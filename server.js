import dotenv from 'dotenv';
dotenv.config({ override: true });
import express from 'express';
import { execFile } from 'node:child_process';
import { promisify } from 'node:util';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import crypto from 'node:crypto';

const run = promisify(execFile);
const app = express();
app.use(express.json({ limit: '200kb' }));
app.use(express.static('public'));

const SKIP = new Set(['node_modules', '.git', 'dist', 'build', '.next', '__pycache__', 'venv', '.venv', 'vendor', 'coverage']);
const EXT = new Set(['.js', '.jsx', '.mjs', '.cjs', '.ts', '.tsx', '.py']);
const JS_TRY = ['', '.js', '.jsx', '.ts', '.tsx', '.mjs', '.cjs', '/index.js', '/index.ts', '/index.tsx', '/index.jsx'];
const URL_RE = /^https:\/\/github\.com\/([\w.-]+)\/([\w.-]+?)(?:\.git)?\/?$/;
const repos = new Map();

async function walk(dir, root, out) {
  for (const e of await fs.readdir(dir, { withFileTypes: true })) {
    if (SKIP.has(e.name)) continue;
    const full = path.join(dir, e.name);
    if (e.isDirectory()) await walk(full, root, out);
    else if (EXT.has(path.extname(e.name)) && out.length < 1500 && (await fs.stat(full)).size < 300_000)
      out.push(path.relative(root, full).split(path.sep).join('/'));
  }
}

function imports(src, isPy) {
  const out = [];
  if (isPy) {
    for (const m of src.matchAll(/^[ \t]*from[ \t]+(\.*[\w.]*)[ \t]+import[ \t]+([\w*, \t]+)/gm))
      out.push([m[1], m[2].split(',').map(s => s.trim().split(/\s+/)[0]).filter(Boolean)]);
    for (const m of src.matchAll(/^[ \t]*import[ \t]+([\w.]+(?:[ \t]*,[ \t]*[\w.]+)*)/gm))
      m[1].split(',').forEach(s => out.push([s.trim(), []]));
  } else
    for (const m of src.matchAll(/(?:from|import|require)\s*\(?\s*['"]([^'"\n]+)['"]/g)) out.push([m[1], []]);
  return out;
}

function jsResolve(spec, from, set) {
  let bases;
  if (spec.startsWith('.')) bases = [path.posix.join(path.posix.dirname(from), spec)];
  else if (/^[@~]\//.test(spec)) bases = [`src/${spec.slice(2)}`, spec.slice(2)];
  else return [];
  for (const raw of bases) {
    const b = path.posix.normalize(raw);
    for (const c of [b, b.replace(/\.[mc]?jsx?$/, '')]) for (const x of JS_TRY) if (set.has(c + x)) return [c + x];
  }
  return [];
}

function pyMap(files) {
  const m = new Map();
  for (const f of files.filter(f => f.endsWith('.py'))) {
    const parts = f.slice(0, -3).split('/');
    if (parts.at(-1) === '__init__') parts.pop();
    for (let i = 0; i < parts.length; i++) { const k = parts.slice(i).join('.'); if (k && !m.has(k)) m.set(k, f); }
  }
  return m;
}

function pyResolve(spec, names, from, set, map) {
  const dots = spec.match(/^\.*/)[0].length, rest = spec.slice(dots);
  const j = (...p) => p.filter(Boolean).join('/');
  const mod = t => t && [`${t}.py`, `${t}/__init__.py`].find(x => set.has(x));
  if (dots) {
    const d = from.split('/').slice(0, -1);
    d.length = Math.max(0, d.length - (dots - 1));
    const b = j(...d, ...rest.split('.').filter(Boolean));
    return [...new Set([mod(b), ...names.map(n => mod(j(b, n)))].filter(Boolean))];
  }
  return [...new Set([map.get(rest), ...names.map(n => map.get(`${rest}.${n}`))].filter(Boolean))];
}

const pkgName = (s, isPy) => s.startsWith('.') ? null : isPy ? s.split('.')[0] : s.startsWith('@') ? s.split('/').slice(0, 2).join('/') : s.split('/')[0];

function scc(n, adj) {
  let t = 0, c = 0;
  const idx = Array(n).fill(-1), low = [], on = [], st = [], comp = Array(n).fill(-1);
  const go = v => {
    idx[v] = low[v] = t++; st.push(v); on[v] = true;
    for (const w of adj[v]) {
      if (idx[w] < 0) { go(w); low[v] = Math.min(low[v], low[w]); }
      else if (on[w]) low[v] = Math.min(low[v], idx[w]);
    }
    if (low[v] === idx[v]) {
      const m = []; let w;
      do { w = st.pop(); on[w] = false; m.push(w); } while (w !== v);
      if (m.length > 1) { m.forEach(x => (comp[x] = c)); c++; }
    }
  };
  for (let v = 0; v < n; v++) if (idx[v] < 0) go(v);
  return { comp, count: c };
}

function quality(nodes, cycles) {
  const issues = [];
  for (let c = 0; c < cycles; c++) {
    const f = nodes.filter(n => n.scc === c).map(n => n.id);
    issues.push({ sev: 'high', title: `Circular dependency (${f.length} files)`, detail: 'These files import each other in a loop, so none of them can be understood, tested or changed on its own. Move the shared code into a new module that both sides import.', files: f.slice(0, 12) });
  }
  const pick = (fn, sort) => nodes.filter(fn).sort(sort);
  const big = pick(n => n.lines > 500, (a, b) => b.lines - a.lines);
  const god = pick(n => n.out > 12, (a, b) => b.out - a.out);
  const hub = pick(n => n.in > 15, (a, b) => b.in - a.in);
  const orph = pick(n => !n.in && !n.out && !n.test, () => 0);
  if (big.length) issues.push({ sev: 'med', title: `${big.length} very large files`, detail: 'Files over 500 lines usually do too many jobs. Split them by responsibility.', files: big.slice(0, 10).map(n => n.id) });
  if (god.length) issues.push({ sev: 'med', title: `${god.length} files import too much`, detail: 'Importing more than 12 modules means the file knows about too many parts of the system.', files: god.slice(0, 10).map(n => n.id) });
  if (hub.length) issues.push({ sev: 'low', title: `${hub.length} heavily used files`, detail: 'More than 15 files depend on each of these. A change here ripples widely, so keep them small, stable and well tested.', files: hub.slice(0, 10).map(n => n.id) });
  if (orph.length) issues.push({ sev: 'low', title: `${orph.length} unconnected files`, detail: 'Nothing imports these and they import nothing internal. They may be dead code, scripts or entry points.', files: orph.slice(0, 10).map(n => n.id) });
  const score = Math.max(0, Math.round(100 - Math.min(cycles * 8, 40) - Math.min(big.length * 3, 20) - Math.min(god.length * 4, 20) - Math.min(orph.length, 10)));
  return { score, issues };
}

async function analyze(dir) {
  const files = []; await walk(dir, dir, files); files.sort();
  const set = new Set(files), py = pyMap(files), idx = new Map(files.map((f, i) => [f, i]));
  const nodes = [], edges = [], ext = new Map();
  for (const f of files) {
    const src = await fs.readFile(path.join(dir, f), 'utf8'), isPy = f.endsWith('.py');
    const deps = new Set(), pk = new Set();
    for (const [spec, names] of imports(src, isPy)) {
      const ts = isPy ? pyResolve(spec, names, f, set, py) : jsResolve(spec, f, set);
      if (ts.length) ts.forEach(t => t !== f && deps.add(t));
      else { const p = pkgName(spec, isPy); if (p) { pk.add(p); ext.set(p, (ext.get(p) || 0) + 1); } }
    }
    const parts = f.split('/');
    const group = parts.length === 1 ? 'root' : ['src', 'app', 'lib', 'packages'].includes(parts[0]) && parts.length > 2 ? `${parts[0]}/${parts[1]}` : parts[0];
    nodes.push({ id: f, group, lines: src.split('\n').length, in: 0, out: 0, scc: -1, test: /(^|\/)(tests?|__tests__|spec)(\/|$)|\.(test|spec)\.|(^|\/)test_/.test(f), ext: [...pk].slice(0, 8) });
    deps.forEach(d => edges.push([idx.get(f), idx.get(d)]));
  }
  const adj = nodes.map(() => []);
  edges.forEach(([a, b]) => { adj[a].push(b); nodes[a].out++; nodes[b].in++; });
  const { comp, count } = scc(nodes.length, adj);
  nodes.forEach((n, i) => (n.scc = comp[i]));
  return { nodes, edges, externals: [...ext].sort((a, b) => b[1] - a[1]).slice(0, 25), quality: quality(nodes, count) };
}

app.get('/api/health', (_, res) => res.json({ groq: !!process.env.GROQ_API_KEY }));

app.post('/api/index', async (req, res) => {
  const m = URL_RE.exec(String(req.body.url || '').trim());
  if (!m) return res.status(400).json({ error: 'Enter a public GitHub URL such as https://github.com/owner/repo' });
  const id = crypto.randomUUID(), dir = path.join(os.tmpdir(), 'repovisor', id);
  try {
    await run('git', ['clone', '--depth', '1', '--quiet', '--', `https://github.com/${m[1]}/${m[2]}.git`, dir], { timeout: 90_000, env: { ...process.env, GIT_TERMINAL_PROMPT: '0' } });
    const g = await analyze(dir);
    if (!g.nodes.length) throw new Error('No JavaScript, TypeScript or Python files found in this repository.');
    if (repos.size >= 5) { const [k, v] = repos.entries().next().value; repos.delete(k); fs.rm(v.dir, { recursive: true, force: true }); }
    const out = { id, name: `${m[1]}/${m[2]}`, dir, ...g };
    repos.set(id, out);
    const { dir: _d, ...pub } = out;
    res.json(pub);
  } catch (e) {
    fs.rm(dir, { recursive: true, force: true });
    res.status(500).json({ error: /not found|Authentication|could not read/i.test(e.message) ? 'Repository not found, or it is private. Only public repos work.' : e.message.slice(0, 300) });
  }
});

function context(r) {
  const groups = {}; r.nodes.forEach(n => (groups[n.group] = (groups[n.group] || 0) + 1));
  const top = [...r.nodes].sort((a, b) => b.in - a.in).slice(0, 12).map(n => `${n.id} (used by ${n.in}, imports ${n.out}, ${n.lines} lines)`);
  return `Repository: ${r.name}
Files: ${r.nodes.length}; internal dependencies: ${r.edges.length}; quality score: ${r.quality.score}/100
Folders: ${Object.entries(groups).map(([k, v]) => `${k}(${v})`).join(', ')}
Most depended-on files:\n${top.join('\n')}
Issues: ${r.quality.issues.map(i => i.title).join('; ') || 'none'}
External packages: ${r.externals.slice(0, 15).map(e => e[0]).join(', ')}`;
}

async function snippets(r, q) {
  const words = q.toLowerCase().match(/[a-z0-9_./-]{3,}/g) || [];
  const ranked = r.nodes.map(n => ({ n, s: words.filter(w => n.id.toLowerCase().includes(w)).length * 10 + n.in * 0.1 }))
    .filter(x => x.s >= 10).sort((a, b) => b.s - a.s).slice(0, 3);
  const parts = [];
  for (const { n } of ranked) {
    const t = (await fs.readFile(path.join(r.dir, n.id), 'utf8')).split('\n').slice(0, 120).join('\n').slice(0, 3500);
    parts.push(`--- ${n.id} (imports: ${n.out}, imported by: ${n.in}) ---\n${t}`);
  }
  return parts.join('\n\n');
}

app.post('/api/ask', async (req, res) => {
  const key = process.env.GROQ_API_KEY;
  if (!key) return res.status(503).json({ error: 'Groq is not configured. Add GROQ_API_KEY to your .env file and restart the server.' });
  const r = repos.get(req.body.id);
  if (!r) return res.status(404).json({ error: 'This repository session expired. Index the repository again.' });
  const q = String(req.body.question || '').slice(0, 1500);
  const history = (Array.isArray(req.body.history) ? req.body.history : []).slice(-6)
    .filter(h => ['user', 'assistant'].includes(h.role)).map(h => ({ role: h.role, content: String(h.content).slice(0, 2000) }));
  try {
    const sys = `You are RepoVisor, a senior engineer explaining a codebase from its dependency graph. Answer only from the context below, cite file paths in backticks, be concise and practical, and say so when the context is not enough.\n\n${context(r)}\n\n${await snippets(r, q)}`;
    const resp = await fetch('https://api.groq.com/openai/v1/chat/completions', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Authorization: `Bearer ${key}` },
      body: JSON.stringify({ model: process.env.GROQ_MODEL || 'llama-3.3-70b-versatile', temperature: 0.2, max_tokens: 900, messages: [{ role: 'system', content: sys }, ...history, { role: 'user', content: q }] }),
    });
    const j = await resp.json();
    if (!resp.ok) throw new Error(j.error?.message || 'Groq request failed');
    res.json({ answer: j.choices[0].message.content });
  } catch (e) { res.status(502).json({ error: e.message.slice(0, 300) }); }
});

const PORT = process.env.PORT || 3000;

app.listen(PORT, '0.0.0.0', () => {
  console.log('RepoVisor running on port ${PORT}');
});
