// Import only individual OK submissions of the selected handle, from local exports.
const fs = require('node:fs')
const path = require('node:path')
const {save, fail} = require('./templates.cjs')
const root = path.dirname(__dirname)
const data = path.resolve(process.argv[2] || path.join(root,'../review'))
const handle = (process.argv[3] || 'phibrain').toLowerCase()
const best = new Map()
for (const name of ['submissions.json','current_assessment/recent_sources.json','current_assessment/submissions.json']) {
    const file = path.join(data,name)
    if (!fs.existsSync(file)) continue
    for (const s of JSON.parse(fs.readFileSync(file,'utf8'))) {
        if (s.verdict !== 'OK' || s.author?.members?.length !== 1 || s.author.members[0].handle.toLowerCase() !== handle) continue
        if (!Number.isSafeInteger(s.id) || !Number.isSafeInteger(s.contestId) || !/^[A-Za-z0-9]+$/.test(s.problem.index)) continue
        const id = s.contestId + s.problem.index
        const old = best.get(id)
        const src = s.source || ''
        const cpp = s.programmingLanguage.includes('C++')
        const own = cpp && /#\s*define\s+(?:FER|fastio)\b|\bvoid\s+handler\s*\(\s*int/.test(src)
        const rank = own ? 3 : src && cpp ? 2 : src ? 1 : 0
        if (!old || rank > old.rank || (rank === old.rank && s.id > old.s.id))
            best.set(id, {s,rank,src})
    }
}
if (!best.size) fail('No hay envíos individuales aceptados en los datos locales.')
const groups = new Map()
let own = 0, historical = 0, skipped = 0
for (const [pid,{s,rank,src}] of [...best].sort((a,b) => a[1].s.contestId-b[1].s.contestId || a[0].localeCompare(b[0]))) {
    const bucket = Math.floor(s.contestId/100)*100
    const segment = s.contestId >= 100000 ? 'gym' : 'contest'
    const url = 'https://codeforces.com/' + segment + '/' + s.contestId
    const ext = rank >= 2 ? 'cpp' : /python|pypy/i.test(s.programmingLanguage) ? 'py' : s.programmingLanguage === 'JavaScript' ? 'js' : ''
    const matched = rank === 3
    const family = matched ? 'Codeforces' : 'Historical'
    const group = family + '/' + bucket
    if (!groups.has(group)) groups.set(group,[])
    let code = 'Solo enlace'
    if (src && ext && !/PRIVATE KEY|cookie\s*[:=]|authorization:|api[_-]?(?:key|secret)|github_pat_|ghp_|C:\\Users|\/home\//i.test(src)) {
        const folder = path.join(root,'Solutions',group)
        fs.mkdirSync(folder,{recursive:true})
        const file = pid + '-' + s.id + '.' + ext
        const dst = path.join(folder, file)
        if (!fs.existsSync(dst)) fs.writeFileSync(dst,src,{flag:'wx'})
        else if (fs.readFileSync(dst,'utf8') !== src) fail('Código editado localmente: ' + dst)
        code = ext === 'cpp' ? 'C++' : ext === 'py' ? 'Python' : 'JavaScript'
        if (matched) own++
        else historical++
    } else skipped++
    const title = s.problem.name.replace(/[|\[\]<>\r\n]/g,' ')
    groups.get(group).push('| [' + pid + ' ' + title + '](' + url + '/problem/' + s.problem.index + ') | ' +
        code + ' | [OK ' + s.id + '](' + url + '/submission/' + s.id + ') |')
}
function index(file, lines) {
    fs.mkdirSync(path.dirname(file),{recursive:true})
    const text = lines.join('\n') + '\n'
    if (fs.existsSync(file)) save(file,fs.readFileSync(file,'utf8'),text)
    else fs.writeFileSync(file,text,{flag:'wx'})
}
for (const family of ['Codeforces','Historical']) {
    const md = ['# ' + (family==='Codeforces'?'Codeforces con cabecera personal':'Otros envíos históricos de Codeforces'), '',
        'Un envío individual con veredicto OK por problema, según el historial local. El índice enlaza a Codeforces. La detección de cabecera usa FER, fastio o handler.', '']
    for (const [group,rows] of groups) {
        if (!group.startsWith(family+'/')) continue
        const start = Number(group.split('/')[1])
        const title = 'Concursos ' + start + ' a ' + (start+99)
        md.push('- [' + title + '](' + start + '/README.md) · ' + rows.length)
        index(path.join(root,'Solutions',group,'README.md'),['# ' + title,'','| Problema | Código | Envío |','|---|---|---|',...rows])
    }
    index(path.join(root,'Solutions',family,'README.md'),md)
}
console.log({problems:best.size, own, historical, skipped})
