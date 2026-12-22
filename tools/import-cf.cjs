// Import only individual OK submissions of the selected handle, from local exports.
const fs = require('node:fs')
const path = require('node:path')
const {save, fail} = require('./templates.cjs')
const root = path.dirname(__dirname)
const data = path.resolve(process.argv[2] || path.join(root,'../review'))
const handle = (process.argv[3] || 'phibrain').toLowerCase()
const best = new Map()
const files = ['submissions.json','current_assessment/recent_sources.json','current_assessment/submissions.json'].map(name=>path.join(data,name))
files.push(path.join(root,'Lab/local/cf-2000-sources.json'),path.join(root,'Lab/local/cf-accepted.json'))
for (const file of files) {
    if (!fs.existsSync(file)) continue
    for (const s of JSON.parse(fs.readFileSync(file,'utf8'))) {
        if (s.verdict !== 'OK' || s.author?.members?.length !== 1 || s.author.members[0].handle.toLowerCase() !== handle) continue
        if (!Number.isSafeInteger(s.id) || !Number.isSafeInteger(s.contestId) || !/^[A-Za-z0-9]+$/.test(s.problem.index)) continue
        if (!Number.isSafeInteger(s.problem.rating) || s.problem.rating < 2000) continue
        const id = s.contestId + s.problem.index
        const old = best.get(id)
        const src = s.source || ''
        const cpp = s.programmingLanguage.includes('C++')
        const own = cpp && /#\s*define\s+(?:FER|fastio)\b|\bvoid\s+handler\s*\(\s*int/.test(src)
        const rank = own ? 3 : src && cpp ? 2 : src ? 1 : 0
        if (!old || (!!src && !old.src) || (!!src === !!old.src && s.id > old.s.id))
            best.set(id, {s,rank,src})
    }
}
if (!best.size) fail('No hay envíos individuales aceptados en los datos locales.')
const groups = new Map()
let own = 0, historical = 0, skipped = 0
for (const [pid,{s,rank,src}] of [...best].sort((a,b) => a[1].s.contestId-b[1].s.contestId || a[0].localeCompare(b[0]))) {
    const segment = s.contestId >= 100000 ? 'gym' : 'contest'
    const url = 'https://codeforces.com/' + segment + '/' + s.contestId
    const ext = rank >= 2 ? 'cpp' : /python|pypy/i.test(s.programmingLanguage) ? 'py' : s.programmingLanguage === 'JavaScript' ? 'js' : ''
    const matched = rank === 3
    const group = 'Codeforces/' + s.problem.rating
    if (!groups.has(s.problem.rating)) groups.set(s.problem.rating,[])
    let code = 'Solo enlace'
    if (src && ext && !/PRIVATE KEY|cookie\s*[:=]|authorization:|api[_-]?(?:key|secret)|github_pat_|ghp_|C:\\Users|\/home\//i.test(src)) {
        const folder = path.join(root,'Solutions',group)
        fs.mkdirSync(folder,{recursive:true})
        const name = s.problem.name.replace(/[^\p{L}\p{N} ._+-]+/gu,' ').replace(/\s+/g,' ').trim().slice(0,90)
        const file = [pid, name || 'Problem', s.id].join(' - ') + '.' + ext
        const dst = path.join(folder, file)
        if (!fs.existsSync(dst)) fs.writeFileSync(dst,src,{flag:'wx'})
        else if (fs.readFileSync(dst,'utf8') !== src) fail('Código editado localmente: ' + dst)
        code = ext === 'cpp' ? 'C++' : ext === 'py' ? 'Python' : 'JavaScript'
        if (matched) own++
        else historical++
    } else skipped++
    const title = s.problem.name.replace(/[|\[\]<>\r\n]/g,' ')
    groups.get(s.problem.rating).push('| [' + pid + ' ' + title + '](' + url + '/problem/' + s.problem.index + ') | ' +
        code + ' | [OK ' + s.id + '](' + url + '/submission/' + s.id + ') |')
}
function index(file, lines) {
    fs.mkdirSync(path.dirname(file),{recursive:true})
    const text = lines.join('\n') + '\n'
    if (fs.existsSync(file)) save(file,fs.readFileSync(file,'utf8'),text)
    else fs.writeFileSync(file,text,{flag:'wx'})
}
const md = ['# Codeforces · 2000+', '',
    '**'+best.size+' problemas** con un envío individual aceptado. Ordenados por dificultad del problema. Se excluyen los envíos de equipo y los problemas sin rating.', '',
    'Cada carpeta agrupa los problemas de un rating. Los enlaces OK llevan al envío en Codeforces. Las fuentes se guardan únicamente en local.', '',
    '| Rating | Problemas | Acumulado ≥ rating |','|---|---:|---:|']
const ratings=[...groups.keys()].sort((a,b)=>b-a)
let total = 0
for (const rating of ratings) {
    const count = groups.get(rating).length
    total += count
    md.push('| ['+rating+']('+rating+'/README.md) | '+count+' | '+total+' |')
}
for (const rating of ratings) {
    const rows = groups.get(rating)
    const table = ['| Problema | Lenguaje | Envío |','|---|---|---|',...rows]
    md.push('','## Rating '+rating,'',...table)
    index(path.join(root,'Solutions/Codeforces',String(rating),'README.md'),
        ['# Codeforces · '+rating,'','[Todos los ratings](../README.md) · '+rows.length+' problemas','',...table])
}
index(path.join(root,'Solutions/Codeforces/README.md'),md)
console.log({problems:best.size, own, historical, skipped})
