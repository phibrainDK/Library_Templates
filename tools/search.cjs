const fs = require('fs')
const path = require('path')

module.exports = function search(root, query, highlight = text => text) {
    let matches = 0
    const dir = path.join(root, 'Solutions')
    const files = new Map()
    for (const file of fs.readdirSync(dir, {recursive:true})) {
        const rel = file.split(path.sep).join('/')
        const match = rel.match(/^(.*?)\/.*?[-/] ?(\d+)\.\w+$/)
        if (!match) continue
        const judge = match[1] === 'Historical' ? 'Codeforces' : match[1]
        files.set(judge + '/' + match[2], rel)
    }
    const local = ['# Fuentes locales', '']
    const counts = new Map()
    for (const judge of ['Codeforces','AtCoder','CodeChef','SPOJ','Yosupo','']) {
        const index = path.join(dir, judge, 'README.md')
        if (!fs.existsSync(index)) continue
        const name = judge || 'Nuevas soluciones'
        local.push('## ' + name, '')
        let rating = ''
        for (const row of fs.readFileSync(index,'utf8').split('\n')) {
            if (judge && (row.startsWith('## Rating ') || row === '## Sin rating')) {
                rating = row.replace(/^## (Rating )?/, '').trim()
                local.push('', '#'+row, '')
            }
            if (!row.startsWith('| [')) continue
            const links = [...row.matchAll(/\[([^\]]+)\]\(([^)]+)\)/g)]
            if (!links.length || !links[0][2].startsWith('https://')) continue
            counts.set(judge, (counts.get(judge) || 0) + 1)
            const [,label,url] = links[0]
            if (judge === 'Yosupo') rating = row.split('|')[2].trim()
            const submissions = links.filter(l => /^(AC |OK |Envío)/.test(l[1]))
            const paths = submissions.map(l => files.get(judge+'/'+l[1].split(' ')[1]))
            if (!judge) {
                const rel = row.split('|')[2].replaceAll(String.fromCharCode(96),'').trim()
                if (/^[\w.-]+\/[\w-]+\.cpp$/.test(rel) && !rel.startsWith('.') && fs.existsSync(path.join(dir,rel))) paths.push(rel)
            }
            const present = paths.filter(Boolean)
            const refs = present.map(rel => '['+path.basename(rel)+']('+encodeURI(rel)+')')
            local.push('- ['+label.trim()+']('+url+') · '+(refs.join(' · ') || 'Solo enlace'))
            const heading = rating ? name+' '+rating : name
            if (!query) continue
            const prefix = judge.toLowerCase()+' '
            const scoped = judge && query.startsWith(prefix)
            const term = scoped ? query.slice(prefix.length) : query
            if (scoped && /^\d{3,4}$/.test(term)) {
                if (rating.split(/[-+]/)[0] !== term) continue
            } else if (!(heading+' '+row).toLowerCase().includes(term)) continue
            if (matches++) console.log()
            console.log(highlight(heading) + '  ·  ' + label.trim())
            console.log('  Problema       ', url)
            for (const [,title,link] of submissions) console.log('  ' + title.padEnd(15), link)
            for (const rel of present) console.log('  Archivo        ', path.relative(process.cwd(),path.join(dir,rel)).split(path.sep).join('/'))
            if (!present.length) console.log('  Solo enlace')
        }
        local.push('')
    }
    if (query) {
        if (!matches) console.log('Sin coincidencias para "' + query + '".')
        else if (matches > 1) console.log('\n' + highlight(matches + ' resultados'))
        return
    }
    fs.writeFileSync(path.join(dir,'LOCAL.md'),local.join('\n'))
    const overview = path.join(dir,'README.md')
    if (!fs.existsSync(overview)) return
    const old = fs.readFileSync(overview,'utf8')
    const next = old.replace(/^(\| \[(\w+)\]\(\w+\/README\.md\) \| )[^|]+/gm,
        (line,prefix,judge) => counts.has(judge) ? prefix + counts.get(judge) + ' ' : line)
    if (old !== next) fs.writeFileSync(overview,next)
}
