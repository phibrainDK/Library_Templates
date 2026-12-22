#!/usr/bin/env node
const fs = require('node:fs')
const path = require('node:path')
const {library, insert, save, fail} = require('./templates.cjs')
const root = path.dirname(__dirname)
const base = path.join(__dirname, fs.existsSync(path.join(__dirname,'base.local.cpp')) ? 'base.local.cpp' : 'base.cpp')
const args = process.argv.slice(2)
let dir = path.join(root, 'Templates')
if (args[0] === '--lib') {
    args.shift()
    dir = path.resolve(args.shift())
}
const help = [
    'tk lazy [cf.cpp]          Inserta después de handler. Por defecto usa main.cpp.',
    'tk lazy dsu a.cpp         Admite varias plantillas.',
    'tk new ronda.cpp lazy     Crea un archivo con tu cabecera. Nunca sobrescribe.',
    'tk list [texto]           Busca nombres y alias.',
    'tk find 914F              Busca problemas AC por ID o título.',
    'tk deps ntt               Muestra el orden de dependencias.',
    'tk show lazy              Escribe el fragmento en stdout.',
    'tk sync                   Regenera el catálogo y los enlaces locales.',
    'tk ac URL archivo.cpp [URL-envío]   Registra una solución aceptada localmente.'
].join('\n')

function run() {
    const lib = library(dir)
    const work = path.join(root,'Work')
    const fromRoot = [root,path.dirname(root)].includes(process.cwd())
    function contestFile(name) {
        if (!fromRoot || !name || path.basename(name) !== name) return name
        const dest = path.join(work, name)
        if (fs.existsSync(name) && fs.existsSync(dest) &&
            fs.statSync(name,{bigint:true}).ino !== fs.statSync(dest,{bigint:true}).ino)
            fail('Hay dos copias de ' + name + '. Indica una ruta explícita.')
        return fs.existsSync(name) ? name : dest
    }
    if (!args.length || ['help', '-h', '--help'].includes(args[0])) return console.log(help)
    if (args[0] === 'find') {
        const needle = args.slice(1).join(' ').toLowerCase()
        if (!needle) fail('Indica el número o el título del problema.')
        const folder = path.join(root, 'Solutions')
        for (const file of fs.readdirSync(folder,{recursive:true})) {
            if (!file.endsWith('README.md')) continue
            const index = path.join(folder,file)
            for (const row of fs.readFileSync(index,'utf8').split('\n')) {
                if (!row.startsWith('| [') || !row.toLowerCase().includes(needle)) continue
                const links = [...row.matchAll(/\[([^\]]+)\]\(([^)]+)\)/g)]
                if (links.length < 2) continue
                console.log(links[0][1],links[0][2])
                const submission = links.find(l => l[1].startsWith('OK ') || l[1] === 'Envío')
                if (submission) console.log(submission[2])
                const match = row.match(/\[OK (\d+)\]/)
                if (match) {
                    const stem = links[0][1].split(' ')[0] + '-' + match[1]
                    for (const ext of ['cpp','py','js']) {
                        const local = path.join(path.dirname(index),stem+'.'+ext)
                        if (fs.existsSync(local)) console.log(path.relative(process.cwd(),local))
                    }
                } else {
                    const local = path.resolve(folder,row.split('|')[2].trim().replaceAll(String.fromCharCode(96),''))
                    if (local.startsWith(folder+path.sep) && fs.existsSync(local)) console.log(path.relative(process.cwd(),local))
                }
            }
        }
        return
    }
    if (args[0] === 'sync' || args[0] === 'ac') {
        const repo = require('./repository.cjs')
        if (args[0] === 'sync') return repo.sync(root, dir, lib)
        args[2] = contestFile(args[2])
        return repo.ac(root, args.slice(1))
    }
    if (args[0] === 'list') {
        const filter = args.slice(1).join(' ').toLowerCase()
        for (const {id, group} of lib.modules.values()) {
            const line = [id, lib.config.aliases[id] || '', group].join('  ')
            if (line.toLowerCase().includes(filter)) console.log(line)
        }
        return
    }
    const cmd = ['new','show','deps','add'].includes(args[0]) ? args.shift() : 'add'
    const file = cmd === 'new' ? args.shift() : /\.(cpp|cc|cxx)$/i.test(args.at(-1)) ? args.pop() : 'main.cpp'
    const ids = args.flatMap(s => s.trim().toLowerCase().split(/[,+\s]+/)).filter(Boolean)
    if (!ids.length && cmd !== 'new') fail(help)
    const order = lib.resolve(ids)
    if (cmd === 'deps') return console.log(order.join(' -> '))
    if (cmd === 'show') return console.log(order.map(id => lib.modules.get(id).body).join('\n\n'))
    if (!file || !/\.(cpp|cc|cxx)$/i.test(file)) fail('Indica un archivo .cpp, .cc o .cxx.')
    const target = path.resolve(contestFile(file))
    if (target.startsWith(dir + path.sep) || target.startsWith(__dirname + path.sep) ||
        target.startsWith(path.join(root,'Templates') + path.sep) ||
        target.startsWith(path.join(root,'Solutions') + path.sep))
        fail('Elige un archivo de concurso fuera de las plantillas.')
    if (cmd === 'new') {
        fs.writeFileSync(target, insert(fs.readFileSync(base,'utf8'), lib, ids), {flag: 'wx'})
        return console.log('Creado ' + path.relative(process.cwd(),target))
    }
    if (!fs.lstatSync(target).isFile()) fail('Se necesita un archivo regular.')
    const old = fs.readFileSync(target, 'utf8')
    if (old.includes('\uFFFD') || old.includes('\0')) fail('Guarda el archivo como UTF-8.')
    const source = old.trim() ? old : fs.readFileSync(base, 'utf8')
    const next = insert(source, lib, ids)
    save(target, old, next)
    console.log(file + (old === next ? ' sin cambios' : ' + ' + order.join(', ')))
}

try { run() } catch (e) {
    console.error('tk: ' + e.message)
    process.exitCode = 1
}
