#!/usr/bin/env node
const fs = require('node:fs')
const path = require('node:path')
const {library, insert, save, fail} = require('./templates.cjs')
const root = path.dirname(__dirname)
const base = path.join(__dirname, fs.existsSync(path.join(__dirname,'base.local.cpp')) ? 'base.local.cpp' : 'base.cpp')
function fresh() {
    const poem = path.join(__dirname,'poem.local.txt')
    const prefix = fs.existsSync(poem) ? fs.readFileSync(poem,'utf8') : ''
    return prefix + fs.readFileSync(base,'utf8')
}
const args = process.argv.slice(2)
let dir = path.join(root, 'Templates')
if (args[0] === '--lib') {
    args.shift()
    dir = path.resolve(args.shift())
}
const help = [
    'tk lazy [cf.cpp]          Inserta después de handler. Por defecto usa main.cpp.',
    'tk lazy dsu a.cpp         Admite varias plantillas.',
    'tk reset main.cpp         Guarda una copia y restaura la cabecera.',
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
        return require('./search.cjs')(root, needle)
    }
    if (args[0] === 'sync' || args[0] === 'ac') {
        const repo = require('./repository.cjs')
        if (args[0] === 'sync') {
            repo.sync(root, dir, lib)
            return require('./search.cjs')(root)
        }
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
    const cmd = ['new','reset','show','deps','add'].includes(args[0]) ? args.shift() : 'add'
    const file = ['new','reset'].includes(cmd) ? args.shift() : /\.(cpp|cc|cxx)$/i.test(args.at(-1)) ? args.pop() : 'main.cpp'
    const ids = args.flatMap(s => s.trim().toLowerCase().split(/[,+\s]+/)).filter(Boolean)
    if (!ids.length && !['new','reset'].includes(cmd)) fail(help)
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
        fs.writeFileSync(target, insert(fresh(), lib, ids), {flag: 'wx'})
        return console.log('Creado ' + path.relative(process.cwd(),target))
    }
    if (!fs.lstatSync(target).isFile()) fail('Se necesita un archivo regular.')
    const old = fs.readFileSync(target, 'utf8')
    if (old.includes('\uFFFD') || old.includes('\0')) fail('Guarda el archivo como UTF-8.')
    if (cmd === 'reset') {
        const canonical = path.join(work,path.basename(target))
        if (path.dirname(target) !== work && !(fs.existsSync(canonical) &&
            fs.statSync(canonical,{bigint:true}).ino === fs.statSync(target,{bigint:true}).ino))
            fail('Solo se puede reiniciar un archivo de Work.')
        const next = insert(fresh(),lib,ids)
        if (old === next) return console.log(file + ' ya está limpio.')
        const backups = path.join(work,'.backups')
        fs.mkdirSync(backups,{recursive:true})
        const backup = path.join(backups,Date.now() + '-' + path.basename(target))
        fs.writeFileSync(backup,old,{flag:'wx'})
        console.log('Respaldo: ' + path.relative(process.cwd(),backup))
        save(target,old,next)
        return console.log('Restablecido ' + file)
    }
    const source = old.trim() ? old : fresh()
    const next = insert(source, lib, ids)
    save(target, old, next)
    console.log(file + (old === next ? ' sin cambios' : ' + ' + order.join(', ')))
}

try { run() } catch (e) {
    console.error('tk: ' + e.message)
    process.exitCode = 1
}
