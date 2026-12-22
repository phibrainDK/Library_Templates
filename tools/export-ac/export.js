globalThis.exportAccepted=async function(site,items){
 const id='phibrain-ac-export'
 if(document.getElementById(id))return 'Ya hay un panel activo.'
 if((site==='atcoder'&&location.hostname!=='atcoder.jp')||(site==='spoj'&&!['www.spoj.com','spoj.com'].includes(location.hostname)))return 'Cambió la página.'
 const panel=document.createElement('section')
 panel.id=id
 panel.style.cssText='position:fixed;bottom:20px;right:20px;z-index:2147483647;background:#12253b;color:white;padding:20px;border-radius:12px;font:16px sans-serif;box-shadow:0 6px 18px #0004'
 const label=document.createElement('p')
 panel.append(label)
 document.body.append(panel)
 const records=[]
 function button(text,action){
   const b=document.createElement('button')
   b.textContent=text
   b.style.cssText='color:#12253b;padding:7px;margin-right:8px;background:#e7f5ff;border-radius:6px'
   b.onclick=e=>{if(e.isTrusted)action(b)}
   panel.append(b)
 }
 let stop=false
 function save(){
    if(!records.length)return
    const a=document.createElement('a')
    a.download=site+'-phibrain-ac.json'
    a.href=URL.createObjectURL(new Blob([JSON.stringify(records)],{type:'application/json'}))
    a.click()
    setTimeout(()=>URL.revokeObjectURL(a.href),30000)
 }
 label.textContent=site+' · phibrain · '+items.length+' AC disponibles'
 if(!items.length){label.textContent='Lista pendiente. Recarga la extensión al actualizarla.';return}
 async function begin(){
    label.textContent=site+" · Conectando…"
    for(const item of items){
        if(stop)break
        const num=String(item.id)
        if(!/^\d+$/.test(num))return
        const at=site==='atcoder'
        if(at&&!/^[\w-]+$/.test(item.contest))return
        const route=at?'/contests/'+item.contest+'/submissions/'+num:'/files/src/save/'+num+'/'
        try{
            const r=await fetch(route,{redirect:'error',mode:'same-origin'})
            if(!r.ok)throw Error('HTTP '+r.status)
            const text=await r.text()
            let source
            if(at){
                const d=new DOMParser().parseFromString(text,'text/html')
                if(!d.querySelector('a[href="/users/phibrain"]')||!d.querySelector('a[href="/contests/'+item.contest+'/tasks/'+item.code+'"]')||
                   !Array.from(d.querySelectorAll('.label,td,span')).some(e=>e.textContent.trim()==='AC'))throw Error('No se confirmó el AC')
                source=d.querySelector('#submission-code')?.textContent
            }else{
                if(/text\/html/.test(r.headers.get('content-type')||'')||/^\s*<(?:html|!doctype)/i.test(text))throw Error('No se obtuvo el código')
                source=text
            }
            if(!source?.trim())throw Error('Sin código')
            records.push({id:num,source})
            label.textContent=site+' · '+records.length+' / '+items.length+' · No cierres la pestaña'
        } catch(e){
            label.textContent='Pausa en '+num+' · '+e.message+' · '+records.length+' guardados'
            return
        }
        await new Promise(r=>setTimeout(r,1800))
    }
    label.textContent='Listo · '+records.length+' fuentes. Guarda el JSON en Descargas.'
    save()
 }
 button('Guardar JSON',save)
 button('Detener',()=>{stop=true})
 begin()
 return 'Exportación iniciada.'
}
