const statusBox=document.getElementById('status'), run=document.getElementById('run')
function report(err){statusBox.textContent='No se pudo iniciar. '+err.message;run.disabled=false}
async function openPanel(){
 const [tab]=await chrome.tabs.query({active:true,currentWindow:true})
 const url=new URL(tab.url || 'about:blank')
 const site=url.hostname==='atcoder.jp'?'atcoder':['www.spoj.com','spoj.com'].includes(url.hostname)?'spoj':''
 if(!site||url.protocol!=='https:'){
   statusBox.textContent='Abre tu perfil en atcoder.jp o spoj.com. Pulsa el icono de la extensión desde esa pestaña.'
   return
 }
 const response=await fetch(chrome.runtime.getURL(site+'.json'))
 if(!response.ok)throw Error('No se encontró la lista de AC.')
 const list=await response.json()
 statusBox.textContent=site+' · '+list.length+' problemas.\nSe guardará un JSON en Descargas. Deja la pestaña abierta.'
 run.disabled=!list.length
 run.onclick=async ()=>{
   try{
      run.disabled=true
      statusBox.textContent='Abriendo el panel…'
      const [r]=await chrome.scripting.executeScript({target:{tabId:tab.id},func:globalThis.exportAccepted,args:[site,list]})
      if(!r.result)throw Error('Recarga el perfil antes de volver a pulsar.')
      statusBox.textContent=r.result+' Puedes cerrar este menú y ver el avance abajo a la derecha.'
   }catch(e){report(e)}
 }
}
openPanel().catch(report)
