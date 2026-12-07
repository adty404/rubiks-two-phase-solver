import{mkdirSync as M,readdirSync as R,readFileSync as F,writeFileSync as W}from'fs'
import{brotliDecompressSync as B}from'zlib'
const E=process.env,I=E.MAKEFUN_INPUT_DIR??'/input',O=E.MAKEFUN_OUTPUT_DIR??'/output',x=new WebAssembly.Instance(new WebAssembly.Module(B(F(new URL('w',import.meta.url))))).exports,d=R(I).sort(),u=new Uint8Array(x.memory.buffer,x.io(),2048)
d.map((k,i)=>u.set(F(I+`/${k}/cube.txt`).subarray(0,54),i*128))
x.run(d.length,5.3e8)
d.map((k,i)=>{M(k=O+'/'+k,{recursive:!0});W(k+'/solution.txt',u.subarray(i=i*128+1,i+u[i-1]))})
