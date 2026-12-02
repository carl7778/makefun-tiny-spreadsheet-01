import{mkdirSync as Mk,readdirSync as Rd,readFileSync as Rf,writeFileSync as Wf}from'node:fs';import{join as Jn}from'node:path';
const{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,U=-2209161600000,fl=Math.floor;
const V={e:'#VALUE!'},W={e:'#DIV/0!'},X={e:'#NUM!'},Y={e:'#REF!'},A={e:'#N/A'},Q={e:'#NAME?'},Zc={e:'#CIRC!'};
const j=v=>v&&v.e,r=v=>typeof v=='number'?0:typeof v=='string'?1:2,f=x=>Number.isFinite(x)?x:X;
const N=v=>typeof v=='number'?v:v==null?0:j(v)?v:typeof v=='boolean'?v?1:0:((m=>m?m[2]?+m[1]/100:+m[1]:V)(/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/.exec(v)));
const T=v=>typeof v=='string'?v:v==null?'':j(v)?v:typeof v=='boolean'?v?'TRUE':'FALSE':''+(+v.toPrecision(15));
const B=v=>typeof v=='boolean'?v:j(v)?v:v==null?false:typeof v=='number'?v!=0:((u=>({TRUE:true,FALSE:false}[u]??V))(v.toUpperCase()));
const D=(a,b)=>{if(a==null||b==null){if(a==null&&b==null)return 0;if(a==null)a=r(b)?r(b)==1?'':false:0;else b=r(a)?r(a)==1?'':false:0}const x=r(a),y=r(b);if(x!=y)return x<y?-1:1;if(x==1){const p=a.toLowerCase(),q=b.toLowerCase();return p==q?0:p<q?-1:1}return(a-b)/Math.abs(a-b)||0};
const TOK=/\d+(?:\.\d+)?|"(?:[^"]|"")*"|\$?[A-Z]\$?\d+(?::\$?[A-Z]\$?\d+)?|[A-Za-z_][\w.]*|<>|<=|>=|[-+*/^&=<>%(),]/g;
function P(s){const t=s.match(TOK)||[];let i=0;const op=v=>t[i]==v;
const bin=(n,o)=>()=>{let a=n();while(o.includes(t[i]))a=['b',t[i++],a,n()];return a};
const prim=()=>{const x=t[i++];if(x[0]>='0'&&x[0]<='9')return['l',+x];if(x[0]=='"')return['l',x.slice(1,-1).replaceAll('""','"')];if(/^\$?[A-Z]\$?\d/.test(x)){const[a,b]=x.replaceAll('$','').split(':').map(q=>[q.charCodeAt(0)-64,+q.slice(1)]);return b?['R',[Math.min(a[0],b[0]),Math.min(a[1],b[1]),Math.max(a[0],b[0]),Math.max(a[1],b[1])]]:['r',a[0],a[1]]}if(x[0]>='A'){const w=x.toUpperCase();if(op('(')){i++;const a=[];if(!op(')')){a.push(cmp());while(op(',')){i++;a.push(cmp())}}i++;return['f',w,a]}return w=='TRUE'?['l',true]:w=='FALSE'?['l',false]:['m',w]}const e=cmp();return i++,e};
const un=()=>op('-')||op('+')?['u',t[i++],un()]:prim();
const pct=()=>{let a=un();for(;op('%');i++)a=['p',a];return a};
const cmp=bin(bin(bin(bin(bin(pct,['^']),['*','/']),['+','-']),['&']),['=','<>','<','>','<=','>=']);
return cmp()}
let M,Z;
const G=(c,r)=>{const k=r*32+c,x=M.get(k);if(!x)return null;if(!x.f)return x.v;if(Z.has(k))return Zc;if(x.h)return x.v;const v=K(x.ast);x.v=v==null?0:v??V;x.h=1;return x.v};
const R=n=>n[0]=='R'?n[1]:n[0]=='r'?[n[1],n[2],n[1],n[2]]:null;
const C=(q,u)=>{const o=[];for(let a=q[1];a<=q[3];a++)for(let b=q[0];b<=(u?q[0]:q[2]);b++)o.push(G(b,a));return o};
const S=a=>{const o=[];for(const n of a){const q=R(n);if(q){for(const v of C(q)){if(j(v))return v;if(typeof v=='number')o.push(v)}}else{const v=N(K(n));if(j(v))return v;o.push(v)}}return o};
const look=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){const x=l[k];if(x==null||j(x)||r(x)!=r(v))continue;const o=D(x,v);if(t==0){if(o==0)return k}else if(t==1?o<=0:o>=0)f=k;else break}return f};
const h=v=>j(v)?v:Math.trunc(v),o=(a,l,m)=>a.length>=l&&a.length<=m,su=x=>x.reduce((a,b)=>a+b,0);
const H={
SUM:a=>{const x=S(a);return j(x)?x:f(su(x))},
AVERAGE:a=>{const x=S(a);return j(x)?x:x.length?f(su(x)/x.length):W},
MIN:a=>{const x=S(a);return j(x)?x:x.length?Math.min(...x):0},
MAX:a=>{const x=S(a);return j(x)?x:x.length?Math.max(...x):0},
COUNT:a=>{let n=0;for(const x of a){const q=R(x);if(q){for(const v of C(q))if(typeof v=='number')n++;continue}const v=K(x);if(typeof v=='number')n++;else if(typeof v=='boolean'||(typeof v=='string'&&!j(N(v))))n++}return n},
IF:a=>{if(!o(a,2,3))return V;const c=B(K(a[0]));return j(c)?c:c?K(a[1]):a.length==3?K(a[2]):false},
VLOOKUP:a=>{if(!o(a,3,4))return V;const v=K(a[0]);if(j(v))return v;if(v==null)return A;const q=R(a[1]);if(!q)return V;const c=h(N(K(a[2])));if(j(c))return c;const ap=a.length==4?B(K(a[3])):true;if(j(ap))return ap;if(c>q[2]-q[0]+1)return Y;const k=look(v,C(q,1),ap?1:0);return k<0?A:G(q[0]+c-1,q[1]+k)},
INDEX:a=>{if(!o(a,2,3))return V;const q=R(a[0]);if(!q)return V;let r=h(N(K(a[1])));if(j(r))return r;let c=1;if(a.length==3){c=h(N(K(a[2])));if(j(c))return c}else if(q[1]==q[3]&&q[2]>q[0]){c=r;r=1}if(r<1||c<1)return V;if(r>q[3]-q[1]+1||c>q[2]-q[0]+1)return Y;return G(q[0]+c-1,q[1]+r-1)},
MATCH:a=>{if(!o(a,2,3))return V;const v=K(a[0]);if(j(v))return v;if(v==null)return A;const q=R(a[1]);if(!q)return V;let t=1;if(a.length==3){t=h(N(K(a[2])));if(j(t))return t;t=Math.sign(t)}if(q[1]!=q[3]&&q[0]!=q[2])return A;const k=look(v,C(q),t);return k<0?A:k+1},
CONCAT:a=>{let s='';for(const x of a){const q=R(x);for(const v of q?C(q):[K(x)]){const t=T(v);if(j(t))return t;s+=t}}return s},
LEFT:a=>s(a,1),RIGHT:a=>s(a,0),
LEN:a=>{if(!o(a,1,1))return V;const t=T(K(a[0]));return j(t)?t:t.length},
DATE:a=>{if(!o(a,3,3))return V;const p=[];for(const x of a){const y=h(N(K(x)));if(j(y))return y;p.push(y)}const[g,m,d]=p;if(g<1900||g>9999)return X;const mo=g*12+m-1,yy=fl(mo/12),s=(Date.UTC(yy,mo-yy*12,1)-U)/864e5+d-1;return s>=61&&s<=2958465?s:X},
YEAR:a=>p(a,0),MONTH:a=>p(a,1),DAY:a=>p(a,2)};
function s(a,l){if(!o(a,1,2))return V;const t=T(K(a[0]));if(j(t))return t;const n=a.length==2?h(N(K(a[1]))):1;if(j(n))return n;if(n<0)return V;return l?t.slice(0,n):n==0?'':t.slice(-n)}
function p(a,k){if(!o(a,1,1))return V;let n=N(K(a[0]));if(j(n))return n;n=fl(n);if(n<61||n>2958465)return X;const z=new Date(n*864e5+U);return[z.getUTCFullYear(),z.getUTCMonth()+1,z.getUTCDate()][k]}
function b(op,a,c){if(op=='&'){const s=T(a);if(j(s))return s;const t=T(c);return j(t)?t:s+t}if(op=='='||op=='<>'||op=='<'||op=='>'||op=='<='||op=='>='){if(j(a))return a;if(j(c))return c;const d=D(a,c);return op=='='?d==0:op=='<>'?d!=0:op=='<'?d<0:op=='>'?d>0:op=='<='?d<=0:d>=0}const x=N(a);if(j(x))return x;const y=N(c);if(j(y))return y;if(op=='+')return f(x+y);if(op=='-')return f(x-y);if(op=='*')return f(x*y);if(op=='/')return y==0?W:f(x/y);if(x==0&&y==0)return X;if(x==0&&y<0)return W;const q=Math.pow(x,y);return q!=q?X:f(q)}
function K(n){const k=n[0];if(k=='l')return n[1];if(k=='r')return G(n[1],n[2]);if(k=='R')return V;if(k=='m')return Q;if(k=='u'){const v=K(n[2]);if(n[1]=='+')return v;const x=N(v);return j(x)?x:-x}if(k=='p'){const x=N(K(n[1]));return j(x)?x:x/100}if(k=='f'){const g=H[n[1]];return g?g(n[2]):Q}return b(n[1],K(n[2]),K(n[3]))}
const w=(n,s)=>{const k=n[0];if(k=='r'){const kk=n[2]*32+n[1],y=M.get(kk);if(y&&y.f)s.push(kk)}else if(k=='R'){const q=n[1];for(let a=q[1];a<=q[3];a++)for(let c=q[0];c<=q[2];c++){const y=M.get(a*32+c);if(y&&y.f)s.push(a*32+c)}}else if(k=='b'){w(n[2],s);w(n[3],s)}else if(k=='u')w(n[2],s);else if(k=='p')w(n[1],s);else if(k=='f')for(const a of n[2])w(a,s)};
const F=v=>j(v)?v.e:typeof v=='string'?JSON.stringify(v):typeof v=='boolean'?(v?'TRUE':'FALSE'):v==null?'0':String(v||0);
for(const id of Rd(I)){M=new Map();const d=[];for(const line of Rf(Jn(I,id,'workbook.txt'),'utf8').split('\n')){if(!line)continue;const[ref,s]=line.split('\t'),c=ref.charCodeAt(0)-64,r=+ref.slice(1);let x;if(s[0]=='='){x={c,r,f:1,ast:P(s.slice(1))};d.push([ref,c,r])}else x={c,r,v:s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:s&&+s==s?+s:s};M.set(r*32+c,x)}
const dep=new Map();for(const[k,x]of M)if(x.f){const s=[];w(x.ast,s);dep.set(k,s)}
Z=new Set();for(const k of dep.keys()){const seen=new Set([k]),st=[...dep.get(k)];let h=0;while(st.length){const e=st.pop();if(e==k){h=1;break}if(seen.has(e))continue;seen.add(e);st.push(...dep.get(e))}if(h)Z.add(k)}
Mk(Jn(O,id));Wf(Jn(O,id,'values.txt'),d.map(a=>a[0]+'\t'+F(G(a[1],a[2]))+'\n').join(''))}
