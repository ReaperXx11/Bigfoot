"use strict";
/* sound, weapons, reloading, creatures, safes, rules */

/* ---------- audio ---------- */
let ac=null,noiseBuf=null,windG=null;
function audioInit(){if(ac){ac.resume();return;}try{ac=new (window.AudioContext||window.webkitAudioContext)();
 noiseBuf=ac.createBuffer(1,ac.sampleRate*2,ac.sampleRate);const d=noiseBuf.getChannelData(0);for(let i=0;i<d.length;i++)d[i]=Math.random()*2-1;
 const s=ac.createBufferSource(),f=ac.createBiquadFilter();windG=ac.createGain();s.buffer=noiseBuf;s.loop=true;f.type='bandpass';f.frequency.value=320;f.Q.value=.8;windG.gain.value=.03;s.connect(f).connect(windG).connect(ac.destination);s.start();}catch(e){ac=null;}}
function out(vol,pan){const g=ac.createGain();g.gain.value=vol;if(ac.createStereoPanner){const p=ac.createStereoPanner();p.pan.value=pan;g.connect(p).connect(ac.destination);}else g.connect(ac.destination);return g;}
function boom(vol,freq,dur,pan=0,delay=0){if(!ac)return;const s=ac.createBufferSource(),f=ac.createBiquadFilter(),g=out(vol,pan),t=ac.currentTime+delay;
 s.buffer=noiseBuf;f.type='lowpass';f.frequency.value=freq;g.gain.setValueAtTime(Math.max(.002,vol),t);g.gain.exponentialRampToValueAtTime(.001,t+dur);s.connect(f).connect(g);s.start(t,Math.random());s.stop(t+dur);}
function tone(f0,f1,dur,vol,type='sawtooth',pan=0,cut=900,delay=0){if(!ac||vol<=.001)return;const o=ac.createOscillator(),g=out(.001,pan),f=ac.createBiquadFilter(),t=ac.currentTime+delay;
 o.type=type;f.type='lowpass';f.frequency.value=cut;o.frequency.setValueAtTime(f0,t);o.frequency.linearRampToValueAtTime(f1,t+dur*.4);o.frequency.linearRampToValueAtTime(f0*.7,t+dur);
 g.gain.setValueAtTime(.001,t);g.gain.linearRampToValueAtTime(vol,t+dur*.2);g.gain.exponentialRampToValueAtTime(.001,t+dur);o.connect(f).connect(g);o.start(t);o.stop(t+dur);}
const click=(v=.3,f=3500)=>boom(v,f,.05);

/* ---------- state ---------- */
const WEAPONS={
 knife:{name:'Hunting Knife',dmg:40,rate:.55,range:3,clip:0},
 revolver:{name:'Revolver',dmg:34,rate:.38,range:90,clip:6,spread:.006,give:24},
 shotgun:{name:'Shotgun',dmg:17,rate:.55,range:40,clip:2,spread:.065,pellets:9,give:16},
 rifle:{name:'Scoped Rifle',dmg:95,rate:1,range:240,clip:5,spread:.001,give:20},
 crossbow:{name:'Crossbow',dmg:130,rate:.5,range:80,clip:1,spread:.003,give:10,quiet:true},
 ar:{name:'Assault Rifle',dmg:26,rate:.1,range:160,clip:30,spread:.014,give:60},
};
const ORDER=Object.keys(WEAPONS);
const START={x:0,z:215,yaw:0};
const me={x:START.x,z:START.z,yaw:0,pitch:0,hp:100,have:{knife:true},cur:'knife',clip:{},ammo:{},cool:0,rl:null,flash:true,down:0,rooted:0,traps:1,silver:false,looted:{},aim:false};
const BF_BASE=3200;
const bf={x:-70,z:-160,yaw:0,hp:BF_BASE,max:BF_BASE,state:'roam',tx:0,tz:0,t:0,atk:0,walk:0,step:0,dead:0,howl:9,swing:0,roar:0,trapped:0,flees:0,moving:false,knock:20};
const codes={};            // safe index -> code the team has read
const codeOf=[],opened=safes.map(()=>false);
const traps=[];            // armed traps in the world {x,z,shut}
const creatures=[];
const peers={};            // teammates by id
const prints=[],bits=[],tracers=[],arrows=[];
let gameSeed=1+(Math.random()*1e9|0),over=null,clock=0,message='',messageT=0,muzzle=0,muzzleAt=[0,0,0],recoil=0,hurtFlash=0,hudDirty=0,keypad=null,heart=0,stats={shots:0,start:0};
const say=(s,t=4)=>{message=s;messageT=t;hudDirty=0;};
const compass=(dx,dz)=>['north','northeast','east','southeast','south','southwest','west','northwest'][(Math.round(Math.atan2(dx,-dz)/.7854)+8)%8];
function panTo(x,z){const dx=x-me.x,dz=z-me.z,d=Math.hypot(dx,dz)||1,yaw=headYaw();return clamp((dx*Math.cos(yaw)-dz*Math.sin(yaw))/d,-1,1);}
const loud=(x,z,range)=>clamp(1-Math.hypot(x-me.x,z-me.z)/range,0,1);

/* codes, note places and wildlife come from the shared seed so every player agrees */
function setupRound(s){gameSeed=s;let r=s%2147483646+1;const R=()=>(r=(r*48271)%2147483647)/2147483647;
 for(let i=items.length-1;i>=0;i--)if(items[i].type==='note')items.splice(i,1);
 const spots=POIS.map((p,i)=>i).filter(i=>i>0).sort(()=>R()-.5);
 safes.forEach((sf,i)=>{codeOf[i]=String(1000+(R()*9000|0));let k=spots.findIndex(j=>POIS[j].name!==sf.name);const p=POIS[spots.splice(k,1)[0]];
  let x=p.x+2,z=p.z+3;if(p.kind==='cave'){x=p.x+Math.sin(p.door+3.14)*3;z=p.z+Math.cos(p.door+3.14)*3;}if(p.kind==='village'){x=p.x-2;z=p.z+2;}if(p.kind==='tower'){x=p.x;z=p.z;}
  addItem('note',x,z,.45,{safe:i});});
 creatures.length=0;
 const add=(type,x,z,hp)=>creatures.push({id:creatures.length,type,x,z,hx:x,hz:z,yaw:R()*6,hp,max:hp,state:'idle',t:0,atk:0,walk:0,dead:0,moving:false,tx:x,tz:z});
 const spot=()=>{for(;;){const x=R()*500-250,z=R()*500-250;if(Math.hypot(x,z-215)>60&&clearOfPOI(x,z,2))return [x,z];}};
 for(let i=0;i<14;i++)add('deer',...spot(),60);
 for(let k=0;k<3;k++){const [x,z]=spot();for(let i=0;i<3;i++)add('wolf',x+i*2.5,z+(i%2)*3,80);}
 for(let i=0;i<4;i++)add('bear',...spot(),320);
}
const players=()=>[{x:me.x,z:me.z,down:me.down,id:'me'},...Object.entries(peers).map(([id,p])=>({x:p.x,z:p.z,down:p.down,id}))];
const teamSize=()=>1+Object.keys(peers).length;
function rescale(){const max=Math.round(BF_BASE*(1+.8*(teamSize()-1))),f=bf.hp/bf.max;bf.max=max;bf.hp=max*f;}

/* ---------- creature AI (only the host or solo player runs this) ---------- */
function stepToward(c,gx,gz,speed,rad,dt){const ex=gx-c.x,ez=gz-c.z,el=Math.hypot(ex,ez);c.moving=false;
 const face=Math.atan2(-ex,-ez);c.yaw+=wrap(face-c.yaw)*Math.min(1,dt*6);
 if(!speed||el<.4)return 0;const ox=c.x,oz=c.z,s=Math.min(el,speed*dt),p={x:c.x+ex/el*s,z:c.z+ez/el*s};collide(p,rad);
 if(Math.hypot(p.x-ox,p.z-oz)<s*.35){p.x=ox-ez/el*s;p.z=oz+ex/el*s;collide(p,rad);}
 c.x=p.x;c.z=p.z;const moved=Math.hypot(p.x-ox,p.z-oz);c.moving=moved>dt*.3;c.walk+=moved*(c.type?3.4:1.9);return moved;}
function nearestPlayer(x,z){let best=null,bd=1e9;for(const p of players()){if(p.down)continue;const d=Math.hypot(p.x-x,p.z-z);if(d<bd){bd=d;best=p;}}return [best,bd];}
function hurtPlayer(id,n,why){if(id==='me')hurt(n,why);else Net.send(id,{t:'hurt',n,why});}
function trapCheck(x,z){for(let i=0;i<traps.length;i++){const t=traps[i];if(!t.shut&&Math.hypot(t.x-x,t.z-z)<.75){t.shut=12;tone(1800,200,.18,loud(t.x,t.z,80)*.8,'square',panTo(t.x,t.z),5000);return t;}}return null;}
function updateCreature(c,dt){
 if(c.dead){c.dead+=dt;if(c.dead>100){const [,d]=nearestPlayer(c.hx,c.hz);if(d>60){c.dead=0;c.hp=c.max;c.x=c.hx;c.z=c.hz;c.state='idle';}}return;}
 const [p,d]=nearestPlayer(c.x,c.z);c.t-=dt;c.atk-=dt;const n=env.night;
 if(d>150){c.moving=false;return;}
 if(c.rooted>0){c.rooted-=dt;c.moving=false;return;}
 let speed=1,gx=c.tx,gz=c.tz,rad=c.type==='bear'?.7:.4;
 if(c.type==='deer'){if(p&&d<(n>.5?12:18)){c.state='flee';c.t=4;}
  if(c.state==='flee'){speed=8;gx=c.x+(c.x-(p?p.x:0));gz=c.z+(c.z-(p?p.z:0));if(c.t<0)c.state='idle';}}
 else if(c.type==='wolf'){if(p&&d<(n>.5?34:20)&&c.hp>c.max*.3){if(c.state!=='hunt')tone(300,520,1.4,loud(c.x,c.z,70)*.4,'triangle',panTo(c.x,c.z),1500);c.state='hunt';c.t=5;}
  if(c.state==='hunt'&&p){speed=5.4+n;gx=p.x;gz=p.z;if(d<1.5){speed=0;if(c.atk<0){c.atk=1.2;hurtPlayer(p.id,7+n*4,'A wolf');}}if(c.t<0||d>50)c.state='idle';}
  if(c.hp<=c.max*.3){speed=6;gx=c.x+(c.x-(p?p.x:0));gz=c.z+(c.z-(p?p.z:0));}}
 else{if(p&&d<(n>.5?17:12)){if(c.state!=='hunt')tone(90,150,1.3,loud(c.x,c.z,60)*.7,'sawtooth',panTo(c.x,c.z),600);c.state='hunt';c.t=7;}
  if(c.state==='hunt'&&p){speed=4.8;gx=p.x;gz=p.z;if(d<2.2){speed=0;if(c.atk<0){c.atk=1.8;hurtPlayer(p.id,22,'A bear');}}if(c.t<0||d>35)c.state='idle';}}
 if(c.state==='idle'){if(c.t<0){c.t=5+Math.random()*9;c.tx=c.hx+(Math.random()-.5)*30;c.tz=c.hz+(Math.random()-.5)*30;}speed=Math.hypot(c.tx-c.x,c.tz-c.z)>1?.9:0;gx=c.tx;gz=c.tz;}
 stepToward(c,gx,gz,speed,rad,dt);
 if(c.moving&&trapCheck(c.x,c.z)){c.rooted=8;damageCreature(c,45);}
}
function pickTarget(){const list=players().filter(p=>!p.down),q=list[Math.random()*list.length|0];
 if(Math.random()<(env.night>.5?.25:.55)||!q){const p=POIS[1+(Math.random()*(POIS.length-1)|0)];bf.tx=p.x+(Math.random()-.5)*40;bf.tz=p.z+(Math.random()-.5)*40;}
 else{const r=env.night>.5?45:120;bf.tx=clamp(q.x+(Math.random()-.5)*r,-260,260);bf.tz=clamp(q.z+(Math.random()-.5)*r,-260,260);}}
function updateBigfoot(dt){
 bf.swing=Math.max(0,bf.swing-dt);bf.roar=Math.max(0,bf.roar-dt);
 if(bf.dead){bf.dead+=dt;bf.moving=false;return;}
 const n=env.night,[p,d]=nearestPlayer(bf.x,bf.z),team=teamSize(),rage=bf.hp<bf.max*.25;
 bf.t-=dt;bf.atk-=dt;bf.howl-=dt;bf.knock-=dt;
 if(bf.howl<0){bf.howl=(n>.5?16:28)+Math.random()*18;event({t:'howl',x:bf.x,z:bf.z});}
 if(bf.knock<0){bf.knock=14+Math.random()*25;if(n>.4)event({t:'knock',x:bf.x,z:bf.z});}
 if(bf.trapped>0){bf.trapped-=dt;bf.moving=false;if(bf.trapped<=0){bf.state='charge';bf.t=15;roar();}return;}
 if(bf.roar>0){bf.moving=false;if(p)stepToward(bf,p.x,p.z,0,.7,dt);return;}
 let speed=2.1+n,gx=bf.tx,gz=bf.tz;
 const sense=30+n*22+(team-1)*3;
 if(!p&&bf.state!=='flee')bf.state='roam';
 if(bf.state==='roam'){if(Math.hypot(bf.tx-bf.x,bf.tz-bf.z)<4||bf.t<0){pickTarget();bf.t=45;}
  if(p&&d<sense){bf.state='stalk';bf.t=8-n*4;event({t:'say',s:'Something is watching you…'});}}
 else if(bf.state==='investigate'){speed=4+n*1.5;if(p&&d<sense){bf.state='stalk';bf.t=3;}else if(Math.hypot(bf.tx-bf.x,bf.tz-bf.z)<5||bf.t<0){bf.state='roam';bf.t=0;}}
 else if(bf.state==='stalk'&&p){speed=d>24?2.4:1.1;gx=p.x;gz=p.z;if(d<14+n*6||bf.t<0){bf.state='charge';bf.t=16;roar();}if(d>sense+25){bf.state='roam';bf.t=0;}}
 else if(bf.state==='charge'&&p){speed=(5.3+n*1.5+(rage?.6:0))*(1+(team-1)*.04);gx=p.x;gz=p.z;
  if(d<2.5){speed=0;if(bf.atk<0){bf.atk=(rage?1.1:1.5)-(team-1)*.1;bf.swing=.6;hurtPlayer(p.id,(22+(team-1)*3)*(1+n*.8),'Bigfoot');}}if(d>60||bf.t<0){bf.state='roam';bf.t=0;}}
 else if(bf.state==='flee'){speed=7.6;gx=bf.tx;gz=bf.tz;if(bf.t<0||Math.hypot(bf.tx-bf.x,bf.tz-bf.z)<5){bf.state='roam';bf.t=0;bf.hp=Math.min(bf.max,bf.hp+bf.max*.03);}}
 else{bf.state='roam';}
 const moved=stepToward(bf,gx,gz,speed,.7,dt);bf.step+=moved;
 if(bf.step>1.6){bf.step=0;event({t:'step',x:bf.x,z:bf.z,yaw:bf.yaw});}
 if(bf.moving&&trapCheck(bf.x,bf.z)){bf.trapped=Math.max(3,7-(team-1));damageBigfoot(220,false);event({t:'say',s:'Bigfoot is caught in a trap! Shoot!'});}
}
function roar(){bf.roar=1.1;event({t:'roar',x:bf.x,z:bf.z});}

/* things everyone should hear or see */
function event(e){applyEvent(e);Net.broadcast(e);}
function applyEvent(e){
 if(e.t==='say')say(e.s,3);
 else if(e.t==='howl'){const v=clamp(1-Math.hypot(e.x-me.x,e.z-me.z)/400,.1,.8),pan=panTo(e.x,e.z);tone(170,390,3.2,v*.45,'sawtooth',pan,1100);tone(113,255,3.2,v*.4,'square',pan,700);tone(166,380,2.6,v*.12,'sawtooth',-pan,500,1.6);
  if(!me.down&&!over)say('A howl echoes from the '+compass(e.x-me.x,e.z-me.z)+(Math.hypot(e.x-me.x,e.z-me.z)<60?'. It is CLOSE.':'.'),4);}
 else if(e.t==='knock'){const v=loud(e.x,e.z,220),pan=panTo(e.x,e.z);for(let i=0;i<3;i++)boom(v,420,.13,pan,i*.42);}
 else if(e.t==='roar'){const v=Math.max(.12,loud(e.x,e.z,110)),pan=panTo(e.x,e.z);tone(95,210,1.6,v*.8,'sawtooth',pan,1400);tone(140,330,1.4,v*.5,'square',pan,1800);boom(v*.6,900,1.4,pan);if(v>.4)say('IT\'S CHARGING!',2);}
 else if(e.t==='step'){const side=prints.length%2?1:-1;prints.push({x:e.x+Math.cos(e.yaw)*.32*side,z:e.z-Math.sin(e.yaw)*.32*side,yaw:e.yaw});if(prints.length>260)prints.shift();
  const v=loud(e.x,e.z,50);if(v>0){boom(v*.8,130,.25,panTo(e.x,e.z));if(v>.6)pulseAll(v*.4,50);}}
 else if(e.t==='code'){if(!codes[e.i]){codes[e.i]=codeOf[e.i];say(`Note: safe at ${safes[e.i].name}, code ${codeOf[e.i]}`,6);click(.3,6000);}}
 else if(e.t==='open'){if(!opened[e.i]){opened[e.i]=true;say(`The safe at ${safes[e.i].name} is open!`,4);tone(300,600,.4,loud(safes[e.i].x,safes[e.i].z,60)*.3,'square');}}
 else if(e.t==='win'){over=e;tone(220,70,3,.6);say('BIGFOOT IS DEAD.',30);}
}

/* ---------- damage ---------- */
function hurt(n,why){if(me.down||over)return;me.hp-=n;hurtFlash=.7;boom(.7,500,.35);pulseAll(1,200);
 if(me.hp<=0){me.hp=0;me.down=teamSize()>1?30:7;me.rl=null;keypad=null;say(why+' took you down.'+(teamSize()>1?' A teammate can revive you.':' Waking up in the trailer…'),6);}}
function revive(full){me.down=0;me.hp=full?100:45;if(full){me.x=START.x;me.z=START.z;}me.rooted=0;}
function damageCreature(c,dmg){if(c.dead)return;c.hp-=dmg;if(c.type==='deer')c.state='flee',c.t=6;else c.state='hunt',c.t=8;if(c.hp<=0){c.dead=.001;c.moving=false;}}
function damageBigfoot(dmg,head){if(bf.dead)return;const before=bf.hp;
 bf.hp-=dmg*(1-.35*env.night)*(bf.trapped>0?1.5:1);
 if(bf.hp<=0){bf.hp=0;bf.dead=.001;bf.moving=false;event({t:'win',time:Math.round(clock-stats.start),team:teamSize()});return;}
 const third=bf.max/3;
 if(bf.flees<2&&before>=bf.max-third*(bf.flees+1)&&bf.hp<bf.max-third*(bf.flees+1)&&bf.trapped<=0){bf.flees++;bf.state='flee';bf.t=13;
  const [p]=nearestPlayer(bf.x,bf.z),a=p?Math.atan2(bf.x-p.x,bf.z-p.z):Math.random()*6;bf.tx=clamp(bf.x+Math.sin(a)*100,-260,260);bf.tz=clamp(bf.z+Math.cos(a)*100,-260,260);event({t:'say',s:'It\'s wounded and running! Follow the tracks.'});}
 else if(bf.state!=='flee'&&bf.state!=='charge'){bf.state='charge';bf.t=16;roar();}
}
/* a hit reported by any player */
function applyHit(target,dmg,head){if(target==='bf')damageBigfoot(dmg,head);else if(creatures[target])damageCreature(creatures[target],dmg);}

/* ---------- shooting ---------- */
function raySphere(o,d,c,r){const x=c[0]-o[0],y=c[1]-o[1],z=c[2]-o[2],t=x*d[0]+y*d[1]+z*d[2];if(t<0)return Infinity;
 const q=x*x+y*y+z*z-t*t;return q<r*r?Math.max(0,t-Math.sqrt(r*r-q)):Infinity;}
function hitSpheres(){const list=[];if(!bf.dead){const y=groundY(bf.x,bf.z),f=[-Math.sin(bf.yaw),-Math.cos(bf.yaw)];
  list.push({id:'bf',head:true,c:[bf.x+f[0]*.2,y+2.96,bf.z+f[1]*.2],r:.34},{id:'bf',c:[bf.x,y+2.15,bf.z],r:.72},{id:'bf',c:[bf.x,y+1.45,bf.z],r:.55},{id:'bf',c:[bf.x,y+.65,bf.z],r:.5});}
 for(const c of creatures){if(c.dead||Math.hypot(c.x-me.x,c.z-me.z)>250)continue;const o=BEASTS[c.type].o,y=groundY(c.x,c.z),f=[-Math.sin(c.yaw),-Math.cos(c.yaw)],hz=o.len+o.neck;
  list.push({id:c.id,head:true,c:[c.x+f[0]*hz,y+o.h+o.rise,c.z+f[1]*hz],r:o.hr*1.2},{id:c.id,c:[c.x,y+o.h,c.z],
