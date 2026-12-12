// Exact finite census, no dependencies. Bit i denotes a complete public
// (filing, singleton ratio) pair. Interning always compares complete keys.
use std::collections::{HashMap,BTreeMap,BTreeSet};
use std::env;
const GOAL:u32=1<<24;
const ABSENT:u32=1<<25;
const ALL:u32=GOAL-1;
type Pair=(u32,u32);
type Key=Vec<(u8,u32)>;

fn bits(mut m:u32) -> impl Iterator<Item=usize>{
    std::iter::from_fn(move || if m==0 {None} else {
        let i=m.trailing_zeros(); m &= m-1; Some(i as usize)
    })
}

struct Game<'a> {
    pool:Vec<u32>, block:&'a [u32], support:u32,
    memo:[HashMap<Pair,u32>;4], arena:[HashMap<Key,u32>;4]
}

impl Game<'_> {
    fn step(&self,m:u32,i:usize)->u32 {
        if m & (1<<i)==0 {return ABSENT}
        (m & !self.block[i]) | if self.support & (1<<i)!=0 {GOAL} else {0}
    }
    // Even numbers are winning. 0 = immediate goal, 1 = unconditional
    // refutation. At a fixed depth, distinct nonconstant normal forms are
    // distinguished by their labelled edges and interned child identifiers.
    fn solve(&mut self, h:usize, (x,y):Pair)->u32 {
        assert!(x!=ABSENT || y!=ABSENT);
        if x&(GOAL|ABSENT)!=0 && y&(GOAL|ABSENT)!=0 {return 0}
        if h==0 {return 1}
        if let Some(&id)=self.memo[h].get(&(x,y)){return id}
        let mut success=vec![];
        let mut refute=vec![];
        for j in 0..self.pool.len(){
            let a=self.pool[j];
            if (x!=ABSENT && x&a==0)||(y!=ABSENT && y&a==0){continue}
            let checkpoint=success.len();
            let mut good=true;
            for i in bits((x|y)&a){
                let next=(self.step(x,i),self.step(y,i));
                let id=self.solve(h-1,next);
                if id%2==1 { good=false; refute.push((i as u8,id)); }
                else { success.push((i as u8,id)); }
            }
            if !good {success.truncate(checkpoint)}
        }
        let losing=success.is_empty();
        let key=if losing {refute} else {success};
        let number=2+2*self.arena[h].len() as u32+losing as u32;
        let id=if key.is_empty(){1}else{*self.arena[h].entry(key).or_insert(number)};
        self.memo[h].insert((x,y),id);
        id
    }
}

fn main(){
    let args:Vec<_>=env::args().skip(1).collect();
    let slice=args.iter().any(|x| x=="--slice");
    let facts:Vec<u32>=(1..16).filter(|f| f&3!=0 && f&12!=0).collect();
    let cases:Vec<_>=facts.iter().flat_map(|&f|bits(f).map(move|i|(f,i))).collect();
    assert_eq!(cases.len(),24);
    let mask=|p:&dyn Fn(u32,usize)->bool| cases.iter().enumerate()
        .filter(|(_, &(g,j))|p(g,j)).fold(0,|m,(i,_)|m|1u32<<i);
    let menus:Vec<_>=facts.iter().map(|&f|mask(&|g,_|f==g)).collect();
    let block:Vec<_>=cases.iter().map(|&(f,i)|mask(&|g,j|
        i/2!=j/2 && f&(1<<j)!=0 && g&(1<<i)!=0)).collect();
    let histories:Vec<_>=(0..24).flat_map(|a|(0..24).map(move|b|[a,b]))
        .filter(|&[a,b]| a!=b && block[a]&(1<<b)==0).collect();
    assert_eq!(histories.len(),424);
    let mut pools=vec![];
    for k in 0..=3 {
        let ps:Vec<u32>=(0u32..512).filter(|p|p.count_ones()==k).collect();
        for (i,&p) in ps.iter().enumerate(){
            if !slice || i==0 || i==ps.len()/2 || i+1==ps.len(){pools.push(p)}
        }
    }
    println!("side,target,pool,horizon,raw,original_unordered_pairs,edited_pairs,profiles,unlabelled,classes,winning_raw,goal_profiles,dead_profiles,live_classes,merged_live_classes,merged_live_inputs,partition_checksum,live_inputs,live_win_inputs,live_win_classes,merged_win_inputs,merged_win_classes,strict_inputs,strict_classes,strict_merged_inputs,strict_win_inputs,strict_win_classes,strict_merged_win_inputs");
    for side in 0..2 {
        // Enumerate edits BEFORE forgetting key order. Multiplicity counts
        // all assignments and public deletions producing an identical game.
        let mut weights=HashMap::<Pair,u64>::new();
        let mut original=BTreeSet::new();
        for a in &histories {for b in &histories {
            for d in 0u32..4 {
                if bits(d).any(|j|cases[a[j]].1/2==side || cases[b[j]].1/2==side){continue}
                let retain=|row:&[usize;2]| bits(3^d).fold(0u32,|m,j|m|(1<<row[j]));
                let pair=(retain(a),retain(b));
                if d==0 {original.insert(pair);}
                *weights.entry(pair).or_default()+=1
            }
        }}
        let total:u64=weights.values().sum();
        for &target in &facts {
            if slice && target!=5 {continue}
            let opposite=target & if side==0 {12}else{3};
            let support=mask(&|f,i| i/2==side && target&(1<<i)!=0 && opposite&!f==0);
            let state=|b:u32| bits(b).fold(ALL,|m,i|m&!block[i]) |
                if b&support!=0 {GOAL} else {0};
            let mut base=HashMap::new();
            for (&(x,y),&w) in &weights {
                *base.entry((state(x),state(y))).or_insert(0u64)+=w;
            }
            for &p in &pools {
                let pool:Vec<_>=bits(p).map(|i|menus[i]).collect();
                let filter=pool.iter().fold(GOAL,|a,b|a|b);
                let mut grouped=BTreeMap::new();
                for (&(x,y),&w) in &base {
                    *grouped.entry((x&filter,y&filter)).or_insert(0u64)+=w;
                }
                let mut game=Game{pool,block:&block,support,
                    memo:Default::default(),arena:Default::default()};
                for h in 0..4 {
                    let mut labels=HashMap::new();
                    let mut by_class=HashMap::<u32,usize>::new();
                    let mut strict=HashMap::<u32,usize>::new();
                    let (mut wins,mut goal,mut dead,mut unordered)=(0,0,0,0);
                    // Audit fingerprint only, never used to merge states.
                    let mut checksum=0u64;
                    for (&(x,y),&w) in &grouped {
                        let id=game.solve(h,(x,y));
                        let next=2*labels.len() as u64+(id%2) as u64;
                        let label=*labels.entry(id).or_insert(next);
                        if slice { eprintln!("row {side} {target} {p} {h} {x} {y} {w} {label}"); }
                        if id%2==0 {wins+=w;}
                        if id==0 {goal+=1;} else if id==1 {dead+=1;}
                        if x<=y {
                            unordered+=1;
                            if id>1 {
                                *by_class.entry(id).or_default()+=1;
                                // No repeated world, individually unforced, all filings playable.
                                if x!=y && (x|y)&GOAL==0 && game.pool.iter().all(|a|x&a!=0 && y&a!=0){
                                    *strict.entry(id).or_default()+=1;
                                }
                            }
                        }
                        for v in [x as u64,y as u64,w,label] {
                            checksum=checksum.wrapping_mul(1000003).wrapping_add(v);
                        }
                    }
                    let merged:Vec<_>=by_class.values().filter(|&&n|n>1).collect();
                    let inputs:usize=merged.iter().map(|&&n|n).sum();
                    let counts=|group:&HashMap<u32,usize>,wins_only:bool| {
                        group.iter().filter(|&(&id,_)| !wins_only || id%2==0)
                          .fold((0,0,0,0),|(n,c,b,m),(_, &a)| (n+a,c+1,b+if a>1{a}else{0},m+usize::from(a>1)))
                    };
                    let (total_live,_,_,_)=counts(&by_class,false);
                    let (wi,wc,wm,wg)=counts(&by_class,true);
                    let (si,sc,sm,_)=counts(&strict,false);
                    let (swi,swc,swm,_)=counts(&strict,true);
                    println!("{side},{target},{p},{h},{total},{},{},{},{unordered},{},{wins},{goal},{dead},{},{},{inputs},{checksum},{total_live},{wi},{wc},{wm},{wg},{si},{sc},{sm},{swi},{swc},{swm}",
                        original.len(),weights.len(),grouped.len(),labels.len(),by_class.len(),merged.len());
                }
            }
        }
    }
}
