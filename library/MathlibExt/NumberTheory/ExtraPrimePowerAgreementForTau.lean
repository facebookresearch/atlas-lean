/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtyTau
open PowerSeries
private def eTabPart0 : Array ℤ := #[1,-1,-1,0,0,1,0,1,0,0,0,0,-1,0,0,-1,0,0,0,0,0,0,1,0,0,0,
    1,0,0,0,0,0]
private def eTabPart1 : Array ℤ := #[0,0,0,-1,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,
    0,0,0,0,0]
private def eTabPart2 : Array ℤ := #[0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,
    0,1,0,0,0]
private def eTabPart3 : Array ℤ := #[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,
    0,0,-1,0]
private def eTabPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,
    0,0,0,0]
private def eTabPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,
    -1,0,0,0,0]
private def eTabPart6 : Array ℤ := #[0,0,0,0,0,0,0]
private def eTab (n : ℕ) : ℤ := ((#[eTabPart0,eTabPart1,eTabPart2,eTabPart3,eTabPart4,
    eTabPart5,eTabPart6] : Array (Array ℤ))[n/32]!).getD (n%32) 0
private def idxPart0 : Array ℤ := #[0,1,-1,0,0,2,0,-2,0,0,0,0,3,0,0,-3,0,0,0,0,0,0,4,0,0,0,-4,
    0,0,0,0,0]
private def idxPart1 : Array ℤ := #[0,0,0,5,0,0,0,0,-5,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,-6,0,0,
    0,0,0,0]
private def idxPart2 : Array ℤ := #[0,0,0,0,0,0,7,0,0,0,0,0,0,-7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
    8,0,0,0]
private def idxPart3 : Array ℤ := #[0,0,0,0,-8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,
    0,0,-9,0]
private def idxPart4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,0,0,
    -10,0,0,0,0]
private def idxPart5 : Array ℤ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11,0,0,0,0,0,0,0,0,0,0,
    -11,0,0,0,0]
private def idxPart6 : Array ℤ := #[0,0,0,0,0,0,0]
private def idx (n : ℕ) : ℤ := ((#[idxPart0,idxPart1,idxPart2,idxPart3,idxPart4,idxPart5,
    idxPart6] : Array (Array ℤ))[n/32]!).getD (n%32) 0
private lemma ec (n : ℕ) (hn : n ≤ 198) : PowerSeries.coeff n (PowerSeries.pentagonalSeries
    ℤ)=eTab n := by
  by_cases h:n∈Set.range pentagonal
  · obtain ⟨k,rfl⟩:=h
    have g:=two_mul_natCast_pentagonal k; have le : (pentagonal k:ℤ)≤198 := by exact_mod_cast hn
    have bd : -13≤k ∧ k≤13 := by constructor <;> by_contra! h <;> nlinarith
    let i : Fin 27 := ⟨(k+13).toNat,by omega⟩
    have e : k=(i.val:ℤ)-13 := by dsimp [i]; omega
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal,Int.coe_negOnePow,e,pentagonal_def]
    rw [e,pentagonal_def] at hn
    exact (by decide +kernel : ∀ i:Fin 27,let k:ℤ:=i.val-13; let j:=(k*(3*k-1)/2).toNat
      j≤198 → (-1:ℤ)^k.natAbs=eTab j) i hn
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h]; symm; by_contra ne
    apply h; refine ⟨idx n,?_⟩; rw [pentagonal_def]
    have e : ∀ i j:Fin 15,let n:=15*i.val+j.val
    n≤198 → eTab n≠0 → ((idx n*(3*idx n-1)/2).toNat)=n := by decide +kernel
    let i : Fin 15 := ⟨n/15,by omega⟩; let j : Fin 15 := ⟨n%15,Nat.mod_lt _ (by decide)⟩
    have eq:n=15*i.val+j.val := by dsimp [i,j]; omega
    exact Eq.mpr (congrArg (fun t => (idx t*(3*idx t-1)/2).toNat=t) eq) (e i j (eq ▸ hn) (eq ▸ ne))
private def convolution (f g : ℕ → ℤ) (n : ℕ) := ∑ j∈Finset.range (n+1), f j*g (n-j)
private lemma mult {u v : ℕ} {f g d : ℕ → ℤ}
    (h : ∀ n:Fin 199, convolution f g n.val=d n.val)
    (a : ∀ n:Fin 199, coeff n.val ((pentagonalSeries ℤ)^u)=f n.val)
    (b : ∀ n:Fin 199, coeff n.val ((pentagonalSeries ℤ)^v)=g n.val) (n : Fin 199) :
    coeff n.val ((pentagonalSeries ℤ)^(u+v))=d n.val := by
  rw [pow_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,←h n]
  apply Finset.sum_congr rfl; intro j hj; have t:=Finset.mem_range.mp hj
  rw [a ⟨j,by have := n.isLt; omega⟩,b ⟨n.val-j,by have := n.isLt; omega⟩]
private lemma case1 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^1)=eTab n.val := by
  rw [pow_one]; exact ec _ (by omega)
private def tab2Part0 : Array ℤ := #[1,-2,-1,2,1,2,-2,0,-2,-2,1,0,0,2,3,-2,2,0,0,-2,-2,0,0,-2]
private def tab2Part1 : Array ℤ := #[-1,0,2,2,-2,2,1,2,0,2,-2,-2,2,0,-2,0,-4,0,0,0,1,-2,0,0]
private def tab2Part2 : Array ℤ := #[2,0,2,2,1,-2,0,2,2,0,0,-2,0,-2,0,-2,2,0,-4,0,0,-2,-1,2]
private def tab2Part3 : Array ℤ := #[0,2,0,0,0,-2,2,4,1,0,0,2,-2,2,-2,0,0,2,0,-2,0,-2,-2,0]
private def tab2Part4 : Array ℤ := #[-2,0,0,0,2,-2,-1,-2,-2,4,0,0,2,0,2,0,0,0,3,-2,0,0,4,2]
private def tab2Part5 : Array ℤ := #[0,-2,0,0,-2,0,0,-2,0,2,0,-2,0,-2,-2,-2,0,0,2,-2,-1,2,0,0]
private def tab2Part6 : Array ℤ := #[0,2,-2,0,-2,2,2,2,2,0,1,2,-2,0,0,0,0,2,0,0,0,0,2,0]
private def tab2Part7 : Array ℤ := #[-2,-2,-4,2,0,0,-2,0,-2,0,2,0,-2,0,0,-4,1,-2,0,0,4,2,-2,2]
private def tab2Part8 : Array ℤ := #[0,0,0,-2,4,0,-2]
private def tab2 (n : ℕ) : ℤ := ((#[tab2Part0,tab2Part1,tab2Part2,tab2Part3,tab2Part4,
    tab2Part5,tab2Part6,tab2Part7,
    tab2Part8] : Array (Array ℤ))[n/24]!).getD (n%24) 0
private lemma case2 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^2)=tab2 n.val :=
  mult (u:=1) (v:=1) (by decide +kernel : ∀ n : Fin 199, convolution eTab eTab n.val=tab2
    n.val) case1 case1 n
private def tab3Part0 : Array ℤ := #[1,-3,0,5,0,0,-7,0,0,0,9,0,0,0,0,-11,0,0,0,0,0,13,0,0]
private def tab3Part1 : Array ℤ := #[0,0,0,0,-15,0,0,0,0,0,0,0,17,0,0,0,0,0,0,0,0,-19,0,0]
private def tab3Part2 : Array ℤ := #[0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0,0,-23,0,0,0,0,0]
private def tab3Part3 : Array ℤ := #[0,0,0,0,0,0,25,0,0,0,0,0,0,0,0,0,0,0,0,-27,0,0,0,0]
private def tab3Part4 : Array ℤ := #[0,0,0,0,0,0,0,0,0,29,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3Part5 : Array ℤ := #[-31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0]
private def tab3Part6 : Array ℤ := #[0,0,0,0,0,0,0,0,0,-35,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def tab3Part7 : Array ℤ := #[0,0,0,37,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-39,0]
private def tab3Part8 : Array ℤ := #[0,0,0,0,0,0,0]
private def tab3 (n : ℕ) : ℤ := ((#[tab3Part0,tab3Part1,tab3Part2,tab3Part3,tab3Part4,
    tab3Part5,tab3Part6,tab3Part7,
    tab3Part8] : Array (Array ℤ))[n/24]!).getD (n%24) 0
private lemma case3 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^3)=tab3 n.val :=
  mult (u:=2) (v:=1) (by decide +kernel : ∀ n : Fin 199, convolution tab2 eTab n.val=tab3
    n.val) case2 case1 n
private def tab6Part0 : Array ℤ := #[1,-6,9,10,-30,0,11,42,0,-70,18,-54,49,90,0,-22,-60,0,
    -110,0,81,180,-78,0]
private def tab6Part1 : Array ℤ := #[130,-198,0,-182,-30,90,121,84,0,0,210,0,-252,-102,-270,
    170,0,0,-69,330,0,-38,420,0]
private def tab6Part2 : Array ℤ := #[-190,-390,0,-108,0,0,0,-300,99,442,210,0,418,-294,0,0,
    -510,378,-540,138,0,-230,-462,0]
private def tab6Part3 : Array ℤ := #[611,570,0,0,132,0,50,-150,0,110,0,-630,-350,0,0,-598,450,
    0,361,660,162,-550,420,0]
private def tab6Part4 : Array ℤ := #[0,378,0,650,-798,-486,-782,0,0,58,-330,0,290,0,441,468,
    -702,0,850,522,0,0,0,810]
private def tab6Part5 : Array ℤ := #[-700,-780,0,-1260,0,0,1188,-918,0,0,-558,0,529,180,0,682,
    1092,-198,0,330,0,180,-462,0]
private def tab6Part6 : Array ℤ := #[-1150,0,-540,0,930,0,-1102,-726,0,-70,210,0,-779,2100,0,
    490,1218,0,0,-630,-990,1178,0,
    0]
private def tab6Part7 : Array ℤ := #[770,-1350,0,-1260,900,0,-540,-1302,0,-518,0,0,0,462,729,
    1450,0,0,612,0,0,-1190,-78,
    1620]
private def tab6Part8 : Array ℤ := #[962,-390,0,0,-1020,0,-220]
private def tab6 (n : ℕ) : ℤ := ((#[tab6Part0,tab6Part1,tab6Part2,tab6Part3,tab6Part4,
    tab6Part5,tab6Part6,tab6Part7,
    tab6Part8] : Array (Array ℤ))[n/24]!).getD (n%24) 0
private lemma case6 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^6)=tab6 n.val :=
  mult (u:=3) (v:=3) (by decide +kernel : ∀ n : Fin 199, convolution tab3 tab3 n.val=tab6
    n.val) case3 case3 n
private def tab12Part0 : Array ℤ := #[1,-12,54,-88,-99,540,-418,-648,594,836,1056,-4104,-209,
    4104,-594,4256,-6480,-4752,
    -298,5016,17226,-12100,-5346,-1296]
private def tab12Part1 : Array ℤ := #[-9063,-7128,19494,29160,-10032,-7668,-34738,8712,-22572,
    21812,49248,-46872,67562,2508,
    -47520,-76912,-25191,67716,32076,7128,29754,36784,-51072,45144]
private def tab12Part2 : Array ℤ := #[-122398,-53460,11286,-27256,57024,122364,99902,3576,
    -29646,-221616,41382,-52272,
    130549,-206712,-180036,336512,145200,100980,-73568,221616,-317142,-148324,15552,
    -225720]
private def tab12Part3 : Array ℤ := #[-32076,108756,196614,74360,-58806,229824,120878,-233928,
    361152,-111340,-349920,
    -491832,-196569,-82764,707454,18392,92016,493668,-559450,416856,-16092,320760,-361152,
    -724032]
private def tab12Part4 : Array ℤ := #[7106,270864,-530442,56168,-261744,52272,930204,406296,
    451440,-339196,562464,-653400,
    -374528,-810744,-248292,779360,20691,-744876,-272746,570240,-153846,-69984,922944,
    1154736]
private def tab12Part5 : Array ℤ := #[657074,-694980,-489402,-349448,-812592,1341900,-2216160,
    -384912,132354,26224,58806,
    943272,1052676,-357048,967518,-518320,-441408,-112860,2222726,-421344,-196614,
    -1552276,-541728,-1515888]
private def tab12Part6 : Array ℤ := #[-1067021,1468776,-1072170,-414072,2216160,1715472,
    1064800,-135432,-1875852,1585892,
    327072,-730728,584858,470448,-2482866,-320760,-1468368,496584,87362,-1198824,114048,
    377948,29502,1177848]
private def tab12Part7 : Array ℤ := #[639122,355752,2298240,2276560,2659392,-2904660,-3991570,
    -1715472,1429218,-2531088,
    627264,1161864,-1777203,-1566588,3648348,-1089232,-1705374,-1715472,3505766,2160432,
    248292,4043852,-4038144,5187456]
private def tab12Part8 : Array ℤ := #[-2566080,1197900,-950346,-2437776,-1211760,-4153248,-520738]
private def tab12 (n : ℕ) : ℤ := ((#[tab12Part0,tab12Part1,tab12Part2,tab12Part3,tab12Part4,
    tab12Part5,tab12Part6,
    tab12Part7,tab12Part8] : Array (Array ℤ))[n/24]!).getD (n%24) 0
private lemma case12 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^12)=tab12 n.val :=
  mult (u:=6) (v:=6) (by decide +kernel : ∀ n : Fin 199, convolution tab6 tab6 n.val=tab12
    n.val) case6 case6 n
private def tab24Part0 : Array ℤ := #[1,-24,252,-1472,4830,-6048,-16744,84480,-113643,-115920,
    534612,-370944,-577738,401856,
    1217160,987136,-6905934,2727432,10661420,-7109760,-4219488,-12830688,18643272,21288960]
private def tab24Part1 : Array ℤ := #[-25499225,13865712,-73279080,24647168,128406630,
    -29211840,-52843168,-196706304,
    134722224,165742416,-80873520,167282496,-182213314,-255874080,-145589976,408038400,
    308120442,101267712,-17125708,-786948864,-548895690,-447438528,2687348496,248758272]
private def tab24Part2 : Array ℤ := #[-1696965207,611981400,-1740295368,850430336,-1596055698,
    1758697920,2582175960,
    -1414533120,2686677840,-3081759120,-5189203740,-1791659520,6956478662,1268236032,
    1902838392,2699296768,-2790474540,-3233333376,-15481826884,10165534848,4698104544,
    1940964480,9791485272,-9600560640]
private def tab24Part3 : Array ℤ := #[1463791322,4373119536,-6425804700,-15693610240,
    -8951543328,3494159424,38116845680,
    4767866880,1665188361,-7394890608,-29335099668,6211086336,-33355661220,411016992,
    32358470760,45164021760,-24992917110,13173496560,9673645072,-27442896384,-13316478336,
    -64496363904,51494658600,-49569988608]
private def tab24Part4 : Array ℤ := #[75013568546,40727164968,-60754911516,37534859200,
    81742959102,41767088832,
    -225755128648,-48807306240,-20380127040,38305336752,90241258356,107866805760,
    73482676310,-61972223040,-45917755128,-16528605184,-85146862638,-64480268160,
    90047003760,-189014559360,65655879534,124540889760,115632958896,102825676800]
private def tab24Part5 : Array ℤ := #[498319933,-166955487888,77646351384,77785143296,
    -359001100500,-45668121408,
    -262717201024,338071388160,-4315678416,66971388960,631528759932,-198311113728,
    -178514816480,371563845216,-353937956400,-583413304320,-297198746214,-112754509056,
    596793577940,119045821440,677211820992,-234995646528,-308865667656,-112181096448]
private def tab24Part6 : Array ℤ := #[620204022900,-35130991728,-427635232164,268217998208,
    -1115433620850,154219312800,
    -824447297848,900676761600,784811057562,214837039872,-255232501440,214308444672,
    1315116754406,-914804296320,-402206035896,-950091448320,-312162946368,-39964520664,
    -357832759588,-453553290624,650708341920,704042392032,2754833892216,-356462346240]
private def tab24Part7 : Array ℤ := #[-1458379197393,800535869280,-1211595753060,25209042176,
    -950387449578,-776603298240,
    426959023400,527734751232,-1307679342480,599830010640,1681384224780,807974455680,
    -996774496018,-232167481728,1753032622824,1574983618560,-880090306620,319595480064,
    -3691995187608,-3955776986112,1226984915520,-1235871806400,2762403350592,680222785536]
private def tab24Part8 : Array ℤ := #[5442387685442,-1800325645104,-703199584080,
    2497932784704,-2876091504354,1458117876384,
    728391402200]
private def tab24 (n : ℕ) : ℤ := ((#[tab24Part0,tab24Part1,tab24Part2,tab24Part3,tab24Part4,
    tab24Part5,tab24Part6,
    tab24Part7,tab24Part8] : Array (Array ℤ))[n/24]!).getD (n%24) 0
private lemma case24 (n : Fin 199) : coeff n.val ((pentagonalSeries ℤ)^24)=tab24 n.val :=
  mult (u:=12) (v:=12) (by decide +kernel : ∀ n : Fin 199, convolution tab12 tab12
    n.val=tab24 n.val) case12 case12 n
/-- Indices of the 45 odd primes from 3 to 199. -/
public abbrev I := Fin 45
/-- The `i`-th odd prime from 3 to 199, in increasing order. -/
public def primeAt : I → ℕ := ![3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,
    83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]
/-- Ramanujan's $\tau(p)$, the coefficient `generalizedTau 24 p` of $q\prod_m(1-q^m)^{24}$. -/
public noncomputable def tau (p : ℕ) := generalizedTau 24 p
private def raw (p : ℕ) := tab24 (p-1)
private lemma link (i : I) : tau (primeAt i)=raw (primeAt i) := by
  have v := (by decide +kernel : ∀ i : I, 3≤primeAt i ∧ primeAt i≤199) i
  let n:Fin 199:=⟨primeAt i-1,by omega⟩
  have e : primeAt i=n.val+1 := by dsimp [n]; omega
  unfold tau; rw [show (24:ℤ)=((24:ℕ):ℤ) by rfl,generalizedTau_natCast,e,coeff_succ_X_mul,case24 n]
  rfl
/-- The three differences for a prime `p` and a value `t`: `t - (1 + p^11)`,
`t - p^2 * (1 + p^7)` and `t - p * (1 + p^9)`, indexed by `j = 0, 1, 2`. -/
public def error (p : ℕ) (t : ℤ) : Fin 3 → ℤ := ![t-(1+(p:ℤ)^11),t-(p:ℤ)^2*(1+(p:ℤ)^7),
    t-(p:ℤ)*(1+(p:ℤ)^9)]
/-- The moduli primes $2, 3, 5$ of the three congruences, indexed by `j = 0, 1, 2`. -/
public def primes : Fin 3 → ℤ := ![2,3,5]
/-- Ramanujan's exponents $8, 3, 2$ for the moduli $2^8$, $3^3$ and $5^2$. -/
public def minimum : Fin 3 → ℕ := ![8,3,2]
/-- The largest exponents $14, 6, 4$ of the three differences over the 45 primes. -/
public def maximum : Fin 3 → ℕ := ![14,6,4]
/-- The table of exponents: `depth i j` is the claimed exact power of `primes j` dividing the
`j`-th difference at `primeAt i`, which the theorem proves. -/
public def depth (i : I) (j : Fin 3) := (#[(![8,5,2]:Fin 3 → ℕ),(![10,3,2]:Fin 3 → ℕ),(![9,4,
    3]:Fin 3 → ℕ),(![8,3,4]:Fin 3 → ℕ),
    (![10,4,2]:Fin 3 → ℕ),(![11,4,2]:Fin 3 → ℕ),(![8,6,2]:Fin 3 → ℕ),(![9,3,2]:Fin 3 → ℕ),
    (![10,3,2]:Fin 3 → ℕ),(![11,4,3]:Fin 3 → ℕ),(![10,6,2]:Fin 3 → ℕ),
    (![12,3,3]:Fin 3 → ℕ),(![8,4,4]:Fin 3 → ℕ),(![10,3,2]:Fin 3 → ℕ),
    (![10,5,2]:Fin 3 → ℕ),(![8,3,2]:Fin 3 → ℕ),(![10,4,3]:Fin 3 → ℕ),(![8,4,2]:Fin 3 → ℕ),
    (![9,4,3]:Fin 3 → ℕ),(![11,6,2]:Fin 3 → ℕ),(![10,4,2]:Fin 3 → ℕ),(![8,3,2]:Fin 3 → ℕ),
    (![11,4,2]:Fin 3 → ℕ),(![11,4,2]:Fin 3 → ℕ),(![10,3,3]:Fin 3 → ℕ),
    (![9,4,2]:Fin 3 → ℕ),(![8,5,3]:Fin 3 → ℕ),(![10,6,2]:Fin 3 → ℕ),(![14,3,2]:Fin 3 → ℕ),
    (![13,6,2]:Fin 3 → ℕ),(![8,3,3]:Fin 3 → ℕ),(![12,3,2]:Fin 3 → ℕ),(![8,4,2]:Fin 3 → ℕ),
    (![10,3,3]:Fin 3 → ℕ),(![9,4,3]:Fin 3 → ℕ),(![10,4,3]:Fin 3 → ℕ),(![8,6,2]:Fin 3 → ℕ),
    (![9,3,2]:Fin 3 → ℕ),(![10,3,2]:Fin 3 → ℕ),(![8,4,2]:Fin 3 → ℕ),(![10,6,3]:Fin 3 → ℕ),
    (![12,3,3]:Fin 3 → ℕ),(![11,4,3]:Fin 3 → ℕ),(![10,4,2]:Fin 3 → ℕ),(![9,6,3]:Fin 3 →
      ℕ)]:Array (Fin 3 → ℕ))[i.val]! j
/-- A 3-bit index of the coordinates where `depth i` strictly exceeds `minimum`: 4 if the
2-adic exponent exceeds 8, plus 2 if the 3-adic exponent exceeds 3, plus 1 if the 5-adic
exponent exceeds 2 (the last coordinate is the lowest bit). -/
public def liftClass (i : I) := (if 8<depth i 0 then 4 else 0)+(if 3<depth i 1 then 2 else
    0)+(if 2<depth i 2 then 1 else 0)
/-- The number of primes in each of the eight classes `liftClass i = k`, for `k = 0, …, 7`. -/
public def sizes : Fin 8 → ℕ := ![2,2,6,2,8,4,12,9]
/-- For each `j`, the primes in range at which the `j`-th exponent equals `maximum j`. -/
public def maximizers : Fin 3 → List ℕ := ![[113],[19,37,73,109,127,163,181,199],[11,43]]
end MurtyTau
open MurtyTau

/-- **Extra prime power agreement in three Ramanujan tau congruences.**
Murty recalls Ramanujan’s congruences for $\tau(p)$ with $1+p^{11}$ modulo $2^8$,
$p^2(1+p^7)$ modulo $3^3$, and $p(1+p^9)$ modulo $5^2$. The following finite
classification is derived here, only for the 45 odd primes $3\le p\le199$. None of the
three differences vanishes. For strict improvements over the three exponents, in order
$(0,0,0)$ through $(1,1,1)$ with the final coordinate varying fastest, the counts are
$2,2,6,2,8,4,12,9$. All three improve at $7,31,61,71,151,157,181,193,199$ and nowhere
else in range. The largest valuations are 14 at 113; 6 at $19,37,73,109,127,163,181,199$;
and 4 at $11,43$, respectively.

Source: M. Ram Murty, *Some Reflections on the Partition Function*, in *Some Contributions to
Number Theory and Beyond*, Fields Institute Communications 90, Springer (2026),
[§2, eq. (5), p. 36](https://www.queensu.ca/academia/ram-murty/sites/acadmurtwww/files/uploaded_files/Papers/Partitions.pdf#page=4). -/
public theorem extra_prime_power_agreement_in_three_ramanujan_tau_congruences :
    (∀ p:Fin 200, (p.val.Prime ∧ 3≤p.val) ↔ ∃ i,primeAt i=p.val) ∧
    (∀ (i:I) (j:Fin 3),let d:=error (primeAt i) (tau (primeAt i)) j
      d≠0 ∧ primes j^depth i j∣d ∧ ¬primes j^(depth i j+1)∣d) ∧
    (∀ j:Fin 3,(∃ i:I,depth i j=minimum j) ∧ ∀ i:I, minimum j≤depth i j ∧ depth i j≤maximum j ∧
      (depth i j=maximum j ↔ primeAt i∈maximizers j)) ∧
    (∀ k:Fin 8,(Finset.univ.filter (fun i:I => liftClass i=k.val)).card=sizes k) ∧
    (∀ i:I,liftClass i=7 ↔ primeAt i∈[7,31,61,71,151,157,181,193,199]) := by
  refine ⟨by decide +kernel,?_,by decide +kernel,by decide +kernel,by decide +kernel⟩
  intro i j; rw [link]
  exact (by decide +kernel : ∀ (i:I) (j:Fin 3),let d:=error (primeAt i) (raw (primeAt i)) j
    d≠0 ∧ primes j^depth i j∣d ∧ ¬primes j^(depth i j+1)∣d) i j
end MetaMathlibExt
