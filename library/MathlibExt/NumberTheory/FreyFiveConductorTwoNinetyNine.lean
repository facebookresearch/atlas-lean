/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FiveSquaredScalarFrobenius
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FreyFive
private abbrev F := ZMod 5
private abbrev Mat := Matrix (Fin 2) (Fin 2) F
private abbrev Q := (F × F) × F × F
private def raw (a b c d : F) : Q := ((a,b),c,d)
private def m (x : Q) : Mat := !![x.1.1,x.1.2; x.2.1,x.2.2]
private def q (x : Mat) := raw (x 0 0) (x 0 1) (x 1 0) (x 1 1)
private lemma mq (x : Mat) : m (q x)=x := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private def d (x : Q) := x.1.1*x.2.2-x.1.2*x.2.1
private def tr (x : Q) := x.1.1+x.2.2
private def one := raw 1 0 0 1
private def mult (x y : Q) := raw (x.1.1*y.1.1+x.1.2*y.2.1) (x.1.1*y.1.2+x.1.2*y.2.2)
  (x.2.1*y.1.1+x.2.2*y.2.1) (x.2.1*y.1.2+x.2.2*y.2.2)
private lemma mm (x y : Q) : m (mult x y)=m x*m y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [m,mult,raw,Matrix.mul_apply,Fin.sum_univ_two]
private lemma idM : m one=1 := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private lemma detM (x : Q) : (m x).det=d x := Matrix.det_fin_two _
private def C := raw 0 (-2) 1 (-1)
private def U (a : F) := raw 1 a 0 1
private def P (g t : Q) :=
  let x := if t.1.1=1 ∧ t.2.1=0 then t.1.2 else t.1.1-1
  let y := if t.1.1=1 ∧ t.2.1=0 then t.2.2-1 else t.2.1
  raw x (g.1.1*x+g.1.2*y) y (g.2.1*x+g.2.2*y)
private def good (g t : Q) := tr g= -1 ∧ d g=2 ∧ tr t=2 ∧ d t=1 ∧ t≠one
private instance decGood (g t : Q) : Decidable (good g t) := by unfold good; infer_instance
private def check (a : F) := ∀ b c e : F, let g := raw a b c e
    tr g= -1 → d g=2 → ∀ t : Q, good g t → d (P g t)≠0 ∧ mult g (P g t)=mult (P g t) C ∧
      ∃ k : F,k≠0 ∧ mult t (P g t)=mult (P g t) (U k)
private lemma check0 : check 0 := by unfold check; decide +kernel
private lemma check1 : check 1 := by unfold check; decide +kernel
private lemma check2 : check 2 := by unfold check; decide +kernel
private lemma check3 : check 3 := by unfold check; decide +kernel
private lemma check4 : check 4 := by unfold check; decide +kernel
private lemma canonical (g t : Q) (h : good g t) : d (P g t)≠0 ∧
    mult g (P g t)=mult (P g t) C ∧ ∃ k : F,k≠0 ∧ mult t (P g t)=mult (P g t) (U k) := by
  obtain ⟨⟨a,b⟩,c,e⟩ := g; have ca : check a := by
    fin_cases a <;> first | exact check0 | exact check1 | exact check2 | exact check3 | exact check4
  exact ca b c e h.1 h.2.1 t h
private def word (a b : Q) : List Bool → Q
  | [] => one
  | h::l => mult (if h then b else a) (word a b l)
private def decode : ℕ → List Bool
  | 0 | 1 => []
  | n+2 => (decide ((n+2)%2=1))::decode ((n+2)/2)
private def words : Array ℕ := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,392,322,600,246,493,631,1263,78,157,
  315,6,13,27,55,111,567,1135,70,141,283,0,0,
  0,0,0,89,719,179,44,359,327,81,528,163,40,
  290,388,556,238,736,1481,1400,620,740,962,0,0,0,
  0,0,1457,1118,728,626,782,1519,189,759,94,379,225,
  903,112,451,1807,86,347,50,173,695,0,0,0,0,
  0,591,295,147,73,36,527,263,131,65,32,483,241,
  120,548,967,999,499,249,124,1144,0,1,72,644,1252,
  0,3,145,366,2505,0,7,200,546,1132,0,15,401,
  1068,1474,0,31,456,878,2424,0,88,59,371,1005,274,
  0,177,119,743,1487,534,0,355,239,14,92,1069,0,
  711,1296,29,185,502,0,0,697,569,311,375,623,751,
  0,1395,194,1270,344,38,46,0,93,0,226,689,77,
  284,155,187,0,348,0,178,294,701,1915,368,1403,3831,
  0,302,1730,0,496,737,2807,993,1475,242,478,0,350,
  957,0,1987,512,0,573,146,784,975,1147,278,56,60,
  0,557,113,121,0,670,227,243,0,1341,992,487,0,
  286,1985,455,0,275,64,369,188,0,68,519,440,889,
  0,196,129,739,377,0,137,1039,184,956,0,393,259,
  952,444,0,61,367,156,758,91,216,441,0,495,1517,
  0,123,22,313,30,183,433,883,0,627,220,0,247,
  45,0,80,526,279,871,217,0,647,494,69,559,1158,
  0,161,1053,802,139,435,0,1295,323,900,34,108,0,
  0,654,262,195,303,1083,646,48,75,0,525,391,18,
  0,270,97,151,0,1422,1293,37,0,541,1051,783,0,
  162,57,969,199,888,49,0,961,463,300,115,364,272,
  0,99,0,1923,28,484,231,729,24,0,480,0,1112,
  571,21,269,0,749,398,87,390,0,578,285,10,134,
  0,374,910,43,539,0,648,142,175,781,0,476,945,
  54,1007,219,125,0,734,606,2939,472,879,503,0,62,
  0,953,370,109,1213,439,251,0,1469,0,411,482,110,
  450,128,1401,324,312,0,316,132,1251,0,205,221,696,
  0,823,700,625,0,102,1468,649,0,580,240,222,1806,
  738,0,114,963,891,706,2425,0,349,166,481,445,572,
  0,1161,174,256,1783,1212,0,0,17,915,12,224,376,
  51,899,0,71,164,0,8,457,207,35,310,25,449,
  0,103,1799,0,143,228,0,1240,635,865,301,0,1294,
  317,432,150,0,2142,158,353,82,0,1138,829,176,1207,
  0,2481,414,944,603,0,273,1977,23,1390,136,988,11,
  882,0,2276,5,1058,0,237,2,622,0,118,3517,1156,
  0,328,1758,47,0,1159,947,267,172,473,133,98,0,
  579,1383,0,289,236,66,144,750,1071,691,0,535,345,
  0,1006,1412,0,1411,335,566,271,880,135,0,705,167,
  352,83,713,67,0,33,0,292,41,356,20,632,16,
  0,2823,0,19,248,193,100,1615,0,9,182,96,1551,
  807,0,4,584,529,775,403,0,79,39,264,387,201,
  0]
private def certificate (x : Q) := decode (words[x.1.1.val+5*x.1.2.val+25*x.2.1.val+125*x.2.2.val]!)
private lemma basisWords : ∀ x : Q, d x≠0 → word C (U 1) (certificate x)=x := by decide +kernel
private lemma gen (H : Submonoid Mat) (c : m C ∈ H) (u : m (U 1) ∈ H)
    (x : Mat) (h : x.det ≠ 0) : x ∈ H := by
  have mem (l) : m (word C (U 1) l)∈H := by
    induction l with
    | nil => exact idM ▸ H.one_mem
    | cons a l ih => cases a <;> rw [word,mm] <;> exact H.mul_mem (by assumption) ih
  have hx : d (q x)≠0 := by rw [←detM,mq]; exact h
  simpa only [basisWords _ hx,mq] using mem (certificate (q x))
private lemma transPower (k : F) (hk : k ≠ 0) : ∃ n : Fin 5,  (m (U k)) ^ n.val = m (U 1) := by
  have E (x y : F) : m (U x)*m (U y)=m (U (x+y)) := by rw [←mm]; congr 1; simp [U,raw,mult,add_comm]
  have powU (n : ℕ) : (m (U k))^n=m (U (n*k)) := by
    induction n with
    | zero => norm_num; exact idM.symm
    | succ n h => rw [pow_succ,h,E,Nat.cast_succ,add_mul,one_mul]
  obtain ⟨n,h⟩ := (by decide +kernel : ∀ k : F,k≠0 → ∃ n : Fin 5,(n.val:F)*k=1) k hk
  exact ⟨n,by rw [powU,h]⟩
private lemma generates (H : Submonoid Mat) (g t : Mat) (hg : g ∈ H) (ht : t ∈ H)
    (traceG : g.trace = -1) (detG : g.det = 2) (traceT : t.trace = 2) (detT : t.det = 1)
    (nt : t ≠ 1) :
    ∀ x : Mat, x.det≠0 → x∈H := by
  have gg : good (q g) (q t) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [Matrix.trace_fin_two,tr,q,raw] using traceG
    · simpa only [Matrix.det_fin_two,d,q,raw] using detG
    · simpa only [Matrix.trace_fin_two,tr,q,raw] using traceT
    · simpa only [Matrix.det_fin_two,d,q,raw] using detT
    · intro he; apply nt; rw [←mq t,he,idM]
  obtain ⟨hp,hgP,k,hk,htP⟩ := canonical _ _ gg
  let p := m (P (q g) (q t))
  have hpd : p.det≠0 := by rw [detM]; exact hp
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero p hpd
  let i : Mat := ↑G⁻¹
  have pi' : p*i=1 := G.mul_inv; have ip : i*p=1 := G.inv_mul
  let f : Mat →* Mat := {
    toFun := fun x => p*x*i
    map_one' := by simpa using pi'
    map_mul' := fun x y => by simp only [mul_assoc,←mul_assoc i p,ip,one_mul] }
  have conj (x y : Mat) (h : x*p=p*y) : f y=x := by
    change p*y*i=x; rw [←h,mul_assoc,pi',mul_one]
  have c : m C∈H.comap f := by
    change f (m C)∈H; rw [conj g _ (by simpa only [mm,mq,p] using congrArg m hgP)]; exact hg
  have u : m (U k)∈H.comap f := by
    change f (m (U k))∈H; rw [conj t _ (by simpa only [mm,mq,p] using congrArg m htP)]; exact ht
  obtain ⟨n,hn⟩ := transPower k hk
  have all := gen (H.comap f) c (hn ▸ (H.comap f).pow_mem u n.val)
  intro x hx; have hi : i.det≠0 := (G⁻¹).det_ne_zero
  have mem := all (i*x*p) (by
    rw [Matrix.det_mul,Matrix.det_mul]; exact mul_ne_zero (mul_ne_zero hi hx) hpd)
  change p*(i*x*p)*i∈H at mem
  simpa only [←mul_assoc,pi',one_mul,mul_assoc x p i,mul_one] using mem

open WeierstrassCurve
/-- The minimal integral equation y²+xy=x³+972x²+243x. -/
@[expose] public def model : WeierstrassCurve ℤ := ⟨1,972,0,243,0⟩
/-- The Frey equation Y²=X(X+1)(X+3888). -/
@[expose] public def legendre : WeierstrassCurve ℚ := ⟨0,3889,0,3888,0⟩
private def changeVars : VariableChange ℚ := ⟨Units.mk0 2 (by decide),0,1,0⟩
private lemma iso : changeVars • legendre = model.map (Int.castRingHom ℚ) := by
  ext <;> decide +kernel
private lemma minimal (E : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (h : C • model.map (Int.castRingHom ℚ) = E.map (Int.castRingHom ℚ)) :
    ∃ m : ℤ, 0 < m ∧ E.Δ = m * model.Δ := by
  let W := model; let q : ℚ := (C.u⁻¹ : ℚˣ)
  have hd : (E.Δ:ℚ)=q^12*W.Δ := by
    simpa only [variableChange_Δ,map_Δ,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.Δ h).symm
  have hc : (E.c₄:ℚ)=q^4*W.c₄ := by
    simpa only [variableChange_c₄,map_c₄,Int.coe_castRingHom,q,W] using
      (congrArg WeierstrassCurve.c₄ h).symm
  have cp : IsCoprime W.Δ (W.c₄^3) := by decide +kernel
  obtain ⟨a,b,hab⟩ := cp
  have ab : (a:ℚ)*W.Δ+b*(W.c₄:ℚ)^3=1 := by exact_mod_cast hab
  let m := a*E.Δ+b*E.c₄^3
  have e : (m:ℚ)=q^12 := by dsimp [m]; push_cast; rw [hd,hc]; linear_combination q^12*ab
  have nz : q ≠ 0 := Units.ne_zero C.u⁻¹
  have hm : 0<(m:ℚ) := e ▸ (by positivity)
  exact ⟨m,by exact_mod_cast hm,by exact_mod_cast (hd.trans (congrArg (· * (W.Δ:ℚ)) e.symm))⟩


/-- The simultaneous vanishing of the cubic equation and its two partial derivatives. -/
@[expose] public def singular {R : Type*} [CommRing R] (x y : R) :=
  y^2+x*y=x^3+972*x^2+243*x ∧ y=3*x^2+1944*x+243 ∧ 2*y+x=0
/-- For a prime $p$ of good reduction, the Frobenius trace, accounting for the point at
infinity. In general this is $p$ minus the affine solution count over $\mathbb{Z}/p\mathbb{Z}$. -/
@[expose] public def ap (p : ℕ) [NeZero p] : ℤ := (p:ℤ)-
  ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun z => decide
    (z.2^2+z.1*z.2=z.1^3+972*z.1^2+243*z.1))).card
private lemma fibers : (∀ x y : ZMod 3, singular x y ↔ x=0 ∧ y=0) ∧
    (∀ x y : ZMod 13, singular x y ↔ x=3 ∧ y=5) ∧
    (∀ x y : ZMod 23, singular x y ↔ x=17 ∧ y=3) ∧
    (∀ p : Fin 3, let (l,x) := (![((3:ℕ),(0:ℕ)),(13,3),(23,17)] : Fin 3 → ℕ × ℕ) p
      ¬l∣1+4*(3*x+972)) := by unfold singular; decide +kernel
/-- The three primes in the support of the minimal discriminant. -/
@[expose] public def badPrimes := [3,13,23]
/-- Exponent of a prime in the minimal discriminant. -/
@[expose] public def vD (p : ℕ) := model.Δ.natAbs.factorization p
private lemma vals (p : ℕ) :
    vD p=if p=3 then 10 else if p=13 then 4 else if p=23 then 2 else 0 := by
  have fac : model.Δ.natAbs.primeFactorsList=[3,3,3,3,3,3,3,3,3,3,13,13,13,13,23,23] := by
    decide +kernel
  rw [vD,←Nat.primeFactorsList_count_eq,fac]
  by_cases a : p=3
  · subst p; decide
  by_cases b : p=13
  · subst p; decide
  by_cases c : p=23
  · subst p; decide
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c]; apply List.count_eq_zero_of_not_mem
  simp [a,b,c]
private lemma residual {G : Type*} [Group G] (ρ : G →* Matˣ) (f i : G)
    (hf : (ρ f : Mat).trace = (ap 2 : F) ∧ (ρ f : Mat).det = 2)
    (hi : ¬5 ∣ vD 13 → (ρ i : Mat).trace = 2 ∧ (ρ i : Mat).det = 1 ∧ (ρ i : Mat) ≠ 1) :
    Function.Surjective ρ := by
  let η := (Units.coeHom Mat).comp ρ
  have ht := hi (by rw [vals]; decide)
  have h := generates (MonoidHom.mrange η) (ρ f) (ρ i) ⟨f,rfl⟩ ⟨i,rfl⟩
    (hf.1.trans (by decide +kernel)) hf.2 ht.1 ht.2.1 ht.2.2
  intro x; obtain ⟨g,hg⟩ := h (x:Mat) (Matrix.GeneralLinearGroup.det_ne_zero x)
  exact ⟨g,Units.ext hg⟩
end FreyFive
open FreyFive WeierstrassCurve

/-- **The mod-five image and conductor of a Frey curve with good dyadic reduction.**
For A=−1, B=3888=16·3⁵, A+B=13²·23, the Frey curve is Y²=X(X+1)(X+3888).
The substitution X=4x, Y=8y+4x gives y²+xy=x³+972x²+243x. Its minimal discriminant is
Δ=3¹⁰·13⁴·23² and c₄=15112657. The three singular fibers are nodal, and the fiber at 2 is
smooth. Counting points gives a₂=−1 and a₅=2. The Frobenius polynomial at 2 is X²+X+2,
irreducible modulo 5. Assume the good-reduction trace and determinant rules, the semistable
conductor formula, and Tate’s inertia description: at a multiplicative prime p≠5 the
residual inertia is trivial if 5 divides vₚ(Δ), and otherwise supplies a nontrivial
unipotent. The mod-five image is GL₂(𝔽₅). The curve has conductor 897; the mod-five
representation has conductor 299=13·23, since v₃(Δ)=10. At 5 the good reduction is ordinary;
using the good finite-flat weight rule gives Serre weight two. These parameters are a
specialization of the two-parameter family, not a solution of Fermat’s equation.

Source: H. Darmon, F. Diamond and R. Taylor, *Fermat’s Last Theorem*,
[§2.2, Propositions 2.11–2.12 and the Frey model, pp. 57–59](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf#page=57). -/
public theorem the_mod_five_image_and_conductor_of_a_frey_curve_with_good_dyadic_reduction :
    (∃ C : VariableChange ℚ, (C.u:ℚ)=2 ∧ C.r=0 ∧ C.s=1 ∧ C.t=0 ∧
      C • legendre=model.map (Int.castRingHom ℚ)) ∧
    model.Δ=3^10*13^4*23^2 ∧ model.c₄=15112657 ∧
    (∀ (E : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      C • model.map (Int.castRingHom ℚ)=E.map (Int.castRingHom ℚ) →
      ∃ m : ℤ, 0<m ∧ E.Δ=m*model.Δ) ∧
    (∀ x y : ZMod 3, singular x y ↔ x=0 ∧ y=0) ∧
    (∀ x y : ZMod 13, singular x y ↔ x=3 ∧ y=5) ∧
    (∀ x y : ZMod 23, singular x y ↔ x=17 ∧ y=3) ∧
    (∀ p : Fin 3, let (l,x) := (![((3:ℕ),(0:ℕ)),(13,3),(23,17)] : Fin 3 → ℕ × ℕ) p
      ¬l∣1+4*(3*x+972)) ∧
    (ap 2,ap 5)=(-1,2) ∧ (∀ x : ZMod 5, x^2+x+2≠0) ∧
    (∀ p, model.Δ.natAbs.factorization p=if p=3 then 10 else if p=13 then 4 else
      if p=23 then 2 else 0) ∧
    (∀ (N L w : ℕ), N=badPrimes.prod → L=(badPrimes.filter fun p => ¬5∣vD p).prod →
      (¬5∣model.Δ → w=2) → (N,L,w)=(897,299,2)) ∧
    ∀ {G : Type} [Group G] (ρ : G →* (Matrix (Fin 2) (Fin 2) (ZMod 5))ˣ) (f i : G),
      (ρ f : Matrix (Fin 2) (Fin 2) (ZMod 5)).trace=(ap 2:ZMod 5) ∧ (ρ f).val.det=2 →
      (¬5∣vD 13 → (ρ i).val.trace=2 ∧ (ρ i).val.det=1 ∧ (ρ i).val≠1) →
      Function.Surjective ρ := by
  refine ⟨⟨changeVars,rfl,rfl,rfl,rfl,iso⟩,by decide +kernel,by decide +kernel,minimal,
    fibers.1,fibers.2.1,fibers.2.2.1,fibers.2.2.2,by decide +kernel,by decide +kernel,
    vals,?_,fun ρ => residual ρ⟩
  rintro N L w rfl rfl h
  rw [h (by decide +kernel)]
  simp only [badPrimes,List.filter_cons,vals]; decide +kernel

end MetaMathlibExt
