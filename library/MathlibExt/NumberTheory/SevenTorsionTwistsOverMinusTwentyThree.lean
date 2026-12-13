/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Algebra.CubicDiscriminant
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace CubicSeven
open Matrix
public abbrev F := ZMod 7
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matˣ
public abbrev Vec := Fin 2 → F
public abbrev GG := Field.absoluteGaloisGroup ℚ
@[expose] public local instance prime : Fact (Nat.Prime 7) := ⟨by decide⟩
private def unit (x y : Mat) (h : x * y = 1 ∧ y * x = 1) : GroupAt := ⟨x, y, h.1, h.2⟩
private def grp {m : ℕ} (gs : Fin m → GroupAt) := Subgroup.closure (Set.range gs)
private def word {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) := (w.map gs).prod
private lemma wordMem {m : ℕ} (gs : Fin m → GroupAt) (w : List (Fin m)) : word gs w ∈ grp gs := by
  induction w with
  | nil => exact (grp gs).one_mem
  | cons j w h => exact (grp gs).mul_mem (Subgroup.subset_closure ⟨j,rfl⟩) h
private lemma enumerate {n m : ℕ} [NeZero n] (gs : Fin m → GroupAt) (f : Fin n → GroupAt)
    (w : Fin n → List (Fin m)) (step : Fin n → Fin m → Fin n) (one : f 0 = 1)
    (reach : ∀ i, f i = word gs (w i)) (next : ∀ i j, f i * gs j = f (step i j)) :
    (grp gs:Set GroupAt)=Set.range f := by
  ext g; constructor
  · intro hg; have mem : g∈Submonoid.closure (Set.range gs) :=
      Subgroup.closure_toSubmonoid_of_finite (s:=Set.range gs) ▸ hg
    clear hg; induction mem using Submonoid.closure_induction_right with
    | one => exact ⟨0,one⟩
    | mul_right x _ y hy ih =>
      obtain ⟨j,rfl⟩ := hy; obtain ⟨i,rfl⟩ := ih; exact ⟨step i j,(next i j).symm⟩
  · rintro ⟨i,rfl⟩; rw [reach]; exact wordMem gs _
private noncomputable def enumEquiv {n : ℕ} (H : Subgroup GroupAt) (f : Fin n → GroupAt)
    (eq : (H : Set GroupAt) = Set.range f) (inj : Function.Injective f) : Fin n ≃ H :=
  Equiv.ofBijective (fun i => ⟨f i,by change f i∈(H:Set GroupAt); rw [eq]; exact ⟨i,rfl⟩⟩) ⟨
    fun _ _ h => inj (congrArg Subtype.val h),by
      intro g; have m : g.val∈(H:Set GroupAt) := g.prop; rw [eq] at m
      obtain ⟨i,h⟩ := m; exact ⟨i,Subtype.ext h⟩⟩
private lemma ambient : Nat.card GroupAt=2016 := by
  rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
private def AG0 : GroupAt := unit !![1, 0; 0, 3] !![1, 0; 0, 5] (by decide +kernel)
private def AGs : Fin 1→GroupAt := ![AG0]
/-- The diagonal image of the first curve. -/
public def A := grp AGs
private def AW : Fin 6 → List (Fin 1) :=
  ![[],
    [0],
    [0, 0],
    [0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0, 0]]
private def AT (i : Fin 6) := word AGs (AW i)
private def AStep : Fin 6 → Fin 1→Fin 6 :=
  ![![1],
    ![2],
    ![3],
    ![4],
    ![5],
    ![0]]
private lemma ASet : (A:Set GroupAt)=Set.range AT :=
  enumerate AGs AT AW AStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma AInj : Function.Injective AT := by decide +kernel
private noncomputable def AE := enumEquiv A AT ASet AInj
private lemma ASize : Nat.card A=6 := (Nat.card_congr AE.symm).trans (Nat.card_fin _)
private lemma AIndex : A.index=336 := by
  have h := A.index_mul_card; rw [ASize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def BG0 : GroupAt := unit !![4, 0; 0, 6] !![2, 0; 0, 6] (by decide +kernel)
private def BGs : Fin 1→GroupAt := ![BG0]
/-- The diagonal image of the twisted curve. -/
public def B := grp BGs
private def BW : Fin 6 → List (Fin 1) :=
  ![[],
    [0],
    [0, 0],
    [0, 0, 0],
    [0, 0, 0, 0],
    [0, 0, 0, 0, 0]]
private def BT (i : Fin 6) := word BGs (BW i)
private def BStep : Fin 6 → Fin 1→Fin 6 :=
  ![![1],
    ![2],
    ![3],
    ![4],
    ![5],
    ![0]]
private lemma BSet : (B:Set GroupAt)=Set.range BT :=
  enumerate BGs BT BW BStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma BInj : Function.Injective BT := by decide +kernel
private noncomputable def BE := enumEquiv B BT BSet BInj
private lemma BSize : Nat.card B=6 := (Nat.card_congr BE.symm).trans (Nat.card_fin _)
private lemma BIndex : B.index=336 := by
  have h := B.index_mul_card; rw [BSize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h

/-- The matrix signature: determinant, trace and dimension of the fixed subspace. -/
public def sig (g : GroupAt) : F×F×ℕ := (g.val.det,g.val.trace,
  if g=1 then 2 else if (g.val-1).det=0 then 1 else 0)
/-- Action on the projective line of slopes, including infinity. -/
public def line (g : GroupAt) (l : Option F) : Option F :=
  let v : Vec := l.elim ![0,1] (fun z => ![1,z]); let u := g.val.mulVec v
  if u 0=0 then none else some (u 1/u 0)
/-- The orbit of a cyclic isogeny kernel. -/
public def lines (H : Subgroup GroupAt) (l : Option F) := Set.range (fun g : H => line g.val l)
private lemma tabulate {I H X : Type*} [Fintype I] [DecidableEq X] (e : I ≃ H)
    (f : H → X) (g : I → X)
      (h : ∀ i, f (e i) = g i) : Set.range f = (Finset.univ.image g:Set X) := by
  ext x; simp only [Set.mem_range,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,rfl⟩; obtain ⟨i,rfl⟩ := e.surjective u; exact ⟨i,(h i).symm⟩
  · rintro ⟨i,rfl⟩; exact ⟨e i,h i⟩
private lemma tally {H : Subgroup GroupAt} {n : ℕ} (e : Fin n ≃ H) (f : Fin n → GroupAt)
    (he : ∀ i, (e i).val = f i) (P : GroupAt → Prop) [DecidablePred P] :
    Nat.card {g : H // P g.val}=(Finset.univ.filter (fun i => P (f i))).card := by
  let q := e.subtypeEquiv (p:=fun i => P (f i)) (q:=fun g => P g.val) (fun i => by rw [he])
  rw [←Nat.card_congr q,Nat.card_eq_fintype_card,Fintype.card_subtype]
private lemma APts (v : Vec) : MulAction.orbit A v=(Finset.univ.image (fun i =>
    (AT i).val.mulVec v):Set Vec) := tabulate AE _ _ (fun _ => rfl)
private lemma ALines (l : Option F) : lines A l=(Finset.univ.image (fun i => line
    (AT i) l):Set (Option F)) := tabulate AE _ _ (fun _ => rfl)
private lemma ASig : Set.range (fun g : A => sig g.val)=(Finset.univ.image (fun i => sig
    (AT i)):Set (F×F×ℕ)) := tabulate AE _ _ (fun _ => rfl)
private lemma AFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : A // P
    g.val}=(Finset.univ.filter (fun i => P (AT i))).card := tally AE AT (fun _ => rfl) P
private lemma BPts (v : Vec) : MulAction.orbit B v=(Finset.univ.image (fun i =>
    (BT i).val.mulVec v):Set Vec) := tabulate BE _ _ (fun _ => rfl)
private lemma BLines (l : Option F) : lines B l=(Finset.univ.image (fun i => line
    (BT i) l):Set (Option F)) := tabulate BE _ _ (fun _ => rfl)
private lemma BSig : Set.range (fun g : B => sig g.val)=(Finset.univ.image (fun i => sig
    (BT i)):Set (F×F×ℕ)) := tabulate BE _ _ (fun _ => rfl)
private lemma BFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : B // P
    g.val}=(Finset.univ.filter (fun i => P (BT i))).card := tally BE BT (fun _ => rfl) P

private def fiber {p : ℕ} [NeZero p] (l r : ZMod p) :=
  (Finset.univ.filter (fun y : ZMod p => y^2+l*y=r)).card
private def ffast {p : ℕ} [NeZero p] (l r : ZMod p) : ℤ :=
  let d := l^2+4*r
  if d=0 then 1 else if d^(p/2)=1 then 2 else 0
private lemma fiberEq {p : ℕ} [hp : Fact p.Prime] (odd : p ≠ 2) (l r : ZMod p) :
    (fiber l r:ℤ)=ffast l r := by
  let d := l^2+4*r
  have hn : (2:ZMod p)≠0 := by
    intro h; have v := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp v)
  let e : {y : ZMod p // y^2+l*y=r} ≃ {v : ZMod p // v^2=d} := {
    toFun := fun y => ⟨2*y.val+l,by dsimp [d]; linear_combination 4*y.prop⟩
    invFun := fun v => ⟨(v.val-l)/2,by
      have h := v.prop; dsimp [d] at h; field_simp [hn]; linear_combination h⟩
    left_inv := fun y => Subtype.ext (by dsimp; field_simp [hn]; ring)
    right_inv := fun v => Subtype.ext (by dsimp; field_simp [hn]; ring) }
  have eq := Fintype.card_congr e; simp only [Fintype.card_subtype] at eq
  have cr := legendreSym.card_sqrts p odd (d.val:ℤ)
  have cv : ((d.val:ℤ):ZMod p)=d := by simp
  rw [cv,Set.toFinset_ofPred] at cr; rw [fiber,eq,cr]
  change _=(if d=0 then 1 else if d^(p/2)=1 then 2 else 0)
  by_cases h : d=0
  · rw [ite_eq_left h,(legendreSym.eq_zero_iff p _).mpr (cv.trans h)]; norm_num
  · rw [ite_eq_right h]; split
    · rename_i hy; have sq : IsSquare ((d.val:ℤ):ZMod p) := by
        rw [cv]; exact (ZMod.euler_criterion p h).mpr hy
      rw [(legendreSym.eq_one_iff p (by rwa [cv])).mpr sq]; norm_num
    · rename_i hy
      rw [(legendreSym.eq_neg_one_iff p).mpr (by rw [cv,ZMod.euler_criterion p h]; exact hy)]
      norm_num
/-- The Weierstrass equation at a residue parameter, over the selected coefficient ring. -/
public def model (R : Type*) [CommRing R] (a : R) (dual : Bool) : WeierstrassCurve R :=
  if dual then ⟨1,4*a^2+2*a+4,0,56*a^2-114*a-120,-316*a^2+224*a+512⟩ else ⟨1,-a^2+a,a^2+a,
    -3*a-2,-2*a-2⟩
private def lin {p : ℕ} (a x : ZMod p) (b : Bool) := let W := model (ZMod p) a b; W.a₁*x+W.a₃
private def rhs {p : ℕ} (a x : ZMod p) (b : Bool) := let W := model (ZMod p) a b
x^3+W.a₂*x^2+W.a₄*x+W.a₆
/-- Modulus minus the affine solution count on the reduced model, with modulus n+1. This is the
Frobenius trace for prime modulus and nonsingular reduction. -/
public def trace (b : Bool) (n a : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),(fiber (lin a x b)
    (rhs a x b):ℤ)
private def certified (b : Bool) (n a : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),ffast (lin a x b)
    (rhs a x b)
private lemma traceEq (b : Bool) (n a : ℕ) [Fact (n + 1).Prime] (odd : n + 1 ≠ 2) : trace b n
    a=certified b n a := by unfold trace certified; simp_rw [fiberEq odd]
/-- Degree-one reductions in the specified range, counted separately for each residue root. -/
public def primes : List (ℕ×ℕ) := ((List.range 79).filter (fun n => decide ((n+1).Prime ∧
    2≤n+1 ∧ n+1≠2 ∧ n+1≠7 ∧ n+1≠23))).flatMap (fun n =>
  ((List.range (n+1)).filter (fun (t : ℕ) => let a : ZMod (n+1) := t; decide
    (a^3-a^2+1=0))).map (fun t => (n+1,t)))
private abbrev Sample := ℕ × ℕ × ℤ × ℤ
private def data : List Sample :=
  [(5, 2, -1, 1),
    (11, 9, -2, -2),
    (17, 10, 4, -4),
    (19, 3, -1, 1),
    (37, 17, 3, 3),
    (43, 30, -5, -5),
    (53, 10, 12, 12),
    (59, 7, -10, 10),
    (59, 9, 4, -4),
    (59, 44, 4, -4),
    (61, 46, 6, -6),
    (67, 19, -2, -2),
    (79, 75, -4, -4)]
private def key (z : Sample) := (z.1,z.2.1)
private lemma ps : primes=data.map key := by decide +kernel
private def tval (b : Bool) (z : Sample) := if b then z.2.2.2 else z.2.2.1
private lemma evaluated (z : Sample)
    (h : z ∈ data) (b : Bool) : trace b (z.1 - 1) z.2.1 = tval b z := by
  have q := (by decide +kernel : ∀ z∈data,(z.1-1+1).Prime ∧ z.1-1+1≠2) z h
  have fact : Fact (z.1-1+1).Prime := ⟨q.1⟩; rw [traceEq _ _ _ q.2]
  exact (by decide +kernel : ∀ z∈data,∀ b,certified b (z.1-1) z.2.1=tval b z) z h b
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
/-- The defining polynomial of the cubic field. -/
public def f (R : Type*) [CommRing R] : R[X] := X^3-X^2+1
private local instance primeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩
private lemma deg (R : Type*) [CommRing R] [Nontrivial R] : (f R).natDegree=3 := by
  unfold f; compute_degree!
private lemma mon (R : Type*) [CommRing R] [Nontrivial R] : (f R).Monic := by unfold f; monicity!
/-- Irreducibility of the cubic of discriminant minus twenty-three. -/
public theorem irr : Irreducible (f ℚ) := by
  have ir : Irreducible (f (ZMod 2)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc,deg]; decide
    · intro x; simp only [f,IsRoot.def,eval_add,eval_sub,eval_pow,eval_one,eval_X]
      fin_cases x <;> decide +kernel
  have z : Irreducible (f ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (mon ℤ)
    simpa [f] using ir
  simpa [f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (mon ℤ).isPrimitive).mp z
public abbrev K := AdjoinRoot (f ℚ)
@[expose] public local instance factIr : Fact (Irreducible (f ℚ)) := ⟨irr⟩
public noncomputable local instance fieldK : Field K := AdjoinRoot.instField
public noncomputable local instance eqK : DecidableEq K := Classical.decEq _
/-- The class of X in the cubic number field. -/
public def a : K := AdjoinRoot.root (f ℚ)
private lemma rootEq : a^3-a^2+1=0 := by
  have h := AdjoinRoot.eval₂_root (f ℚ); change (aeval a) (f ℚ)=0 at h
  simpa only [f,map_add,map_sub,map_pow,aeval_X,map_one] using h
private lemma degree : Module.finrank ℚ K=3 := (AdjoinRoot.powerBasis
    irr.ne_zero).finrank.trans (deg ℚ)
/-- The two integral models at the cubic generator. -/
public abbrev E (b : Bool) : Affine K := (model K a b).toAffine
private lemma ratio0 : (E true).c₄=(49)*(E false).c₄ := by
  dsimp [E,model,c₄,c₆,Δ,b₂,b₄,b₆,b₈]; linear_combination (1296-528*a)*rootEq
private lemma ratio1 : (E true).c₆=(-343)*(E false).c₆ := by
  dsimp [E,model,c₄,c₆,Δ,b₂,b₄,b₆,b₈]
  linear_combination (-51192-79848*a-54144*a^2+17856*a^3)*rootEq
private lemma ratio2 : (E true).Δ=(117649)*(E false).Δ := by
  dsimp [E,model,c₄,c₆,Δ,b₂,b₄,b₆,b₈]
  linear_combination (32261754 + 44476404*a - 76073094*a^2 - 80352629*a^3 + 27361683*a^4 +
      14214999*a^5 - 1882384*a^7)*rootEq
private lemma disc : (E false).Δ=128+512*a+256*a^2 := by
  dsimp [E,model,Δ,b₂,b₄,b₆,b₈]
  linear_combination (-1050-180*a+1318*a^2+421*a^3-227*a^4-103*a^5+16*a^7)*rootEq
private lemma nzDelta : 128+512*a+256*a^2≠0 := by
  intro h; have cert : (-19/6272 + 1/196*a - 11/3136*a^2)*(128 + 512*a + 256*a^2)=1 := by
      linear_combination (-68/49 - 44/49*a)*rootEq
  rw [h,mul_zero] at cert; exact zero_ne_one cert
private local instance elliptic (b : Bool) : (E b).IsElliptic := (isElliptic_iff _).mpr
    (isUnit_iff_ne_zero.mpr (by
  cases b
  · rw [disc]; exact nzDelta
  · rw [ratio2,disc]; exact mul_ne_zero (by norm_num) nzDelta))
private def jval := (775213+600048*a-567638*a^2)/128
private lemma jInvariant : ∀ b,(E b).c₄^3/(E b).Δ=jval := by
  have base : (E false).c₄^3/(E false).Δ=jval := by
    apply (div_eq_iff (disc ▸ nzDelta)).mpr; dsimp [c₄,Δ,b₂,b₄,b₆,b₈,E,model,jval]
    linear_combination (415784265/64 + 189586177/32*a - 686353109/64*a^2 - 1110973465/128*a^3 +
        626640635/128*a^4 + 428393049/128*a^5 - 25397977/64*a^6 - 34386485/64*a^7 - 95486*a^8 +
        300203/4*a^9)*rootEq
  intro b; cases b
  · exact base
  · rw [ratio0,ratio2,←base]; ring
private lemma nonrational (q : ℚ) : jval≠(q:K) := by
  let g : ℚ[X] := 775213+600048*X-567638*X^2-C (128*q)
  have d2 : g.natDegree=2 := by dsimp [g]; compute_degree!
  intro eq; have ev : (aeval a) g=0 := by
    simp [g,map_ofNat]; dsimp [jval] at eq; linear_combination 128*eq
  have d := minpoly.dvd ℚ a ev
  have mm : minpoly ℚ a=f ℚ := (AdjoinRoot.minpoly_root irr.ne_zero).trans
    (by rw [(mon ℚ).leadingCoeff]; simp)
  rw [mm] at d; have le := natDegree_le_of_dvd d (fun h => by rw [h] at d2; simp at d2)
  rw [d2,deg] at le; omega
private def x1 : K := -a+a^2
private def y1 : K := -1
private lemma on1 : (E false).Nonsingular x1 y1 := by
  apply Affine.equation_iff_nonsingular.mp; rw [equation_iff]; dsimp [E,model,x1,y1]
  linear_combination (3)*rootEq
/-- The explicit rational seven-torsion point. -/
public def pt1 : (E false).Point := Point.some x1 y1 on1
private def x2 : K := 2-5*a+3*a^2
private def y2 : K := 7-8*a+4*a^2
private lemma on2 : (E false).Nonsingular x2 y2 := by
  apply Affine.equation_iff_nonsingular.mp; rw [equation_iff]; dsimp [E,model,x2,y2]
  linear_combination (61-102*a+78*a^2-18*a^3)*rootEq
/-- The double of the explicit point. -/
public def pt2 : (E false).Point := Point.some x2 y2 on2
private def x3 : K := 2-a-a^2
private def y3 : K := -1-4*a^2
private lemma on3 : (E false).Nonsingular x3 y3 := by
  apply Affine.equation_iff_nonsingular.mp; rw [equation_iff]; dsimp [E,model,x3,y3]
  linear_combination (-3+14*a+6*a^2+2*a^3)*rootEq
/-- The triple of the explicit point. -/
public def pt3 : (E false).Point := Point.some x3 y3 on3
private lemma denom1 : y1-(E false).negY x1 y1≠0 := by
  intro h; have cert : (-1/2+1/2*a-1/2*a^2)*(y1-(E false).negY x1 y1)=1 := by
    dsimp [E,model,x1,y1,negY]
    linear_combination (-a)*rootEq
  rw [h,mul_zero] at cert; exact zero_ne_one cert
private lemma sum1 : pt1+pt1=pt2 := by
  have diff := sub_ne_zero.mp denom1
  have slope : (E false).slope x1 x1 y1 y1=-2+2*a := by
    rw [slope_of_Y_ne rfl diff]; apply (div_eq_iff denom1).mpr
    dsimp [E,model,x1,y1,x1,y1,negY]; linear_combination (-5+a)*rootEq
  change Point.some _ _ on1+Point.some _ _ on1=Point.some _ _ on2
  rw [Point.add_self_of_Y_ne diff,Point.some.injEq,slope]; constructor
  · dsimp [E,model,addX,x1,x2]; ring
  · dsimp [E,model,addY,negY,negAddY,addX,x1,x2,y1,y2]; linear_combination (-4)*rootEq
private lemma denom2 : x2-x1≠0 := by
  intro h; have cert : (-1/2-1/2*a+1/2*a^2)*(x2-x1)=1 := by
    dsimp [E,model,x1,y1,x2,negY]
    linear_combination (-2+a)*rootEq
  rw [h,mul_zero] at cert; exact zero_ne_one cert
private lemma sum2 : pt2+pt1=pt3 := by
  have diff := sub_ne_zero.mp denom2
  have slope : (E false).slope x2 x1 y2 y1=-2*a+2*a^2 := by
    rw [slope_of_X_ne diff]; apply (div_eq_iff denom2).mpr
    dsimp [E,model,x2,y2,x1,y1,negY]; linear_combination (8-4*a)*rootEq
  change Point.some _ _ on2+Point.some _ _ on1=Point.some _ _ on3
  rw [Point.add_of_X_ne diff,Point.some.injEq,slope]; constructor
  · dsimp [E,model,addX,x1,x2,x3]; linear_combination (-4+4*a)*rootEq
  · dsimp [E,model,addY,negY,negAddY,addX,x1,x2,x3,y2,y3]
    linear_combination (-4-4*a+16*a^2-8*a^3)*rootEq
private lemma denom3 : x3-x1≠0 := by
  intro h; have cert : (1/2-1/2*a+1/2*a^2)*(x3-x1)=1 := by
    dsimp [E,model,x1,y1,x3,negY]
    linear_combination (-a)*rootEq
  rw [h,mul_zero] at cert; exact zero_ne_one cert
private lemma sum3 : pt3+pt1=-pt3 := by
  have diff := sub_ne_zero.mp denom3
  have slope : (E false).slope x3 x1 y3 y1=2*a-2*a^2 := by
    rw [slope_of_X_ne diff]; apply (div_eq_iff denom3).mpr
    dsimp [E,model,x3,y3,x1,y1,negY]; linear_combination (-4*a)*rootEq
  change Point.some _ _ on3+Point.some _ _ on1=-Point.some _ _ on3
  rw [Point.add_of_X_ne diff,Point.neg_some,Point.some.injEq,slope]; constructor
  · dsimp [E,model,addX,x1,x3]; linear_combination (-4+4*a)*rootEq
  · dsimp [E,model,addY,negY,negAddY,addX,x1,x3,y3]
    linear_combination (4+4*a-16*a^2+8*a^3)*rootEq
private lemma multiples : 2 • pt1=pt2 ∧ 3 • pt1=pt3 ∧ addOrderOf pt1=7 := by
  have d : 2 • pt1=pt2 := (two_nsmul pt1).trans sum1
  have t : 3 • pt1=pt3 := by rw [show 3=2+1 by rfl,add_nsmul,one_nsmul,d,sum2]
  refine ⟨d,t,addOrderOf_eq_prime ?_ (Point.some_ne_zero _)⟩
  calc
    7 • pt1 = (3 • pt1+pt1)+3 • pt1 := by abel
    _ = 0 := by rw [t,sum3,neg_add_cancel]

public abbrev Omega := AlgebraicClosure K
public abbrev GK := Omega ≃ₐ[K] Omega
public noncomputable local instance eqOmega : DecidableEq Omega := Classical.decEq _
public abbrev Pt (b : Bool) := ((E b).baseChange Omega).toAffine.Point
/-- The subgroup of geometric points annihilated by seven. -/
@[expose] public def tors (b : Bool) := AddSubgroup.torsionBy (Pt b) (7:ℤ)
public noncomputable local instance modSeven (b : Bool) : Module F (tors b) :=
  AddSubgroup.torsionBy.zmodModule
public abbrev Frame (b : Bool) := Vec ≃ₗ[F] tors b
private def xy {b : Bool} (ordinate : Bool) : Pt b→Omega
  | .zero => 0
  | .some x y _ => if ordinate then y else x
/-- Both coordinates of all geometric seven-torsion points generate the division field. -/
public def divisionField (b : Bool) := IntermediateField.adjoin K
  {x | ∃ P : tors b,∃ t : Bool,x=xy t P.val}
/-- In the chosen basis the representation acts on the coordinates through the field
  automorphism. -/
public def Compatible (b : Bool) (e : Frame b) (r : GK →* GroupAt) := ∀ g v,
  (e ((r g).val.mulVec v)).val=Point.map g.toAlgHom (e v).val
private lemma fixedAdjoin (g : GK) (S : Set Omega) : g∈(IntermediateField.adjoin K
    S).fixingSubgroup ↔ ∀ x∈S,g x=x := by
  rw [IntermediateField.mem_fixingSubgroup_iff]; constructor
  · intro h x hx; exact h x (IntermediateField.subset_adjoin _ _ hx)
  · intro h; let L := IntermediateField.adjoin K S
    have eq : g.toAlgHom.comp L.val=L.val := IntermediateField.adjoin_algHom_ext K h
    intro y hy; exact DFunLike.congr_fun eq (⟨y,hy⟩:L)
private lemma fieldKer (b : Bool) (e : Frame b) (r : GK →* GroupAt) (cmp : Compatible b e r) :
    (divisionField b).fixingSubgroup=r.ker := by
  ext g; rw [divisionField,fixedAdjoin,MonoidHom.mem_ker]; constructor
  · intro h; apply Units.ext; apply Matrix.mulVec_injective; funext v
    rw [Units.val_one,Matrix.one_mulVec]; apply e.injective; apply Subtype.ext; rw [cmp]
    have cx (t : Bool) : g (xy t (e v).val)=xy t (e v).val := h _ ⟨e v,t,rfl⟩
    generalize (e v).val=P at cx ⊢; cases P with
    | zero => exact map_zero _
    | some x y on => exact (Point.some.injEq ..).mpr ⟨cx false,cx true⟩
  · rintro eq _ ⟨P,t,rfl⟩; obtain ⟨v,rfl⟩ := e.surjective P
    have f := cmp g v; rw [eq,Units.val_one,Matrix.one_mulVec] at f
    have co (Q : Pt b) : xy t (Point.map g.toAlgHom Q)=g (xy t Q) := by
      cases Q with
      | zero => exact (map_zero g).symm
      | some x y h => cases t <;> rfl
    rw [←co,f.symm]
private lemma detFaith (b : Bool) (M : GroupAt) (mem : M ∈ (if b then B else A : Subgroup
    GroupAt)) : M.val.det=1 ↔ M=1 := by
  cases b
  · change M∈(A:Set GroupAt) at mem; rw [ASet] at mem; obtain ⟨i,rfl⟩ := mem
    exact (by decide +kernel : ∀ i,(AT i).val.det=1 ↔ AT i=1) i
  · change M∈(B:Set GroupAt) at mem; rw [BSet] at mem; obtain ⟨i,rfl⟩ := mem
    exact (by decide +kernel : ∀ i,(BT i).val.det=1 ↔ BT i=1) i
private lemma cyclo (b : Bool) (e : Frame b) (r : GK →* GroupAt) (cmp : Compatible b e r)
    (im : r.range = if b then B else A) (z : Omega) (prim : IsPrimitiveRoot z 7) (weil : ∀ g,
      g z = z ^ ((r g).val.det.val)) :
    divisionField b=IntermediateField.adjoin K {z} := by
  have ker : (IntermediateField.adjoin K {z}).fixingSubgroup=r.ker := by
    ext g; rw [fixedAdjoin,MonoidHom.mem_ker]; simp only [Set.mem_singleton_iff,forall_eq]
    rw [weil]
    have mem : r g∈(if b then B else A : Subgroup GroupAt) := im ▸ (show r g∈r.range from ⟨_,rfl⟩)
    rw [←detFaith b _ mem]; constructor
    · intro eq
      have n := prim.pow_inj ((r g).val.det.val_lt) (by decide : 1<7) (eq.trans (pow_one z).symm)
      exact ZMod.val_injective 7 n
    · intro eq; rw [eq]; exact pow_one z
  rw [←InfiniteGalois.fixedField_fixingSubgroup (divisionField b),fieldKer b e r cmp,←ker,
    InfiniteGalois.fixedField_fixingSubgroup]
private lemma embDegree {I : Type} [Finite I] (f : I → Omega) : Module.finrank K
    (IntermediateField.adjoin K (Set.range f))=Nat.card (Set.range (fun g : GK => fun i => g
      (f i))) := by
  classical
  let L := IntermediateField.adjoin K (Set.range f)
  let fd : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  let gen (i : I) : L := ⟨f i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let emb (h : L→ₐ[K]Omega) := fun i => h (gen i)
  have ij : Function.Injective emb := by
    intro u v eq; apply IntermediateField.adjoin_algHom_ext; rintro _ ⟨i,rfl⟩; exact congrFun eq i
  have eq : Set.range emb=Set.range (fun g : GK => fun i => g (f i)) := by
    ext v; constructor
    · rintro ⟨h,rfl⟩; let t := h.liftNormal Omega
      let g : GK := AlgEquiv.ofBijective t (AlgHom.normal_bijective K Omega Omega t)
      exact ⟨g,funext (fun i => h.liftNormal_commutes Omega (gen i))⟩
    · rintro ⟨g,rfl⟩; exact ⟨g.toAlgHom.comp L.val,rfl⟩
  rw [←eq,Nat.card_range_of_injective ij,Nat.card_eq_fintype_card]
  exact (AlgHom.card K L Omega).symm
private lemma fieldDegree (b : Bool) (e : Frame b) (r : GK →* GroupAt) (cmp : Compatible b e r)
    (im : r.range = if b then B else A) (z : Omega) (prim : IsPrimitiveRoot z 7) (weil : ∀ g,
      g z = z ^ ((r g).val.det.val)) : Module.finrank K (divisionField b) = 6 := by
  rw [cyclo b e r cmp im z prim weil]
  have singleton : ({z}:Set Omega)=Set.range (fun _ : Unit => z) := by ext; simp
  rw [singleton,embDegree]; let val (i : Fin 6) := fun _ : Unit => z^(i.val+1)
  have inj : Function.Injective val := by
    intro i j h
    have k := prim.pow_inj (by omega : i.val+1<7) (by omega : j.val+1<7) (congrFun h ())
    exact Fin.ext (by omega)
  have dets (x : F) (nz : x≠0) : ∃ g : GK,(r g).val.det=x := by
    suffices h : ∃ M∈(if b then B else A : Subgroup GroupAt),M.val.det=x by
      obtain ⟨M,h,v⟩ := h; rw [←im] at h; obtain ⟨g,rfl⟩ := h; exact ⟨g,v⟩
    cases b
    · obtain ⟨i,di⟩ := (by decide +kernel : ∀ x : F,x≠0 → ∃ i,(AT i).val.det=x) x nz
      exact ⟨AT i,(AE i).prop,di⟩
    · obtain ⟨i,di⟩ := (by decide +kernel : ∀ x : F,x≠0 → ∃ i,(BT i).val.det=x) x nz
      exact ⟨BT i,(BE i).prop,di⟩
  have eq : Set.range (fun g : GK => fun _ : Unit => g z)=Set.range val := by
    ext v; constructor
    · rintro ⟨g,rfl⟩; let d := (r g).val.det
      have nz : d≠0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (r g).isUnit)
      have valnz : d.val≠0 := fun h => nz ((ZMod.val_eq_zero d).mp h)
      have lt := d.val_lt; refine ⟨⟨d.val-1,by omega⟩,?_⟩; funext; change z^(d.val-1+1)=g z
      rw [weil,show d.val-1+1=d.val by omega]
    · rintro ⟨i,rfl⟩; have nz := (by decide +kernel : ∀ i : Fin 6,((i.val+1:ℕ):F)≠0) i
      obtain ⟨g,h⟩ := dets _ nz; refine ⟨g,?_⟩; funext; change g z=z^(i.val+1); rw [weil,h]
      change z^((i.val+1)%7)=_; rw [Nat.mod_eq_of_lt (by omega : i.val+1<7)]
  rw [eq,Nat.card_range_of_injective inj,Nat.card_fin]
/-- Nonzero-point orbit lengths for the two diagonal images. -/
public def targetProfile : Bool→List ℕ := fun b => if b then [2,2,2,3,3,6,6,6,6,6,6] else [1,
    1,1,1,1,1,6,6,6,6,6,6,6]
/-- Sizes of distinct orbits of nonzero points, each orbit counted once. -/
public noncomputable def orbitSizes (H : Subgroup GroupAt) : Multiset ℕ := by
  classical
  exact (((Finset.univ.erase (0:Vec)).image (MulAction.orbit H)).val.map Set.ncard)
private lemma sizes (b : Bool) : orbitSizes (if b then B else A)=(targetProfile b:Multiset ℕ) := by
  classical
  let tab (b : Bool) (v : Vec) := if b then Finset.univ.image (fun i => (BT i).val.mulVec v)
    else Finset.univ.image (fun i => (AT i).val.mulVec v)
  have h (v : Vec) : MulAction.orbit (if b then B else A : Subgroup GroupAt) v=
      (tab b v:Set Vec) := by
    cases b <;> first | exact APts _ | exact BPts _
  let S := (Finset.univ.erase (0:Vec)).image (tab b)
  have eq : (Finset.univ.erase (0:Vec)).image
      (MulAction.orbit (if b then B else A : Subgroup GroupAt))=S.map ⟨(↑),
    Finset.coe_injective⟩ := by ext v; simp [S,Finset.mem_image,h]
  rw [orbitSizes,eq,Finset.map_val,Multiset.map_map]
  change S.val.map (fun a : Finset Vec => (a:Set Vec).ncard)=_; simp only [Set.ncard_coe_finset]
  cases b <;> decide +kernel
/-- Exact mod-seven trace predictions for the two models. -/
public def TraceData := ∀ x ∈ primes,((trace false (x.1-1) x.2:F)=1+(x.1:F)) ∧ ((trace true
    (x.1-1) x.2:F)=(x.1:F)^4+(x.1:F)^3)
private lemma sampleResult : TraceData ∧ primes.length=13 ∧ (∀ i : Fin 6,(primes.filter
    (fun z => z.1%7==i.val+1)).length=(![1,2,4,3,3,0] : Fin 6→ℕ) i) ∧ trace false 4 2= -1 ∧
      trace true 4 2=1 := by
  refine ⟨?_,by decide +kernel,by decide +kernel,evaluated (5,2,-1,1) (by decide +kernel)
    false,evaluated (5,2,-1,1) (by decide +kernel) true⟩
  intro x hx; rw [ps] at hx; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx; dsimp only [key]
  rw [evaluated u hu,evaluated u hu]
  exact (by decide +kernel : ∀ u∈data,((tval false u:F)=1+(u.1:F)) ∧
    ((tval true u:F)=(u.1:F)^4+(u.1:F)^3)) u hu
end
end CubicSeven
open CubicSeven
attribute [local instance] CubicSeven.factIr CubicSeven.fieldK CubicSeven.eqK
  CubicSeven.eqOmega CubicSeven.modSeven

/-- **Two seven-torsion actions over the cubic field of discriminant minus twenty-three.**
Put a³−a²+1=0. The first curve has equation y²+xy+(a²+a)y=x³+(−a²+a)x²−(3a+2)x−2a−2.
The second is y²+xy=x³+(4a²+2a+4)x²+(56a²−114a−120)x−316a²+224a+512. Their c₄ and c₆
ratios are 49 and −343, so the short models differ by the twist −7. Their common j is
(775213+600048a−567638a²)/128 and is not rational. On the first curve P=(a²−a,−1)
has order seven, with 2P=(2−5a+3a²,7−8a+4a²) and 3P=(2−a−a²,−1−4a²).

The classified images are generated by $\begin{pmatrix}1&0\\0&3\end{pmatrix}$ and
$\begin{pmatrix}4&0\\0&6\end{pmatrix}$, respectively. Both have order six, index 336,
and determinant identifies each full division field with K(ζ₇), for K=ℚ(a). The first
curve has six nonzero rational seven-torsion points; for the second, the least degree of a
nonzero seven-torsion point is two. For the thirteen degree-one reductions at primes p≤79
other than 2,7,23, the two traces are congruent to 1+p and p⁴+p³ mod seven. At p=5, a≡2,
they are −1 and 1.

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, [§§6.3–6.5, pp. 34–36](https://arxiv.org/pdf/1504.07618#page=34) and
[Table 12, p. 45](https://arxiv.org/pdf/1504.07618#page=45), gives the two cubic-field
models and their image identifications. The determinant law is the Weil pairing input;
the point multiples, field and finite prime counts are derived here. -/
public theorem two_seven_torsion_actions_over_the_cubic_field_of_discriminant_minus_twenty_three
    (r : Bool → GK →* GroupAt) (e : ∀ b, Frame b) (cmp : ∀ b, Compatible b (e b) (r b))
    (image : ∀ b, (r b).range = if b then B else A) (z : Omega) (prim : IsPrimitiveRoot z 7)
    (weil : ∀ b g, g z = z ^ ((r b g).val.det.val)) :
    Module.finrank ℚ K=3 ∧ (E true).c₄=49*(E false).c₄ ∧ (E true).c₆= -343*(E false).c₆ ∧
    (∀ q : ℚ,(E false).c₄^3/(E false).Δ≠(q:K)) ∧ 2 • pt1=pt2 ∧ 3 • pt1=pt3 ∧ addOrderOf pt1=7 ∧
    (∀ b,Nat.card (r b).range=6 ∧ (r b).range.index=336 ∧
      divisionField b=IntermediateField.adjoin K {z} ∧
      Module.finrank K (divisionField b)=6 ∧ orbitSizes (r b).range=(targetProfile b:Multiset ℕ)) ∧
    TraceData ∧ primes.length=13 ∧ (∀ i : Fin 6,(primes.filter
      (fun k => k.1%7==i.val+1)).length=(![1,2,4,3,3,0] : Fin 6→ℕ) i) ∧ trace false 4 2= -1 ∧
        trace true 4 2=1 := by
  refine ⟨degree,ratio0,ratio1,fun q => by
      rw [jInvariant]; exact nonrational q,multiples.1,multiples.2.1,multiples.2.2,?_,sampleResult⟩
  intro b; refine ⟨?_,?_,cyclo b (e b) (r b) (cmp b) (image b) z prim (weil b),fieldDegree b
    (e b) (r b) (cmp b) (image b) z prim (weil b),?_⟩
  · rw [image]; cases b
    · exact ASize
    · exact BSize
  · rw [image]; cases b
    · exact AIndex
    · exact BIndex
  · rw [image]; exact sizes b
end MetaMathlibExt
