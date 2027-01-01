/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.GaloisRepresentation
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.GroupTheory.Index
public import MathlibExt.AlgebraicGeometry.EllipticCurve.DivisionPolynomialZSMul
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace FiftyIsogeny
open Matrix
open MulAction (orbit)
public abbrev F := ZMod 5
public abbrev Mat := Matrix (Fin 2) (Fin 2) F
public abbrev GroupAt := Matrix.GeneralLinearGroup (Fin 2) F
public abbrev Vec := Fin 2 → F
public abbrev GG := Field.absoluteGaloisGroup ℚ
@[expose] public local instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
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
private lemma ambient : Nat.card GroupAt=480 := by
  rw [Matrix.card_GL_field (𝔽:=F) 2,ZMod.card,Fin.prod_univ_two]; decide
private def leftHG0 : GroupAt := unit !![4, 0; 0, 3] !![4, 0; 0, 2] (by decide +kernel)
private def leftHG1 : GroupAt := unit !![1, 1; 0, 1] !![1, 4; 0, 1] (by decide +kernel)
private def leftHGs : Fin 2→GroupAt := ![leftHG0, leftHG1]
/-- The classified image for the first conductor-fifty curve. -/
public def leftH := grp leftHGs
private def leftHW : Fin 20 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 0],
    [0, 1],
    [1, 0],
    [1, 1],
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 0],
    [1, 0, 0],
    [1, 0, 1],
    [1, 1, 0],
    [1, 1, 1],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
    [0, 1, 0, 0],
    [0, 1, 0, 1],
    [1, 0, 0, 0],
    [1, 1, 1, 1]]
private def leftHT (i : Fin 20) := word leftHGs (leftHW i)
private def leftHStep : Fin 20 → Fin 2→Fin 20 :=
  ![![1, 2],
    ![3, 4],
    ![5, 6],
    ![7, 8],
    ![9, 5],
    ![10, 11],
    ![12, 13],
    ![0, 14],
    ![15, 9],
    ![16, 17],
    ![18, 3],
    ![8, 12],
    ![17, 1],
    ![4, 19],
    ![6, 15],
    ![19, 18],
    ![13, 7],
    ![14, 10],
    ![2, 16],
    ![11, 0]]
private lemma leftHSet : (leftH:Set GroupAt)=Set.range leftHT :=
  enumerate leftHGs leftHT leftHW leftHStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma leftHInj : Function.Injective leftHT := by decide +kernel
private noncomputable def leftHE := enumEquiv leftH leftHT leftHSet leftHInj
private lemma leftHSize : Nat.card leftH=20 := (Nat.card_congr leftHE.symm).trans (Nat.card_fin _)
private lemma leftHIndex : leftH.index=24 := by
  have h := leftH.index_mul_card; rw [leftHSize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def rightHG0 : GroupAt := unit !![3, 0; 0, 4] !![2, 0; 0, 4] (by decide +kernel)
private def rightHG1 : GroupAt := unit !![1, 1; 0, 1] !![1, 4; 0, 1] (by decide +kernel)
private def rightHGs : Fin 2→GroupAt := ![rightHG0, rightHG1]
/-- The classified image for its isogenous partner. -/
public def rightH := grp rightHGs
private def rightHW : Fin 20 → List (Fin 2) :=
  ![[],
    [0],
    [1],
    [0, 0],
    [0, 1],
    [1, 0],
    [1, 1],
    [0, 0, 0],
    [0, 0, 1],
    [0, 1, 0],
    [0, 1, 1],
    [1, 0, 0],
    [1, 0, 1],
    [1, 1, 1],
    [0, 0, 0, 1],
    [0, 0, 1, 0],
    [0, 0, 1, 1],
    [0, 1, 0, 0],
    [1, 0, 0, 0],
    [1, 1, 1, 1]]
private def rightHT (i : Fin 20) := word rightHGs (rightHW i)
private def rightHStep : Fin 20 → Fin 2→Fin 20 :=
  ![![1, 2],
    ![3, 4],
    ![5, 6],
    ![7, 8],
    ![9, 10],
    ![11, 12],
    ![4, 13],
    ![0, 14],
    ![15, 16],
    ![17, 11],
    ![8, 5],
    ![18, 3],
    ![16, 1],
    ![12, 19],
    ![13, 18],
    ![19, 17],
    ![14, 9],
    ![6, 7],
    ![2, 15],
    ![10, 0]]
private lemma rightHSet : (rightH:Set GroupAt)=Set.range rightHT :=
  enumerate rightHGs rightHT rightHW rightHStep (by decide +kernel) (fun _ => rfl)
    (by decide +kernel)
private lemma rightHInj : Function.Injective rightHT := by decide +kernel
private noncomputable def rightHE := enumEquiv rightH rightHT rightHSet rightHInj
private lemma rightHSize : Nat.card rightH=20 := (Nat.card_congr rightHE.symm).trans
    (Nat.card_fin _)
private lemma rightHIndex : rightH.index=24 := by
  have h := rightH.index_mul_card; rw [rightHSize,ambient] at h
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
private lemma leftHPts (v : Vec) : orbit leftH v=(Finset.univ.image (fun i =>
    (leftHT i).val.mulVec v):Set Vec) := tabulate leftHE _ _ (fun _ => rfl)
private lemma leftHLines (l : Option F) : lines leftH l=(Finset.univ.image (fun i => line
    (leftHT i) l):Set (Option F)) := tabulate leftHE _ _ (fun _ => rfl)
private lemma leftHSig : Set.range (fun g : leftH => sig g.val)=(Finset.univ.image
    (fun i => sig (leftHT i)):Set (F×F×ℕ)) := tabulate leftHE _ _ (fun _ => rfl)
private lemma leftHFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : leftH // P
    g.val}=(Finset.univ.filter (fun i => P (leftHT i))).card := tally leftHE leftHT (fun _ => rfl) P
private lemma rightHPts (v : Vec) : orbit rightH v=(Finset.univ.image (fun i =>
    (rightHT i).val.mulVec v):Set Vec) := tabulate rightHE _ _ (fun _ => rfl)
private lemma rightHLines (l : Option F) : lines rightH l=(Finset.univ.image (fun i => line
    (rightHT i) l):Set (Option F)) := tabulate rightHE _ _ (fun _ => rfl)
private lemma rightHSig : Set.range (fun g : rightH => sig g.val)=(Finset.univ.image
    (fun i => sig (rightHT i)):Set (F×F×ℕ)) := tabulate rightHE _ _ (fun _ => rfl)
private lemma rightHFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : rightH // P
    g.val}=(Finset.univ.filter (fun i => P (rightHT i))).card := tally rightHE rightHT
      (fun _ => rfl) P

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
private def changeBasis : Fin 29 → GroupAt :=
  ![unit !![0, 1; 1, 0] !![0, 1; 1, 0] (by decide +kernel),
    unit !![1, 1; 2, 0] !![0, 3; 1, 2] (by decide +kernel),
    unit !![1, 1; 4, 0] !![0, 4; 1, 1] (by decide +kernel),
    unit !![1, 1; 1, 0] !![0, 1; 1, 4] (by decide +kernel),
    unit !![1, 1; 3, 0] !![0, 2; 1, 3] (by decide +kernel),
    unit !![1, 0; 0, 1] !![1, 0; 0, 1] (by decide +kernel),
    unit !![1, 0; 0, 3] !![1, 0; 0, 2] (by decide +kernel),
    unit !![1, 0; 0, 2] !![1, 0; 0, 3] (by decide +kernel),
    unit !![1, 0; 0, 4] !![1, 0; 0, 4] (by decide +kernel),
    unit !![0, 1; 1, 4] !![1, 1; 1, 0] (by decide +kernel),
    unit !![1, 0; 2, 3] !![1, 0; 1, 2] (by decide +kernel),
    unit !![1, 0; 4, 1] !![1, 0; 1, 1] (by decide +kernel),
    unit !![1, 0; 1, 4] !![1, 0; 1, 4] (by decide +kernel),
    unit !![1, 0; 3, 2] !![1, 0; 1, 3] (by decide +kernel),
    unit !![0, 1; 1, 3] !![2, 1; 1, 0] (by decide +kernel),
    unit !![1, 0; 2, 1] !![1, 0; 3, 1] (by decide +kernel),
    unit !![1, 0; 4, 2] !![1, 0; 3, 3] (by decide +kernel),
    unit !![1, 0; 1, 3] !![1, 0; 3, 2] (by decide +kernel),
    unit !![1, 0; 3, 4] !![1, 0; 3, 4] (by decide +kernel),
    unit !![0, 1; 1, 1] !![4, 1; 1, 0] (by decide +kernel),
    unit !![1, 0; 3, 3] !![1, 0; 4, 2] (by decide +kernel),
    unit !![1, 0; 1, 1] !![1, 0; 4, 1] (by decide +kernel),
    unit !![1, 0; 2, 2] !![1, 0; 4, 3] (by decide +kernel),
    unit !![1, 0; 4, 4] !![1, 0; 4, 4] (by decide +kernel),
    unit !![0, 1; 1, 2] !![3, 1; 1, 0] (by decide +kernel),
    unit !![1, 0; 3, 1] !![1, 0; 2, 1] (by decide +kernel),
    unit !![1, 0; 1, 2] !![1, 0; 2, 3] (by decide +kernel),
    unit !![1, 0; 2, 4] !![1, 0; 2, 4] (by decide +kernel),
    unit !![1, 0; 4, 3] !![1, 0; 2, 2] (by decide +kernel)]
private def chosen : Fin 20 → Fin 20 → Fin 29 :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 5, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 8],
    ![0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0],
    ![0, 9, 0, 0, 10, 11, 0, 0, 0, 0, 12, 0, 13, 0, 0, 0, 0, 0, 0, 0],
    ![0, 14, 0, 0, 15, 16, 0, 0, 0, 0, 17, 0, 18, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 7, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 6],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 1, 0, 2, 4, 0],
    ![0, 0, 0, 14, 0, 0, 0, 0, 18, 17, 0, 15, 0, 0, 0, 0, 16, 0, 0, 0],
    ![0, 0, 0, 19, 0, 0, 0, 0, 20, 21, 0, 22, 0, 0, 0, 0, 23, 0, 0, 0],
    ![0, 0, 0, 24, 0, 0, 0, 0, 25, 26, 0, 27, 0, 0, 0, 0, 28, 0, 0, 0],
    ![0, 24, 0, 0, 27, 28, 0, 0, 0, 0, 26, 0, 25, 0, 0, 0, 0, 0, 0, 0],
    ![0, 19, 0, 0, 22, 23, 0, 0, 0, 0, 21, 0, 20, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 6, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 7],
    ![0, 0, 0, 0, 0, 0, 0, 24, 0, 0, 0, 0, 0, 0, 26, 27, 0, 28, 25, 0],
    ![0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 12, 10, 0, 11, 13, 0],
    ![0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 17, 15, 0, 16, 18, 0],
    ![0, 0, 0, 9, 0, 0, 0, 0, 13, 12, 0, 10, 0, 0, 0, 0, 11, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 19, 0, 0, 0, 0, 0, 0, 21, 22, 0, 23, 20, 0],
    ![0, 0, 8, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 5]]
private lemma conjugators (g h : GroupAt) (hg : g ∈ leftH) (hh : h ∈ rightH) (s : sig g = sig h) :
    IsConj g h := by
  change g∈(leftH:Set GroupAt) at hg; change h∈(rightH:Set GroupAt) at hh
  rw [leftHSet] at hg; rw [rightHSet] at hh; obtain ⟨i,rfl⟩ := hg; obtain ⟨j,rfl⟩ := hh
  have rule := (by decide +kernel : ∀ i j,sig (leftHT i)=sig (rightHT j) →
    changeBasis (chosen i j)*leftHT i=rightHT j*changeBasis (chosen i j)) i j s
  exact isConj_iff.mpr ⟨_,by rw [rule,mul_inv_cancel_right]⟩
private def sigs : Fin 5→F×F×ℕ := ![(1,2,1),(1,2,2),(2,2,0),(3,1,0),(4,0,1)]
/-- Multiplicities of all element signatures, as opposed to a sample of primes. -/
public def sameHistogram := ∀ i : Fin 5,
    Nat.card {g : leftH // sig g.val=sigs i}=(![4,1,5,5,5] : Fin 5→ℕ) i ∧
    Nat.card {g : rightH // sig g.val=sigs i}=(![4,1,5,5,5] : Fin 5→ℕ) i
private lemma hist : sameHistogram := by
  intro i; rw [leftHFreq (fun g => sig g=sigs i),rightHFreq (fun g => sig g=sigs i)]
  fin_cases i <;> decide +kernel
/-- The nonzero-vector orbit decompositions in the two bases. -/
public def Orbits := (orbit leftH (![0, 1] : Vec)).ncard = 20 ∧
  (orbit leftH (![1, 0] : Vec)).ncard = 2 ∧ (orbit leftH (![2, 0] : Vec)).ncard = 2 ∧
  (orbit rightH (![0, 1] : Vec)).ncard = 10 ∧ (orbit rightH (![0, 2] : Vec)).ncard = 10 ∧
  (orbit rightH (![1, 0] : Vec)).ncard = 4 ∧
  (∀ v : Vec,v≠0 ↔ v∈orbit leftH ![0,1] ∨ v∈orbit leftH ![1,0] ∨ v∈orbit leftH ![2,0]) ∧
  (∀ v : Vec,v≠0 ↔ v∈orbit rightH ![0,1] ∨ v∈orbit rightH ![0,2] ∨ v∈orbit rightH ![1,0])
private lemma orbits : Orbits := by
  unfold Orbits; simp only [leftHPts,rightHPts,Set.ncard_coe_finset,Finset.mem_coe]; decide +kernel
/-- The pair of rational curves in general Weierstrass form. -/
@[expose] public def E (R : Type*) [CommRing R] (b : Bool) : WeierstrassCurve R :=
  if b then ⟨1,0,1,-1,-2⟩ else ⟨1,0,1,-76,298⟩
private def rhs {p : ℕ} (b : Bool) (x : ZMod p) := if b then x^3-x-2 else x^3-76*x+298
private def psi {p : ℕ} (b : Bool) (x : ZMod p) :=
  let W := E (ZMod p) b; let c := W.b₄; let d := W.b₆; let e := W.b₈
  let v := 4*x^3+x^2+2*c*x+d; let u := 3*x^4+x^3+3*c*x^2+3*d*x+e
  let w := 2*x^6+x^5+5*c*x^4+10*d*x^3+10*e*x^2+(e-c*d)*x+c*e-d^2
  w*v^2-u^3
private lemma divPoly {p : ℕ} (b : Bool) (x : ZMod p) : ((E (ZMod p) b).preΨ' 5).eval x=psi b
    x := by
  rw [show 5=2*(0+2)+1 by rfl,WeierstrassCurve.preΨ'_odd]
  cases b <;> simp [psi,E,WeierstrassCurve.Ψ₃,WeierstrassCurve.preΨ₄,WeierstrassCurve.Ψ₂Sq,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,
    WeierstrassCurve.preΨ'_one,WeierstrassCurve.preΨ'_two,WeierstrassCurve.preΨ'_three,
    WeierstrassCurve.preΨ'_four,Polynomial.eval_ofNat] <;> ring
/-- Trace and number of rational five-torsion points at a prime p=n+1 of good reduction. -/
public def counts (b : Bool) (n : ℕ) : ℤ×ℤ :=
  ((n+1:ℕ)-∑ x : ZMod (n+1),(fiber (x+1) (rhs b x):ℤ),
   1+∑ x : ZMod (n+1),if psi b x=0 then (fiber (x+1) (rhs b x):ℤ) else 0)
private def fastCounts (b : Bool) (n : ℕ) : ℤ×ℤ :=
  ((n+1:ℕ)-∑ x : ZMod (n+1),ffast (x+1) (rhs b x),
   1+∑ x : ZMod (n+1),if psi b x=0 then ffast (x+1) (rhs b x) else 0)
private lemma countsEq (b : Bool) (n : ℕ) [Fact (n + 1).Prime] (h : n + 1 ≠ 2) : counts b
    n=fastCounts b n := by
  unfold counts fastCounts; simp_rw [fiberEq h]
/-- The exact Frobenius signature. Five fixed points mean a one-dimensional fixed space. -/
public def observed (p : ℕ) (v : ℤ × ℤ) : F×F×ℕ :=
    (p, v.1, if v.2 = 25 then 2 else if v.2 = 5 then 1
    else 0)
/-- The sample of good primes through 251, indexed by p−1. -/
public def good := (List.range 251).filter (fun n => decide ((n+1).Prime ∧ n+1≠2 ∧ n+1≠5))
private abbrev Sample := ℕ × ℤ × ℤ × ℤ × ℤ
private def part0 : List Sample :=
  [(3, 1, 1, 1, 1),
    (7, 2, 1, 2, 1),
    (11, -3, 5, -3, 5),
    (13, -4, 1, -4, 1)]
private def part4 : List Sample :=
  [(17, -3, 1, -3, 1),
    (19, 5, 5, 5, 5),
    (23, 6, 1, 6, 1),
    (29, 0, 5, 0, 5)]
private def part8 : List Sample :=
  [(31, 2, 5, 2, 5),
    (37, 2, 1, 2, 1),
    (41, -3, 5, -3, 5),
    (43, -4, 1, -4, 1)]
private def part12 : List Sample :=
  [(47, 12, 1, 12, 1),
    (53, 6, 1, 6, 1),
    (59, 0, 5, 0, 5),
    (61, 2, 5, 2, 5)]
private def part16 : List Sample :=
  [(67, -13, 1, -13, 1),
    (71, 12, 5, 12, 5),
    (73, 11, 1, 11, 1),
    (79, -10, 5, -10, 5)]
private def part20 : List Sample :=
  [(83, -9, 1, -9, 1),
    (89, 15, 5, 15, 5),
    (97, 2, 1, 2, 1),
    (101, -18, 5, -18, 5)]
private def part24 : List Sample :=
  [(103, -4, 1, -4, 1),
    (107, -3, 1, -3, 1),
    (109, -10, 5, -10, 5),
    (113, -9, 1, -9, 1)]
private def part28 : List Sample :=
  [(127, 2, 1, 2, 1),
    (131, 12, 5, 12, 5),
    (137, -3, 1, -3, 1),
    (139, 5, 5, 5, 5)]
private def part32 : List Sample :=
  [(149, 0, 5, 0, 5),
    (151, 2, 5, 2, 25),
    (157, 2, 1, 2, 1),
    (163, 11, 1, 11, 1)]
private def part36 : List Sample :=
  [(167, 12, 1, 12, 1),
    (173, -24, 1, -24, 1),
    (179, -15, 5, -15, 5),
    (181, 2, 5, 2, 5)]
private def part40 : List Sample :=
  [(191, -18, 5, -18, 5),
    (193, -19, 1, -19, 1),
    (197, -18, 1, -18, 1),
    (199, 20, 5, 20, 5)]
private def part44 : List Sample :=
  [(211, -13, 25, -13, 5),
    (223, -4, 1, -4, 1),
    (227, 12, 1, 12, 1),
    (229, 20, 5, 20, 5)]
private def part48 : List Sample :=
  [(233, 6, 1, 6, 1),
    (239, 0, 5, 0, 5),
    (241, 17, 5, 17, 25),
    (251, 27, 5, 27, 25)]
private def parts : List (List Sample) := [part0, part4, part8, part12, part16, part20,
    part24, part28, part32, part36, part40, part44, part48]
private def data := parts.flatten
private def readout (b : Bool) (u : Sample) : ℤ×ℤ := if b then (u.2.2.2.1,u.2.2.2.2) else
    (u.2.1,u.2.2.1)
private lemma ps : good=data.map (fun u => u.1-1) := by decide +kernel
private lemma batch0 : ∀ z∈part0,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch4 : ∀ z∈part4,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch8 : ∀ z∈part8,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part8,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch12 : ∀ z∈part12,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part12,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch16 : ∀ z∈part16,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part16,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch20 : ∀ z∈part20,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part20,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch24 : ∀ z∈part24,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part24,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch28 : ∀ z∈part28,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part28,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch32 : ∀ z∈part32,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part32,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch36 : ∀ z∈part36,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part36,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch40 : ∀ z∈part40,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part40,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch44 : ∀ z∈part44,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part44,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma batch48 : ∀ z∈part48,∀ b,fastCounts b (z.1-1)=readout b z := by
  intro z h; simp only [part48,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> decide +kernel
private lemma evaluates (z : Sample)
    (h : z ∈ data) (b : Bool) : counts b (z.1 - 1) = readout b z := by
  have prop : ∀ z∈data,(z.1-1+1).Prime ∧ z.1-1+1≠2 := by unfold data; decide +kernel
  have hp : Fact (z.1-1+1).Prime := ⟨(prop _ h).1⟩; rw [countsEq _ _ (prop _ h).2]
  obtain ⟨part,mem,hit⟩ := List.mem_flatten.mp h
  simp only [parts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact batch0 z hit b
  · exact batch4 z hit b
  · exact batch8 z hit b
  · exact batch12 z hit b
  · exact batch16 z hit b
  · exact batch20 z hit b
  · exact batch24 z hit b
  · exact batch28 z hit b
  · exact batch32 z hit b
  · exact batch36 z hit b
  · exact batch40 z hit b
  · exact batch44 z hit b
  · exact batch48 z hit b
private def actual (b : Bool) (n : ℕ) := observed (n+1) (counts b n)
private lemma listEq (b : Bool) : good.map (actual b)=data.map (fun z => observed z.1
    (readout b z)) := by
  rw [ps,List.map_map]; apply List.map_congr_left; intro z hz
  have pos := (by decide +kernel : data.all (fun z => decide (0<z.1))=true)
  have hz' := of_decide_eq_true (List.all_eq_true.mp pos z hz)
  change observed (z.1-1+1) (counts b (z.1-1))=_; rw [evaluates z hz,show z.1-1+1=z.1 by omega]
/-- Observed prime multiplicities, in order of determinant and fixed-space dimension. -/
public def Frequency := ∀ j : Fin 5,(good.map (actual false)).count (sigs j)=(![12,1,13,14,
    12] : Fin 5→ℕ) j ∧ (good.map (actual true)).count (sigs j)=(![10,3,13,14,12] : Fin 5→ℕ) j
private lemma freq : Frequency := by intro j; rw [listEq,listEq]; fin_cases j <;> decide +kernel
private lemma differences : (good.filter (fun n => decide (actual false n≠actual true
    n))).map (·+1)=[151,211,241,251] := by
  rw [ps,List.filter_map,List.map_map]
  have pr (z : Sample) (hz : z∈data) (b : Bool) : actual b (z.1-1)=observed (z.1-1+1)
    (readout b z) := by rw [actual,evaluates _ hz]
  have eq : data.filter (fun z => decide (actual false (z.1-1)≠actual true
    (z.1-1)))=data.filter (fun z => decide (observed (z.1-1+1) (readout false z)≠observed
      (z.1-1+1) (readout true z))) := by
    apply List.filter_congr; intro z hz; rw [pr z hz,pr z hz]
  simp only [Function.comp_def]; rw [eq]; decide +kernel

private lemma fixed (g : GroupAt) : (sig g).2.2=2 ↔ g=1 := by
  unfold sig; dsimp only; split_ifs <;> simp_all
private lemma classified (s : Bool) (g : GroupAt) (h : g ∈ (if s then rightH else leftH)) : sig
    g∈Set.range sigs := by
  cases s
  · change g∈(leftH:Set GroupAt) at h; rw [leftHSet] at h; obtain ⟨i,rfl⟩ := h
    exact (by decide +kernel : ∀ i,∃ j,sigs j=sig (leftHT i)) i
  · change g∈(rightH:Set GroupAt) at h; rw [rightHSet] at h; obtain ⟨i,rfl⟩ := h
    exact (by decide +kernel : ∀ i,∃ j,sigs j=sig (rightHT i)) i
private lemma different (g h : GroupAt) (gH : g ∈ leftH) (hH : h ∈ rightH)
    (det : g.val.det = h.val.det) : ¬IsConj g h ↔ sig g ≠ sig h := by
  refine ⟨fun n eq => n (conjugators g h gH hH eq),?_⟩; intro ns rel
  obtain ⟨i,gi⟩ := classified false g gH; obtain ⟨j,hj⟩ := classified true h hH
  have d : (sigs i).1=(sigs j).1 := by rw [gi,hj]; exact det
  have id : g=1 ↔ h=1 := by obtain ⟨u,eq⟩ := isConj_iff.mp rel; rw [←eq]; simp
  have e : (sigs i).2.2=2 ↔ (sigs j).2.2=2 := by rw [gi,hj,fixed,fixed]; exact id
  have eq := (by decide +kernel : ∀ i j,(sigs i).1=(sigs j).1 → ((sigs i).2.2=2 ↔
    (sigs j).2.2=2) → sigs i=sigs j) i j d e
  exact ns (gi.symm.trans (eq.trans hj))
/-- Ordinary good-reduction Frobenius comparison for the two chosen torsion bases. -/
public def Comparison (r : Bool → GG →* GroupAt) (fr : ℕ → GG) := ∀ b n, n ∈ good → sig (r b (fr
    (n+1)))=actual b n
private lemma firstDiff (r : Bool → GG →* GroupAt) (fr : ℕ → GG) (im : ∀ b, (r b).range = if b then
    rightH else leftH)
    (c : Comparison r fr) (p : ℕ) (hp : p.Prime) (goodp : p ≠ 2 ∧ p ≠ 5) (small : p ≤ 251) :
    ¬IsConj (r false (fr p)) (r true (fr p)) ↔ p∈([151,211,241,251]:List ℕ) := by
  let n := p-1; have v : n+1=p := by dsimp [n]; have := hp.pos; omega
  have m : n∈good := by
    simp only [good,List.mem_filter,List.mem_range,decide_eq_true_eq]
    exact ⟨by omega,v ▸ ⟨hp,goodp⟩⟩
  have mm (b : Bool) : r b (fr p)∈(if b then rightH else leftH) := im b ▸ (show r b
    (fr p)∈(r b).range from ⟨_,rfl⟩)
  have f (b : Bool) : sig (r b (fr p))=actual b n := by rw [←v]; exact c b n m
  have dt := congrArg Prod.fst (f false); have dt' := congrArg Prod.fst (f true)
  rw [different _ _ (mm false) (mm true) (dt.trans dt'.symm),f,f,←differences,List.mem_map]
  constructor
  · intro h; exact ⟨n,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,v⟩
  · rintro ⟨u,k,up⟩; have un : u=n := by omega
    subst u
    exact of_decide_eq_true (List.mem_filter.mp k).2
private lemma examples : counts false 150=(2,5) ∧ counts true 150=(2,25) ∧
    counts false 210=(-13,25) ∧ counts true 210=(-13,5) :=
  ⟨evaluates (151,2,5,2,25) (by decide +kernel) false,evaluates (151,2,5,2,25)
    (by decide +kernel) true,
    evaluates (211,-13,25,-13,5) (by decide +kernel) false,evaluates (211,-13,25,-13,5)
      (by decide +kernel) true⟩
end FiftyIsogeny
open FiftyIsogeny

/-- **The first different mod-five Frobenius classes in a conductor-fifty isogeny pair.**
For A: y²+xy+y=x³−76x+298 and B: y²+xy+y=x³−x−2, the mod-five images in suitable bases
are 5B.1.4 and 5B.1.3. Both have order 20 and index 24. Each contains
$\begin{pmatrix}1&1\\0&1\end{pmatrix}$; the other generator is
$\begin{pmatrix}4&0\\0&3\end{pmatrix}$ for A and $\begin{pmatrix}3&0\\0&4\end{pmatrix}$ for B.
They have the same ambient conjugacy classes with the same multiplicities, but their nonzero
point orbit lengths are 2,2,20 and 4,10,10. Thus no single change of basis conjugates the groups.

Among good primes through 251, precisely 151,211,241,251 have different Frobenius classes.
At 151 both curves have 150 points but have 5 and 25 rational five-torsion points, respectively;
at 211 both have 225 points and the counts are 25 and 5. For signatures (determinant, trace,
fixed dimension) in the order (1,2,1),(1,2,2),(2,2,0),(3,1,0),(4,0,1), the group counts
are 4,1,5,5,5 in each image. On the 52 primes the respective counts are 12,1,13,14,12 and
10,3,13,14,12. These frequencies are finite counts, not prime densities.

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, [Lemma 3.6, pp. 7–8](https://arxiv.org/pdf/1504.07618#page=8),
[Definition 3.25, p. 15](https://arxiv.org/pdf/1504.07618#page=15) and
[Table 3, p. 37](https://arxiv.org/pdf/1504.07618#page=37). The image identifications and
good-reduction comparison are inputs; the individual prime signatures are computed. -/
public theorem the_first_different_mod_five_frobenius_classes_in_a_conductor_fifty_isogeny_pair
    (r : Bool → GG →* GroupAt) (fr : ℕ → GG) (c : Comparison r fr)
    (basis : ∀ b, torsionPts (E ℚ b) 5 ≃ₗ[F] Vec)
    (_coord : ∀ b σ v, basis b (galLinearMap (E ℚ b) 5 σ v) = (r b σ).val.mulVec (basis b v))
    (im : ∀ b, (r b).range = if b then rightH else leftH) :
    Nat.card (r false).range=20 ∧ Nat.card (r true).range=20 ∧ (r false).range.index=24 ∧
    (r true).range.index=24 ∧ sameHistogram ∧ Orbits ∧ Frequency ∧
    (∀ p : ℕ,p.Prime → p≠2 ∧ p≠5 → p≤251 → (¬IsConj (r false (fr p)) (r true
      (fr p)) ↔ p∈([151,211,241,251]:List ℕ))) ∧
    counts false 150=(2,5) ∧ counts true 150=(2,25) ∧ counts false 210=(-13,25) ∧
      counts true 210=(-13,5) := by
  rw [im false,im true]
  exact ⟨leftHSize,rightHSize,leftHIndex,rightHIndex,hist,orbits,freq,firstDiff r fr im c,examples⟩
end MetaMathlibExt
