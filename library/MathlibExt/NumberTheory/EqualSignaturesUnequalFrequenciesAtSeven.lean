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
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TetrahedralSeven
open Matrix
open MulAction (orbit)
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
private def tetraG0 : GroupAt := unit !![4, 0; 5, 2] !![2, 0; 2, 4] (by decide +kernel)
private def tetraG1 : GroupAt := unit !![5, 2; 1, 2] !![2, 5; 6, 5] (by decide +kernel)
private def tetraG2 : GroupAt := unit !![3, 0; 0, 3] !![5, 0; 0, 5] (by decide +kernel)
private def tetraGs : Fin 3→GroupAt := ![tetraG0, tetraG1, tetraG2]
/-- The classified group over the field of discriminant minus seven. -/
public def tetra := grp tetraGs
private def tetraW : Fin 72 → List (Fin 3) :=
  ![[],
    [0],
    [1],
    [2],
    [0, 0],
    [0, 1],
    [0, 2],
    [1, 0],
    [1, 1],
    [1, 2],
    [2, 2],
    [0, 0, 1],
    [0, 0, 2],
    [0, 1, 0],
    [0, 1, 1],
    [0, 1, 2],
    [0, 2, 2],
    [1, 0, 0],
    [1, 0, 1],
    [1, 0, 2],
    [1, 1, 1],
    [1, 1, 2],
    [1, 2, 2],
    [0, 0, 1, 0],
    [0, 0, 1, 1],
    [0, 0, 1, 2],
    [0, 0, 2, 2],
    [0, 1, 0, 0],
    [0, 1, 0, 1],
    [0, 1, 0, 2],
    [0, 1, 1, 1],
    [0, 1, 1, 2],
    [0, 1, 2, 2],
    [1, 0, 0, 2],
    [1, 0, 1, 0],
    [1, 0, 1, 1],
    [1, 0, 1, 2],
    [1, 0, 2, 2],
    [1, 1, 1, 2],
    [1, 1, 2, 2],
    [0, 0, 1, 0, 0],
    [0, 0, 1, 0, 1],
    [0, 0, 1, 0, 2],
    [0, 0, 1, 1, 2],
    [0, 0, 1, 2, 2],
    [0, 1, 0, 0, 2],
    [0, 1, 0, 1, 1],
    [0, 1, 0, 1, 2],
    [0, 1, 0, 2, 2],
    [0, 1, 1, 1, 2],
    [0, 1, 1, 2, 2],
    [1, 0, 0, 2, 2],
    [1, 0, 1, 0, 0],
    [1, 0, 1, 0, 2],
    [1, 0, 1, 1, 2],
    [1, 0, 1, 2, 2],
    [1, 1, 1, 2, 2],
    [0, 0, 1, 0, 0, 2],
    [0, 0, 1, 0, 1, 2],
    [0, 0, 1, 0, 2, 2],
    [0, 0, 1, 1, 2, 2],
    [0, 1, 0, 0, 2, 2],
    [0, 1, 0, 1, 1, 2],
    [0, 1, 0, 1, 2, 2],
    [0, 1, 1, 1, 2, 2],
    [1, 0, 1, 0, 0, 2],
    [1, 0, 1, 0, 2, 2],
    [1, 0, 1, 1, 2, 2],
    [0, 0, 1, 0, 0, 2, 2],
    [0, 0, 1, 0, 1, 2, 2],
    [0, 1, 0, 1, 1, 2, 2],
    [1, 0, 1, 0, 0, 2, 2]]
private def tetraT (i : Fin 72) := word tetraGs (tetraW i)
private def tetraStep : Fin 72 → Fin 3→Fin 72 :=
  ![![1, 2, 3],
    ![4, 5, 6],
    ![7, 8, 9],
    ![6, 9, 10],
    ![0, 11, 12],
    ![13, 14, 15],
    ![12, 15, 16],
    ![17, 18, 19],
    ![14, 20, 21],
    ![19, 21, 22],
    ![16, 22, 8],
    ![23, 24, 25],
    ![3, 25, 26],
    ![27, 28, 29],
    ![24, 30, 31],
    ![29, 31, 32],
    ![26, 32, 14],
    ![2, 13, 33],
    ![34, 35, 36],
    ![33, 36, 37],
    ![35, 0, 38],
    ![31, 38, 39],
    ![37, 39, 20],
    ![40, 41, 42],
    ![8, 34, 43],
    ![42, 43, 44],
    ![10, 44, 24],
    ![5, 23, 45],
    ![20, 46, 47],
    ![45, 47, 48],
    ![46, 1, 49],
    ![43, 49, 50],
    ![48, 50, 30],
    ![9, 29, 51],
    ![52, 4, 53],
    ![28, 40, 54],
    ![53, 54, 55],
    ![51, 55, 35],
    ![54, 3, 56],
    ![50, 56, 0],
    ![11, 7, 57],
    ![30, 52, 58],
    ![57, 58, 59],
    ![21, 53, 60],
    ![59, 60, 34],
    ![15, 42, 61],
    ![41, 17, 62],
    ![38, 62, 63],
    ![61, 63, 46],
    ![62, 6, 64],
    ![60, 64, 1],
    ![22, 48, 28],
    ![18, 27, 65],
    ![65, 12, 66],
    ![47, 57, 67],
    ![66, 67, 40],
    ![67, 10, 2],
    ![25, 19, 68],
    ![49, 65, 69],
    ![68, 69, 52],
    ![39, 66, 4],
    ![32, 59, 41],
    ![58, 33, 70],
    ![56, 70, 17],
    ![70, 16, 5],
    ![36, 45, 71],
    ![71, 26, 11],
    ![63, 68, 7],
    ![44, 37, 18],
    ![64, 71, 27],
    ![69, 51, 13],
    ![55, 61, 23]]
private lemma tetraSet : (tetra:Set GroupAt)=Set.range tetraT :=
  enumerate tetraGs tetraT tetraW tetraStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma tetraInj : Function.Injective tetraT := by decide +kernel
private noncomputable def tetraE := enumEquiv tetra tetraT tetraSet tetraInj
private lemma tetraSize : Nat.card tetra=72 := (Nat.card_congr tetraE.symm).trans (Nat.card_fin _)
private lemma tetraIndex : tetra.index=28 := by
  have h := tetra.index_mul_card; rw [tetraSize,ambient] at h
  exact Nat.eq_of_mul_eq_mul_right (by decide) h
private def triG0 : GroupAt := unit !![2, 0; 0, 4] !![4, 0; 0, 2] (by decide +kernel)
private def triG1 : GroupAt := unit !![0, 1; 6, 0] !![0, 6; 1, 0] (by decide +kernel)
private def triG2 : GroupAt := unit !![3, 0; 0, 3] !![5, 0; 0, 5] (by decide +kernel)
private def triGs : Fin 3→GroupAt := ![triG0, triG1, triG2]
/-- The comparison group over the field of seven elements. -/
public def tri := grp triGs
private def triW : Fin 36 → List (Fin 3) :=
  ![[],
    [0],
    [1],
    [2],
    [0, 0],
    [0, 1],
    [0, 2],
    [1, 0],
    [1, 1],
    [1, 2],
    [2, 2],
    [0, 0, 2],
    [0, 1, 1],
    [0, 1, 2],
    [0, 2, 2],
    [1, 0, 1],
    [1, 0, 2],
    [1, 1, 1],
    [1, 1, 2],
    [1, 2, 2],
    [0, 0, 2, 2],
    [0, 1, 1, 1],
    [0, 1, 1, 2],
    [0, 1, 2, 2],
    [1, 0, 1, 1],
    [1, 0, 1, 2],
    [1, 0, 2, 2],
    [1, 1, 1, 2],
    [1, 1, 2, 2],
    [0, 1, 1, 1, 2],
    [0, 1, 1, 2, 2],
    [1, 0, 1, 1, 2],
    [1, 0, 1, 2, 2],
    [1, 1, 1, 2, 2],
    [0, 1, 1, 1, 2, 2],
    [1, 0, 1, 1, 2, 2]]
private def triT (i : Fin 36) := word triGs (triW i)
private def triStep : Fin 36 → Fin 3→Fin 36 :=
  ![![1, 2, 3],
    ![4, 5, 6],
    ![7, 8, 9],
    ![6, 9, 10],
    ![0, 7, 11],
    ![2, 12, 13],
    ![11, 13, 14],
    ![5, 15, 16],
    ![12, 17, 18],
    ![16, 18, 19],
    ![14, 19, 8],
    ![3, 16, 20],
    ![15, 21, 22],
    ![9, 22, 23],
    ![20, 23, 12],
    ![8, 24, 25],
    ![13, 25, 26],
    ![24, 0, 27],
    ![22, 27, 28],
    ![26, 28, 17],
    ![10, 26, 15],
    ![17, 1, 29],
    ![25, 29, 30],
    ![19, 30, 21],
    ![21, 4, 31],
    ![18, 31, 32],
    ![23, 32, 24],
    ![31, 3, 33],
    ![30, 33, 0],
    ![27, 6, 34],
    ![32, 34, 1],
    ![29, 11, 35],
    ![28, 35, 4],
    ![35, 10, 2],
    ![33, 14, 5],
    ![34, 20, 7]]
private lemma triSet : (tri:Set GroupAt)=Set.range triT :=
  enumerate triGs triT triW triStep (by decide +kernel) (fun _ => rfl) (by decide +kernel)
private lemma triInj : Function.Injective triT := by decide +kernel
private noncomputable def triE := enumEquiv tri triT triSet triInj
private lemma triSize : Nat.card tri=36 := (Nat.card_congr triE.symm).trans (Nat.card_fin _)
private lemma triIndex : tri.index=56 := by
  have h := tri.index_mul_card; rw [triSize,ambient] at h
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
private lemma tetraPts (v : Vec) : orbit tetra v=(Finset.univ.image (fun i =>
    (tetraT i).val.mulVec v):Set Vec) := tabulate tetraE _ _ (fun _ => rfl)
private lemma tetraLines (l : Option F) : lines tetra l=(Finset.univ.image (fun i => line
    (tetraT i) l):Set (Option F)) := tabulate tetraE _ _ (fun _ => rfl)
private lemma tetraSig : Set.range (fun g : tetra => sig g.val)=(Finset.univ.image
    (fun i => sig (tetraT i)):Set (F×F×ℕ)) := tabulate tetraE _ _ (fun _ => rfl)
private lemma tetraFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : tetra // P
    g.val}=(Finset.univ.filter (fun i => P (tetraT i))).card := tally tetraE tetraT (fun _ => rfl) P
private lemma triPts (v : Vec) : orbit tri v=(Finset.univ.image (fun i =>
    (triT i).val.mulVec v):Set Vec) := tabulate triE _ _ (fun _ => rfl)
private lemma triLines (l : Option F) : lines tri l=(Finset.univ.image (fun i => line
    (triT i) l):Set (Option F)) := tabulate triE _ _ (fun _ => rfl)
private lemma triSig : Set.range (fun g : tri => sig g.val)=(Finset.univ.image (fun i => sig
    (triT i)):Set (F×F×ℕ)) := tabulate triE _ _ (fun _ => rfl)
private lemma triFreq (P : GroupAt → Prop) [DecidablePred P] : Nat.card {g : tri // P
    g.val}=(Finset.univ.filter (fun i => P (triT i))).card := tally triE triT (fun _ => rfl) P
/-- Representatives for the eight lines of the torsion plane. -/
public def repLine (i : Fin 8) : Vec := if i.val=7 then ![0,1] else ![1,i.val]
private def which (v : Vec) : Fin 8 :=
  if v 0=0 then 7 else ⟨(v 1/v 0).val,by have z := ZMod.val_lt (v 1/v 0); omega⟩
private def slopeAct (M : Mat) (i : Fin 8) := which (M.mulVec (repLine i))
private lemma normRep (v : Vec) (h : v ≠ 0) : ∃ c : F, c ≠ 0 ∧ v = c • repLine (which v) :=
  (by decide +kernel : ∀ x : Vec,x≠0 → ∃ c : F,c≠0 ∧ x=c • repLine (which x)) v h
private lemma scale (c : F) (h : c ≠ 0) (v : Vec) : which (c • v) = which v :=
  (by decide +kernel : ∀ a : F,a≠0 → ∀ v : Vec,which (a • v)=which v) c h v
private lemma nonzero (M : GroupAt) {v : Vec} (h : v ≠ 0) : M.val.mulVec v ≠ 0 := by
  intro z; apply h; have e := congrArg ((M⁻¹).val.mulVec) z
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,Matrix.one_mulVec,Matrix.mulVec_zero] using e
private lemma comp (A B : GroupAt) (i : Fin 8) : slopeAct (A*B).val i=slopeAct A.val
    (slopeAct B.val i) := by
  have nz : repLine i≠0 := (by decide +kernel : ∀ j : Fin 8,repLine j≠0) i
  obtain ⟨c,nc,hc⟩ := normRep _ (nonzero B nz)
  change which ((A.val*B.val).mulVec (repLine i))=_
  rw [←Matrix.mulVec_mulVec,hc,Matrix.mulVec_smul,scale c nc]
  rfl
private lemma idLine (i : Fin 8) : slopeAct (1:Mat) i=i := (by decide +kernel : ∀ j : Fin 8,slopeAct
    (1:Mat) j=j) i
/-- The permutation of the eight one-dimensional subspaces induced by a matrix. -/
public def perm : GroupAt →* Equiv.Perm (Fin 8) where
  toFun A := {toFun := slopeAct A.val, invFun := slopeAct (A⁻¹).val,
              left_inv := fun i => by rw [←comp,inv_mul_cancel]; exact idLine i,
              right_inv := fun i => by rw [←comp,mul_inv_cancel]; exact idLine i}
  map_one' := Equiv.ext idLine
  map_mul' A B := Equiv.ext (comp A B)
private def tetraRep : Fin 12 → Fin 72 := ![0, 1, 2, 4, 5, 7, 11, 13, 17, 18, 23, 27]
private def tetraBig (i : Fin 12) := perm (tetraT (tetraRep i))
private def tetraAct : Fin 12 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![2, 0, 1, 3],
    ![2, 3, 0, 1],
    ![1, 2, 0, 3],
    ![1, 3, 2, 0],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![2, 1, 3, 0],
    ![3, 0, 2, 1],
    ![3, 1, 0, 2],
    ![1, 0, 3, 2],
    ![3, 2, 1, 0]]
private def tetraInv : Fin 12 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![1, 2, 0, 3],
    ![2, 3, 0, 1],
    ![2, 0, 1, 3],
    ![3, 0, 2, 1],
    ![0, 3, 1, 2],
    ![0, 2, 3, 1],
    ![3, 1, 0, 2],
    ![1, 3, 2, 0],
    ![2, 1, 3, 0],
    ![1, 0, 3, 2],
    ![3, 2, 1, 0]]
private def tetraSmall (j : Fin 12) : Equiv.Perm (Fin 4) where
  toFun := tetraAct j
  invFun := tetraInv j
  left_inv := (by decide +kernel : ∀ j i,tetraInv j (tetraAct j i)=i) j
  right_inv := (by decide +kernel : ∀ j i,tetraAct j (tetraInv j i)=i) j
private def tetraProd : Fin 12 → Fin 12→Fin 12 :=
  ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    ![1, 3, 4, 0, 6, 7, 2, 10, 11, 8, 5, 9],
    ![2, 5, 0, 8, 9, 1, 7, 6, 3, 4, 11, 10],
    ![3, 0, 6, 1, 2, 10, 4, 5, 9, 11, 7, 8],
    ![4, 7, 1, 11, 8, 3, 10, 2, 0, 6, 9, 5],
    ![5, 8, 9, 2, 7, 6, 0, 11, 10, 3, 1, 4],
    ![6, 10, 3, 9, 11, 0, 5, 4, 1, 2, 8, 7],
    ![7, 11, 8, 4, 10, 2, 1, 9, 5, 0, 3, 6],
    ![8, 2, 7, 5, 0, 11, 9, 1, 4, 10, 6, 3],
    ![9, 6, 5, 10, 3, 8, 11, 0, 2, 7, 4, 1],
    ![10, 9, 11, 6, 5, 4, 3, 8, 7, 1, 0, 2],
    ![11, 4, 10, 7, 1, 9, 8, 3, 6, 5, 2, 0]]
private lemma tetraBigMem (i : Fin 12) : tetraBig i∈tetra.map perm := by
  refine ⟨tetraT (tetraRep i),?_,rfl⟩; rw [tetraSet]; exact ⟨_,rfl⟩
private noncomputable def tetraEB : Fin 12 ≃ tetra.map perm := Equiv.ofBijective (fun i =>
    ⟨tetraBig i,tetraBigMem i⟩) ⟨
  fun _ _ e => (by decide +kernel : Function.Injective tetraBig) (congrArg Subtype.val e),by
    intro v; obtain ⟨u,mem,h⟩ := v.prop; change u∈(tetra:Set GroupAt) at mem; rw [tetraSet] at mem
    obtain ⟨i,rfl⟩ := mem
    obtain ⟨j,e⟩ := (by decide +kernel : ∀ i,∃ j,tetraBig j=perm (tetraT i)) i
    exact ⟨j,Subtype.ext (e.trans h)⟩⟩
private lemma evenSmall (i : Fin 12) : tetraSmall i∈alternatingGroup (Fin 4) := by
  obtain ⟨a,b,c,d,n,k,h⟩ := (by decide +kernel : ∀ i : Fin 12,∃ a b c d : Fin 4,
    a≠b ∧ c≠d ∧ tetraSmall i=Equiv.swap a b*Equiv.swap c d) i
  change (tetraSmall i).sign=1
  rw [h,map_mul,Equiv.Perm.sign_swap n,Equiv.Perm.sign_swap k]; decide
private def tetraTarget (i : Fin 12) : alternatingGroup (Fin 4) := ⟨tetraSmall i,evenSmall i⟩
private lemma tetraBij : Function.Bijective tetraTarget := by
  have ij : Function.Injective tetraTarget := fun _ _ e => (by decide +kernel :
    Function.Injective tetraSmall) (congrArg Subtype.val e)
  have card : Fintype.card (Fin 12)=Fintype.card (alternatingGroup (Fin 4)) := by
    rw [←Nat.card_eq_fintype_card (α:=alternatingGroup (Fin 4)),nat_card_alternatingGroup,
      Nat.card_fin,Fintype.card_fin]; decide
  exact ⟨ij,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card)).mp ij⟩
private noncomputable def tetraIso : tetra.map perm ≃* alternatingGroup (Fin 4) where
  toEquiv := tetraEB.symm.trans (Equiv.ofBijective tetraTarget tetraBij)
  map_mul' x y := by
    obtain ⟨i,rfl⟩ := tetraEB.surjective x; obtain ⟨j,rfl⟩ := tetraEB.surjective y
    have e : tetraEB i*tetraEB j=tetraEB (tetraProd i j) := Subtype.ext ((by decide +kernel :
      ∀ i j,tetraBig i*tetraBig j=tetraBig (tetraProd i j)) i j)
    change tetraTarget (tetraEB.symm (tetraEB i*tetraEB j))=tetraTarget (tetraEB.symm
      (tetraEB i))*tetraTarget (tetraEB.symm (tetraEB j))
    rw [e,tetraEB.symm_apply_apply,tetraEB.symm_apply_apply,tetraEB.symm_apply_apply]
    exact (by decide +kernel : ∀ i j,tetraTarget (tetraProd i j)=tetraTarget i*tetraTarget j) i j
private def triRep : Fin 6 → Fin 36 := ![0, 1, 2, 4, 5, 7]
private def triBig (i : Fin 6) := perm (triT (triRep i))
private def triAct : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![2, 0, 1],
    ![0, 2, 1],
    ![1, 2, 0],
    ![2, 1, 0],
    ![1, 0, 2]]
private def triInv : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2],
    ![1, 2, 0],
    ![0, 2, 1],
    ![2, 0, 1],
    ![2, 1, 0],
    ![1, 0, 2]]
private def triSmall (j : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := triAct j
  invFun := triInv j
  left_inv := (by decide +kernel : ∀ j i,triInv j (triAct j i)=i) j
  right_inv := (by decide +kernel : ∀ j i,triAct j (triInv j i)=i) j
private def triProd : Fin 6 → Fin 6→Fin 6 :=
  ![![0, 1, 2, 3, 4, 5],
    ![1, 3, 4, 0, 5, 2],
    ![2, 5, 0, 4, 3, 1],
    ![3, 0, 5, 1, 2, 4],
    ![4, 2, 1, 5, 0, 3],
    ![5, 4, 3, 2, 1, 0]]
private lemma triBigMem (i : Fin 6) : triBig i∈tri.map perm := by
  refine ⟨triT (triRep i),?_,rfl⟩; rw [triSet]; exact ⟨_,rfl⟩
private noncomputable def triEB : Fin 6 ≃ tri.map perm := Equiv.ofBijective (fun i =>
    ⟨triBig i,triBigMem i⟩) ⟨
  fun _ _ e => (by decide +kernel : Function.Injective triBig) (congrArg Subtype.val e),by
    intro v; obtain ⟨u,mem,h⟩ := v.prop; change u∈(tri:Set GroupAt) at mem; rw [triSet] at mem
    obtain ⟨i,rfl⟩ := mem; obtain ⟨j,e⟩ := (by decide +kernel : ∀ i,∃ j,triBig j=perm (triT i)) i
    exact ⟨j,Subtype.ext (e.trans h)⟩⟩
private abbrev triTarget := triSmall
private lemma triBij : Function.Bijective triTarget := by
  have ij : Function.Injective triTarget := by decide +kernel
  have card : Fintype.card (Fin 6)=Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]; decide
  exact ⟨ij,(Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq card)).mp ij⟩
private noncomputable def triIso : tri.map perm ≃* Equiv.Perm (Fin 3) where
  toEquiv := triEB.symm.trans (Equiv.ofBijective triTarget triBij)
  map_mul' x y := by
    obtain ⟨i,rfl⟩ := triEB.surjective x; obtain ⟨j,rfl⟩ := triEB.surjective y
    have e : triEB i*triEB j=triEB (triProd i j) := Subtype.ext ((by decide +kernel : ∀ i j,
      triBig i*triBig j=triBig (triProd i j)) i j)
    change triTarget (triEB.symm (triEB i*triEB j))=triTarget (triEB.symm
      (triEB i))*triTarget (triEB.symm (triEB j))
    rw [e,triEB.symm_apply_apply,triEB.symm_apply_apply,triEB.symm_apply_apply]
    exact (by decide +kernel : ∀ i j,triTarget (triProd i j)=triTarget i*triTarget j) i j
/-- The set of signatures has no multiplicities. -/
public def signatures (G : Subgroup GroupAt) := Set.range (fun g : G => sig g.val)
/-- Number of trace-zero elements. -/
public noncomputable def zeros (G : Subgroup GroupAt) := Nat.card {g : G // g.val.val.trace=0}
/-- Number of scalar matrices in the group. -/
public noncomputable def scalars (G : Subgroup GroupAt) := Nat.card {g : G // g.val.val 0 1=0 ∧
    g.val.val 1 0=0 ∧ g.val.val 0 0=g.val.val 1 1}
private lemma stats : signatures tetra=signatures tri ∧ (signatures tetra).ncard=15 ∧
    zeros tetra=18 ∧ zeros tri=18 ∧ scalars tetra=6 ∧ scalars tri=6 := by
  unfold signatures zeros scalars
  rw [tetraFreq (fun g => g.val.trace=0),triFreq (fun g => g.val.trace=0),
    tetraFreq (fun g => g.val 0 1=0 ∧ g.val 1 0=0 ∧ g.val 0 0=g.val 1 1),
    triFreq (fun g => g.val 0 1=0 ∧ g.val 1 0=0 ∧ g.val 0 0=g.val 1 1)]
  simp only [tetraSig,triSig,Finset.coe_inj,Set.ncard_coe_finset]; decide +kernel
private lemma dets (b : Bool) : Set.range (fun g : (if b then tetra else tri : Subgroup
    GroupAt) => g.val.val.det)={1,2,4} := by
  cases b
  · have e := tabulate triE (fun g : tri => g.val.val.det) (fun i => (triT i).val.det)
      (fun _ => rfl)
    change Set.range (fun g : tri => g.val.val.det)=_; rw [e]; ext d
    exact (by decide +kernel : ∀ d : F,d∈Finset.univ.image (fun i => (triT i).val.det) ↔ d=1 ∨
      d=2 ∨ d=4) d
  · have e := tabulate tetraE (fun g : tetra => g.val.val.det) (fun i => (tetraT i).val.det)
      (fun _ => rfl)
    change Set.range (fun g : tetra => g.val.val.det)=_; rw [e]; ext d
    exact (by decide +kernel : ∀ d : F,d∈Finset.univ.image (fun i => (tetraT i).val.det) ↔
      d=1 ∨ d=2 ∨ d=4) d
/-- The orbit decompositions on isogeny lines and on nonzero points. -/
public def Orbits := (lines tetra (some 0)).ncard = 4 ∧ (lines tetra (some 2)).ncard = 4 ∧
  (lines tri (some 0)).ncard = 2 ∧ (lines tri (some 1)).ncard = 6 ∧
  (orbit tetra (![0, 1] : Vec)).ncard = 24 ∧
  (orbit tetra (![1, 2] : Vec)).ncard = 24 ∧ (orbit tri (![0, 1] : Vec)).ncard = 12 ∧
  (orbit tri (![1, 1] : Vec)).ncard = 36 ∧
  (∀ l, l ∈ lines tetra (some 0) ∨ l ∈ lines tetra (some 2)) ∧ (∀ l, l ∈ lines tri (some 0) ∨
    l ∈ lines tri (some 1)) ∧
  (∀ v : Vec,v≠0 ↔ v∈orbit tetra ![0,1] ∨ v∈orbit tetra ![1,2]) ∧
  (∀ v : Vec,v≠0 ↔ v∈orbit tri ![0,1] ∨ v∈orbit tri ![1,1])
private lemma orbs : Orbits := by
  unfold Orbits
  simp only [tetraLines,triLines,tetraPts,triPts,Set.ncard_coe_finset,Finset.mem_coe]
  decide +kernel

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
public def model (R : Type*) [CommRing R] (a : R) (_dual : Bool) : WeierstrassCurve R :=
  ⟨3-a,5*a-7,6*a-2,1217*a-851,-19779*a-3823⟩
private def lin {p : ℕ} (a x : ZMod p) (b : Bool) := let W := model (ZMod p) a b; W.a₁*x+W.a₃
private def rhs {p : ℕ} (a x : ZMod p) (b : Bool) := let W := model (ZMod p) a b
x^3+W.a₂*x^2+W.a₄*x+W.a₆
/-- The modulus minus the affine point count of the reduced model, where n is the modulus minus one;
it is the Frobenius trace when the modulus is prime and the reduction is nonsingular. -/
public def trace (b : Bool) (n a : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),(fiber (lin a x b)
    (rhs a x b):ℤ)
private def certified (b : Bool) (n a : ℕ) : ℤ := (n+1:ℕ)-∑ x : ZMod (n+1),ffast (lin a x b)
    (rhs a x b)
private lemma traceEq (b : Bool) (n a : ℕ) [Fact (n + 1).Prime] (odd : n + 1 ≠ 2) : trace b n
    a=certified b n a := by unfold trace certified; simp_rw [fiberEq odd]
/-- Degree-one reductions in the specified range, counted separately for each residue root. -/
public def primes : List (ℕ×ℕ) := ((List.range 127).filter (fun n => decide ((n+1).Prime ∧
    3≤n+1 ∧ n+1≠7 ∧ n+1≠79))).flatMap (fun n =>
  ((List.range (n+1)).filter (fun (t : ℕ) => let a : ZMod (n+1) := t; decide
    (a^2-a+2=0))).map (fun t => (n+1,t)))
private abbrev Sample := ℕ × ℕ × ℤ
private def data : List Sample :=
  [(11, 5, 0),
    (11, 7, -2),
    (23, 10, -3),
    (23, 14, -4),
    (29, 8, 6),
    (29, 22, -6),
    (37, 9, -10),
    (37, 29, 4),
    (43, 19, 8),
    (43, 25, 6),
    (53, 15, 2),
    (53, 39, -12),
    (67, 12, -2),
    (67, 56, -14),
    (71, 32, 7),
    (71, 40, 7),
    (107, 49, -10),
    (107, 59, 0),
    (109, 30, 2),
    (109, 80, -2),
    (113, 43, -21),
    (113, 71, 15),
    (127, 23, -13),
    (127, 105, 7)]
private def key (z : Sample) := (z.1,z.2.1)
private lemma ps : primes=data.map key := by decide +kernel
private def tval (_b : Bool) (z : Sample) := z.2.2
private lemma evaluated (z : Sample)
    (h : z ∈ data) (b : Bool) : trace b (z.1 - 1) z.2.1 = tval b z := by
  have q := (by decide +kernel : ∀ z∈data,(z.1-1+1).Prime ∧ z.1-1+1≠2) z h
  have fact : Fact (z.1-1+1).Prime := ⟨q.1⟩; rw [traceEq _ _ _ q.2]
  exact (by decide +kernel : ∀ z∈data,∀ b,certified b (z.1-1) z.2.1=tval b z) z h b
private lemma measured : primes.length=24 ∧ primes.filter (fun z => decide (trace false
    (z.1-1) z.2%7=0))=[(11,5),(67,56),(71,32),(71,40),(107,59),(113,43),(127,105)] := by
  rw [ps,List.filter_map]; simp only [Function.comp_def]
  have eq : data.filter (fun z => decide (trace false ((key z).1-1)
    (key z).2%7=0))=data.filter (fun z => decide (tval false z%7=0)) := by
    apply List.filter_congr; intro z hz
    exact congrArg (fun t : ℤ => decide (t%7=0)) (evaluated z hz false)
  rw [eq]; decide +kernel
public noncomputable local instance eqCl {K : Type*} [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _
/-- The geometric seven-torsion on the given Weierstrass model. -/
@[expose] public noncomputable def tors {K : Type*} [Field K] (a : K) :=
  AddSubgroup.torsionBy ((model K a false).baseChange (AlgebraicClosure K)).toAffine.Point (7:ℤ)
public noncomputable local instance moduleSeven {K : Type*} [Field K] (a : K) :
    Module F (tors a) := AddSubgroup.torsionBy.zmodModule
/-- The field automorphism acts on the actual elliptic coordinates in the chosen basis. -/
public def Geometric {K : Type*} [Field K] (a : K) (r : Field.absoluteGaloisGroup K →* GroupAt) :=
  ∃ e : Vec ≃ₗ[F] tors a,∀ g v,(e ((r g).val.mulVec v)).val=
    WeierstrassCurve.Affine.Point.map g.toAlgHom (e v).val
end TetrahedralSeven
open TetrahedralSeven

/-- **Equal mod-seven signatures and unequal trace-zero frequencies.**
For a²−a+2=0 take E: y²+(3−a)xy+(6a−2)y=x³+(5a−7)x²+(1217a−851)x−19779a−3823.
Its classified image over ℚ(a) is generated by $\begin{pmatrix}4&0\\5&2\end{pmatrix}$,
$\begin{pmatrix}5&2\\1&2\end{pmatrix}$ and 3I. Compare the subgroup generated by
$\begin{pmatrix}2&0\\0&4\end{pmatrix}$, $\begin{pmatrix}0&1\\-1&0\end{pmatrix}$ and 3I.
Their orders are 72 and 36 and their indices 28 and 56. The projective groups are A₄ and S₃.
Both have six scalars, determinant image {1,2,4} and the same 15 distinct signatures
(determinant, trace, fixed dimension). Each has 18 trace-zero elements: their proportions
are 1/4 and 1/2. Line orbit lengths are 4,4 versus 2,6; nonzero vector orbit lengths are
24,24 versus 12,36.

For primes 3≤p≤127 other than 7 and 79, each root of a²−a+2 mod p counts separately.
Exactly seven of the 24 reductions have trace zero mod seven: (p,a)=(11,5),(67,56),(71,32),
(71,40),(107,59),(113,43),(127,105). This finite sample is not a proof of the image identification.

Source: A. V. Sutherland, *Computing images of Galois representations attached to elliptic
curves*, [Lemmas 3.27–3.29, pp. 15–17](https://arxiv.org/pdf/1504.07618#page=16) and
[Table 9, p. 42](https://arxiv.org/pdf/1504.07618#page=42), gives the signature criterion
and the curve with image 7A4.1[2]. No curve realization of the comparison group is assumed. -/
public theorem equal_mod_seven_signatures_and_unequal_trace_zero_frequencies
    {K : Type*} [Field K] [CharZero K] (a : K) (ha : a ^ 2 - a + 2 = 0)
    (r : Field.absoluteGaloisGroup K →* GroupAt) (_actual : Geometric a r)
      (image : r.range = tetra) :
    (model K a false).a₁=3-a ∧ a^2=a-2 ∧ Nat.card r.range=72 ∧ Nat.card tri=36 ∧
    r.range.index=28 ∧ tri.index=56 ∧ Nonempty (r.range.map perm ≃* alternatingGroup (Fin 4)) ∧
    Nonempty (tri.map perm ≃* Equiv.Perm (Fin 3)) ∧ signatures r.range=signatures tri ∧
    (signatures r.range).ncard=15 ∧ zeros r.range=18 ∧ zeros tri=18 ∧ scalars r.range=6 ∧
      scalars tri=6 ∧
    (zeros r.range:ℚ)/Nat.card r.range=1/4 ∧ (zeros tri:ℚ)/Nat.card tri=1/2 ∧ Orbits ∧
      primes.length=24 ∧
    primes.filter (fun z => decide (trace false (z.1-1) z.2%7=0))=[(11,5),(67,56),(71,32),(71,
      40),(107,59),(113,43),(127,105)] := by
  rw [image]; obtain ⟨eq,card,t,u,x,y⟩ := stats
  have q1 : (zeros tetra:ℚ)/Nat.card tetra=1/4 := by rw [t,tetraSize]; norm_num
  have q2 : (zeros tri:ℚ)/Nat.card tri=1/2 := by rw [u,triSize]; norm_num
  exact ⟨rfl,by linear_combination ha,tetraSize,triSize,tetraIndex,triIndex,⟨tetraIso⟩,
    ⟨triIso⟩,eq,card,t,u,x,y,q1,q2,orbs,measured⟩
end MetaMathlibExt
