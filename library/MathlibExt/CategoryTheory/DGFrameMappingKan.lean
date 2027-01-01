/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.CosimplicialHom
public import MathlibExt.CategoryTheory.CosimplicialDGMappingModels
public import MathlibExt.CategoryTheory.DGFibrationPullback
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Mapping spaces from a DG frame to small DG categories

For a DG frame `R` on a small DG category `T` over a commutative ring, the functor
`SSet.cosimplicialHom R.diagram` sends a small DG category `E` to the simplicial set whose
`n`-simplices are the DG functors from the `n`-th term of the frame to `E`. It sends every fibration
of small DG categories to a Kan fibration, and every small DG category to a Kan complex.

## Main definitions

* `zeroDGCat`: the DG category with one object and zero Hom complexes.

## Main results

* `hasLiftingProperty_boundary`: the lifting property of latching maps in terms of boundary
  inclusions.
* `isTerminalZeroDGCat` and `isFibration_toZeroDGCat`: the DG category `zeroDGCat` is terminal, and
  every DG functor to it is a fibration.
* `fibration_cosimplicialHom_diagram_map`: fibrations of DG categories induce Kan fibrations.
* `kanComplex_cosimplicialHom_diagram_obj`: the mapping spaces to small DG categories are Kan
  complexes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open scoped Simplicial

namespace MathlibExt.CategoryTheory.DGFibrations

universe v u

section Latching

variable {C : Type u} [Category.{v} C] {D : SimplexCategory ⥤ C} {n : ℕ}

/- The simplex of the boundary given by a proper injective map. -/
private def boundarySimplex (a : LatchingIndex ⦋n⦌) :
    (SSet.boundary.{v} n).obj (op a.obj.left) :=
  ⟨SSet.stdSimplex.objEquiv.symm a.obj.hom, fun h ↦ by
    have h₁ : a.obj.left.len < n := a.property.1
    have h₂ : Function.Surjective a.obj.hom.toOrderHom := h
    have h₃ : n + 1 ≤ a.obj.left.len + 1 := by
      simpa using Fintype.card_le_of_surjective _ h₂
    omega⟩

private lemma map_boundarySimplex {a a' : LatchingIndex ⦋n⦌} (f : a ⟶ a') :
    (SSet.boundary.{v} n).toSSet.map f.hom.left.op (boundarySimplex a') = boundarySimplex a :=
  Subtype.ext ((SSet.stdSimplex.map_objEquiv_symm _ _).trans
    (congrArg SSet.stdSimplex.objEquiv.symm (Over.w f.hom)))

/- The cocone on the latching diagram given by a map out of the boundary. -/
private def boundaryCocone {E : C}
    (g : (SSet.boundary.{v} n).toSSet ⟶ (SSet.cosimplicialHom D).obj E) :
    Cocone (latchingDiagram D ⦋n⦌) where
  pt := E
  ι :=
    { app a := g.app (op a.obj.left) (boundarySimplex a)
      naturality a a' f := by
        have := NatTrans.naturality_apply g f.hom.left.op (boundarySimplex a')
        rw [map_boundarySimplex] at this
        exact this.symm.trans (Category.comp_id _).symm }

/- Let `D` be a functor from the simplex category to a category, with a chosen colimit of its
latching diagram in degree `n`, and let `p : E ⟶ E'` be a morphism such that the latching map from
that colimit to `D [n]` has the left lifting property against `p`. Then the map from
`[m] ↦ (D [m] ⟶ E)` to `[m] ↦ (D [m] ⟶ E')` induced by `p` has the right lifting property against
the boundary inclusion `∂Δ[n] ⟶ Δ[n]`. -/
theorem hasLiftingProperty_boundary (L : ColimitCocone (latchingDiagram D ⦋n⦌)) {E E' : C}
    (p : E ⟶ E') [h : HasLiftingProperty (L.isColimit.desc (latchingCocone D ⦋n⦌)) p] :
    HasLiftingProperty (SSet.boundary.{v} n).ι ((SSet.cosimplicialHom D).map p) := by
  refine ⟨fun {g b} sq ↦ ?_⟩
  let l₀ : L.cocone.pt ⟶ D.obj ⦋n⦌ := L.isColimit.desc (latchingCocone D ⦋n⦌)
  let g₀ : L.cocone.pt ⟶ E := L.isColimit.desc (boundaryCocone g)
  have hl₀ (a : LatchingIndex ⦋n⦌) : L.cocone.ι.app a ≫ l₀ = D.map a.obj.hom :=
    L.isColimit.fac _ a
  have hg₀ (a : LatchingIndex ⦋n⦌) :
      L.cocone.ι.app a ≫ g₀ = g.app (op a.obj.left) (boundarySimplex a) :=
    L.isColimit.fac _ a
  replace h : HasLiftingProperty l₀ p := h
  have sq' : CommSq g₀ l₀ p (SSet.cosimplicialHomEquiv b) := ⟨by
    refine L.isColimit.hom_ext fun a ↦ ?_
    rw [← Category.assoc, ← Category.assoc, hg₀, hl₀]
    have := congrArg (fun φ : (SSet.boundary.{v} n).toSSet ⟶ (SSet.cosimplicialHom D).obj E' ↦
      φ.app (op a.obj.left) (boundarySimplex a)) sq.w
    exact (this.trans (congrArg (b.app (op a.obj.left)) (congrArg SSet.stdSimplex.objEquiv.symm
      (Category.id_comp a.obj.hom)).symm)).trans (SSet.cosimplicialHomEquiv_naturality _ b)⟩
  refine ⟨⟨⟨SSet.cosimplicialHomEquiv.symm sq'.lift, ?_, ?_⟩⟩⟩
  · obtain _ | n := n
    · exact SSet.boundary.hom_ext₀
    · refine SSet.boundary.hom_ext fun i ↦ ?_
      let a : LatchingIndex ⦋n + 1⦌ := ⟨Over.mk (SimplexCategory.δ i), Nat.lt_succ_self n,
        SimplexCategory.mono_iff_injective.1 (inferInstanceAs (Mono (SimplexCategory.δ i)))⟩
      apply SSet.cosimplicialHomEquiv.injective
      rw [SSet.boundary.ι_ι_assoc]
      refine (SSet.cosimplicialHomEquiv_naturality (SimplexCategory.δ i) _).trans ?_
      rw [Equiv.apply_symm_apply]
      have h' := hg₀ a
      rw [← sq'.fac_left, ← Category.assoc, hl₀ a] at h'
      exact h'
  · apply SSet.cosimplicialHomEquiv.injective
    rw [SSet.cosimplicialHomEquiv_comp, Equiv.apply_symm_apply, sq'.fac_right]

end Latching

section Zero

variable (k : Type u) [CommRing k]

/- The DG category over a commutative ring with one object and zero Hom complexes. -/
def zeroDGCat : DGCat k where
  carrier := PUnit.{u + 1}
  dg := DGCategoryData.toDGCategory
    { hom _ _ := { X := fun _ ↦ ModuleCat.of k PUnit.{u + 1}, d := fun _ _ ↦ 0 }
      comp _ _ _ _ := 0
      id _ := 0
      d_comp _ _ _ := rfl
      comp_assoc _ _ _ _ _ _ := rfl
      id_comp _ := rfl
      comp_id _ := rfl }

variable {k}

instance subsingleton_dgHom_zeroDGCat (x y : zeroDGCat k) (n : ℤ) : Subsingleton (DGHom k n x y) :=
  inferInstanceAs (Subsingleton PUnit)

variable (k) in
/- The DG category with one object and zero Hom complexes is terminal among small DG categories. -/
def isTerminalZeroDGCat : IsTerminal (zeroDGCat k) :=
  IsTerminal.ofUniqueHom
    (fun E ↦ EnrichedFunctor.ofDGMap (R := k) (C := E) (D := zeroDGCat k) (fun _ ↦ PUnit.unit)
      (fun _ ↦ 0) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl))
    (fun _ _ ↦ dgFunctor_ext (fun _ ↦ rfl) (fun _ _ _ _ ↦ heq_of_eq (Subsingleton.elim _ _)))

/- Every DG functor from a small DG category to the DG category with one object and zero Hom
complexes is a fibration. -/
theorem isFibration_toZeroDGCat {E : DGCat k} (f : E ⟶ zeroDGCat k) : IsFibration f :=
  (isFibration_iff f).2 ⟨fun _ _ _ _ ↦ ⟨0, Subsingleton.elim _ _⟩,
    fun x _ _ _ ↦ ⟨x, rfl, dgId k x, isHomotopyEquiv_dgId x, heq_of_eq (Subsingleton.elim _ _)⟩⟩

end Zero

section Frame

variable {k : Type u} [CommRing k] {T : DGCat k} (R : DGFrame k T)

private lemma quasiEquivalences_diagram_map {m n : SimplexCategory} (a : m ⟶ n) :
    quasiEquivalences k (R.diagram.map a) := by
  refine (quasiEquivalences k).of_postcomp _ (R.augmentation.app n) (R.augmentation_weak n) ?_
  rw [show R.diagram.map a ≫ R.augmentation.app n = R.augmentation.app m from
    (R.augmentation.naturality a).trans (Category.comp_id (R.augmentation.app m))]
  exact R.augmentation_weak m

private lemma hasLiftingProperty_boundary_diagram {E E' : DGCat k} (p : E ⟶ E')
    (hp : IsTrivialFibration p) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u} n).ι ((SSet.cosimplicialHom R.diagram).map p) := by
  have : HasLiftingProperty
      ((R.latching ⦋n⦌).isColimit.desc (latchingCocone R.diagram ⦋n⦌)) p :=
    ⟨fun {a b} sq ↦ by
      obtain ⟨l, h₁, h₂⟩ := R.reedy_cofibrant ⦋n⦌ E E' p hp a b sq.w
      exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩⟩
  exact hasLiftingProperty_boundary (R.latching ⦋n⦌) p

/-- Every term of a DG frame over a commutative ring is a cofibrant DG category. -/
theorem isCofibrant_diagram_obj (n : SimplexCategory) : IsCofibrant (R.diagram.obj n) := by
  intro D E p hp b
  let X := (SSet.cosimplicialHom R.diagram).obj D
  let Y := (SSet.cosimplicialHom R.diagram).obj E
  let q : X ⟶ Y := (SSet.cosimplicialHom R.diagram).map p
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨j⟩
    exact hasLiftingProperty_boundary_diagram R p hp j
  have := h (initial.to Y) (MorphismProperty.monomorphisms.infer_property _)
  let sq : CommSq (initial.to X) (initial.to Y) q (𝟙 Y) := ⟨by simp⟩
  exact ⟨sq.lift.app (op n) b, ConcreteCategory.congr_hom (congr_app sq.fac_right (op n)) b⟩

open SSet.modelCategoryQuillen in
/- Let `R` be a DG frame on a small DG category over a commutative ring, and `p : E ⟶ E'` a
fibration of small DG categories. Then the map from the simplicial set of DG functors `R [n] ⟶ E`
to that of DG functors `R [n] ⟶ E'` given by composition with `p` is a Kan fibration. -/
theorem fibration_cosimplicialHom_diagram_map {E E' : DGCat k} (p : E ⟶ E') (hp : IsFibration p) :
    HomotopicalAlgebra.Fibration ((SSet.cosimplicialHom R.diagram).map p) :=
  SSet.fibration_cosimplicialHom_map (W := quasiEquivalences k) (F := fibrations k)
    (fun p g hp ↦ exists_isPullback p g hp)
    (fun p hp hp' n ↦ hasLiftingProperty_boundary_diagram R p ⟨hp, hp'⟩ n)
    (fun v ↦ quasiEquivalences_diagram_map R v) p hp

/- Let `R` be a DG frame on a small DG category over a commutative ring, and `E` a small DG
category. The simplicial set whose `n`-simplices are the DG functors `R [n] ⟶ E` is a Kan
complex. -/
theorem kanComplex_cosimplicialHom_diagram_obj (E : DGCat k) :
    SSet.KanComplex ((SSet.cosimplicialHom R.diagram).obj E) :=
  SSet.kanComplex_cosimplicialHom_obj (W := quasiEquivalences k) (F := fibrations k)
    (fun p g hp ↦ exists_isPullback p g hp)
    (fun p hp hp' n ↦ hasLiftingProperty_boundary_diagram R p ⟨hp, hp'⟩ n)
    (fun v ↦ quasiEquivalences_diagram_map R v) (isTerminalZeroDGCat k)
    ((isTerminalZeroDGCat k).from E) (isFibration_toZeroDGCat _)

end Frame

end MathlibExt.CategoryTheory.DGFibrations
