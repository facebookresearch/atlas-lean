/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplexCategory.RezkSharpDegeneracyCuts
public import MathlibExt.AlgebraicTopology.SimplicialObject.Latching
public import MathlibExt.AlgebraicTopology.SimplicialSet.ProperSubsetCutData

/-! The original proper retained-cut diagram maps into the actual native
latching index. Epi/cardinality/inverse work belongs to the cut-data provider.
No latching equivalence, Mono/cofibredness or Sharp outcome is assumed. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace SimplexCategory.RezkSharpDegeneracy

/-- A smaller retained-cut map is constant on each fibre of a larger one. -/
private theorem cut_fibres_refine {n : ℕ} {T U : Finset (Fin n)} (h : T ⊆ U)
    {a b : Fin (n + 1)}
    (hab : (cutQuotient U).toOrderHom a = (cutQuotient U).toOrderHom b) :
    (cutQuotient T).toOrderHom a = (cutQuotient T).toOrderHom b := by
  have ordered (x y : Fin (n + 1)) (hxy : x ≤ y)
      (heq : (cutQuotient U).toOrderHom x = (cutQuotient U).toOrderHom y) :
      (cutQuotient T).toOrderHom x = (cutQuotient T).toOrderHom y := by
    have hcard : (U.filter (fun i => i.val < x.val)).card =
        (U.filter (fun i => i.val < y.val)).card := congrArg Fin.val heq
    have hsubset : U.filter (fun i => i.val < x.val) ⊆
        U.filter (fun i => i.val < y.val) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiU, hix⟩
      exact Finset.mem_filter.mpr ⟨hiU, lt_of_lt_of_le hix hxy⟩
    have hpref : U.filter (fun i => i.val < x.val) =
        U.filter (fun i => i.val < y.val) :=
      Finset.eq_of_subset_of_card_le hsubset hcard.ge
    have hTpref : T.filter (fun i => i.val < x.val) =
        T.filter (fun i => i.val < y.val) := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiT, hix⟩
        exact ⟨hiT, lt_of_lt_of_le hix hxy⟩
      · rintro ⟨hiT, hiy⟩
        have hyU : i ∈ U.filter (fun j => j.val < y.val) :=
          Finset.mem_filter.mpr ⟨h hiT, hiy⟩
        have hxU : i ∈ U.filter (fun j => j.val < x.val) := by
          rw [hpref]
          exact hyU
        exact ⟨hiT, (Finset.mem_filter.mp hxU).2⟩
    apply Fin.ext
    change (T.filter (fun i => i.val < x.val)).card =
      (T.filter (fun i => i.val < y.val)).card
    exact congrArg Finset.card hTpref
  rcases le_total a b with hle | hle
  · exact ordered a b hle hab
  · exact (ordered b a hle hab.symm).symm

/-- The ordinal map from `⦋U.card⦌` to `⦋T.card⦌`: a section of the quotient of `U`, followed by the
quotient of `T`. For `T ⊆ U` it factors the quotient of `T` through that of `U`
(`cutFactor_triangle`). -/
def cutFactor {n : ℕ} (T U : Finset (Fin n)) :
    ⦋U.card⦌ ⟶ ⦋T.card⦌ := by
  letI : Epi (cutQuotient U) := cutQuotient_epi U
  letI : IsSplitEpi (cutQuotient U) := isSplitEpi_of_epi (cutQuotient U)
  exact section_ (cutQuotient U) ≫ cutQuotient T

/-- For `T ⊆ U`, the factor map takes the quotient of `U` to the quotient of `T`: the triangle of
quotient arrows out of `⦋n⦌` commutes. -/
theorem cutFactor_triangle {n : ℕ} (T U : Finset (Fin n)) (h : T ⊆ U) :
    cutQuotient U ≫ cutFactor T U = cutQuotient T := by
  let : Epi (cutQuotient U) := cutQuotient_epi U
  let : IsSplitEpi (cutQuotient U) := isSplitEpi_of_epi (cutQuotient U)
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext a
  simp only [cutFactor, SimplexCategory.comp_toOrderHom]
  apply cut_fibres_refine h
  exact SimplexCategory.congr_toOrderHom_apply (IsSplitEpi.id (cutQuotient U))
    ((cutQuotient U).toOrderHom a)

/-- The real quotient epi makes the commuting ordinal factor unique. -/
theorem cutFactor_unique {n : ℕ} (T U : Finset (Fin n)) (h : T ⊆ U)
    (beta : ⦋U.card⦌ ⟶ ⦋T.card⦌)
    (hbeta : cutQuotient U ≫ beta = cutQuotient T) :
    beta = cutFactor T U := by
  let : Epi (cutQuotient U) := cutQuotient_epi U
  apply (cancel_epi (cutQuotient U)).mp
  exact hbeta.trans (cutFactor_triangle T U h).symm

theorem cutFactor_id {n : ℕ} (T : Finset (Fin n)) :
    cutFactor T T = 𝟙 ⦋T.card⦌ := by
  apply (cutFactor_unique T T (Finset.Subset.refl T) (𝟙 _) (by simp)).symm

/-- Inclusion composition gives the original opposite ordinal composition. -/
theorem cutFactor_comp {n : ℕ} (T U V : Finset (Fin n))
    (hTU : T ⊆ U) (hUV : U ⊆ V) :
    cutFactor U V ≫ cutFactor T U =
      cutFactor T V := by
  apply cutFactor_unique T V (hTU.trans hUV) (cutFactor U V ≫ cutFactor T U)
  rw [← Category.assoc, cutFactor_triangle U V hUV, cutFactor_triangle T U hTU]

/-- The exact native latching object associated to a proper retained-cut set. -/
def cutLatchingObject (n : ℕ)
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    SimplicialObject.latchingIndex n :=
  ⟨CostructuredArrow.mk (cutQuotient T.1).op,
    ⟨cutQuotient_epi T.1, by simpa using Finset.card_lt_card T.2⟩⟩

/-- The original subset inclusion maps to the native comma morphism of quotient arrows. -/
def cutLatchingMorphism {n : ℕ}
    {T U : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))}
    (h : T.1 ⊆ U.1) : cutLatchingObject n T ⟶ cutLatchingObject n U :=
  ObjectProperty.homMk
    (CostructuredArrow.homMk (cutFactor T.1 U.1).op (by
      apply Quiver.Hom.unop_inj
      change cutQuotient U.1 ≫ cutFactor T.1 U.1 = cutQuotient T.1
      exact cutFactor_triangle T.1 U.1 h))

/-- The concrete ordered-cut functor into the existing native latching index. -/
def orderedCutsToLatching (n : ℕ) :
    SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n)) ⥤
      SimplicialObject.latchingIndex n where
  obj T := cutLatchingObject n T
  map f := cutLatchingMorphism (leOfHom f)
  map_id T := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    change (cutFactor T.1 T.1).op = (𝟙 ⦋T.1.card⦌).op
    exact congrArg Quiver.Hom.op (cutFactor_id T.1)
  map_comp {T U V} f g := by
    apply ObjectProperty.hom_ext
    apply CostructuredArrow.hom_ext
    apply Quiver.Hom.unop_inj
    change cutFactor T.1 V.1 = cutFactor U.1 V.1 ≫ cutFactor T.1 U.1
    exact (cutFactor_comp T.1 U.1 V.1 (leOfHom f) (leOfHom g)).symm

/-- The native object's source degree and degeneracy arrow are exactly the original ones. -/
theorem orderedCutsToLatching_object_data (n : ℕ)
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    ((orderedCutsToLatching n).obj T).obj.left = op ⦋T.1.card⦌ ∧
      ((orderedCutsToLatching n).obj T).obj.hom = (cutQuotient T.1).op := by
  exact ⟨rfl, rfl⟩

/-- Every mapped native comma arrow commutes with the original degeneracy arrows. -/
theorem orderedCutsToLatching_triangle (n : ℕ)
    {T U : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))}
    (f : T ⟶ U) :
    ((orderedCutsToLatching n).map f).hom.left ≫
        ((orderedCutsToLatching n).obj U).obj.hom =
      ((orderedCutsToLatching n).obj T).obj.hom :=
  CostructuredArrow.w ((orderedCutsToLatching n).map f).hom

end SimplexCategory.RezkSharpDegeneracy

namespace CategoryTheory.SimplicialObject.RezkOrderedCuts
open SimplexCategory.RezkSharpDegeneracy
variable {C : Type u} [Category.{v} C]

/-- The original ordered-cut diagram is a restriction of the actual native latching diagram. -/
def diagram (X : SimplicialObject C) (n : ℕ) :
    SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n)) ⥤ C :=
  orderedCutsToLatching n ⋙ latchingDiagram X n

theorem diagram_obj (X : SimplicialObject C) (n : ℕ)
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    (diagram X n).obj T = X.obj (op ⦋T.1.card⦌) := rfl

theorem diagram_map (X : SimplicialObject C) (n : ℕ)
    {T U : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))}
    (f : T ⟶ U) :
    (diagram X n).map f = X.map (cutFactor T.1 U.1).op := rfl

/-- The native diagram map and original degeneracy arrows commute on every cut inclusion. -/
theorem diagram_degeneracy_triangle (X : SimplicialObject C) (n : ℕ)
    {T U : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))}
    (f : T ⟶ U) :
    (diagram X n).map f ≫ X.map (cutQuotient U.1).op =
      X.map (cutQuotient T.1).op := by
  change X.map (cutFactor T.1 U.1).op ≫ X.map (cutQuotient U.1).op =
    X.map (cutQuotient T.1).op
  calc
    _ = X.map ((cutFactor T.1 U.1).op ≫ (cutQuotient U.1).op) :=
      (X.map_comp _ _).symm
    _ = _ := by
      apply X.congr_map
      apply Quiver.Hom.unop_inj
      exact cutFactor_triangle T.1 U.1 (leOfHom f)

/-- A native latching leg followed by its map is the same original quotient arrow. -/
theorem native_latching_leg (X : SimplicialObject C) (n : ℕ)
    [HasColimitsOfShape (latchingIndex n) C]
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    latchingι X n ((orderedCutsToLatching n).obj T) ≫ latchingMap X n =
      X.map (cutQuotient T.1).op :=
  latchingMap_ι X n ((orderedCutsToLatching n).obj T)

end CategoryTheory.SimplicialObject.RezkOrderedCuts
