/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.AlgebraicTopology.SimplexCategory.OrderedCutsToNativeLatchingIndex
public import Mathlib.CategoryTheory.Equivalence

/-! The inverse uses the original native epi's cut set. Scalar cut inverse
and cardinality laws are inputs from the separate cut-data provider. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
universe u v
open CategoryTheory Opposite
open scoped Simplicial

namespace SimplexCategory.RezkSharpDegeneracy

/-- Composition of monotone ordinal maps can only discard retained cuts. -/
theorem cutPositions_comp_subset {n k l : ℕ}
    (sigma : ⦋n⦌ ⟶ ⦋k⦌) (beta : ⦋k⦌ ⟶ ⦋l⦌) :
    cutPositions (sigma ≫ beta) ⊆ cutPositions sigma := by
  intro i hi
  have rise : beta.toOrderHom (sigma.toOrderHom i.castSucc) <
      beta.toOrderHom (sigma.toOrderHom i.succ) := by
    simpa only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and,
      SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply] using hi
  have lower : sigma.toOrderHom i.castSucc ≤ sigma.toOrderHom i.succ :=
    sigma.toOrderHom.monotone (show i.castSucc ≤ i.succ from Nat.le_succ i.val)
  have strict : sigma.toOrderHom i.castSucc < sigma.toOrderHom i.succ := by
    by_contra h
    have equal := le_antisymm lower (le_of_not_gt h)
    rw [equal] at rise
    exact (lt_irrefl _) rise
  simpa only [cutPositions, Finset.mem_filter, Finset.mem_univ, true_and] using strict

end SimplexCategory.RezkSharpDegeneracy

namespace CategoryTheory.SimplicialObject.RezkCutIndexEquivalence
open SimplexCategory.RezkSharpDegeneracy

/-- Every native latching epi gives its actual proper retained-cut set. -/
def nativeCuts (n : ℕ) (a : latchingIndex n) :
    SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n)) := by
  letI : Epi a.obj.hom.unop := a.property.1
  exact ⟨cutPositions a.obj.hom.unop, Finset.ssubset_iff_subset_ne.mpr ⟨
    Finset.subset_univ _, by
      intro h
      have hcard : (cutPositions a.obj.hom.unop).card = a.obj.left.unop.len :=
        card_cutPositions a.obj.hom.unop
      have hn : a.obj.left.unop.len = n := by
        simpa only [h, Finset.card_univ, Fintype.card_fin] using hcard.symm
      exact (Nat.ne_of_lt a.property.2) hn⟩⟩

/-- The native comma factorization induces the original cut-set inclusion. -/
theorem nativeCuts_morphism_subset {n : ℕ} {a b : latchingIndex n}
    (f : a ⟶ b) : (nativeCuts n a).1 ⊆ (nativeCuts n b).1 := by
  have triangle : b.obj.hom.unop ≫ f.hom.left.unop = a.obj.hom.unop := by
    apply Quiver.Hom.op_inj
    simp
  change cutPositions a.obj.hom.unop ⊆ cutPositions b.obj.hom.unop
  rw [← triangle]
  exact cutPositions_comp_subset b.obj.hom.unop f.hom.left.unop

/-- The actual inverse functor on native latching objects and comma morphisms. -/
def nativeLatchingToCuts (n : ℕ) :
    latchingIndex n ⥤
      SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n)) where
  obj a := nativeCuts n a
  map f := homOfLE (nativeCuts_morphism_subset f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The retained-cut scalar left inverse is the object-level unit equation. -/
theorem cuts_roundtrip (n : ℕ)
    (T : SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) :
    (nativeLatchingToCuts n).obj ((orderedCutsToLatching n).obj T) = T := by
  apply Subtype.ext
  exact cutPositions_cutQuotient T.1

/-- Native latching comma arrows are uniquely determined by their epi triangle. -/
theorem native_latching_hom_ext {n : ℕ} {a b : latchingIndex n}
    (f g : a ⟶ b) : f = g := by
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  let : Epi b.obj.hom.unop := b.property.1
  apply (cancel_epi b.obj.hom.unop).mp
  have hf : b.obj.hom.unop ≫ f.hom.left.unop = a.obj.hom.unop := by
    apply Quiver.Hom.op_inj
    simp
  have hg : b.obj.hom.unop ≫ g.hom.left.unop = a.obj.hom.unop := by
    apply Quiver.Hom.op_inj
    simp
  exact hf.trans hg.symm

/-- The counit is the native equality Iso of the original target degree and epi arrow. -/
def nativeRoundtripIso (n : ℕ) (a : latchingIndex n) :
    (orderedCutsToLatching n).obj ((nativeLatchingToCuts n).obj a) ≅ a := by
  letI : Epi a.obj.hom.unop := a.property.1
  let hcard : (cutPositions a.obj.hom.unop).card = a.obj.left.unop.len :=
    card_cutPositions a.obj.hom.unop
  let degree : (op ⦋(cutPositions a.obj.hom.unop).card⦌) ≅ a.obj.left :=
    (CategoryTheory.eqToIso (congrArg SimplexCategory.mk hcard)).symm.op
  apply ObjectProperty.isoMk
  refine CostructuredArrow.isoMk degree ?_
  apply Quiver.Hom.unop_inj
  change a.obj.hom.unop ≫ eqToHom (congrArg SimplexCategory.mk hcard).symm =
    cutQuotient (cutPositions a.obj.hom.unop)
  apply (cancel_mono (eqToHom (congrArg SimplexCategory.mk hcard))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
    (cutQuotient_cutPositions a.obj.hom.unop).symm

/-- The exact underlying counit arrow is the cardinality equality transport in opposite degree. -/
theorem native_roundtrip_left_map (n : ℕ) (a : latchingIndex n) :
    (nativeRoundtripIso n a).hom.hom.left =
      (eqToHom (congrArg SimplexCategory.mk
        (show (cutPositions a.obj.hom.unop).card = a.obj.left.unop.len from
          @card_cutPositions _ _ a.obj.hom.unop a.property.1)).symm).op := by
  rfl

/-- The counit's underlying comma morphism retains the original native epi triangle. -/
theorem native_roundtrip_degeneracy_triangle (n : ℕ) (a : latchingIndex n) :
    (nativeRoundtripIso n a).hom.hom.left ≫ a.obj.hom =
      ((orderedCutsToLatching n).obj ((nativeLatchingToCuts n).obj a)).obj.hom :=
  CostructuredArrow.w (nativeRoundtripIso n a).hom.hom

/-- Transport through the counit retains the original native latching structure arrow. -/
theorem counit_original_latching_leg
    {C : Type u} [Category.{v} C] (X : SimplicialObject C) (n : ℕ)
    [CategoryTheory.Limits.HasColimitsOfShape (latchingIndex n) C]
    (a : latchingIndex n) :
    X.map (nativeRoundtripIso n a).hom.hom.left ≫
        latchingι X n a ≫ latchingMap X n =
      X.map (((orderedCutsToLatching n).obj ((nativeLatchingToCuts n).obj a)).obj.hom) := by
  rw [latchingMap_ι, ← X.map_comp]
  exact X.congr_map (native_roundtrip_degeneracy_triangle n a)

/-- The full natural unit keeps the original proper-cut objects. -/
def unitIso (n : ℕ) :
    𝟭 (SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n))) ≅
      orderedCutsToLatching n ⋙ nativeLatchingToCuts n :=
  NatIso.ofComponents (fun T => CategoryTheory.eqToIso (cuts_roundtrip n T).symm)
    (by intro T U f; exact Subsingleton.elim _ _)

/-- The full natural counit retains the original native epi arrow. -/
def counitIso (n : ℕ) :
    nativeLatchingToCuts n ⋙ orderedCutsToLatching n ≅ 𝟭 (latchingIndex n) :=
  NatIso.ofComponents (nativeRoundtripIso n)
    (by intro a b f; exact native_latching_hom_ext _ _)

set_option linter.unusedVariables false in
/-- The constructed cut/native functors and actual unit/counit form an index equivalence. -/
def orderedCutIndexEquivalence (n : ℕ) :
    SSet.RezkProperSubset.Proper (Finset.univ : Finset (Fin n)) ≌ latchingIndex n where
  functor := orderedCutsToLatching n
  inverse := nativeLatchingToCuts n
  unitIso := unitIso n
  counitIso := counitIso n
  functor_unitIso_comp T := native_latching_hom_ext _ _

/-- The original degree-zero case is retained by the same equivalence constructor. -/
theorem index_equivalence_zero_functor :
    (orderedCutIndexEquivalence 0).functor = orderedCutsToLatching 0 := rfl

end CategoryTheory.SimplicialObject.RezkCutIndexEquivalence
