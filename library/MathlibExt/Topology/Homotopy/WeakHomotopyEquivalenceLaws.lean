/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.BasepointChange
import MathlibExt.Topology.Homotopy.ComponentQuotient
public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# Homotopy invariance and cancellation of weak homotopy equivalences

Basepoint transport compares the maps induced by homotopic continuous maps. Functoriality
on path components and pointed homotopy groups gives cancellation of a weak right factor.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.IsWeakHomotopyEquivalence

open CategoryTheory TopCat HomotopyGroup ContinuousMap Topology

/-- A homotopy equivalence induces a weak homotopy equivalence. -/
theorem ofEquiv {X Y : TopCat.{u}} (e : HomotopyEquiv X Y) :
    IsWeakHomotopyEquivalence (TopCat.ofHom e.toFun) := by
  apply (isWeakHomotopyEquivalence_iff_bijective _).mpr
  have h₀ : (⇑e.pathComponentQuotient) = zerothHomotopyMap (TopCat.ofHom e.toFun) := by
    funext q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    exact e.pathComponentQuotient_mk x
  rw [← h₀]
  exact ⟨e.pathComponentQuotient.bijective,
    fun x n => mapOfEqMonoidHom_bijective_of_homotopyEquiv e n x⟩

/-- Weak homotopy equivalence is invariant under homotopy of maps. -/
theorem homotopic_iff {X Y : TopCat.{u}} {f g : X ⟶ Y} (h : f.hom.Homotopic g.hom) :
    IsWeakHomotopyEquivalence f ↔ IsWeakHomotopyEquivalence g := by
  rw [isWeakHomotopyEquivalence_iff_bijective, isWeakHomotopyEquivalence_iff_bijective]
  have e : zerothHomotopyMap f = zerothHomotopyMap g := by
    funext x
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective x
    exact ZerothHomotopy.sound (h.some.evalAt y)
  rw [e]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro n
  change Function.Bijective (mapOfEq (N := Fin (n + 1)) f.hom (x := x) rfl) ↔
    Function.Bijective (mapOfEq g.hom rfl)
  rw [mapOfEq_eq_changeBasepoint_comp h.some x]
  exact Function.Bijective.of_comp_iff' (changeBasepointMulEquiv n (h.some.evalAt x)).bijective _

/-- Postcomposition by a weak homotopy equivalence preserves and reflects weak equivalences. -/
theorem comp_weak_iff {X Y Z : TopCat.{u}} {f : X ⟶ Y} (g : Y ⟶ Z)
    (hg : IsWeakHomotopyEquivalence g) :
    IsWeakHomotopyEquivalence (f ≫ g) ↔ IsWeakHomotopyEquivalence f := by
  rw [isWeakHomotopyEquivalence_iff_bijective] at hg ⊢
  rw [isWeakHomotopyEquivalence_iff_bijective]
  have hπ₀ : TopCat.zerothHomotopyMap (f ≫ g) =
      TopCat.zerothHomotopyMap g ∘ TopCat.zerothHomotopyMap f :=
    funext (TopCat.zerothHomotopyMap_comp_apply f g)
  rw [hπ₀, Function.Bijective.of_comp_iff' hg.1]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro n
  change Function.Bijective (mapOfEq (N := Fin (n + 1)) (g.hom.comp f.hom) (x := x) rfl) ↔
    Function.Bijective (mapOfEq (N := Fin (n + 1)) f.hom (x := x) rfl)
  rw [mapOfEq_comp g.hom f.hom rfl rfl]
  exact Function.Bijective.of_comp_iff' (hg.2 (f x) n) _

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels.IsWeakHomotopyEquivalence
