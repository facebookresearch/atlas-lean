/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.KInjective.ZeroDifferential

/-!
# K-injectivity from actual zero-differential homotopy data

The native zero-map homology data and the homology isomorphism of a
homotopy equivalence transfer injectivity of the original homology
objects to a zero-differential homotopy model. A separate retract
criterion uses only the given chain maps and their native homotopy.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Native zero-map homology identifies the injective degree objects without a new model. -/
theorem isKInjective_of_zero_differential_of_injective_homology
    (L : CochainComplex C ℤ) (hL : ∀ i j, L.d i j = 0)
    [∀ i, Injective (L.homology i)] : L.IsKInjective := by
  have : ∀ i, Injective (L.X i) := fun i => by
    have hi : Injective (L.homology i) := ‹∀ j, Injective (L.homology j)› i
    let homologyToSc : L.homology i ≅ (L.sc i).homology :=
      HomologicalComplex.homologyIsoSc' L ((ComplexShape.up ℤ).prev i) i
        ((ComplexShape.up ℤ).next i) rfl rfl
    exact Injective.of_iso
      (homologyToSc ≪≫
        (ShortComplex.LeftHomologyData.ofZeros (L.sc i) (hL _ _) (hL _ _)).homologyIso) hi
  exact isKInjective_of_zero_differential L hL

/-- Injective homology and an actual zero-differential homotopy equivalence give K-injectivity. -/
theorem isKInjective_of_homotopy_equiv_zero_differential
    {K L : CochainComplex C ℤ} (e : HomotopyEquiv K L)
    (hL : ∀ i j, L.d i j = 0) [∀ i, Injective (K.homology i)] : K.IsKInjective := by
  classical
  haveI : ∀ i, Injective (L.X i) := fun i =>
    Injective.of_iso (e.toHomologyIso i ≪≫
      (ShortComplex.LeftHomologyData.ofZeros (L.sc i) (hL _ _) (hL _ _)).homologyIso)
      inferInstance
  haveI : L.IsKInjective := isKInjective_of_zero_differential L hL
  exact e.symm.isKInjective

/-- K-injectivity descends along given chain maps that retract up to native homotopy. -/
theorem isKInjective_of_homotopy_retract {K L : CochainComplex C ℤ}
    (ι : K ⟶ L) (r : L ⟶ K) (h : Homotopy (ι ≫ r) (𝟙 K))
    [L.IsKInjective] : K.IsKInjective where
  nonempty_homotopy_zero f hA :=
    ⟨(Homotopy.ofEq (by simp only [Category.comp_id])).trans
      ((h.symm.compLeft f).trans
        ((Homotopy.ofEq ((Category.assoc f ι r).symm)).trans
          (((IsKInjective.homotopyZero (f ≫ ι) hA).compRight r).trans
            (Homotopy.ofEq (by simp only [zero_comp])))))⟩

/-- Given homotopy-retraction data into an injective zero-differential complex suffices. -/
theorem isKInjective_of_zero_differential_homotopy_retract
    {K L : CochainComplex C ℤ} (ι : K ⟶ L) (r : L ⟶ K)
    (h : Homotopy (ι ≫ r) (𝟙 K)) (hL : ∀ i j, L.d i j = 0)
    [∀ i, Injective (L.X i)] : K.IsKInjective := by
  haveI : L.IsKInjective := isKInjective_of_zero_differential L hL
  exact isKInjective_of_homotopy_retract ι r h

end CochainComplex
