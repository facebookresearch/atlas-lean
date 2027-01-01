/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels
public import MathlibExt.Algebra.Homology.CyclicModuleHomology

/-!
# The completed negative-cyclic model of a DG category's mixed trace

For the mixed trace `M` of a DG category, the completed negative-cyclic term of degree `n` is the
product over `i : ℕ` of the trace terms of degree `n - 2 i`, and its differential is the fixed
product differential `d + u ε` (`GradedMixedCochainModels.differential`), where `ε` is the
Connes map of `M`. This file proves that this differential squares to zero, using that `ε` is a
closed cochain (`d ε + ε d = 0`) of square zero, and assembles the resulting cochain complex as
`dg_category_negative_trace`, keeping the full name of the wanted definition it provides (hence
`nolint defsWithUnderscore` on it). Its terms are the products themselves, so the comparison
isomorphisms are identities.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCategoryNegativeTrace

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open CochainComplex.HomComplex

universe u

variable {k : Type u} [CommRing k] {C : DGCat k}

/-- The Connes map of a mixed trace anticommutes with the trace differential, elementwise: for
`y` in degree `p`, `d (ε y) + ε (d y) = 0`, with the degrees given up to equality. For
`p₁ ≠ p + 1` both differentials vanish, so only the typing equalities are assumed. -/
private theorem connes_d_add_connes (M : TraceMixedModel C) (p a b p₁ : ℤ)
    (h₁ : p + -1 = a) (h₂ : p₁ + -1 = b)
    (y : M.total.complex.X p) :
    M.total.complex.d a b ((M.connes.v p a h₁).hom y) +
      (M.connes.v p₁ b h₂).hom (M.total.complex.d p p₁ y) = 0 := by
  by_cases hp : p₁ = p + 1
  · have ha : a = p - 1 := by omega
    have hb : p = b := by omega
    subst ha
    subst hb
    subst hp
    have h := δ_v (-1) 0 (by omega) M.connes p p (by omega) (p - 1) (p + 1) (by omega) rfl
    rw [M.closed] at h
    simpa using (ConcreteCategory.congr_hom h y).symm
  · rw [M.total.complex.shape a b (by simp only [ComplexShape.up_Rel]; omega),
      M.total.complex.shape p p₁ (by simp only [ComplexShape.up_Rel]; omega)]
    simp

/-- The Connes map of a mixed trace squares to zero, elementwise, with the degrees given up to
equality. -/
private theorem connes_connes_apply (M : TraceMixedModel C) (p a b : ℤ)
    (h₁ : p + -1 = a) (h₂ : a + -1 = b) (y : M.total.complex.X p) :
    (M.connes.v a b h₂).hom ((M.connes.v p a h₁).hom y) = 0 := by
  obtain rfl : a = p - 1 := by omega
  obtain rfl : b = p - 2 := by omega
  have h := Cochain.comp_v M.connes M.connes (show (-1 : ℤ) + -1 = -2 from rfl) p (p - 1)
    (p - 2) (by omega) (by omega)
  rw [M.square] at h
  simpa using (ConcreteCategory.congr_hom h y).symm

/-- The coefficient `i + 1` of the square of the product differential vanishes, given that `ε`
kills the incoming term `z`. -/
private theorem differential_sq_succ (M : TraceMixedModel C) (n : ℤ) (j : ℕ)
    (y₁ : M.total.complex.X (n - 2 * ((j + 1 : ℕ) : ℤ))) (y : M.total.complex.X (n - 2 * (j : ℤ)))
    (z : M.total.complex.X (n + 1 - 2 * (j : ℤ)))
    (hz : (M.connes.v (n + 1 - 2 * (j : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ))
      (by omega)).hom z = 0) :
    M.total.complex.d (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ))
        (M.total.complex.d (n - 2 * ((j + 1 : ℕ) : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) y₁ +
          (M.connes.v (n - 2 * (j : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)).hom y) +
      (M.connes.v (n + 1 - 2 * (j : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)).hom
        (M.total.complex.d (n - 2 * (j : ℤ)) (n + 1 - 2 * (j : ℤ)) y + z) = 0 := by
  rw [map_add, map_add, HomologicalComplex.d_comp_d_apply, zero_add, hz, add_zero]
  exact connes_d_add_connes M (n - 2 * (j : ℤ)) _ _ _ _ _ y

/-- The negative-cyclic product differential `d + u ε` of a mixed trace squares to zero. -/
private theorem differential_comp_differential (M : TraceMixedModel C) (n : ℤ) :
    differential (mixedTrace M) 0 n ≫ differential (mixedTrace M) 0 (n + 1) = 0 := by
  ext x
  funext i
  change (differential (mixedTrace M) 0 (n + 1)).hom
    ((differential (mixedTrace M) 0 n).hom x) i = 0
  rcases i with _ | j
  · change M.total.complex.d (n + 1 - 2 * ((0 : ℕ) : ℤ)) (n + 1 + 1 - 2 * ((0 : ℕ) : ℤ))
        (M.total.complex.d (n - 2 * ((0 : ℕ) : ℤ)) (n + 1 - 2 * ((0 : ℕ) : ℤ)) (x 0) + 0) + 0 = 0
    rw [add_zero, add_zero]
    exact HomologicalComplex.d_comp_d_apply _ _ _ _ _
  · change M.total.complex.d (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ))
        (M.total.complex.d (n - 2 * ((j + 1 : ℕ) : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (x (j + 1)) +
          (M.connes.v (n - 2 * (j : ℤ)) (n + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)).hom (x j)) +
        (M.connes.v (n + 1 - 2 * (j : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ)) (by omega)).hom
          (M.total.complex.d (n - 2 * (j : ℤ)) (n + 1 - 2 * (j : ℤ)) (x j) +
            (show M.total.complex.X (n + 1 - 2 * (j : ℤ)) from
              incoming (mixedTrace M) 0 n j x)) = 0
    have hz : (M.connes.v (n + 1 - 2 * (j : ℤ)) (n + 1 + 1 - 2 * ((j + 1 : ℕ) : ℤ))
        (by omega)).hom
          (show M.total.complex.X (n + 1 - 2 * (j : ℤ)) from
            incoming (mixedTrace M) 0 n j x) = 0 := by
      rcases j with _ | j
      · exact map_zero _
      · exact connes_connes_apply M (n - 2 * (j : ℤ)) _ _ _ _ (x j)
    exact differential_sq_succ M n j (x (j + 1)) (x j) _ hz

end MathlibExt.Algebra.Homology.DGCategoryNegativeTrace

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.DGCategoryNegativeTrace

universe u

/-- Assemble the full source [[u]] completed product, retaining every coefficient and differential.
It is defined over any commutative ring `k`; the source's setting of a base field is the special
case where `k` is a field. -/
@[nolint defsWithUnderscore]
def dg_category_negative_trace (k : Type u) [CommRing k] (C : DGCat k)
    (M : TraceMixedModel C) : NegativeTraceModel M where
  complex := CochainComplex.of (term (mixedTrace M) 0) (fun n => differential (mixedTrace M) 0 n)
    (by exact differential_comp_differential M)
  termIso _ := Iso.refl _
  differential_eq n := by
    simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact CochainComplex.of_d _ _ n

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
