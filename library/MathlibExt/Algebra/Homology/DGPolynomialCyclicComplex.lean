/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeModels

/-!
# The polynomial cyclic complex of a mixed Hochschild model

For a mixed Hochschild model `M` of a DG algebra `A` over a commutative ring `k`, with
Hochschild differential `b` and Connes operator `B`, the polynomial cyclic complex has term
`⊕_{i ≥ 0} C^{r + 2i} u^{-i}` in cohomological degree `r` (`CyclicValues M r`) and differential
`b + uB` (`cyclicDifferential M r`): `b` keeps the power `u^{-i}`, `uB` sends `u^{-(i+1)}` to
`u^{-i}`, and `uB` is zero on `u^0`. Its differential squares to zero by `b² = 0`,
`bB + Bb = 0` and `B² = 0` (`cyclicDifferential_comp_cyclicDifferential`).

`WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted.dg_polynomial_cyclic_complex` records this
complex as a `PolynomialCyclicModel M`, its terms identified with `CyclicValues M r` by the
identity; it keeps the full name, statement and docstring of the wanted entry it retires, so its
name keeps the wanted entry's underscores (`nolint defsWithUnderscore`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex

open _root_.CategoryTheory
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open CochainComplex.HomComplex

universe u

variable {k : Type u} [CommRing k] {A : DGAlgebra k} (M : HochschildMixedModel A)

/-- The cyclic differential on a single coefficient `x u^{-i}`. -/
lemma cyclicDifferential_includeCoefficient (r : ℤ) (i : ℕ) (x : CyclicSummand M r i) :
    cyclicDifferential M r (includeCoefficient M r i x) =
      internalBlock M r i x + connesBlock M r i x := by
  simp [cyclicDifferential, includeCoefficient]

lemma internalBlock_apply (r : ℤ) (i : ℕ) (x : CyclicSummand M r i) :
    internalBlock M r i x = includeCoefficient M (r + 1) i
      ((M.total.complex.d (r + 2 * (i : ℤ)) (r + 1 + 2 * (i : ℤ))).hom x) := rfl

lemma connesBlock_zero_apply (r : ℤ) (x : CyclicSummand M r 0) :
    connesBlock M r 0 x = 0 := rfl

lemma connesBlock_succ_apply (r : ℤ) (i : ℕ) (x : CyclicSummand M r (i + 1)) :
    connesBlock M r (i + 1) x = includeCoefficient M (r + 1) i
      ((M.connes.v (r + 2 * ((i + 1 : ℕ) : ℤ)) (r + 1 + 2 * (i : ℤ)) (by omega)).hom x) := rfl

/-- The relation `bB + Bb = 0` of the mixed model, at one element. -/
lemma connes_d_add_d_connes (r : ℤ) (j : ℕ) (x : CyclicSummand M r (j + 1)) :
    (M.connes.v (r + 1 + 2 * ((j + 1 : ℕ) : ℤ)) (r + 1 + 1 + 2 * (j : ℤ)) (by omega)).hom
        ((M.total.complex.d (r + 2 * ((j + 1 : ℕ) : ℤ))
          (r + 1 + 2 * ((j + 1 : ℕ) : ℤ))).hom x) +
      (M.total.complex.d (r + 1 + 2 * (j : ℤ)) (r + 1 + 1 + 2 * (j : ℤ))).hom
        ((M.connes.v (r + 2 * ((j + 1 : ℕ) : ℤ)) (r + 1 + 2 * (j : ℤ)) (by omega)).hom x) =
      0 := by
  have h := congrArg (fun z : Cochain M.total.complex M.total.complex 0 =>
    (z.v (r + 2 * ((j + 1 : ℕ) : ℤ)) (r + 1 + 1 + 2 * (j : ℤ)) (by omega)).hom x) M.closed
  simp only [δ_v (-1) 0 (by omega) M.connes (r + 2 * ((j + 1 : ℕ) : ℤ))
      (r + 1 + 1 + 2 * (j : ℤ)) (by omega) (r + 1 + 2 * (j : ℤ))
      (r + 1 + 2 * ((j + 1 : ℕ) : ℤ)) (by omega) (by omega),
    Int.negOnePow_zero, one_smul, Cochain.zero_v, ModuleCat.hom_add, ModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h
  exact (add_comm _ _).trans h

/-- The relation `B² = 0` of the mixed model, at one element. -/
lemma connes_connes (r : ℤ) (l : ℕ) (x : CyclicSummand M r (l + 1 + 1)) :
    (M.connes.v (r + 1 + 2 * ((l + 1 : ℕ) : ℤ)) (r + 1 + 1 + 2 * (l : ℤ)) (by omega)).hom
        ((M.connes.v (r + 2 * ((l + 1 + 1 : ℕ) : ℤ)) (r + 1 + 2 * ((l + 1 : ℕ) : ℤ))
          (by omega)).hom x) = 0 := by
  have h := congrArg (fun z : Cochain M.total.complex M.total.complex (-2) =>
    (z.v (r + 2 * ((l + 1 + 1 : ℕ) : ℤ)) (r + 1 + 1 + 2 * (l : ℤ)) (by omega)).hom x) M.square
  simp only [Cochain.comp_v M.connes M.connes (show (-1 : ℤ) + (-1) = -2 from rfl)
      (r + 2 * ((l + 1 + 1 : ℕ) : ℤ)) (r + 1 + 2 * ((l + 1 : ℕ) : ℤ))
      (r + 1 + 1 + 2 * (l : ℤ)) (by omega) (by omega),
    Cochain.zero_v, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact h

/-- The cyclic differential `b + uB` squares to zero. -/
theorem cyclicDifferential_comp_cyclicDifferential (r : ℤ) :
    cyclicDifferential M (r + 1) ∘ₗ cyclicDifferential M r = 0 := by
  refine DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => ?_
  change cyclicDifferential M (r + 1) (cyclicDifferential M r (includeCoefficient M r i x)) = 0
  have hbb : (M.total.complex.d (r + 1 + 2 * (i : ℤ)) (r + 1 + 1 + 2 * (i : ℤ))).hom
      ((M.total.complex.d (r + 2 * (i : ℤ)) (r + 1 + 2 * (i : ℤ))).hom x) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
    rfl
  rw [cyclicDifferential_includeCoefficient, map_add, internalBlock_apply,
    cyclicDifferential_includeCoefficient, internalBlock_apply, hbb, map_zero, zero_add]
  cases i with
  | zero => rw [connesBlock_zero_apply, connesBlock_zero_apply, map_zero, add_zero]
  | succ j =>
    rw [connesBlock_succ_apply, connesBlock_succ_apply, cyclicDifferential_includeCoefficient,
      internalBlock_apply, ← add_assoc, ← map_add, connes_d_add_d_connes, map_zero, zero_add]
    cases j with
    | zero => exact connesBlock_zero_apply M (r + 1) _
    | succ l => rw [connesBlock_succ_apply, connes_connes, map_zero]

/-- The polynomial cyclic complex of a mixed Hochschild model `M`: its term in degree `r` is
`⊕_{i ≥ 0} C^{r + 2i} u^{-i}` and its differential is `b + uB`, with `uB` zero on `u^0`. -/
def polynomialCyclicComplex : Cochains k :=
  CochainComplex.of (fun r => ModuleCat.of k (CyclicValues M r))
    (fun r => ModuleCat.ofHom (cyclicDifferential M r))
    (fun r => ModuleCat.hom_ext (cyclicDifferential_comp_cyclicDifferential M r))

lemma polynomialCyclicComplex_d (r : ℤ) :
    (polynomialCyclicComplex M).d r (r + 1) = ModuleCat.ofHom (cyclicDifferential M r) := by
  simp [polynomialCyclicComplex, CochainComplex.of_d]

end MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex

namespace WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted

open _root_.CategoryTheory
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open MathlibExt.Algebra.Homology.DGCyclicHodgeModels
open MathlibExt.Algebra.Homology.DGPolynomialCyclicComplex

universe u

/-- Assemble the actual polynomial quotient with its fixed b+uB differential. -/
@[nolint defsWithUnderscore]
def dg_polynomial_cyclic_complex (k : Type u) [CommRing k]
    (A : MathlibExt.Algebra.Homology.DGAlgebra k) (M : HochschildMixedModel A) :
    PolynomialCyclicModel M where
  complex := polynomialCyclicComplex M
  termIso _ := Iso.refl _
  differential_eq r := by
    rw [polynomialCyclicComplex_d]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end WantedExt.AlgebraicGeometry.DGCyclicHodgeModelsWanted
