/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.HilbertSum
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.UnitalBound
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.OfFiniteGram
public import MathlibExt.Analysis.CStarAlgebra.CompletelyPositiveMap.FiniteGram
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Nonreal Gram maps and an infinite Hilbert sum

The finite-Gram constructor turns the map z ↦ z + z into a CP map without
assuming complete positivity. Its image of a concrete rank-one Gram matrix
has nonreal off-diagonal entries. A scalar representation then gives a CP
map on the Hilbert sum indexed by all natural numbers, with two nonreal packet
coordinates, an operator-norm calculation, and an empty-family boundary case.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ENNReal BigOperators

namespace MathlibExtTest.CPHilbertSum

private abbrev complexSpectralOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ

private theorem complexSpectralStarOrder :
    @StarOrderedRing ℂ _ complexSpectralOrder _ := CStarAlgebra.spectralOrderedRing ℂ

attribute [local instance] complexSpectralOrder complexSpectralStarOrder

private def doubled : ℂ →ₗ[ℂ] ℂ := LinearMap.id + LinearMap.id

private theorem doubledGram (n : ℕ) (a b : Fin n → ℂ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * doubled (star (a i) * a j) * b j := by
  have hFactor :
      (∑ i : Fin n, ∑ j : Fin n, star (b i) * (star (a i) * a j) * b j) =
        star (∑ i : Fin n, a i * b i) * (∑ j : Fin n, a j * b j) := by
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [star_mul]
    ring
  have hBase :
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, star (b i) * (star (a i) * a j) * b j := by
    rw [hFactor]
    exact star_mul_self_nonneg _
  simpa only [doubled, LinearMap.add_apply, LinearMap.id_apply, mul_add, add_mul,
    Finset.sum_add_distrib] using add_nonneg hBase hBase

private def doubledCP : CompletelyPositiveMap.Canonical ℂ ℂ :=
  CompletelyPositiveMap.ofFiniteGram doubled doubledGram

example : doubledCP (1 + Complex.I) = 2 + 2 * Complex.I := by
  change (1 + Complex.I) + (1 + Complex.I) = 2 + 2 * Complex.I
  ring

example : ‖doubledCP 1‖ = 2 := by
  change ‖(1 : ℂ) + 1‖ = 2
  norm_num

example :
    0 ≤ CStarMatrix.ofMatrix (!![(2 : ℂ), 2 * Complex.I; -(2 * Complex.I), 2]) := by
  let a : Fin 2 → ℂ := ![1, Complex.I]
  let G : CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.ofMatrix (Matrix.of fun i j => star (a i) * a j)
  have hG : 0 ≤ G := CStarMatrix.gram_nonneg a
  have hImage := doubledCP.map_cstarMatrix_nonneg G hG
  have hFormula : G.map doubledCP =
      CStarMatrix.ofMatrix (!![(2 : ℂ), 2 * Complex.I; -(2 * Complex.I), 2]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G, a, doubledCP, doubled, CStarMatrix.map_apply,
        CStarMatrix.ofMatrix_apply] <;> ring
  rwa [hFormula] at hImage

example :
    ‖CompletelyPositiveMap.ofFiniteGram (0 : ℂ →ₗ[ℂ] ℂ)
      (by intro n a b; simp) (1 + Complex.I)‖ = 0 := by
  simp only [CompletelyPositiveMap.ofFiniteGram_apply, LinearMap.zero_apply, norm_zero]

private def scalarOperatorHom : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun c := c • ContinuousLinearMap.id ℂ ℂ
  map_zero' := zero_smul ℂ (ContinuousLinearMap.id ℂ ℂ)
  map_add' c d := add_smul c d (ContinuousLinearMap.id ℂ ℂ)
  map_smul' c d := by
    change (c * d) • ContinuousLinearMap.id ℂ ℂ =
      c • (d • ContinuousLinearMap.id ℂ ℂ)
    exact (smul_smul c d (ContinuousLinearMap.id ℂ ℂ)).symm
  map_mul' c d := by
    apply ContinuousLinearMap.ext
    intro z
    change (c * d) * z = c * (d * z)
    exact mul_assoc c d z
  map_star' c := by
    rw [star_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]

private def scalarCP :
    CompletelyPositiveMap.Canonical ℂ (ℂ →L[ℂ] ℂ) := by
  letI : PartialOrder ℂ := CStarAlgebra.spectralOrder ℂ
  letI : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing ℂ
  letI : PartialOrder (ℂ →L[ℂ] ℂ) := CStarAlgebra.spectralOrder _
  letI : StarOrderedRing (ℂ →L[ℂ] ℂ) := CStarAlgebra.spectralOrderedRing _
  exact CompletelyPositiveMapClass.toCompletelyPositiveLinearMap scalarOperatorHom

private theorem scalarCP_one : scalarCP 1 = 1 := by
  change (1 : ℂ) • ContinuousLinearMap.id ℂ ℂ = 1
  rw [one_smul]
  rfl

private theorem scalarCP_bound (a : ℂ) : ‖scalarCP a‖ ≤ ‖a‖ :=
  CompletelyPositiveMap.norm_canonical_apply_le_of_unital scalarCP
    (by rw [scalarCP_one]; simp) a

private abbrev HilbertVector := lp (fun _ : ℕ => ℂ) 2

private abbrev sumCP : CompletelyPositiveMap.Canonical ℂ (HilbertVector →L[ℂ] HilbertVector) :=
  CompletelyPositiveMap.hilbertSum (fun _ : ℕ => scalarCP) (fun _ a => scalarCP_bound a)

private def packet : HilbertVector :=
  lp.single 2 0 (1 + Complex.I) + lp.single 2 2 (2 - Complex.I)

private theorem packet_zero : packet 0 = 1 + Complex.I := by
  simp [packet, lp.single_apply]

private theorem packet_two : packet 2 = 2 - Complex.I := by
  simp [packet, lp.single_apply]

example : sumCP Complex.I packet 0 = -1 + Complex.I := by
  rw [CompletelyPositiveMap.hilbertSum_apply]
  change Complex.I * packet 0 = -1 + Complex.I
  rw [packet_zero, mul_add, mul_one, Complex.I_mul_I]
  ring

example : sumCP Complex.I packet 2 = 1 + 2 * Complex.I := by
  rw [CompletelyPositiveMap.hilbertSum_apply]
  change Complex.I * packet 2 = 1 + 2 * Complex.I
  rw [packet_two, mul_sub, Complex.I_mul_I]
  ring

example (n : ℕ) (h0 : n ≠ 0) (h2 : n ≠ 2) : sumCP Complex.I packet n = 0 := by
  rw [CompletelyPositiveMap.hilbertSum_apply]
  change Complex.I * packet n = 0
  simp [packet, lp.single_apply, h0, h2]

example : ‖sumCP (2 : ℂ)‖ = 2 := by
  let v : HilbertVector := lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ)
  have hv : ‖v‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ => ℂ) (2 : ℝ≥0∞) (0 : ℕ) (1 : ℂ)‖ = 1
    rw [lp.norm_single (by norm_num)]
    norm_num
  have hValue : sumCP (2 : ℂ) v 0 = 2 := by
    rw [CompletelyPositiveMap.hilbertSum_apply]
    change (2 : ℂ) * v 0 = 2
    simp [v, lp.single_apply]
  have hLower : ‖sumCP (2 : ℂ) v 0‖ ≤ ‖sumCP (2 : ℂ)‖ := by
    calc
      ‖sumCP (2 : ℂ) v 0‖ ≤ ‖sumCP (2 : ℂ) v‖ :=
        lp.norm_apply_le_norm (by norm_num) _ 0
      _ ≤ ‖sumCP (2 : ℂ)‖ * ‖v‖ := (sumCP (2 : ℂ)).le_opNorm v
      _ = ‖sumCP (2 : ℂ)‖ := by rw [hv, mul_one]
  rw [hValue] at hLower
  norm_num at hLower
  have hUpper := CompletelyPositiveMap.norm_hilbertSum_apply_le
    (fun _ : ℕ => scalarCP) (fun _ a => scalarCP_bound a) (2 : ℂ)
  change ‖sumCP (2 : ℂ)‖ ≤ ‖(2 : ℂ)‖ at hUpper
  norm_num at hUpper
  exact le_antisymm hUpper hLower

example :
    ‖CompletelyPositiveMap.hilbertSum (I := Empty) (H := fun _ => ℂ)
      (fun e => Empty.elim e) (fun e => Empty.elim e) (1 + Complex.I)‖ = 0 := by
  apply norm_eq_zero.mpr
  ext z e
  exact Empty.elim e

end MathlibExtTest.CPHilbertSum

end
