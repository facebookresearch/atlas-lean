/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fintype.Pi
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.RiemannZeta
import MathlibExt.NumberTheory.ArithmeticFunction.CoprimalityIndicatorMultiplicativity

open Finset MetaMathlibExt

namespace MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct

-- Path graph on three vertices with the singleton vertex cover `{1}`.
example : coprimalityDensity ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
    Finset (Fin 3 × Fin 3)) =
    ∏' p : Nat.Primes, ((1 - 1 / ((p : ℕ) : ℝ)) +
      (1 / ((p : ℕ) : ℝ)) * (1 - 1 / ((p : ℕ) : ℝ)) ^ 2) := by
  have hE : ∀ e ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)), e.1 < e.2 := by decide
  have hJ : ∀ e ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
      Finset (Fin 3 × Fin 3)), e.1 ∈ ({(1 : Fin 3)} : Finset (Fin 3)) ∨
      e.2 ∈ ({(1 : Fin 3)} : Finset (Fin 3)) := by decide
  have hmain := coprimalityDensity_eq_vertex_cover_product (k := 3) (by decide) _ hE _ hJ
  rw [hmain]
  apply tprod_congr
  intro p
  have hset : ((({(1 : Fin 3)} : Finset (Fin 3)).powerset.filter
      (fun L => ∀ e ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
        Finset (Fin 3 × Fin 3)), ¬(e.1 ∈ L ∧ e.2 ∈ L))))
      = {∅, ({(1 : Fin 3)} : Finset (Fin 3))} := by decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_singleton]
  have cL0 : (∅ : Finset (Fin 3)).card = 0 := by decide
  have cJ0 : (({(1 : Fin 3)} : Finset (Fin 3)) \ ∅).card = 1 := by decide
  have cN0 : (((univ.filter fun i => ∃ l ∈ (∅ : Finset (Fin 3)),
      (l, i) ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
        Finset (Fin 3 × Fin 3)) ∨ (i, l) ∈ ({((0 : Fin 3), (1 : Fin 3)),
        ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3))) \
      {(1 : Fin 3)} : Finset (Fin 3))).card = 0 := by decide
  have cL1 : (({(1 : Fin 3)} : Finset (Fin 3))).card = 1 := by decide
  have cJ1 : (({(1 : Fin 3)} : Finset (Fin 3)) \
      ({(1 : Fin 3)} : Finset (Fin 3))).card = 0 := by decide
  have cN1 : (((univ.filter fun i => ∃ l ∈ ({(1 : Fin 3)} : Finset (Fin 3)),
      (l, i) ∈ ({((0 : Fin 3), (1 : Fin 3)), ((1 : Fin 3), (2 : Fin 3))} :
        Finset (Fin 3 × Fin 3)) ∨ (i, l) ∈ ({((0 : Fin 3), (1 : Fin 3)),
        ((1 : Fin 3), (2 : Fin 3))} : Finset (Fin 3 × Fin 3))) \
      {(1 : Fin 3)} : Finset (Fin 3))).card = 2 := by decide
  rw [cL0, cJ0, cN0, cL1, cJ1, cN1]
  simp only [pow_zero, one_mul, pow_one, add_zero, zero_add]

-- Single edge with the full vertex cover: the non-independent `{0, 1}` drops out.
example : coprimalityDensity ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) =
    ∏' p : Nat.Primes, (1 - (1 / ((p : ℕ) : ℝ)) ^ 2) := by
  have hE : ∀ e ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)),
      e.1 < e.2 := by decide
  have hJ : ∀ e ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)),
      e.1 ∈ ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) ∨
      e.2 ∈ ({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) := by decide
  have hmain := coprimalityDensity_eq_vertex_cover_product (k := 2) (by decide) _ hE _ hJ
  rw [hmain]
  apply tprod_congr
  intro p
  have hset : ((({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)).powerset.filter
      (fun L => ∀ e ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)),
        ¬(e.1 ∈ L ∧ e.2 ∈ L))))
      = {∅, ({(0 : Fin 2)} : Finset (Fin 2)), ({(1 : Fin 2)} : Finset (Fin 2))} := by
    decide
  rw [hset, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have cL0 : (∅ : Finset (Fin 2)).card = 0 := by decide
  have cJ0 : (({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) \ ∅).card = 2 := by decide
  have cN0 : (((univ.filter fun i => ∃ l ∈ (∅ : Finset (Fin 2)),
      (l, i) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∨
        (i, l) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))) \
      {(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2))).card = 0 := by decide
  have cL1 : (({(0 : Fin 2)} : Finset (Fin 2))).card = 1 := by decide
  have cJ1 : (({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) \
      ({(0 : Fin 2)} : Finset (Fin 2))).card = 1 := by decide
  have cN1 : (((univ.filter fun i => ∃ l ∈ ({(0 : Fin 2)} : Finset (Fin 2)),
      (l, i) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∨
        (i, l) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))) \
      {(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2))).card = 0 := by decide
  have cL2 : (({(1 : Fin 2)} : Finset (Fin 2))).card = 1 := by decide
  have cJ2 : (({(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2)) \
      ({(1 : Fin 2)} : Finset (Fin 2))).card = 1 := by decide
  have cN2 : (((univ.filter fun i => ∃ l ∈ ({(1 : Fin 2)} : Finset (Fin 2)),
      (l, i) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) ∨
        (i, l) ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2))) \
      {(0 : Fin 2), (1 : Fin 2)} : Finset (Fin 2))).card = 0 := by decide
  rw [cL0, cJ0, cN0, cL1, cJ1, cN1, cL2, cJ2, cN2]
  simp only [pow_zero, one_mul, pow_one, add_zero]
  set u := 1 / ((p : ℕ) : ℝ) with hu
  ring

private def singleEdge : Finset (Fin 3 × Fin 3) := {(0, 1)}

private def coverWithIsolatedVertex : Finset (Fin 3) := {0, 2}

-- The isolated vertex 2 can be in or out of L and its two weights cancel.
private theorem single_edge_factor (z : Fin 3 → ℂ) :
    (∑ L ∈ coverWithIsolatedVertex.powerset.filter
        (fun L => ∀ e ∈ singleEdge, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
        (∏ l ∈ L, z l) * ∏ i ∈ (coverWithIsolatedVertex \ L) ∪
          ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ singleEdge ∨ (i, l) ∈ singleEdge) \
            coverWithIsolatedVertex), (1 - z i)) = 1 - z 0 * z 1 := by
  have hsets : coverWithIsolatedVertex.powerset.filter
      (fun L => ∀ e ∈ singleEdge, ¬ (e.1 ∈ L ∧ e.2 ∈ L)) =
      {∅, {0}, {2}, {0, 2}} := by decide
  let B (L : Finset (Fin 3)) := (coverWithIsolatedVertex \ L) ∪
    ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ singleEdge ∨ (i, l) ∈ singleEdge) \
      coverWithIsolatedVertex)
  have b0 : B ∅ = {0, 2} := by decide
  have b1 : B {0} = {1, 2} := by decide
  have b2 : B {2} = {0} := by decide
  have b3 : B {0, 2} = {1} := by decide
  change (∑ L ∈ _, (∏ l ∈ L, z l) * ∏ i ∈ B L, (1 - z i)) = _
  rw [hsets, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton, b0, b1, b2, b3]
  rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide)]
  simp only [prod_singleton, prod_empty, one_mul]
  ring

-- Independently compare this prime sum with the ordinary p-series of exponent 2.
example : Summable fun p : Nat.Primes => ‖(-(((p : ℕ) : ℂ) ^ (-1 : ℂ)) ^ 2 : ℂ)‖ := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)
  have hp : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 : ℝ) :=
    h.comp_injective Subtype.val_injective
  apply hp.congr
  intro p
  simp only [norm_neg, norm_pow, Complex.norm_natCast_cpow_of_pos p.property.pos,
    Complex.neg_re, Complex.one_re]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

example : Summable fun p : Nat.Primes => ‖(-(((p : ℕ) : ℂ) ^ (-1 : ℂ)) ^ 2 : ℂ)‖ := by
  have h := coprimality_euler_factor_summable (k := 3) (by decide) singleEdge (by decide)
    coverWithIsolatedVertex (by decide) (fun _ => 1) (by
      intro T _ hT
      simp only [sum_const, nsmul_eq_mul, mul_one, Complex.natCast_re]
      exact_mod_cast (show 1 < T.card by omega))
  simp only [single_edge_factor, sub_sub_cancel_left, pow_two] at h ⊢
  exact h

-- With no edges the empty set is a vertex cover, and all weights sum to `1`.
example (z : Fin 2 → ℤ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin 2) =>
        ∀ e ∈ (∅ : Finset (Fin 2 × Fin 2)), ¬ (e.1 ∈ S ∧ e.2 ∈ S)),
      (∏ i ∈ S, z i) * ∏ i ∈ univ \ S, (1 - z i) = 1 := by
  rw [sum_independent_weight_eq_sum_vertex_cover ∅ ∅ (by simp)]
  simp

end MathlibExtTest.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDensityEqVertexCoverProduct
