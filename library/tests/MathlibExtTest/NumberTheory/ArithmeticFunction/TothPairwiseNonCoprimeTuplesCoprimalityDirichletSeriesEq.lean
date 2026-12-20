/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArithmeticFunction.TothPairwiseNonCoprimeTuplesCoprimalityDirichletSeriesEq

/-!
# Tests for the coprimality Dirichlet series

A single edge with the full cover tests exclusion of non-independent subsets.
A three-vertex path tests the neighbors outside a singleton cover.
-/

open Finset MetaMathlibExt

namespace MathlibExtTest.CoprimalityDirichletSeries

private def edge : Finset (Fin 2 × Fin 2) := {(0, 1)}

private def path : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}

private noncomputable def factor {k : ℕ} (E : Finset (Fin k × Fin k))
    (J : Finset (Fin k)) (z : Fin k → ℂ) : ℂ :=
  ∑ L ∈ J.powerset.filter (fun L => ∀ e ∈ E, ¬ (e.1 ∈ L ∧ e.2 ∈ L)),
    (∏ l ∈ L, z l) *
      ∏ i ∈ (J \ L) ∪ ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ E ∨ (i, l) ∈ E) \ J),
        (1 - z i)

private lemma edge_factor (z : Fin 2 → ℂ) :
    factor edge {0, 1} z = 1 - z 0 * z 1 := by
  have hsets : ({0, 1} : Finset (Fin 2)).powerset.filter
      (fun L => ∀ e ∈ edge, ¬ (e.1 ∈ L ∧ e.2 ∈ L)) = {∅, {0}, {1}} := by decide
  let B (L : Finset (Fin 2)) := ({0, 1} \ L) ∪
    ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ edge ∨ (i, l) ∈ edge) \ {0, 1})
  have b0 : B ∅ = {0, 1} := by decide
  have b1 : B {0} = {1} := by decide
  have b2 : B {1} = {0} := by decide
  change (∑ L ∈ _, (∏ l ∈ L, z l) * ∏ i ∈ B L, (1 - z i)) = _
  rw [hsets, sum_insert (by decide), sum_insert (by decide), sum_singleton, b0, b1, b2]
  rw [prod_insert (by decide)]
  simp only [prod_singleton, prod_empty, one_mul]
  ring

example (s : Fin 2 → ℂ) (hs : ∀ i, 1 < (s i).re) :
    (∑' n : Fin 2 → ℕ, (coprimalityIndicator edge (fun i => n i + 1) : ℂ) /
      ∏ i, ((n i + 1 : ℕ) : ℂ) ^ s i) =
    riemannZeta (s 0) * riemannZeta (s 1) *
      ∏' p : Nat.Primes,
        (1 - ((p : ℕ) : ℂ) ^ (-s 0) * ((p : ℕ) : ℂ) ^ (-s 1)) := by
  rw [coprimality_dirichlet_series_eq (by decide) edge (by decide)
    {0, 1} (by decide) s hs, Fin.prod_univ_two]
  congr 1
  exact tprod_congr fun p => edge_factor (fun i => ((p : ℕ) : ℂ) ^ (-s i))

private lemma path_factor (z : Fin 3 → ℂ) :
    factor path {1} z = (1 - z 1) + z 1 * (1 - z 0) * (1 - z 2) := by
  have hsets : ({1} : Finset (Fin 3)).powerset.filter
      (fun L => ∀ e ∈ path, ¬ (e.1 ∈ L ∧ e.2 ∈ L)) = {∅, {1}} := by decide
  let B (L : Finset (Fin 3)) := ({1} \ L) ∪
    ((univ.filter fun i => ∃ l ∈ L, (l, i) ∈ path ∨ (i, l) ∈ path) \ {1})
  have b0 : B ∅ = {1} := by decide
  have b1 : B {1} = {0, 2} := by decide
  change (∑ L ∈ _, (∏ l ∈ L, z l) * ∏ i ∈ B L, (1 - z i)) = _
  rw [hsets, sum_insert (by decide), sum_singleton, b0, b1, prod_insert (by decide)]
  simp only [prod_singleton, prod_empty, one_mul]
  ring

example (s : Fin 3 → ℂ) (hs : ∀ i, 1 < (s i).re) :
    (∑' n : Fin 3 → ℕ, (coprimalityIndicator path (fun i => n i + 1) : ℂ) /
      ∏ i, ((n i + 1 : ℕ) : ℂ) ^ s i) =
    (∏ i, riemannZeta (s i)) *
      ∏' p : Nat.Primes, ((1 - ((p : ℕ) : ℂ) ^ (-s 1)) +
        ((p : ℕ) : ℂ) ^ (-s 1) * (1 - ((p : ℕ) : ℂ) ^ (-s 0)) *
          (1 - ((p : ℕ) : ℂ) ^ (-s 2))) := by
  rw [coprimality_dirichlet_series_eq (by decide) path (by decide) {1} (by decide) s hs]
  congr 1
  exact tprod_congr fun p => path_factor (fun i => ((p : ℕ) : ℂ) ^ (-s i))

example : coprimalityIndicator edge ![2, 3] = 1 := by
  norm_num [coprimalityIndicator, edge]
  decide

example : coprimalityIndicator edge ![2, 4] = 0 := by
  norm_num [coprimalityIndicator, edge]
  decide

end MathlibExtTest.CoprimalityDirichletSeries
