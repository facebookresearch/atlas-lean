/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RichExtraction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
import MathlibExt.GraphTheory.RamseyInducedSizes.RichScales
import MathlibExt.GraphTheory.RamseyInducedSizes.SparseDensity
import Mathlib.Tactic.Linarith

/-!
# Linear-size rich sets in Ramsey graphs

A sparse or co-sparse witness built out of eighth-root-sized batches contradicts the sparse
trace estimate. The surviving reservoir has only fifth-root-many exceptional vertices for
each large test set.

Source: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(§3.1, Lemma 3.1)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter Finset

/-- For each `C > 0` there is a positive reciprocal density denominator `Q`, independent of the
subset threshold. For every positive denominator `d` there is `c > 0` such that any sufficiently
large graph of order `n` with clique and independence numbers below `C log n` has a set `U` of
size at least `c n` rich at denominators `d,Q`, with at most `b` exceptional vertices per test
set for some `b` satisfying `b^5 ≤ U.card`. -/
public theorem exists_linear_rich_set (C : ℝ) (hC : 0 < C) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ d : ℕ, 0 < d → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        (G.cliqueNum : ℝ) < C * Real.log n → (G.indepNum : ℝ) < C * Real.log n →
          ∃ U : Finset (Fin n), c * n ≤ U.card ∧ ∃ b : ℕ, b ^ 5 ≤ U.card ∧ RichOn G U d Q b := by
  obtain ⟨q, hq, hscale⟩ := exists_trace_scale C hC
  refine ⟨4 * q, by omega, fun d hd => ?_⟩
  let D := (4 * d) ^ (2 * q)
  have hD : 0 < D := pow_pos (by omega) _
  refine ⟨1 / (2 * D), by positivity, ?_⟩
  filter_upwards [hscale, eventually_reservoir_scale D d hD, eventually_ge_atTop 1]
    with n htrace hreserv hn
  intro G _ hcl hin
  let L := ⌈C * Real.log n⌉₊
  let z := (n : ℝ) ^ (1 / 8 : ℝ)
  let m := ⌈z⌉₊
  let K := ⌈(n : ℝ) / (2 * D)⌉₊
  obtain ⟨hDK, hdm, hsmall⟩ := hreserv
  have hz : 0 < z := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  have hm : 0 < m := Nat.ceil_pos.mpr hz
  have hK : (1 / (2 * (D : ℝ))) * n ≤ K := by rw [one_div_mul_eq_div]; exact Nat.le_ceil _
  have hn' : D * K ≤ (univ : Finset (Fin n)).card := by simpa using hDK
  obtain ⟨U, _, hKU, hrich⟩ | ⟨Y, _, hy, hbad⟩ :=
    rich_or_sparse G univ hd hm (show d * (2 * m) ≤ K from hdm) hn'
  · exact ⟨U, hK.trans (Nat.cast_le.mpr hKU), 2 * m, hsmall.trans hKU, hrich⟩
  exfalso
  have hω : G.cliqueNum < L := Nat.lt_ceil.mpr hcl
  have hα : G.indepNum < L := Nat.lt_ceil.mpr hin
  have hb (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (hc : H.cliqueNum < L)
      (hi : H.indepNum < L) (hp : q * entries H.Adj Y Y ≤ 2 * Y.card ^ 2) : False := by
    have h := sparse_induced_card_bound H Y (show (100 : ℝ) ≤ q by exact_mod_cast hq) hc hi
      (by exact_mod_cast hp)
    have hY : (Y.card : ℝ) / 4 - L ≤ z := h.trans htrace.2
    have hLz : (L : ℝ) ≤ z := htrace.1
    have hy' : (q : ℝ) * m ≤ Y.card := by exact_mod_cast hy
    have hmz : z ≤ m := Nat.le_ceil _
    have hqm := mul_le_mul_of_nonneg_right (by exact_mod_cast hq : (100 : ℝ) ≤ q)
      (Nat.cast_nonneg (α := ℝ) m)
    linarith only [hY, hLz, hy', hqm, hmz, hz]
  exact hbad.elim (hb G hω hα) (hb Gᶜ (by simpa using hα) (by simpa using hω))

end MathlibExt.GraphTheory.RamseyInducedSizes
