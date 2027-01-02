/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.IsolatedEdgeWindows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Nonmonotonicity and exact four-vertex component laws -/

open Finset MeasureTheory Filter Topology
open MathlibExt.Combinatorics.RamseyErdosLowerBound MathlibExt.Combinatorics.IsolatedEdges
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped unitInterval NNReal
noncomputable section
namespace MathlibExtTest.IsolatedEdges

private def single (e : Pair 3) := decide (e.val = {0, 1})
private def path (e : Pair 3) := single e || decide (e.val = {1, 2})
-- Along a nested sequence of graphs an isolated edge can appear and then disappear.
example : (∀ e, single e = true → path e = true) ∧ count (fun _ : Pair 3 ↦ false) = 0 ∧
    count single = 1 ∧ count path = 0 := by decide +kernel

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw (fun _ : Pair 4 ↦ half)
private lemma counts : (univ.filter fun w : Pair 4 → Bool ↦ count w = 0).card = 55 ∧
    (univ.filter fun w : Pair 4 → Bool ↦ count w = 1).card = 6 ∧
    (univ.filter fun w : Pair 4 → Bool ↦ count w = 2).card = 3 := by decide +kernel
private lemma law (k : ℕ) : μ.real {w | count w = k} =
    ((univ.filter fun w : Pair 4 → Bool ↦ count w = k).card : ℝ) / 64 := by
  have atom (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have eq (e) : (if w e then (half : ℝ) else 1 - half) = 1 / 2 := by
      cases w e <;> norm_num [half]
    simp only [eq, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [show {w | count w = k} = (↑(univ.filter fun w : Pair 4 → Bool ↦ count w = k) :
      Set (Pair 4 → Bool)) by ext; simp,
    ← sum_measureReal_singleton]
  simp [atom, div_eq_mul_inv]

-- Of the 64 four-vertex graphs, the three two-component outcomes are the three
-- perfect matchings. The other six nonzero outcomes contain a single edge.
example : μ.real {w | count w = 0} = 55 / 64 ∧ μ.real {w | count w = 1} = 3 / 32 ∧
    μ.real {w | count w = 2} = 3 / 64 := by
  simp_rw [law]; rw [counts.1, counts.2.1, counts.2.2]; norm_num
example : (∫ w, (count w : ℝ) ∂μ) = 3 / 16 ∧ (∫ w, ((count w).choose 2 : ℝ) ∂μ) = 3 / 64 := by
  rw [mean_count, factorial_moments]
  norm_num [half, intensity, Nat.choose, Finset.prod_range_succ, Nat.factorial]
example : (1 / 8 : ℝ) ≤ μ.real {w | 0 < count w} ∧ μ.real {w | 0 < count w} ≤ 3 / 16 := by
  have h := presence_bounds 2 half; norm_num [half, intensity, Nat.choose] at h; exact h

-- The marked-pair ratio need not exist. At p = 1 the only pair is isolated on two
-- vertices, whereas no pair is isolated on four. The unnormalized identity covers both.
example : intensity 2 1 = 1 ∧ intensity 4 1 = 0 ∧ intensity 4 0 = 0 := by
  norm_num [intensity, Nat.choose]

-- A signed test function checks deletion beyond nonnegative moments.
example : (∫ w, (count w : ℝ) * ((count w : ℝ) - 3) ∂μ) = -9 / 32 := by
  have h := deletion 2 half (fun k ↦ (k : ℝ) - 3)
  simp only [Nat.cast_add, Nat.cast_one] at h
  rw [integral_sub (Integrable.of_finite) (integrable_const _),
    integral_add (integrable_const _) Integrable.of_finite, mean_count] at h
  norm_num [half, intensity, Nat.choose] at h ⊢
  exact h

-- Concrete admissible sequences at the two thresholds; offset zero in the upper
-- window gives intensity 1/4, not the intensity 1 of the lower sequence n²p=2.
example : ∃ p q : ℕ → I,
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | 0 < count w})
      atTop (𝓝 (1 - Real.exp (-1))) ∧
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ q n)).real {w | 0 < count w})
      atTop (𝓝 (1 - Real.exp (-(1 / 4)))) := by
  obtain ⟨p, q, hp, hq⟩ := window_sequences 2 0
  have a := (presence_windows p 2 0).1 (tendsto_const_nhds.congr' (hp.mono fun _ e ↦ e.symm))
  have b := (presence_windows q 2 0).2
    (tendsto_const_nhds.congr' (hq.mono fun _ e ↦ by linarith only [e]))
  exact ⟨p, q, by norm_num at a ⊢; exact a, by norm_num at b ⊢; exact b⟩

end MathlibExtTest.IsolatedEdges
