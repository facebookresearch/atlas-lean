/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.Linarith

/-!
# Qualitative consequences of the quantitative construction

The logarithmic coefficient in the independence bound tends to zero, so any fixed positive
independence allowance eventually exceeds it.
-/

open Filter SimpleGraph

namespace MathlibExt.GraphTheory.RamseyTuranK4

open Classical in
/-- **Qualitative bounds from the logarithmic construction.** Fix a real $C$. Suppose that for
all sufficiently large $n$ there is a four-clique-free graph on $n$ vertices with at least
$n^2/8$ edges and independence number at most $Cn(\log\log n)^{3/2}/\sqrt{\log n}$.
Then for every $a>0$ and all sufficiently large $n$ there is a four-clique-free graph on
$n$ vertices with at least $n^2/8$ edges and independence number at most $an$. -/
public theorem qualitative_lower {C : ℝ}
    (h : ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ C * Real.log (Real.log n) ^ (3 / 2 : ℝ) / Real.log n ^ (1 / 2 : ℝ) * n ∧
      (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ (n : ℕ) in atTop, ∃ G : SimpleGraph (Fin n), G.CliqueFree 4 ∧
      (G.indepNum : ℝ) ≤ a * n ∧ (n : ℝ) ^ 2 / 8 ≤ G.edgeFinset.card := by
  have hlim := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hz := (hlim.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  rw [mul_zero] at hz
  filter_upwards [h, hz.eventually (gt_mem_nhds ha)] with n hn hb
  obtain ⟨G, hG, hi, he⟩ := hn
  refine ⟨G, hG, hi.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)), he⟩
  simpa only [Function.comp_apply, ← mul_div_assoc] using hb.le

end MathlibExt.GraphTheory.RamseyTuranK4
