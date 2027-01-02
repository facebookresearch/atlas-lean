/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.DeepPeak
public import MathlibExt.Probability.PercolationLocality.HalfSpaceExponent

/-! # A strict peak with branches of unbounded depth forces exponent at most one -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech Filter ProductBondPercolation Topology
open scoped NNReal

/-- **Persistent descents force slow upper decay.** If at some root the probability of being a
strict peak reaching every depth is positive, the upward half-space exponent there is at most
$1$. The claim is at the specified density, not a continuity assertion in the density.

Source: Local proof for the distinction between heavy and light clusters; see [T. Hutchcroft,
*Nonuniqueness and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation] for the surrounding result. -/
theorem exponent_le_of_deep_peaks {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m) (o : V) {d : ℕ}
    (hd : ∀ z, G.degree z ≤ d) (p : {q : ℝ≥0 // 0 < q ∧ q ≤ 1})
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) : let D := modularRatio (markedAut G m)
    let μ := bernoulliProductMeasure (E := Sym2 V) p.val p.property.2
    0 < μ.real (strictPeak G D o ∩ ⋂ n : ℕ, deepDescent G D o n) →
      halfSpaceExponent G D o p ≤ 1 := by
  let D := modularRatio (markedAut G m) (V := V)
  let μ := bernoulliProductMeasure (E := Sym2 V) p.val p.property.2
  let P := μ.real (strictPeak G D o ∩ ⋂ n : ℕ, deepDescent G D o n)
  let A t := halfSpaceProb G D o p.val p.property.2 t
  let α := halfSpaceExponent G D o p
  change 0 < P → α ≤ 1
  intro hP
  by_contra! h
  have rates (n : ℕ) (hn' : 1 ≤ n) : A n ≤ Real.exp (-α*n) := by
    let t : Set.Ici (1 : ℝ) := ⟨n, by change (1 : ℝ) ≤ n; exact_mod_cast hn'⟩
    have hb : α ≤ -Real.log (A n)/(n : ℝ) := ciInf_le (f := fun t : Set.Ici (1 : ℝ) =>
      -Real.log (A t.val)/t.val) ⟨0,Set.forall_mem_range.mpr (fun t => div_nonneg
        (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))
        (zero_le_one.trans t.2))⟩ t
    have hl := (le_div_iff₀ (Nat.cast_pos.mpr (show 0 < n from hn'))).mp hb
    have ha := halfSpaceProb_pos G m hc ht hn o p.val p.property.1 p.property.2 (n : ℝ)
    exact (Real.exp_log ha).symm.trans_le (Real.exp_le_exp.mpr (by linarith only [hl]))
  have bound (n : ℕ) (hn' : 1 ≤ n) : P ≤ ((d : ℝ)+1)*Real.exp ((1-α)*(n : ℝ)) := by
    have hsub : P ≤ μ.real (strictPeak G D o ∩ deepDescent G D o n) := measureReal_mono
      (Set.inter_subset_inter_right _ (Set.iInter_subset (fun j : ℕ => deepDescent G D o j) n))
      (measure_ne_top μ _)
    apply (hsub.trans (deep_peak_prob_le G m hc ht o hd p.val p.property.2
      (Nat.cast_pos.mpr hn'))).trans
    calc _ ≤ ((d : ℝ)+1)*Real.exp n*Real.exp (-α*n) :=
              mul_le_mul_of_nonneg_left (rates n hn') (by positivity)
         _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have htend : Tendsto (fun n : ℕ => ((d : ℝ)+1)*Real.exp ((1-α)*(n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr h))).const_mul ((d : ℝ)+1)
  exact hP.not_ge (ge_of_tendsto htend ((eventually_ge_atTop 1).mono bound))

end MathlibExt.Probability.PercolationLocality
