/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpacePositive
public import MathlibExt.Probability.PercolationLocality.HalfSpaceSubcritical
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The half-space exponent at positive densities -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal

/-- **Positive-density half-space exponent.** For $0<p\le1$, take the infimum over real
$t\ge1$ of $-\log A_p(t)/t$. This is the negative of the supremum of $\log A_p(t)/t$.
On a nonunimodular transitive marked graph every crossing probability in this formula is
positive. For general weights the real logarithm here is zero at zero.

Source: Local definition for the half-space crossing argument; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def halfSpaceExponent {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V)
    (p : {p : ℝ≥0 // 0 < p ∧ p ≤ 1}) : ℝ :=
  ⨅ t : Set.Ici (1 : ℝ), -Real.log (halfSpaceProb G D o p.val p.property.2 t.val) / t.val

private theorem rate_nonneg {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (o : V)
    (p : ℝ≥0) (hp : p ≤ 1) (t : Set.Ici (1 : ℝ)) :
    0 ≤ -Real.log (halfSpaceProb G D o p hp t) / t.val :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos measureReal_nonneg measureReal_le_one))
    (zero_le_one.trans t.property)

/-- **Strict decrease from a positive exponent.** In a connected locally finite countable
graph with a transitive nonunimodular group preserving its marks, if $0<p<q<1$, then
$\alpha_q\le(\log q/\log p)\alpha_p$. In particular $\alpha_q<\alpha_p$ if $\alpha_p>0$.

Source: Local proof for the half-space crossing argument; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem halfSpaceExponent_sprinkling {V A : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (m : V → V → A) (hc : G.Connected) (hm : MarkTransitive G m)
    (hn : ∃ x y : V, modularRatio (markedAut G m) x y ≠ 1) (o : V)
    {p q : {p : ℝ≥0 // 0 < p ∧ p ≤ 1}} (hpq : p.val < q.val) (hq : q.val < 1) :
    let α := halfSpaceExponent G (modularRatio (markedAut G m)) o
    α q ≤ (Real.log (q.val : ℝ) / Real.log (p.val : ℝ)) * α p := by
  let D := modularRatio (markedAut G m) (V := V)
  let r := Real.log (p.val : ℝ) / Real.log (q.val : ℝ)
  have lq : Real.log (q.val : ℝ) < 0 := Real.log_neg q.property.1 hq
  have lpq : Real.log (p.val : ℝ) < Real.log (q.val : ℝ) := Real.log_lt_log p.property.1 hpq
  have hr : 1 < r := (one_lt_div_of_neg lq).mpr lpq
  have hpow : q.val ^ r = p.val := by
    apply NNReal.coe_injective
    rw [NNReal.coe_rpow, Real.rpow_def_of_pos (show (0 : ℝ) < q.val from q.property.1)]
    dsimp [r]
    rw [mul_comm, div_mul_cancel₀ _ lq.ne, Real.exp_log (show (0 : ℝ) < p.val from p.property.1)]
  let α := halfSpaceExponent G D o
  have hmul : r * α q ≤ α p := by
    apply le_ciInf
    intro t
    have ht := zero_lt_one.trans_le t.property
    have h := halfSpace_sprinkling G D o q.val q.property.2 hr.le t.val
    have hs : halfSpaceProb G D o p.val p.property.2 t.val ≤
        halfSpaceProb G D o q.val q.property.2 t.val ^ r := by simpa only [hpow] using h
    have hlog := Real.log_le_log (halfSpaceProb_pos G m hc hm hn o p.val p.property.1
      p.property.2 t.val) hs
    have hqpos := halfSpaceProb_pos G m hc hm hn o q.val q.property.1 q.property.2 t.val
    rw [Real.log_rpow hqpos] at hlog
    have hrate : α q ≤ -Real.log (halfSpaceProb G D o q.val q.property.2 t.val) / t.val :=
      ciInf_le ⟨0, Set.forall_mem_range.mpr (rate_nonneg G D o q.val q.property.2)⟩ t
    apply (mul_le_mul_of_nonneg_left hrate (zero_le_one.trans hr.le)).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  change α q ≤ _
  have hpos := zero_lt_one.trans hr
  have hdiv := (le_div_iff₀ hpos).mpr ((mul_comm (α q) r) ▸ hmul)
  simpa [r, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

end MathlibExt.Probability.PercolationLocality
