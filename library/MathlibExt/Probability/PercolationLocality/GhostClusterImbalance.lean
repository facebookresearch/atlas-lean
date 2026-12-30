/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterStops

/-! # Ghost-weighted imbalance of an actual Bernoulli bond cluster -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation Filter
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Ghost-weighted relative imbalance.** If a record has $n$ tested bonds of which $k$ are
open, this is $|k-pn|(1-e^{-hn})/n$. It is defined to be zero at $n=0$.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def ghostReward (p h : ℝ) (s : BondRecord V) : ℝ :=
  |recordImbalance p s| * ((1 - Real.exp (-h * s.tested.card)) / s.tested.card)

/-- **Range of relative ghost imbalance.** For Bernoulli density and nonnegative ghost intensity
every record contributes a value in $[0,1]$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem reward_unit (p : ℝ≥0) (hp : p ≤ 1) {h : ℝ} (hh : 0 ≤ h) (s : BondRecord V) :
    ghostReward p h s ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ (s.tested.card : ℝ) := Nat.cast_nonneg _
  have ho : 0 ≤ (s.opened.card : ℝ) := Nat.cast_nonneg _
  have hc : (s.opened.card : ℝ) ≤ s.tested.card :=
    Nat.cast_le.mpr (Finset.card_le_card s.opened_subset)
  have hb : |recordImbalance p s| ≤ s.tested.card := by
    unfold recordImbalance
    exact abs_le.mpr ⟨by linarith [mul_le_of_le_one_left hn (show (p : ℝ) ≤ 1 from hp)],
      (sub_le_self _ (mul_nonneg (show (0 : ℝ) ≤ p from p.2) hn)).trans hc⟩
  have hE : 0 ≤ 1 - Real.exp (-h * s.tested.card) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh) hn))
  refine ⟨mul_nonneg (abs_nonneg _) (div_nonneg hE hn), ?_⟩
  by_cases hzero : s.tested.card = 0
  · simp [ghostReward, hzero]
  · have hpos := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero hzero)
    unfold ghostReward
    rw [← mul_div_assoc, div_le_one hpos]
    exact (mul_le_mul_of_nonneg_right hb hE).trans
      (mul_le_of_le_one_right hn (by linarith [Real.exp_pos (-h * s.tested.card)]))

private theorem reward_zero_off (o : V) (ω : Sym2 V → Bool) (p h : ℝ)
    (hout : ω ∉ ⋃ j, stopCell G o j) : ghostReward p h (terminalRecord G o ω) = 0 := by
  classical
  by_cases hf : (gcluster G ω o).Finite
  · let K := hf.toFinset
    have hK : (K : Set V) = gcluster G ω o := hf.coe_toFinset
    have hc : finiteCarrier G o ω = K := dite_eq_left hf
    have hN : (touching G K).card = 0 := by
      by_contra hn
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hh := finite_cluster_stops G o ω hK
      dsimp only at hh
      rw [hj] at hh
      exact hout (Set.mem_iUnion.mpr ⟨j, hh⟩)
    simp [ghostReward, terminalRecord, hc, hN]
  · have hc : finiteCarrier G o ω = ∅ := dite_eq_right hf
    simp [ghostReward, terminalRecord, hc, touching]

/-- **Exploration bound for Bernoulli bond percolation.** For every root of every countable
locally finite graph, let $T$ count edges touching its finite open cluster and $O$ count the
open edges there. With zero contribution from infinite clusters and from $T=0$, one has
$\mathbb E[|O-pT|(1-e^{-hT})/T]\le4\sqrt{p(1-p)h}$ for $h>0$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem ghost_cluster_imbalance [Countable V] (o : V) (p : ℝ≥0) (hp : p ≤ 1) {h : ℝ} (hh : 0 < h) :
    ∫ ω, ghostReward p h (terminalRecord G o ω) ∂bernoulliProductMeasure p hp ≤
      4 * Real.sqrt ((p : ℝ) * (1 - p) * h) := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  let C := stopCell G o
  let P := clusterProcedure G o
  let Y (ω : Sym2 V → Bool) := ghostReward p h (terminalRecord G o ω)
  let Z n (ω : Sym2 V → Bool) := recordImbalance p (recordAt G o ω n)
  let σ := Real.sqrt ((p : ℝ) * (1 - p))
  have hnn : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) :=
    mul_nonneg (show (0 : ℝ) ≤ p from p.2) (sub_nonneg.mpr hp)
  obtain ⟨hm, hd⟩ := stopCell_partition G o
  have hY (j : ℕ) {ω : Sym2 V → Bool} (hω : ω ∈ C j) :
      Y ω = ghostReward p h (recordAt G o ω (j+1)) :=
    congrArg (ghostReward p h) (terminalRecord_at_stop G o j hω)
  have hInt : IntegrableOn Y (⋃ j, C j) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · apply AEStronglyMeasurable.iUnion
      intro j
      apply (P.memLp_state (emptyRecord V) μ (j+1)
        (ghostReward p h)).aestronglyMeasurable.restrict.congr
      exact (ae_restrict_iff' (hm j)).mpr (Eventually.of_forall fun ω hω => (hY j hω).symm)
    · filter_upwards with ω
      have he := reward_unit p hp hh.le (terminalRecord G o ω)
      exact (abs_of_nonneg he.1).trans_le he.2
  rw [Real.sqrt_mul hnn, ← mul_assoc, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (μ := μ) (reward_zero_off G o · p h)]
  apply stopped_ghost_integral_le μ Z C hm hd
    (fun n => P.memLp_state (emptyRecord V) μ n _) (Real.sqrt_nonneg _) hh
  · intro n
    rw [Real.sq_sqrt hnn]; exact record_second_moment G o p hp n
  · intro j m hjm ω hω
    exact congrArg (recordImbalance p) (record_frozen G o ω hjm hω.1)
  · exact hInt
  · intro j ω hω
    change Y ω = _
    rw [hY j hω]
    unfold ghostReward
    rw [show (recordAt G o ω (j+1)).tested.card = j+1 from hω.2]

attribute [inherit_doc ghostReward] ghostReward.eq_1

end MathlibExt.Probability.PercolationLocality
