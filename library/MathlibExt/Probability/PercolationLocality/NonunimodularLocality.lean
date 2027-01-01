/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.UpperTailTransfer
public import MathlibExt.Probability.PercolationLocality.BoundedSurvival

/-! # Ruling out nonunimodular approximants subcritical above the limit threshold -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation Filter Topology
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

/-- **Nonunimodular subsequence contradiction.** Uniform exponential growth and a degree bound
rule out an entire locally converging nonunimodular sequence whose thresholds exceed a common
density $q>p_c(G)$. The uniform upper height cutoff is transferred at an intermediate
supercritical density, not at criticality.

Source: Local proof for the nonunimodular case of locality; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§5.1, proof of Theorem
1.2)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem nonunimodular_subsequence_contradiction {V : ℕ → Type*} {W : Type*}
    [∀ i, Countable (V i)] [Countable W] [Infinite W]
    (Gs : ∀ i, SimpleGraph (V i)) (G : SimpleGraph W)
    [∀ i, (Gs i).LocallyFinite] [G.LocallyFinite] (hcs : ∀ i, (Gs i).Connected) (hc : G.Connected)
    (ht : G.IsVertexTransitive) (hloc : ConvergesLocally Gs G) (os : ∀ i, V i) (o : W)
    (ms : ∀ i, V i → V i → Unit) (hm : ∀ i, MarkTransitive (Gs i) (ms i))
    (hne : ∀ i, ∃ x y : V i, modularRatio (markedAut (Gs i) (ms i)) x y ≠ 1)
    {d : ℕ} (hd : ∀ i z, (Gs i).degree z ≤ d) {g : ℝ} (hg : 1 < g)
    (hv : ∀ i (r : ℕ), g ^ r ≤ (({z | (Gs i).dist (os i) z ≤ r} : Set _).ncard : ℝ))
    {q : ℝ} (hq₀ : criticalProb G < q) (hq₁ : q < 1)
    (hbad : ∀ i, q ≤ criticalProb (Gs i)) : False := by
  classical
  obtain ⟨m,s,_,hmt,⟨v,_,hne'⟩,hmatch⟩ :=
    exists_locally_matching_modularRatios hc hcs hloc os o ms hm hd hne
  obtain ⟨b,hb,hbq⟩ := exists_between hq₀
  have hb₀ := (criticalProb_mem_unit G).1.trans_lt hb
  let p : {u : ℝ≥0 // 0 < u ∧ u ≤ 1} := ⟨⟨b,hb₀.le⟩,hb₀,(hbq.trans hq₁).le⟩
  let Q : {u : ℝ≥0 // 0 < u ∧ u ≤ 1} := ⟨⟨q,(hb₀.trans hbq).le⟩,hb₀.trans hbq,hq₁.le⟩
  let θ := rootSurvival G p.val p.property.2 o
  have hθ : 0 < θ := (div_pos (sub_pos.mpr hb)
    (mul_pos hb₀ (sub_pos.mpr (hb.trans (hbq.trans hq₁))))).trans_le
    (meanField_rootSurvival G hc ht o p.val p.property.2 hb)
  obtain ⟨H,hH,hcut⟩ := exists_uniform_upper_cutoff d hg hb₀ (half_pos hθ)
  let D := modularRatio (markedAut G m) (V := W)
  let Ds (i : ℕ) := modularRatio (markedAut (Gs (s i)) (ms (s i))) (V := V (s i))
  have hs : ∀ᶠ i in atTop, (bernoulliProductMeasure p.val p.property.2).real
      (unrestrictedHit (Gs (s i)) (Ds i) (os (s i)) H) ≤ θ/2 := Eventually.of_forall (fun i =>
    (hcut (Gs (s i)) (ms (s i)) (hcs _) (hm _) (os _) (hd _) (hv _) p.val p.property.2
      le_rfl (hbq.trans_le (hbad _))).le)
  have hsmall := unrestrictedHit_transfer (fun i => Gs (s i)) G D o Ds (fun i => os (s i))
    hmatch H (θ/2) p.val p.property.2 hs
  have hnu : ∃ x y : W, D x y ≠ 1 := ⟨o,v,hne'⟩
  have hα := exponent_le_of_bounded_survival G m hc hmt o hnu p (hbq.trans hq₁)
    (zero_lt_one.trans_le hH) (hsmall.trans_lt (half_lt_self hθ))
  have hα' := halfSpaceExponent_lt_one_of_sprinkling G m hc hmt hnu o (p := p) (q := Q) hbq hq₁ hα
  have hev := eventually_pc_lt_of_small_exponent G m (fun i => ms (s i)) (fun i => hcs (s i))
    (fun i => hm (s i)) hc hmt hnu o (fun i => os (s i)) hmatch Q hα'
  obtain ⟨i,hi⟩ := hev.exists
  exact hi.not_ge (hbad (s i))

end MathlibExt.Probability.PercolationLocality
