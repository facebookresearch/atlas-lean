/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.NonunimodularLocality
public import MathlibExt.Probability.PercolationLocality.UnimodularLocality

/-! # Locality of bond thresholds under a uniform return spectral bound -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open Filter Topology ProductBondPercolation
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted

private theorem local_subsequence {V : ℕ → Type*} {W : Type*} {Gs : ∀ i, SimpleGraph (V i)}
    {G : SimpleGraph W} (h : ConvergesLocally Gs G) {s : ℕ → ℕ} (hs : StrictMono s) :
    ConvergesLocally (fun i => Gs (s i)) G := by
  intro r
  obtain ⟨N,hN⟩ := h r
  exact ⟨N,fun i hi => hN (s i) (hi.trans (hs.id_le i))⟩

/-- **Threshold convergence under a uniform return bound.** Along any locally convergent sequence
of infinite connected locally finite transitive graphs whose return spectral radii are eventually
bounded by a common constant below $1$, bond critical probabilities converge to that of the
limit. Both kinds of transitive automorphism group are allowed.

Source: Spectral-radius specialization of [T. Hutchcroft, *Locality of the critical probability
for transitive graphs of exponential growth* (§1, Theorem
1.2)][Hutchcroft2020LocalityExponentialGrowth]; the argument here treats both symmetry cases. -/
theorem spectral_locality {V : ℕ → Type*} {W : Type*} [∀ i, Countable (V i)] [Countable W]
    [∀ i, Nontrivial (V i)] [Infinite W] [∀ i, DecidableEq (V i)]
    (Gs : ∀ i, SimpleGraph (V i)) (G : SimpleGraph W) [∀ i, (Gs i).LocallyFinite] [G.LocallyFinite]
    (hcs : ∀ i, (Gs i).Connected) (hts : ∀ i, (Gs i).IsVertexTransitive) (hc : G.Connected)
    (ht : G.IsVertexTransitive) (hloc : ConvergesLocally Gs G) {c : ℝ} (hc₁ : c < 1)
    (hρ : ∀ᶠ i in atTop, ∀ x : V i, spectralRadius (Gs i) x ≤ c) :
    Tendsto (fun i => criticalProb (Gs i)) atTop (𝓝 (criticalProb G)) := by
  classical
  let os (i : ℕ) := (hcs i).nonempty.some
  let o := hc.nonempty.some
  let C := max c (1/2 : ℝ)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_right ..)
  have hC₁ : C < 1 := max_lt hc₁ (by norm_num)
  let g := 1/C^2
  have hg : 1 < g := (one_lt_div (sq_pos_of_pos hC)).mpr
    (by nlinarith [sq_pos_of_pos (sub_pos.mpr hC₁)])
  have hv : ∀ᶠ i in atTop, ∀ r : ℕ, g^r ≤ (({z | (Gs i).dist (os i) z ≤ r} : Set _).ncard : ℝ) := by
    filter_upwards [hρ] with i hi r
    exact ball_volume_ge_inv_sq_pow (Gs i) (hcs i) (hts i) (os i) hC
      ((hi _).trans (le_max_left ..)) r
  let m (i : ℕ) := fun _ _ : V i => ()
  let U i := ∀ x y : V i, modularRatio (markedAut (Gs i) (m i)) x y = 1
  have mt (i : ℕ) : MarkTransitive (Gs i) (m i) := fun x y => by
    obtain ⟨e,he⟩ := hts i x y; exact ⟨e,he,fun _ _ => rfl⟩
  have hev (q : ℝ) (hq : criticalProb G < q) : ∀ᶠ i in atTop, criticalProb (Gs i) ≤ q := by
    by_cases h1 : q < 1
    · by_contra hn
      have bad := (not_eventually.mp hn).mono fun i hi => lt_of_not_ge hi
      by_cases hu : ∃ᶠ i in atTop, q < criticalProb (Gs i) ∧ U i
      · obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop hu
        have hlim := unimodular_expander_locality (fun i => Gs (s i)) G (fun i => hcs (s i))
          (fun i => hts (s i)) hc ht (local_subsequence hloc hs) hc₁
          (hs.tendsto_atTop.eventually hρ)
          (Eventually.of_forall (fun i => (h i).2))
        exact hq.not_ge (ge_of_tendsto hlim (Eventually.of_forall (fun i => (h i).1.le)))
      · have hU := not_frequently.mp hu
        obtain ⟨s,hs,h⟩ := extraction_of_frequently_atTop
          (bad.and_eventually (hU.and ((eventually_degree_eq hloc hcs hc).and hv)))
        apply nonunimodular_subsequence_contradiction (fun i => Gs (s i)) G (fun i => hcs (s i))
          hc ht (local_subsequence hloc hs) (fun i => os (s i)) o (fun i => m (s i)) (fun i => mt _)
          _ (fun i z => ((h i).2.2.1 z o).le) hg (fun i => (h i).2.2.2) hq h1 (fun i => (h i).1.le)
        intro i
        have hn' : ¬U (s i) := fun hU' => (h i).2.1 ⟨(h i).1,hU'⟩
        simpa only [U,not_forall] using hn'
    · exact Eventually.of_forall fun i => (criticalProb_mem_unit (Gs i)).2.trans (le_of_not_gt h1)
  have hup : limsup (fun i => criticalProb (Gs i)) atTop ≤ criticalProb G := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro q hq; exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop
      (fun i => (criticalProb_mem_unit (Gs i)).1)) (hev q hq)
  exact tendsto_of_le_liminf_of_limsup_le (criticalProb_le_liminf hcs hc hts ht hloc) hup
    ⟨1, eventually_map.mpr (Eventually.of_forall fun i => (criticalProb_mem_unit (Gs i)).2)⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun i => (criticalProb_mem_unit (Gs i)).1)⟩

end MathlibExt.Probability.PercolationLocality
