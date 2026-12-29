/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.LowerSemicontinuity
public import MathlibExt.Probability.PercolationLocality.BondRelabel

/-! # The two-point bound at, as well as strictly below, the critical density -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech Filter Topology ProductBondPercolation
open scoped NNReal

variable {V : Type*} [Countable V] (G : SimpleGraph V)

private theorem persistent_connection (o z : V) (a : ℝ) (p : ℝ≥0) (hp : p ≤ 1)
    (h : a < twoPoint G p hp o z) : ∀ᶠ q : ℝ in 𝓝 (p : ℝ),
      ∀ (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1), a < twoPoint G ⟨q, hq₀⟩ hq₁ o z := by
  classical
  obtain ⟨F, hF⟩ := ((tendsto_window G p hp o z).eventually (lt_mem_nhds h)).exists
  let E := windowConnection G F o z
  have hdep := ih_indicator_dependsOn_of_event (windowConnection_dependsOn G F o z)
  change a < (bernoulliProductMeasure p hp).real E at hF
  rw [realProb_cylinder_eq_prob p hp E F hdep] at hF
  have hne := (differentiable_realProb_cylinder E F).continuous.continuousAt (x := (p : ℝ))
  filter_upwards [hne.tendsto.eventually (lt_mem_nhds hF)] with q hq hq₀ hq₁
  let t : ℝ≥0 := ⟨q, hq₀⟩
  change a < prob (t : ℝ) (F.restrict '' E) at hq
  rw [← realProb_cylinder_eq_prob t hq₁ E F hdep] at hq
  have ht₁ : t ≤ 1 := hq₁
  exact hq.trans_le (measureReal_mono (μ := bernoulliProductMeasure (E := Sym2 V) t ht₁)
    (fun _ hw => hw.mono inf_le_left) (measure_ne_top _ _))

/-- **Two-point decay up to criticality.** On a connected countable locally finite transitive
graph with ball volumes at least $g^n$ around $o$, the infimum of the two-point function over
pairs at distance at most $k$ is at most $g^{-k}$ whenever $0\le p\le p_c$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem inf_twoPoint_le_of_le_criticalProb [G.LocallyFinite] (hc : G.Connected)
    (ht : G.IsVertexTransitive) (o : V) {g : ℝ} (hg : 0 < g)
    (hvol : ∀ n : ℕ, g ^ n ≤ (({y | G.dist o y ≤ n} : Set V).ncard : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hle : (p : ℝ) ≤ criticalProb G) (k : ℕ) :
    (⨅ xy : {z : V × V // G.dist z.1 z.2 ≤ k}, twoPoint G p hp xy.val.1 xy.val.2) ≤
      1 / g ^ k := by
  classical
  obtain hlt | heq := hle.lt_or_eq
  · exact inf_twoPoint_le_of_lt_criticalProb G hc ht o hg hvol p hp hlt k
  by_contra! h
  obtain ⟨a, hga, ha⟩ := exists_between h
  let K := closedWalkBall G o k
  have hk (z : V) : z ∈ K ↔ G.dist o z ≤ k := Set.ext_iff.mp (coe_closedWalkBall G hc o k) z
  have he : ∀ᶠ q : ℝ in 𝓝 (p : ℝ), ∀ z ∈ K, ∀ (h₀ : 0 ≤ q) (h₁ : q ≤ 1),
      a < twoPoint G ⟨q, h₀⟩ h₁ o z := by
    apply (eventually_all_finset K).mpr
    intro z hz
    apply persistent_connection G o z a p hp
    apply ha.trans_le
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => measureReal_nonneg⟩
      (⟨(o, z), (hk z).mp hz⟩ : {xy : V × V // G.dist xy.1 xy.2 ≤ k})
  have hpos : 0 < (p : ℝ) := heq.symm ▸ (fluxThreshold_eq_criticalProb G ht o) ▸
    fluxThreshold_pos G o
  have hleft : ∀ᶠ q : ℝ in 𝓝[<] (p : ℝ), 0 < q ∧ q < (p : ℝ) ∧
      ∀ z ∈ K, ∀ (h₀ : 0 ≤ q) (h₁ : q ≤ 1), a < twoPoint G ⟨q, h₀⟩ h₁ o z := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hpos), self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds he] with q h₀ h₁ hK using ⟨h₀, h₁, hK⟩
  obtain ⟨q, hq₀, hq, hqK⟩ := hleft.exists
  let t : ℝ≥0 := ⟨q, le_of_lt hq₀⟩
  have ht₁ : t ≤ 1 := (show q < (p : ℝ) from hq).le.trans (show (p : ℝ) ≤ 1 from hp)
  have nePairs : Nonempty {z : V × V // G.dist z.1 z.2 ≤ k} := ⟨⟨(o, o), by simp⟩⟩
  have bound := inf_twoPoint_le_of_lt_criticalProb G hc ht o hg hvol t ht₁
    ((show q < (p : ℝ) from hq).trans_eq heq) k
  apply hga.not_ge
  apply le_trans _ bound
  apply le_ciInf
  rintro ⟨⟨x, y⟩, hxy⟩
  obtain ⟨e, heo⟩ := ht x o
  have hd : G.dist o (e y) ≤ k := heo ▸ (e.dist_eq x y).trans_le hxy
  have hτ := twoPoint_iso e t ht₁ x y
  rw [heo] at hτ
  exact (hqK (e y) ((hk _).mpr hd) (le_of_lt hq₀) ht₁).le.trans_eq hτ.symm

end MathlibExt.Probability.PercolationLocality
