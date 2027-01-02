/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TwoClusterWeighted

/-! # Explicit decay of the probability of two large clusters across an edge -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation Filter
open scoped NNReal

variable {V A : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]

/-- **Two large incident-edge clusters.** On a connected graph with degree bound $d$ and a
unimodular transitive group preserving the marks, suppose every cluster is almost surely finite.
For $p>0$ and $n\ge1$, the probability that a fixed edge separates two clusters each touching
at least $n$ bonds is at most $32d\sqrt{(1-p)/(pn)}$.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem two_cluster_incident_le (m : V → V → A) (hc : G.Connected) (ht : MarkTransitive G m)
    (hu : ∀ x y : V, modularRatio (markedAut G m) x y = 1) {d : ℕ} (hd : ∀ x, G.degree x ≤ d)
    {o v : V} (hov : G.Adj o v) (p : ℝ≥0) (hp₀ : 0 < p) (hp : p ≤ 1) {n : ℕ} (hn : 0 < n)
    (hf : ∀ x, ∀ᵐ ω ∂bernoulliProductMeasure (E := Sym2 V) p hp, (gcluster G ω x).Finite) :
    (bernoulliProductMeasure p hp).real (separatedIncident G o v n) ≤
      32 * d * Real.sqrt ((1 - (p : ℝ)) / (p*n)) := by
  let q := (bernoulliProductMeasure p hp).real (separatedIncident G o v n)
  have hp' : (0 : ℝ) < p := hp₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb := two_cluster_weighted G m hc ht hu hd hov p hp (one_div_pos.mpr hn') n hf
  have hfac : (1/2 : ℝ) ≤ hitFactor (1/(n : ℝ)) n := by
    rw [hitFactor, neg_mul, one_div_mul_cancel hn'.ne', Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2]
  have hsqrt : Real.sqrt ((p : ℝ)*(1-p)*(1/n)) = p * Real.sqrt ((1-(p : ℝ))/(p*n)) := by
    rw [show (p : ℝ)*(1-p)*(1/n) = (p : ℝ)^2*((1-(p : ℝ))/(p*n)) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp'.le]
  rw [hsqrt] at hb
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/2) hfac 2)
    (mul_nonneg hp'.le (show 0 ≤ q from measureReal_nonneg))
  change (p : ℝ) * q * _ ≤ _ at hb
  apply le_of_mul_le_mul_left (a := (p : ℝ)) _ hp'
  nlinarith only [hm.trans hb]

/-- **Two large vertex clusters below criticality.** In a connected countable locally finite
transitive graph with at least two vertices, a unimodular transitive marking, and degree bound
$d$, the probability an edge separates two clusters each of at least $n\ge1$ vertices is at
most $64d\sqrt{(1-p)/(pn)}$ for $0<p<p_c$.

Source: Compare [T. Hutchcroft, *Locality of the critical probability for transitive graphs of
exponential growth* (§1.1, Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth], which counts
incident edges. The vertex-count version and its constant are proved here. -/
theorem two_cluster_vertex_le [Nontrivial V] (m : V → V → A) (hc : G.Connected)
    (ht : MarkTransitive G m) (hu : ∀ x y : V, modularRatio (markedAut G m) x y = 1)
    {d : ℕ} (hd : ∀ x, G.degree x ≤ d) {o v : V} (hov : G.Adj o v)
    (p : ℝ≥0) (hp₀ : 0 < p) (hp : p ≤ 1) (hsub : (p : ℝ) < criticalProb G) {n : ℕ} (hn : 0 < n) :
    (bernoulliProductMeasure p hp).real (separateLarge G o v n) ≤
      64 * d * Real.sqrt ((1 - (p : ℝ)) / (p*n)) := by
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  have htrans : G.IsVertexTransitive := fun x y => by
    obtain ⟨e, he, _⟩ := ht x y; exact ⟨e, he⟩
  have hf (x : V) : ∀ᵐ ω ∂μ, (gcluster G ω x).Finite := ae_finite_of_summable G p hp x
    (summable_twoPoint_of_lt_criticalProb G htrans x p hp hsub)
  let k := (n+1)/2
  have hk : 0 < k := by dsimp [k]; omega
  have sub : separateLarge G o v n ≤ᵐ[μ] separatedIncident G o v k := by
    filter_upwards [hf o, hf v] with ω ho hv hω
    have bound {x : V} (hl : ω ∈ largeCluster G x n) (hh : (gcluster G ω x).Finite) :
        k ≤ (touching G (finiteCarrier G x ω)).card := by
      obtain ⟨T, hnT, hT⟩ := hl
      have hsize : n ≤ (finiteCarrier G x ω).card := hnT.trans (Finset.card_le_card
        (fun z hz => mem_finiteCarrier.mpr ⟨hh, hT z hz⟩))
      have hinc := card_le_twice_touching G hc.preconnected.exists_adj_of_nontrivial
        (finiteCarrier G x ω)
      dsimp only [k]; omega
    exact ⟨hω.2.2, ho, hv, bound hω.1 ho, bound hω.2.1 hv⟩
  have hq := (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae sub)).trans
    (two_cluster_incident_le G m hc ht hu hd hov p hp₀ hp hk hf)
  apply hq.trans
  have hp' : (0 : ℝ) < p := hp₀
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnk : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show n ≤ 4*k by dsimp [k]; omega)
  have hfr : (1 - (p : ℝ))/(p*k) ≤ 4*((1-(p : ℝ))/(p*n)) := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hnk (sub_nonneg.mpr (show (p : ℝ) ≤ 1 from hp))]
  have hs := Real.sqrt_le_sqrt hfr
  have h4 : Real.sqrt 4 = 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_nonneg (4 : ℝ)]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4] at hs
  exact (mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 32 * d)).trans_eq (by ring)

end MathlibExt.Probability.PercolationLocality
