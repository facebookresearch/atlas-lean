/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.CriticalTwoPoint

/-! # Three weakly connected vertices in a controlled ball -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech SimpleGraph ProductBondPercolation Filter Topology
open scoped NNReal

variable {V : Type*} [Countable V] (G : SimpleGraph V)

/-- **Walk lower bound for two-point probabilities.** Along any walk of length $k$, the
connection probability is at least $p^k$, also for walks repeating bonds.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem pow_length_le_twoPoint (p : ℝ≥0) (hp : p ≤ 1) {u v : V} (w : G.Walk u v) :
    (p : ℝ)^w.length ≤ twoPoint G p hp u v := by
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  induction w with
  | nil =>
    have he (x : V) : {ω | x ∈ gcluster G ω x} = Set.univ :=
      Set.eq_univ_of_forall fun ω => self_mem_gcluster G ω x
    simp only [Walk.length_nil, pow_zero, twoPoint, he]
    change 1 ≤ μ.real Set.univ; simp [μ]
  | @cons x z y hx w ih =>
    have hbit : (p : ℝ) ≤ twoPoint G p hp x z := by
      rw [← Percolation.coord_true_prob p hp s(x,z)]
      apply measureReal_mono (μ := μ) _ (measure_ne_top μ _)
      intro ω hω
      exact (show (openSubgraph G ω).Adj x z from ⟨⟨hω,hx.ne⟩,hx⟩).reachable
    rw [Walk.length_cons, pow_succ, mul_comm]
    exact (mul_le_mul hbit ih (pow_nonneg p.2 _) measureReal_nonneg).trans
      (twoPoint_mul_le G p hp x z y)

private theorem small_neighbor [G.LocallyFinite] (hc : G.Connected) (ht : G.IsVertexTransitive)
    (o : V) {g : ℝ} (hg : 0 < g) (hv : ∀ n : ℕ, g^n ≤ (({z | G.dist o z ≤ n} : Set V).ncard : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hle : (p : ℝ) ≤ criticalProb G) {k : ℕ} {δ : ℝ} (hδ : 1/g^k < δ) :
    ∃ z, G.dist o z ≤ k ∧ twoPoint G p hp o z < δ := by
  have nePairs : Nonempty {z : V × V // G.dist z.1 z.2 ≤ k} := ⟨⟨(o,o),by simp⟩⟩
  obtain ⟨⟨⟨u,v⟩,hd⟩, hτ⟩ := exists_lt_of_ciInf_lt
    ((inf_twoPoint_le_of_le_criticalProb G hc ht o hg hv p hp hle k).trans_lt hδ)
  obtain ⟨e,he⟩ := ht u o
  exact ⟨e v, he ▸ (e.dist_eq u v).trans_le hd, he ▸ (twoPoint_iso e p hp u v).symm.trans_lt hτ⟩

/-- **A localized triple with small pair probabilities.** On an exponentially growing
transitive graph at or below criticality, two radii $k,l$ with $g^{-k}<\delta$ and
$g^{-l}<\delta b^k$ suffice to find three vertices in the radius-$k+l$ ball, including its
center, whose pair probabilities are all below $\delta$, uniformly in densities $p\ge b>0$.

Source: Local proof for the two-point estimate on growing graphs; see [T. Hutchcroft, *Locality
of the critical probability for transitive graphs of exponential growth* (§1, equation
(1.3))][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_sparse_triple [G.LocallyFinite] (hc : G.Connected) (ht : G.IsVertexTransitive)
    (o : V) {g : ℝ} (hg : 0 < g) (hv : ∀ n : ℕ, g^n ≤ (({z | G.dist o z ≤ n} : Set V).ncard : ℝ))
    (p : ℝ≥0) (hp : p ≤ 1) (hle : (p : ℝ) ≤ criticalProb G) {b δ : ℝ} (hb : 0 < b)
    (hbp : b ≤ p) (hδ : 0 < δ) {k l : ℕ} (hk : 1/g^k < δ) (hl : 1/g^l < δ*b^k) :
    ∃ x y, G.dist o x ≤ k+l ∧ G.dist o y ≤ k+l ∧ twoPoint G p hp o x < δ ∧
      twoPoint G p hp o y < δ ∧ twoPoint G p hp x y < δ := by
  obtain ⟨x,hx,hox⟩ := small_neighbor G hc ht o hg hv p hp hle hk
  obtain ⟨y,hy,hoy⟩ := small_neighbor G hc ht o hg hv p hp hle hl
  obtain ⟨w,hw⟩ := hc.exists_walk_length_eq_dist o x
  have h1 : (p : ℝ) ≤ 1 := hp
  have hb1 : b ≤ 1 := hbp.trans h1
  have htau : b^k ≤ twoPoint G p hp o x :=
    ((pow_le_pow_of_le_one hb.le hb1 (hw.trans_le hx)).trans
      (pow_le_pow_left₀ hb.le hbp w.length)).trans (pow_length_le_twoPoint G p hp w)
  refine ⟨x,y,by omega,by omega,hox,
    hoy.trans_le (mul_le_of_le_one_right hδ.le (pow_le_one₀ hb.le hb1)),?_⟩
  apply lt_of_mul_lt_mul_left (a := b^k) _ (pow_nonneg hb.le _)
  exact ((mul_le_mul_of_nonneg_right htau measureReal_nonneg).trans
    (twoPoint_mul_le G p hp o x y)).trans_lt (hoy.trans_eq (mul_comm _ _))

end MathlibExt.Probability.PercolationLocality
