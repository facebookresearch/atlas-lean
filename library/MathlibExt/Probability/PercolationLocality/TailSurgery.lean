/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.PathOpening
public import MathlibExt.Probability.PercolationLocality.BondRelabel
public import MathlibExt.Probability.PercolationLocality.LowerSemicontinuity

/-! # A subcritical cluster-tail estimate from path opening and two-point decay -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech SimpleGraph ProductBondPercolation
open scoped NNReal

/-- **Cluster-volume tail probability.** This is the probability that the open component of
$o$ contains at least $n$ vertices at density $p$.

Source: Local definition for the two-cluster bound used in the unimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§1.1, Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def clusterTail {V : Type*} (G : SimpleGraph V) (p : ℝ≥0) (hp : p ≤ 1)
    (o : V) (n : ℕ) : ℝ := (bernoulliProductMeasure p hp).real (largeCluster G o n)

private theorem large_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {o : V} {n : ℕ} (h : LargeComponent G o n) : LargeComponent H (e o) n := by
  obtain ⟨T, hn, hw⟩ := h
  refine ⟨T.map e.toEquiv.toEmbedding, (Finset.card_map _).symm ▸ hn, ?_⟩
  intro z hz
  obtain ⟨w, hmem, rfl⟩ := Finset.mem_map.mp hz
  exact (hw w hmem).map e.toHom

/-- **Cluster tails under relabelling.** A rooted graph isomorphism preserves each open
cluster-volume tail probability at every density $p$.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem clusterTail_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (p : ℝ≥0) (hp : p ≤ 1) (o : V) (n : ℕ) :
    clusterTail G p hp o n = clusterTail H p hp (e o) n := by
  let E : Sym2 V ≃ Sym2 W := {
    toFun := Sym2.map e
    invFun := Sym2.map e.symm
    left_inv := by rintro ⟨a,b⟩; simp
    right_inv := by rintro ⟨a,b⟩; simp }
  unfold clusterTail
  rw [bernoulli_relabel_real E]
  congr 1
  ext ω
  let g := openBondIso e ω
  exact ⟨fun h => large_map g h, fun h => g.symm_apply_apply o ▸ large_map g.symm h⟩

/-- **A cluster tail from two-point decay and edge separation.** In a subcritical connected
countable locally finite transitive graph with ball sizes at least $g^k$, let $Q$ bound the
probability of separate clusters of size at least $n$ across every edge. Then for $0<p<1$,
$P_p(n)^2\le g^{-k}+pQ/[(1-p)p^k]$ at every distance scale $k$.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem clusterTail_sq_le {V : Type*} [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (hc : G.Connected) (ht : G.IsVertexTransitive) (o : V) {g : ℝ} (hg : 0 < g)
    (hvol : ∀ r : ℕ, g ^ r ≤ (({y | G.dist o y ≤ r} : Set V).ncard : ℝ)) (p : ℝ≥0)
    (hpos : 0 < p) (hp : (p : ℝ) < 1) (hlt : (p : ℝ) < criticalProb G) {n : ℕ} {Q : ℝ}
    (hQ : 0 ≤ Q) (hb : ∀ u v, G.Adj u v →
      (bernoulliProductMeasure (E := Sym2 V) p hp.le).real (separateLarge G u v n) ≤ Q) (k : ℕ) :
    clusterTail G p hp.le o n ^ 2 ≤ 1 / g ^ k + (p : ℝ) * Q / (1 - p) / (p : ℝ) ^ k := by
  classical
  let μ := bernoulliProductMeasure (E := Sym2 V) p (show p ≤ 1 from hp.le)
  let R := (p : ℝ) * Q / (1 - p) / (p : ℝ) ^ k
  have hconst (x : V) : clusterTail G p hp.le x n = clusterTail G p hp.le o n := by
    obtain ⟨e, he⟩ := ht x o
    exact he ▸ clusterTail_iso e p hp.le x n
  have hpair (z : {z : V × V // G.dist z.1 z.2 ≤ k}) :
      clusterTail G p hp.le o n ^ 2 - R ≤ twoPoint G p hp.le z.val.1 z.val.2 := by
    obtain ⟨⟨u, v⟩, huv⟩ := z
    obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
    have hs := path_opening_bound G p hp hQ hb w
    have hpow := pow_le_pow_of_le_one (show (0 : ℝ) ≤ p from p.2)
      (show (p : ℝ) ≤ 1 from hp.le) (hw.trans_le huv)
    have hsep : μ.real (separateLarge G u v n) ≤ R := by
      apply (le_div_iff₀ (pow_pos (show (0 : ℝ) < p from hpos) k)).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow measureReal_nonneg).trans hs
    have hposcor := largeCluster_harris G p hp.le u v n
    change clusterTail G p hp.le u n * clusterTail G p hp.le v n ≤ _ at hposcor
    rw [hconst u, hconst v, ← sq] at hposcor
    have he : largeCluster G u n ∩ largeCluster G v n ⊆
        {ω | v ∈ gcluster G ω u} ∪ separateLarge G u v n := by
      intro ω h; by_cases hc' : v ∈ gcluster G ω u
      · exact Or.inl hc'
      · exact Or.inr ⟨h.1, h.2, hc'⟩
    have huv' := (measureReal_mono (μ := μ) he (measure_ne_top μ _)).trans
      (measureReal_union_le _ _)
    have h := hposcor.trans (huv'.trans (add_le_add (le_refl _) hsep))
    exact sub_le_iff_le_add.mpr h
  have hpairNonempty : Nonempty {z : V × V // G.dist z.1 z.2 ≤ k} := ⟨⟨(o, o), by simp⟩⟩
  apply sub_le_iff_le_add.mp
  exact (le_ciInf hpair).trans (inf_twoPoint_le_of_lt_criticalProb G hc ht o hg hvol p hp.le hlt k)

end MathlibExt.Probability.PercolationLocality
