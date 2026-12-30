/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.TailSurgery
public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall

/-! # Comparing survival and cluster size across a common rooted ball -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech SimpleGraph ProductBondPercolation
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

variable {V W : Type*} [Countable V] {G : SimpleGraph V} {H : SimpleGraph W}

private theorem embedded_tail (f : G ↪g H) (p : ℝ≥0) (hp : p ≤ 1) (x : V) (n : ℕ) :
    clusterTail G p hp x n ≤ clusterTail H p hp (f x) n := by
  let μ := bernoulliProductMeasure (E := Sym2 W) p hp
  unfold clusterTail
  rw [Measure.real, ← bernoulli_precomp_map f.toEmbedding.sym2Map p hp,
    Measure.map_apply (by fun_prop) (measurableSet_largeCluster G x n)]
  apply measureReal_mono (μ := μ) _ (measure_ne_top μ _)
  rintro ω ⟨T, hc, hw⟩
  let h : openSubgraph G (fun e => ω (f.toEmbedding.sym2Map e)) →g openSubgraph H ω :=
    ⟨f, fun {a b} hab => ⟨⟨hab.1.1, f.injective.ne hab.1.2⟩, f.map_rel_iff.mpr hab.2⟩⟩
  refine ⟨T.map f.toEmbedding, (Finset.card_map _).symm ▸ hc, ?_⟩
  intro y hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hy
  exact (hw z hz).map h

omit [Countable V] in
private theorem large_in_ball [G.LocallyFinite] (hc : G.Connected) (o : V) (r : ℕ)
    (ω : Sym2 V → Bool) (hi : (gcluster G ω o).Infinite) :
    LargeComponent ((openSubgraph G ω).induce {z | G.dist o z ≤ r}) ⟨o, by simp⟩ (r + 1) := by
  classical
  let B := {z | G.dist o z ≤ r}
  obtain ⟨y, hy, hout⟩ := hi.exists_notMem_finset (closedWalkBall G o r)
  have hy' : r < G.dist o y := by
    change y ∉ (closedWalkBall G o r : Set V) at hout
    rw [coe_closedWalkBall G hc] at hout
    exact lt_of_not_ge hout
  obtain ⟨w, hpath⟩ := (show (openSubgraph G ω).Reachable o y from hy).exists_isPath
  have hlen : r ≤ w.length := by
    have hl := G.dist_le (w.mapLe (show openSubgraph G ω ≤ G from inf_le_right))
    rw [Walk.length_mapLe] at hl
    exact hy'.le.trans hl
  let a := w.take r
  have ha : a.length = r := by simp [a, Nat.min_eq_left hlen]
  have hs (z : V) (hz : z ∈ a.support) : z ∈ B := by
    let u := a.takeUntil z hz
    have hl := G.dist_le (u.mapLe (show openSubgraph G ω ≤ G from inf_le_right))
    rw [Walk.length_mapLe] at hl
    exact hl.trans ((a.length_takeUntil_le_length hz).trans_eq ha)
  let b := a.induce B hs
  have hb : b.IsPath := Walk.isPath_induce.mpr (hpath.take r)
  refine ⟨b.support.toFinset, ?_, fun z hz => b.reachable_of_mem_support b.start_mem_support
    (List.mem_toFinset.mp hz)⟩
  rw [List.toFinset_card_of_nodup hb.support_nodup, Walk.length_support,
    show b.length = a.length from Walk.length_induce hs, ha]

/-- **Survival forces a locally visible large cluster.** On a connected countable locally
finite graph the probability of an infinite cluster at $o$ is bounded by the probability of
at least $r+1$ vertices in its open cluster inside the radius-$r$ induced ball.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem survival_le_ball_tail [G.LocallyFinite] (hc : G.Connected) (o : V) (r : ℕ)
    (p : ℝ≥0) (hp : p ≤ 1) : rootSurvival G p hp o ≤
      clusterTail (ball G o r) p hp ⟨o, by simp⟩ (r + 1) := by
  let B := {z | G.dist o z ≤ r}
  let inc := Function.Embedding.subtype (fun z => G.dist o z ≤ r)
  let μ := bernoulliProductMeasure (E := Sym2 V) p hp
  change μ.real _ ≤ (bernoulliProductMeasure (E := Sym2 B) p hp).real _
  conv_rhs => rw [Measure.real, ← bernoulli_precomp_map inc.sym2Map p hp,
    Measure.map_apply (by fun_prop)
      (measurableSet_largeCluster (ball G o r) ⟨o, by simp⟩ (r + 1))]
  apply measureReal_mono (μ := μ) _ (measure_ne_top μ _)
  intro ω hω
  have he : openSubgraph (ball G o r) (fun e => ω (inc.sym2Map e)) =
      (openSubgraph G ω).induce B := by
    ext x y
    change ((ω s(x.val, y.val) = true ∧ x ≠ y) ∧ G.Adj x.val y.val) ↔
      ((ω s(x.val, y.val) = true ∧ x.val ≠ y.val) ∧ G.Adj x.val y.val)
    exact ⟨fun ⟨⟨hw, _⟩, hg⟩ => ⟨⟨hw, hg.ne⟩, hg⟩,
      fun ⟨⟨hw, hne⟩, hg⟩ => ⟨⟨hw, fun h => hne (congrArg Subtype.val h)⟩, hg⟩⟩
  change LargeComponent _ _ _
  rw [he]
  exact large_in_ball hc o r ω hω

/-- **Transporting the survival lower bound.** If two rooted radius-$r$ balls agree, the
root survival probability in the connected countable locally finite first graph is bounded
by the probability of at least $r+1$ cluster vertices in the second graph.

Source: Local proof for the two-cluster bound used in the unimodular case; see [T. Hutchcroft,
*Locality of the critical probability for transitive graphs of exponential growth* (§1.1,
Corollary 1.7)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem survival_le_tail_of_ball_iso [Countable W] [G.LocallyFinite] (hc : G.Connected)
    {o : V} {v : W} {r : ℕ} (e : ball G o r ≃g ball H v r) (he : (e ⟨o, by simp⟩ : W) = v)
    (p : ℝ≥0) (hp : p ≤ 1) : rootSurvival G p hp o ≤ clusterTail H p hp v (r + 1) := by
  let X : {z // G.dist o z ≤ r} := ⟨o, by simp⟩
  have h := (survival_le_ball_tail hc o r p hp).trans_eq (clusterTail_iso e p hp X (r + 1))
  have hj := embedded_tail (H := H) (SimpleGraph.Embedding.induce {z | H.dist v z ≤ r})
    p hp (e X) (r + 1)
  exact he ▸ h.trans hj

end MathlibExt.Probability.PercolationLocality
