/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterInvariants

/-! # Termination and the terminal open and closed bond counts of cluster exploration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ProductBondPercolation SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Exact cluster at a halt.** If the frontier is empty after $n$ stages, the discovered
vertices are the whole open root cluster, and the tested bonds are exactly its incident edges.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem cluster_at_halt (o : V) (ω : Sym2 V → Bool) (n : ℕ)
    (h : (clusterProcedure G o).query (recordAt G o ω n) = none) : let s := recordAt G o ω n
    (discovered o s : Set V) = gcluster G ω o ∧ s.tested = touching G (discovered o s) := by
  classical
  let s := recordAt G o ω n
  obtain ⟨hO, hK, hT⟩ := record_invariants G o ω n
  have hall := cluster_query_halt G h
  refine ⟨Set.Subset.antisymm hK ?_, Finset.Subset.antisymm hT hall⟩
  intro y hy
  change (openSubgraph G ω).Reachable o y at hy
  rw [reachable_iff_reflTransGen] at hy
  induction hy with
  | refl => exact Finset.mem_insert_self ..
  | @tail x z _ he ih =>
    have htested := hall (mem_touching.mpr ⟨he.2, x, ih, Sym2.mem_mk_left _ _⟩)
    have hopen := (hO s(x, z)).mpr ⟨htested, he.1.1⟩
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨s(x, z), hopen, Sym2.mem_toFinset.mpr (Sym2.mem_mk_right x z)⟩)

/-- **No lost query steps.** While there is still a bond to query after $n$ stages, exactly
$n$ distinct bonds have been inspected.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem tested_card_of_active (o : V) (ω : Sym2 V → Bool) (n : ℕ)
    (hactive : (clusterProcedure G o).query (recordAt G o ω n) ≠ none) :
    (recordAt G o ω n).tested.card = n := by
  classical
  induction n with
  | zero => rfl
  | succ n ih =>
    let P := clusterProcedure G o
    let s := recordAt G o ω n
    cases hq : P.query s with
    | none =>
      have heq : recordAt G o ω (n+1) = s := by
        change P.run _ ω (n+1) = _
        rw [BondProcedure.run, show P.query (P.run (emptyRecord V) ω n) = none from hq]
      exact (hactive (heq ▸ hq)).elim
    | some e =>
      have heq : recordAt G o ω (n+1) = P.step s (ω e) := by
        change P.run _ ω (n+1) = _
        rw [BondProcedure.run, show P.query (P.run (emptyRecord V) ω n) = some e from hq]
      have hf : e ∉ s.tested := P.fresh s e hq
      have hprev : s.tested.card = n := ih (fun hn => Option.some_ne_none e (hq.symm.trans hn))
      rw [heq, (cluster_query_step G hq (ω e)).1, Finset.card_insert_of_notMem hf, hprev]

/-- **A finite cluster is fully explored by its incident-edge count.** If the open component
of $o$ is $K$, exploration halts no later than stage $|E(K)|$ and has then tested exactly
$|E(K)|$ bonds. This conclusion is deterministic.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem finite_cluster_stops (o : V) (ω : Sym2 V → Bool) {K : Finset V}
    (hK : (K : Set V) = gcluster G ω o) : let n := (touching G K).card
    let s := recordAt G o ω n
    (clusterProcedure G o).query s = none ∧ s.tested.card = n := by
  classical
  let n := (touching G K).card
  let s := recordAt G o ω n
  have hi := record_invariants G o ω n
  have hsub : touching G (discovered o s) ⊆ touching G K := by
    intro i he
    obtain ⟨hG, x, hx, hxi⟩ := mem_touching.mp he
    exact mem_touching.mpr ⟨hG, x, show x ∈ (K : Set V) from hK.symm ▸ hi.2.1 x hx, hxi⟩
  have hhalt : (clusterProcedure G o).query s = none := by
    by_contra hn
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨hfront, hnot⟩ := Finset.mem_sdiff.mp (cluster_query_mem G he)
    have heq : s.tested = touching G K := Finset.eq_of_subset_of_card_le
      (hi.2.2.trans hsub) (tested_card_of_active G o ω n hn).ge
    exact hnot (heq ▸ hsub hfront)
  obtain ⟨hv, he⟩ := cluster_at_halt G o ω n hhalt
  have hvertices : discovered o s = K := Finset.coe_inj.mp (hv.trans hK.symm)
  exact ⟨hhalt, congrArg Finset.card (he.trans (congrArg (touching G) hvertices))⟩

/-- **Halted records are frozen.** Once cluster exploration stops, every later stage $m\ge n$ has
the same record, hence the same imbalance.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem record_frozen (o : V) (ω : Sym2 V → Bool) {n m : ℕ} (hnm : n ≤ m)
    (hn : (clusterProcedure G o).query (recordAt G o ω n) = none) :
    recordAt G o ω m = recordAt G o ω n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    change (clusterProcedure G o).run _ ω (k+1) = _
    rw [BondProcedure.run, show (clusterProcedure G o).run _ ω k = recordAt G o ω n from ih, hn]

end MathlibExt.Probability.PercolationLocality
