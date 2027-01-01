/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterProcedure

/-! # Correctness of the tested, open, and discovered sets during exploration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Empty exploration record.** Both the tested and the open sets are $\varnothing$.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def emptyRecord (V : Type*) : BondRecord V := ⟨∅, ∅, Finset.Subset.refl _⟩

/-- **Record at stage $n$.** Start a root's cluster procedure with the empty record and make
$n$ successive updates, staying still if exploration finishes earlier.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable abbrev recordAt (o : V) (ω : Sym2 V → Bool) (n : ℕ) : BondRecord V :=
  (clusterProcedure G o).run (emptyRecord V) ω n

/-- **Exploration imbalance.** For a record with $O$ open bonds out of $T$ tested bonds, the
centered count is $O-pT$.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def recordImbalance (p : ℝ) (s : BondRecord V) : ℝ :=
  s.opened.card - p * s.tested.card

/-- **Second moment of exploration.** The centered count actualized in Bernoulli root-cluster
exploration after $n$ stages has second moment at most $p(1-p)n$, including halted histories.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem record_second_moment [Countable V] (o : V) (p : NNReal) (hp : p ≤ 1) (n : ℕ) :
    ∫ ω, (recordImbalance p (recordAt G o ω n))^2 ∂StatMech.bernoulliProductMeasure p hp ≤
      (p : ℝ) * (1 - p) * n := by
  classical
  apply BondProcedure.centered_query_second_moment _ _ _ _ _ _ _ n
  · simp [recordImbalance, emptyRecord]
  · intro s e he
    have hf := (clusterProcedure G o).fresh s e he
    have ht : e ∉ s.tested := hf
    have ho : e ∉ s.opened := fun hh => ht (s.opened_subset hh)
    obtain ⟨ht₁, ho₁⟩ := cluster_query_step G he true
    obtain ⟨ht₀, ho₀⟩ := cluster_query_step G he false
    simp only [recordImbalance, ht₁, ho₁, ht₀, ho₀, ite_true, Bool.false_eq_true, ite_false,
      Finset.card_insert_of_notMem ht, Finset.card_insert_of_notMem ho, Nat.cast_add, Nat.cast_one]
    constructor <;> ring

private theorem endpoints {e : Sym2 V} {x y : V} (hx : x ∈ e) (hy : y ∈ e)
    (hne : x ≠ y) : e = s(x, y) := by
  obtain ⟨z, rfl⟩ := hx
  obtain h | h := Sym2.mem_iff.mp hy
  · exact (hne h.symm).elim
  · rw [h]

/-- **Exploration invariants.** At every stage $n$ the open record is exactly the tested bonds
that are open in the configuration, every discovered vertex belongs to the actual root cluster,
and each tested edge touches the current set of discovered vertices.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem record_invariants (o : V) (ω : Sym2 V → Bool) (n : ℕ) : let s := recordAt G o ω n
    (∀ e, e ∈ s.opened ↔ e ∈ s.tested ∧ ω e = true) ∧
    (∀ z ∈ discovered o s, z ∈ gcluster G ω o) ∧ s.tested ⊆ touching G (discovered o s) := by
  classical
  induction n with
  | zero => simp [recordAt, BondProcedure.run, emptyRecord, discovered, self_mem_gcluster]
  | succ n ih =>
    let s := recordAt G o ω n
    let P := clusterProcedure G o
    let I (t : BondRecord V) := (∀ e, e ∈ t.opened ↔ e ∈ t.tested ∧ ω e = true) ∧
      (∀ z ∈ discovered o t, z ∈ gcluster G ω o) ∧ t.tested ⊆ touching G (discovered o t)
    change I (P.run (emptyRecord V) ω (n+1))
    rw [BondProcedure.run]
    cases hq : P.query (P.run (emptyRecord V) ω n) with
    | none => exact ih
    | some e =>
      change P.query s = some e at hq
      change I s at ih
      let t := P.step s (ω e)
      change I t
      dsimp only [I]
      obtain ⟨ht, hop⟩ := cluster_query_step G hq (ω e)
      have hf := (Finset.mem_sdiff.mp (cluster_query_mem G hq)).1
      obtain ⟨hG, x, hx, hxe⟩ := mem_touching.mp hf
      have hsub : s.opened ⊆ t.opened := by
        rw [show t.opened = _ from hop]; cases ω e <;> simp
      have hd (z : V) : z ∈ discovered o s → z ∈ discovered o t := by
        unfold discovered
        apply Finset.insert_subset_insert
        intro z hz
        obtain ⟨i, hi, hz⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨i, hsub hi, hz⟩
      refine ⟨fun i => ?_, fun z hz => ?_, fun i hi => ?_⟩
      · rw [show t.tested = _ from ht, show t.opened = _ from hop]
        by_cases he : i = e
        · subst i
          have hno : e ∉ s.opened := fun h => (P.fresh s e hq) (s.opened_subset h)
          cases ω e <;> simp [hno]
        · cases ω e <;> simp [he, ih.1 i]
      · have hold := ih.2.1
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact self_mem_gcluster _ _ _
        obtain ⟨i, hi, hzi⟩ := Finset.mem_biUnion.mp hz
        have hi' : i ∈ t.opened := hi
        rw [show t.opened = _ from hop] at hi'
        by_cases hb : ω e = true
        · rw [ite_eq_left hb] at hi'
          rcases Finset.mem_insert.mp hi' with rfl | old
          · by_cases heq : x = z
            · exact heq ▸ hold x hx
            have hed := endpoints hxe (Sym2.mem_toFinset.mp hzi) heq
            rw [hed] at hb hG
            have ha : (openSubgraph G ω).Adj x z := ⟨⟨hb, heq⟩, hG⟩
            exact (hold x hx).trans ha.reachable
          · exact hold z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, old, hzi⟩))
        · rw [ite_eq_right hb] at hi'
          exact hold z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi', hzi⟩))
      · rw [show t.tested = _ from ht] at hi
        have old : i ∈ touching G (discovered o s) := by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hf
          · exact ih.2.2 hi
        obtain ⟨hiG, z, hz, hzi⟩ := mem_touching.mp old
        exact mem_touching.mpr ⟨hiG, z, hd z hz, hzi⟩

attribute [inherit_doc emptyRecord] emptyRecord.eq_1
attribute [inherit_doc recordImbalance] recordImbalance.eq_1

end MathlibExt.Probability.PercolationLocality
