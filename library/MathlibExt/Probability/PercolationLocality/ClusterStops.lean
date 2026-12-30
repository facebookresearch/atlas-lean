/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ClusterHalting
public import MathlibExt.Probability.PercolationLocality.StoppedGhostIntegral

/-! # Positive finite stopping times of root-cluster exploration -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MeasureTheory StatMech ProductBondPercolation
open scoped NNReal

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Positive stopping event.** This event means that after $j+1$ stages the frontier is
empty and exactly $j+1$ bonds have actually been inspected.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def stopCell (o : V) (j : ℕ) : Set (Sym2 V → Bool) := {ω |
  (clusterProcedure G o).query (recordAt G o ω (j+1)) = none ∧
    (recordAt G o ω (j+1)).tested.card = j+1}

/-- **The stopping events are measurable and mutually exclusive.** For countable locally finite
bond percolation, finite stopping times $n>0$ give disjoint measurable events.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem stopCell_partition [Countable V] (o : V) :
    (∀ j, MeasurableSet (stopCell G o j)) ∧
      Pairwise (fun j k => Disjoint (stopCell G o j) (stopCell G o k)) := by
  classical
  let P := clusterProcedure G o
  let a := emptyRecord V
  constructor
  · intro j
    let U := (P.envelope a (j+1)).filter fun s => P.query s = none ∧ s.tested.card = j+1
    have heq : stopCell G o j = ⋃ s ∈ U, P.stateEvent a (j+1) s := by
      ext ω
      constructor
      · intro h
        exact Set.mem_iUnion₂.mpr ⟨_, Finset.mem_filter.mpr ⟨P.run_mem a ω _, h⟩, rfl⟩
      · intro h
        obtain ⟨s, hs, he⟩ := Set.mem_iUnion₂.mp h
        change P.run a ω (j+1) = s at he
        change P.query (P.run a ω (j+1)) = none ∧ (P.run a ω (j+1)).tested.card = j+1
        rw [he]
        exact (Finset.mem_filter.mp hs).2
    rw [heq]
    exact MeasurableSet.biUnion U.countable_toSet fun s _ => P.measurable_stateEvent a _ s
  · have ord {j k : ℕ} (hjk : j ≤ k) {ω : Sym2 V → Bool} (hj : ω ∈ stopCell G o j)
        (hk : ω ∈ stopCell G o k) : j = k := by
      have hf := record_frozen G o ω (Nat.succ_le_succ hjk) hj.1
      exact Nat.succ.inj (hj.2.symm.trans ((congrArg (fun s => s.tested.card) hf.symm).trans hk.2))
    intro i j hij
    exact Set.disjoint_left.mpr fun ω hi hj => hij ((le_total i j).elim (fun h => ord h hi hj)
      (fun h => (ord h hj hi).symm))

/-- **Finite cluster carrier.** Take the vertex set of the open root cluster as a finite set when
finite, or the empty set $\varnothing$ when infinite.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def finiteCarrier (o : V) (ω : Sym2 V → Bool) : Finset V := by
  classical
  exact if hf : (gcluster G ω o).Finite then hf.toFinset else ∅

/-- **Terminal record of a finite cluster.** For a finite root cluster, its record contains all
touching bonds and, among them, exactly the open ones. An infinite cluster is represented by the
record $(\varnothing,\varnothing)$.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def terminalRecord (o : V) (ω : Sym2 V → Bool) : BondRecord V := by
  classical
  let F := touching G (finiteCarrier G o ω)
  exact ⟨F, F.filter (fun e => ω e = true), Finset.filter_subset ..⟩

/-- **The terminal record agrees at every finite stop.** At a stopping time $n>0$ the record
found by the algorithm is precisely the one defined from the actual finite cluster.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem terminalRecord_at_stop (o : V) (j : ℕ) {ω : Sym2 V → Bool} (hj : ω ∈ stopCell G o j) :
    terminalRecord G o ω = recordAt G o ω (j+1) := by
  classical
  let s := recordAt G o ω (j+1)
  obtain ⟨hk, he⟩ := cluster_at_halt G o ω (j+1) hj.1
  have hfin : (gcluster G ω o).Finite := hk ▸ (discovered o s).finite_toSet
  have hcarrier : finiteCarrier G o ω = discovered o s := by
    unfold finiteCarrier
    rw [dite_eq_left hfin]; exact Finset.coe_inj.mp (hfin.coe_toFinset.trans hk.symm)
  have htested : (terminalRecord G o ω).tested = s.tested := by
    change touching G (finiteCarrier G o ω) = _
    rw [hcarrier]; exact he.symm
  have hopen : (terminalRecord G o ω).opened = s.opened := by
    ext e
    change e ∈ (touching G (finiteCarrier G o ω)).filter _ ↔ _
    rw [Finset.mem_filter, ← show (terminalRecord G o ω).tested =
        touching G (finiteCarrier G o ω) from rfl,
      htested]
    exact ((record_invariants G o ω (j+1)).1 e).symm
  have extR (x y : BondRecord V) (ht : x.tested = y.tested) (ho : x.opened = y.opened) : x = y := by
    cases x; cases y; congr
  exact extR _ _ htested hopen

attribute [inherit_doc finiteCarrier] finiteCarrier.eq_1
attribute [inherit_doc terminalRecord] terminalRecord.eq_1

end MathlibExt.Probability.PercolationLocality
