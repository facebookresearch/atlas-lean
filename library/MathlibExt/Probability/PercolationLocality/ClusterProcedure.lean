/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.QueryVariance

/-! # Exploring the incident bonds of a root's open cluster -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph ProductBondPercolation

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- **Bonds touching a finite vertex set.** Take the union, over vertices in $K$, of the
unordered pairs joining that vertex to a neighbor in the original graph.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def touching (K : Finset V) : Finset (Sym2 V) := by
  classical
  exact K.biUnion fun x => (G.neighborFinset x).image fun y => s(x, y)

variable {G} in
/-- **Membership in the touching bonds.** A pair is in this set exactly when it is a graph
edge and at least one of its endpoints is in $K$.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem mem_touching {K : Finset V} {e : Sym2 V} :
    e ∈ touching G K ↔ e ∈ G.edgeSet ∧ ∃ x ∈ K, x ∈ e := by
  classical
  constructor
  · intro he
    obtain ⟨x, hx, hi⟩ := Finset.mem_biUnion.mp he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
    exact ⟨(G.mem_neighborFinset _ _).mp hy, x, hx, Sym2.mem_mk_left _ _⟩
  · rintro ⟨he, x, hx, y, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr
      ⟨y, (G.mem_neighborFinset _ _).mpr he, rfl⟩⟩

/-- **Exploration state.** A record consists of finite sets $O\subseteq T$, with $T$ the tested
bonds and $O$ the affirmative answers.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
structure BondRecord (V : Type*) where
  /-- **Tested bonds.** The finite set $T$ of bonds inspected so far.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  tested : Finset (Sym2 V)
  /-- **Open tested bonds.** The set $O$ of bonds found open by the exploration.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  opened : Finset (Sym2 V)
  /-- **Record consistency.** The open bonds $O$ and the tested bonds $T$ satisfy $O\subseteq T$.

  Source: Local exploration data for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
  critical probability for transitive graphs of exponential growth* (§1.1, Theorem
  1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
  opened_subset : opened ⊆ tested

/-- **Discovered vertices.** Keep the root $o$ and the endpoints of all recorded open bonds.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def discovered (o : V) (s : BondRecord V) : Finset V := by
  classical
  exact insert o (s.opened.biUnion Sym2.toFinset)

/-- **Exploration frontier.** The bonds touching the currently discovered vertices outside the
set $T$ of tested bonds.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def frontier (o : V) (s : BondRecord V) : Finset (Sym2 V) := by
  classical
  exact touching G (discovered o s) \ s.tested

/-- **Select a frontier edge.** Choose an edge of the current frontier $F$ when nonempty; return
no edge when the frontier is empty.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def nextFrontier (o : V) (s : BondRecord V) : Option (Sym2 V) :=
  if h : (frontier G o s).Nonempty then some h.choose else none

/-- **Validity of the selection.** Any selected bond $e$ belongs to the current frontier.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem nextFrontier_mem {o : V} {s : BondRecord V} {e : Sym2 V}
    (he : nextFrontier G o s = some e) :
    e ∈ frontier G o s := by
  unfold nextFrontier at he
  split at he
  · rename_i hn
    exact Option.some.inj he ▸ hn.choose_spec
  · contradiction

/-- **Record a bond answer.** Insert the observed bond $e$ in the tested set and, for an open
answer, also in the open set.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def recordAnswer (s : BondRecord V) (e : Sym2 V) (b : Bool) : BondRecord V := by
  classical
  refine ⟨insert e s.tested, if b then insert e s.opened else s.opened, ?_⟩
  cases b
  · exact s.opened_subset.trans (Finset.subset_insert ..)
  · exact Finset.insert_subset_insert e s.opened_subset

/-- **Root cluster exploration.** Query an element $e$ of the frontier, halt if it is empty,
record the new bond as tested and also as open on an affirmative answer. No invariance of the
tie-breaking choice is required.

Source: Local definition for the two-ghost estimate; see [T. Hutchcroft, *Locality of the
critical probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
noncomputable def clusterProcedure (o : V) : BondProcedure (Sym2 V) (BondRecord V) := by
  classical
  exact {
    seen := BondRecord.tested
    query := nextFrontier G o
    step := fun s b => match nextFrontier G o s with | none => s | some e => recordAnswer s e b
    fresh := fun _ _ he => (Finset.mem_sdiff.mp (nextFrontier_mem G he)).2
    retain := fun s e he b => by rw [he]; exact Finset.subset_insert _ _
    record := fun s e he b => by rw [he]; exact Finset.mem_insert_self _ _ }

/-- **The next tested bond lies in the frontier.** A query at a given state is an actual edge
touching a discovered vertex $v$, and it has not already been tested.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem cluster_query_mem {o : V} {s : BondRecord V} {e : Sym2 V}
    (he : (clusterProcedure G o).query s = some e) : e ∈ frontier G o s := nextFrontier_mem G he

/-- **Halting criterion.** Whenever no bond is queried, every edge touching a discovered vertex
$v$ has been tested.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem cluster_query_halt {o : V} {s : BondRecord V} (hn : (clusterProcedure G o).query s = none) :
    touching G (discovered o s) ⊆ s.tested := by
  classical
  intro e he
  by_contra h
  have hf : (frontier G o s).Nonempty := ⟨e, Finset.mem_sdiff.mpr ⟨he, h⟩⟩
  change nextFrontier G o s = none at hn
  simp [nextFrontier, hf] at hn

/-- **Effect of a query.** Insert the selected pair $e$ in the tested set and insert it in the
open set precisely on the affirmative branch.

Source: Local proof for the two-ghost estimate; see [T. Hutchcroft, *Locality of the critical
probability for transitive graphs of exponential growth* (§1.1, Theorem
1.6)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem cluster_query_step [DecidableEq V] {o : V} {s : BondRecord V} {e : Sym2 V}
    (he : (clusterProcedure G o).query s = some e) (b : Bool) :
    ((clusterProcedure G o).step s b).tested = insert e s.tested ∧
      ((clusterProcedure G o).step s b).opened = (if b then insert e s.opened else s.opened) := by
  have hstep : (clusterProcedure G o).step s b = recordAnswer s e b := by
    change (match nextFrontier G o s with | none => s | some i => recordAnswer s i b) = _
    rw [show nextFrontier G o s = some e from he]
  rw [hstep]
  cases b <;> constructor <;> ext i <;> simp [recordAnswer]

attribute [inherit_doc discovered] discovered.eq_1
attribute [inherit_doc nextFrontier] nextFrontier.eq_1
attribute [inherit_doc recordAnswer] recordAnswer.eq_1
attribute [inherit_doc touching] touching.eq_1

end MathlibExt.Probability.PercolationLocality
