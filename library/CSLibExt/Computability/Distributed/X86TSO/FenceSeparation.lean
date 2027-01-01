/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.X86TSO.Axiomatic

/-!
# MFENCE separation and sequential consistency

Assume a strict total memory order satisfying the read and ordering constraints. Separating
every store from its later loads by an MFENCE makes the restriction of that order to
memory accesses sequentially consistent.
-/

@[expose] public section

namespace Cslib.Distributed.X86TSO

variable {E P A R V : Type*}

/-- For a memory read, adjoining the program-order previous writes does not change the
memory-order previous writes if memory order preserves all stores before that read. -/
theorem EventStructure.previousWrites_union_eq (S : EventStructure E P A R V)
    (mo : E → E → Prop) (r : E) (hr : r ∈ S.memReads)
    (before : ∀ w ∈ S.memWrites, S.po w r → mo w r) :
    S.previousWrites mo r ∪ S.previousWrites S.po r = S.previousWrites mo r := by
  apply Set.union_eq_self_of_subset_right
  rintro w ⟨⟨l, v, hw⟩, hp, loc⟩
  obtain ⟨a, u, ha⟩ := hr
  have eq : l = .mem a := by simpa [hw, ha, Action.loc] using loc
  subst l
  exact ⟨⟨_, v, hw⟩, before w ⟨a, v, hw⟩ hp, loc⟩

/-- A finite trace of memory accesses and MFENCEs with program and memory orders.
Occurrences are elements of `E`, so two occurrences can carry the same action.
Finiteness restricts the model to finite executions even though the order argument
only uses the read and ordering constraints. -/
structure FenceTrace (E P A V : Type*) [_finite : Finite E] where
  /-- The executing thread of each occurrence. -/
  thread : E → P
  /-- A load or store with address and value, or an MFENCE. The register type is empty. -/
  action : E → Action (Location P A Empty) V
  /-- The initial value at every address. -/
  initial : A → V
  /-- Strict program order. -/
  po : E → E → Prop
  /-- Strict memory order, including fences. -/
  mo : E → E → Prop
  /-- Program order is irreflexive and transitive. -/
  program : IsStrictOrder E po
  /-- Program order compares only occurrences on the same thread. -/
  same_thread : ∀ i j, po i j → thread i = thread j
  /-- Each thread's distinct occurrences are comparable in program order. -/
  thread_total : ∀ i j, i ≠ j → thread i = thread j → po i j ∨ po j i
  /-- Memory order is a strict total order on all occurrences. -/
  memory : IsStrictTotalOrder E mo

namespace FenceTrace

variable [Finite E] (T : FenceTrace E P A V)

/-- The underlying event structure. A single index per thread places all program
edges in the causality relation. There are no locked instructions. -/
def events : EventStructure E P A Empty V where
  proc := T.thread
  poi := fun _ => 0
  action := T.action
  intraCausality := T.po
  atomicity := ∅

/-- The event structure and the trace have exactly the same program order. -/
theorem events_po : T.events.po = T.po := by
  funext i j
  simp [events, EventStructure.po]

/-- Given the eligible stores to address `a`, the load returns the initial value if the
set is empty and otherwise the value of its greatest member in memory order. -/
def Returns (a : A) (v : V) (writes : Set E) : Prop :=
  (writes = ∅ ∧ v = T.initial a) ∨
    ∃ s ∈ writes, T.action s = .write (.mem a) v ∧ ∀ t ∈ writes, t = s ∨ T.mo t s

/-- The required ordering, read and MFENCE constraints for a strict total memory order. -/
structure Constraints : Prop where
  /-- Preserve program order from a load to a load or store. -/
  read_order : ∀ r ∈ T.events.memReads, ∀ e ∈ T.events.memAccesses, T.po r e → T.mo r e
  /-- Preserve program order between stores. -/
  write_order : ∀ s ∈ T.events.memWrites, ∀ t ∈ T.events.memWrites, T.po s t → T.mo s t
  /-- A load considers same-address stores preceding it in memory or program order. -/
  read_value : ∀ r a v, T.action r = .read (.mem a) v →
    T.Returns a v (T.events.previousWrites T.mo r ∪ T.events.previousWrites T.events.po r)
  /-- An MFENCE follows earlier accesses and precedes later accesses on its thread. -/
  fence_order : ∀ f ∈ T.events.mfences, ∀ e ∈ T.events.memAccesses,
    (T.po e f → T.mo e f) ∧ (T.po f e → T.mo f e)

/-- Every store followed in program order by a load has an intervening MFENCE,
regardless of the two addresses. -/
def Separated : Prop :=
  ∀ s ∈ T.events.memWrites, ∀ r ∈ T.events.memReads, T.po s r →
    ∃ f ∈ T.events.mfences, T.po s f ∧ T.po f r

/-- On accesses, memory order preserves program order. Each load reads the last
preceding store to its address in memory order, or the initial value if none exists. -/
def SequentiallyConsistent : Prop :=
  (∀ i ∈ T.events.memAccesses, ∀ j ∈ T.events.memAccesses, T.po i j → T.mo i j) ∧
    ∀ r a v, T.action r = .read (.mem a) v → T.Returns a v (T.events.previousWrites T.mo r)

/-- In a finite trace satisfying the ordering, read and MFENCE constraints, separating
each store by an MFENCE from every load after it in program order makes the strict
memory order sequentially consistent on loads and stores.

Source: A. Linden and P. Wolper, "A Verification-Based Approach to Memory Fence Insertion
in Relaxed Memory Systems", SPIN 2011, LNCS 6823, Springer, 2011, Section 2, TSO constraints
1–4, and Section 4, Lemma 1 and its proof,
<https://orbi.uliege.be/bitstream/2268/91581/1/LW%20SPIN2011.pdf> (not read; unverified)
-/
theorem sequentiallyConsistent_of_separated (h : T.Constraints) (sep : T.Separated) :
    T.SequentiallyConsistent := by
  have ordered : ∀ i ∈ T.events.memAccesses, ∀ j ∈ T.events.memAccesses, T.po i j → T.mo i j := by
    intro i hi j hj hp
    rcases hi with ri | wi
    · exact h.read_order i ri j hj hp
    rcases hj with rj | wj
    · obtain ⟨f, hf, hif, hfj⟩ := sep i wi j rj hp
      exact T.memory.trans i f j ((h.fence_order f hf i (.inr wi)).1 hif)
        ((h.fence_order f hf j (.inl rj)).2 hfj)
    · exact h.write_order i wi j wj hp
  refine ⟨ordered, ?_⟩
  intro r a v hr
  have read : r ∈ T.events.memReads := ⟨a, v, hr⟩
  have value := h.read_value r a v hr
  rw [T.events.previousWrites_union_eq T.mo r read] at value
  · exact value
  · rw [T.events_po]
    exact fun w hw => ordered w (.inr hw) r (.inl read)

end FenceTrace

end Cslib.Distributed.X86TSO
