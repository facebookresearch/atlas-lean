/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Compactness.LocallyFinite
public import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Tactic

/-! # Compact and countably compact tests for local finiteness -/

public section

open Set Filter Function Topology

namespace FiniteFamilyTest

variable {X ι : Type*} [TopologicalSpace X]

/-- **Countably compact sets meet only finitely many members of a locally finite family.**
If $K$ is countably compact and $(A_i)$ is locally finite in the ambient space, then
only finitely many indices satisfy $K\cap A_i\ne\varnothing$. No covering assumption is needed.

Source: The sequentially compact cover case is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.10x, p. 103. The relative countably compact version is derived here. -/
theorem finite_hits {K : Set X} (hc : IsCountablyCompact K) {A : ι → Set X}
    (hl : LocallyFinite A) : {i | (A i ∩ K).Nonempty}.Finite := by
  classical
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  choose u hu using fun n : ℕ ↦ (e n).property
  obtain ⟨x, _, hx⟩ := hc.seq_clusterPt u (.of_forall fun n ↦ (hu n).2)
  obtain ⟨V, hv, hfin⟩ := hl x
  have hfreq := mapClusterPt_iff_frequently.mp hx V hv
  have fin := hfin.preimage (Subtype.val_injective.comp e.injective).injOn
  exact (Nat.frequently_atTop_iff_infinite.mp hfreq) (fin.subset fun n hn ↦ ⟨u n, (hu n).1, hn⟩)

/-- **Countable compactness is characterized by locally finite sequences of sets.**
A space is countably compact if and only if each locally finite sequence of arbitrary subsets
has only finitely many nonempty terms. No separation axiom is needed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.10x, p. 103, where finiteness of locally finite covers of sequentially compact
spaces is posed as an exercise. The converse and the sequence test are not stated there. -/
theorem countablyCompact_iff (X : Type*) [TopologicalSpace X] : CountablyCompactSpace X ↔
    ∀ A : ℕ → Set X, LocallyFinite A → {n | (A n).Nonempty}.Finite := by
  constructor
  · intro h A hl; simpa using finite_hits h.isCountablyCompact_univ hl
  · intro h
    constructor
    apply IsCountablyCompact.of_seq_clusterPt
    intro u _
    by_contra! bad
    have loc : LocallyFinite (fun n ↦ ({u n} : Set X)) := by
      intro x
      have hn : ¬ MapClusterPt x atTop u := by simpa using bad x
      rw [mapClusterPt_iff_frequently] at hn
      push Not at hn
      obtain ⟨V, hv, he⟩ := hn
      obtain ⟨N, hN⟩ := eventually_atTop.mp he
      refine ⟨V, hv, (finite_lt_nat N).subset fun n hit ↦ ?_⟩
      exact lt_of_not_ge fun hge ↦ hN n hge (singleton_inter_nonempty.mp hit)
    have hf := h _ loc
    exact (infinite_univ : (univ : Set ℕ).Infinite) (by simpa using hf)

/-- **Compact sets detect local finiteness in first-countable spaces.**
In a first-countable space, an indexed family of arbitrary subsets is locally finite if and only
if every compact subset meets only finitely many indices.

Source: The forward implication is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19x, Problem 19.8x, p. 103. The first-countable converse is derived here. -/
theorem locallyFinite_iff [FirstCountableTopology X] (A : ι → Set X) : LocallyFinite A ↔
    ∀ K : Set X, IsCompact K → {i | (A i ∩ K).Nonempty}.Finite := by
  classical
  refine ⟨fun hl _ hk ↦ hl.finite_nonempty_inter_compact hk, fun h x ↦ ?_⟩
  by_contra! bad
  obtain ⟨B, hb⟩ := (𝓝 x).exists_antitone_basis
  -- Choose successively smaller basis neighborhoods and never use the same index twice.
  let P (p : ℕ × ι) := (A p.2 ∩ B p.1).Nonempty
  let R (a b : ℕ × ι) := a.1 < b.1 ∧ a.2 ≠ b.2
  have step (s : Finset (ℕ × ι)) (_ : ∀ p ∈ s, P p) : ∃ q, P q ∧ ∀ p ∈ s, R p q := by
    let m := s.sup Prod.fst + 1
    obtain ⟨i, hi, fresh⟩ := (bad _ (hb.mem m)).exists_notMem_finset (s.image Prod.snd)
    exact ⟨(m, i), hi, fun p hp ↦ ⟨Nat.lt_succ_of_le (Finset.le_sup hp),
      fun e ↦ fresh (Finset.mem_image.mpr ⟨p, hp, e⟩)⟩⟩
  obtain ⟨g, hg, hrel⟩ := exists_seq_of_forall_finset_exists P R step
  choose u hu using hg
  have inc : StrictMono fun n ↦ (g n).1 := fun _ _ hn ↦ (hrel _ _ hn).1
  have inj : Injective fun n ↦ (g n).2 := by
    intro i j e; rcases lt_trichotomy i j with h | h | h
    · exact ((hrel _ _ h).2 e).elim
    · exact h
    · exact ((hrel _ _ h).2 e.symm).elim
  have conv := hb.tendsto fun n ↦ hb.antitone (inc.id_le n) (hu n).2
  have hf := h _ conv.isCompact_insert_range
  apply (infinite_range_of_injective inj).not_finite
  exact hf.subset (by rintro _ ⟨n, rfl⟩; exact ⟨u n, (hu n).1, Or.inr (mem_range_self n)⟩)

end FiniteFamilyTest
