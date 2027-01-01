/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.Transposition.Simplification
public import CSLibExt.Bioinformatics.Rearrangement.Transposition.SingleMoves
import Mathlib.Order.Fin.Basic

/-!
# Charging legal moves to the odd-cycle deficit

Suppose every unsorted simple framed permutation admits a nonempty sequence of `k` legal moves
that gains `Δ` odd cycles with `4k ≤ 3Δ`. Then every framed permutation of `n` interior entries
can be sorted within three quarters of its odd-cycle deficit `n + 1 - c_odd`.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph

open MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

private theorem oddCycles_le (n : ℕ) (p : List ℕ) : oddCycles n p ≤ n + 1 := by
  classical
  unfold oddCycles
  simpa [Nat.card_Icc] using (Finset.card_filter_le (Finset.Icc 1 (n + 1)) _)

private theorem le_of_full_oddCycles {n : ℕ} {p : List ℕ} (h : oddCycles n p = n + 1)
    {i j : ℕ} (hi : i ∈ Finset.Icc 1 (n + 1)) (hj : j ∈ cycleOf n p i) : i ≤ j := by
  classical
  unfold oddCycles at h
  have hcard : (Finset.Icc 1 (n + 1)).card = n + 1 := by simp [Nat.card_Icc]
  have heq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hcard.trans h.symm).le
  rw [← heq] at hi
  exact (Finset.mem_filter.1 hi).2.1 j hj

private theorem idxOf_lt_succ_of_full {n : ℕ} {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) (h : oddCycles n p = n + 1) {x : ℕ} (hx : x < n + 1) :
    p.idxOf x < p.idxOf (x + 1) := by
  obtain ⟨_, hperm, hfirst, hlast⟩ := hp
  have index (v : ℕ) (hv : v < n + 2) : p.idxOf v < p.length :=
    List.idxOf_lt_length_iff.2 (hperm.mem_iff.2 (List.mem_range.2 (hlen ▸ hv)))
  have entry (v : ℕ) (hv : v < n + 2) : p.getD (p.idxOf v) 0 = v := by
    rw [List.getD_eq_getElem _ _ (index v hv), List.getElem_idxOf]
  have e := entry x (by omega)
  have en := entry (x + 1) (by omega)
  have ix := index x (by omega)
  have ixn := index (x + 1) (by omega)
  change p.getD (p.length - 1) 0 = p.length - 1 at hlast
  change p.getD 0 0 = 0 at hfirst
  have hi : p.idxOf x ≠ p.length - 1 := by intro eq; rw [eq, hlast] at e; omega
  have hj : p.idxOf (x + 1) ≠ 0 := by intro eq; rw [eq, hfirst] at en; omega
  classical
  apply le_of_full_oddCycles h (Finset.mem_Icc.2 (by omega) : p.idxOf x + 1 ∈ _)
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_Icc.2 (by omega), 1, ?_⟩
  simp only [Function.iterate_one, cycleSucc, Nat.add_sub_cancel, e]

/-- At zero odd-cycle deficit the framed list is the identity. -/
theorem eq_range_of_full_oddCycles {n : ℕ} {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) (h : oddCycles n p = n + 1) : p = List.range (n + 2) := by
  have bound (x : Fin (n + 2)) : p.idxOf x.val < p.length :=
    List.idxOf_lt_length_iff.2 (hp.2.1.mem_iff.2 (List.mem_range.2 (by simp [hlen])))
  let pos (x : Fin (n + 2)) : Fin (n + 2) := ⟨p.idxOf x.val, by simpa [hlen] using bound x⟩
  have hm : StrictMono pos := Fin.strictMono_iff_lt_succ.2 fun x =>
    idxOf_lt_succ_of_full hlen hp h x.isLt
  apply List.ext_getElem (by simpa using hlen)
  intro i hi _
  let x : Fin (n + 2) := ⟨i, hlen ▸ hi⟩
  have he : p.idxOf i = i := congrArg Fin.val (congrFun hm.eq_id x)
  rw [List.getElem_range]
  simpa only [he] using (List.getElem_idxOf (x := i) (xs := p) (bound x))

/-- The three cut positions of a block exchange. -/
abbrev Cut := ℕ × ℕ × ℕ

/-- Strictly increasing cut positions between the fixed framing entries. -/
def Legal (n : ℕ) (o : Cut) : Prop :=
  0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ n + 1

/-- Apply a sequence of adjacent block exchanges from left to right. -/
def applyCuts (ops : List Cut) (p : List ℕ) : List ℕ :=
  ops.foldl (fun l o => transposition l o.1 o.2.1 o.2.2) p

-- A cluster is charged against the odd cycles it creates, not its number of breakpoints.
/-- A nonempty legal sequence paid for by the gain in odd cycles. -/
def HasImprovement (n : ℕ) (p : List ℕ) : Prop :=
  ∃ ops : List Cut, ops ≠ [] ∧ (∀ o ∈ ops, Legal n o) ∧
    (applyCuts ops p).length = n + 2 ∧ WellFormed (applyCuts ops p, 0) ∧
    4 * ops.length + 3 * oddCycles n p ≤ 3 * oddCycles n (applyCuts ops p)

/-- A legal cut gaining two odd cycles is an efficient nonempty step. -/
theorem improve_of_one {n : ℕ} {p : List ℕ} (hlen : p.length = n + 2)
    (hp : WellFormed (p, 0)) {o : Cut} (ho : Legal n o)
    (hc : oddCycles n p + 2 ≤ oddCycles n (transposition p o.1 o.2.1 o.2.2)) : HasImprovement n p :=
        by
  obtain ⟨hi, hij, hjk, hk⟩ := ho
  have h := (Framed.of_wellFormed hlen hp).after hi hij hjk hk
  refine ⟨[o], by simp, ?_, h.length_eq, h.toWF, ?_⟩
  · intro u hu
    simpa only [List.mem_singleton.1 hu, Legal] using And.intro hi (And.intro hij (And.intro hjk
        hk))
  · change 4 * 1 + 3 * oddCycles n p ≤ 3 * oddCycles n (transposition p o.1 o.2.1 o.2.2)
    omega

/-- Efficient steps on simple permutations suffice: project each sorting budget and induct on the
deficit. -/
theorem bound_of_simple_steps
    (step : ∀ N (q : List ℕ), q.length = N + 2 → WellFormed (q, 0) → q ≠ List.range (N + 2) →
      (∀ i ∈ Finset.Icc 1 (N + 1), (cycleOf N q i).card ≤ 3) → HasImprovement N q)
    (n : ℕ) {p : List ℕ} (hlen : p.length = n + 2) (hp : WellFormed (p, 0)) :
    ∃ m, SortingByTranspositionsFeasible (p, m) ∧ 4 * m + 3 * oddCycles n p ≤ 3 * (n + 1) := by
  obtain ⟨N, q, len, wf, simple, same, proj⟩ := exists_equivalent_simple hlen hp
  by_cases hid : q = List.range (N + 2)
  · have hc := oddCycles_le n p
    refine ⟨0, proj 0 ⟨[], by simp, by simp, ?_⟩, by omega⟩
    simpa only [List.foldl_nil, len] using hid
  obtain ⟨ops, hne, hleg, len', wf', cost⟩ := step N q len wf hid simple
  have hpos := List.length_pos_iff.mpr hne
  have hnlt : N + 1 - oddCycles N (applyCuts ops q) < n + 1 - oddCycles n p := by
    have hbound := oddCycles_le N (applyCuts ops q)
    omega
  obtain ⟨m, ⟨tail, ht, hv, hs⟩, hm⟩ := bound_of_simple_steps step N len' wf'
  simp only [len'] at hv hs
  refine ⟨ops.length + m, proj _ ⟨ops ++ tail, ?_, ?_, ?_⟩, by omega⟩
  · simp only [List.length_append]; omega
  · intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · simpa only [len, show N + 2 - 1 = N + 1 by omega, Legal] using hleg o ho
    · simpa only [len] using hv o ho
  · simpa only [applyCuts, List.foldl_append, len] using hs
termination_by n + 1 - oddCycles n p
decreasing_by exact hnlt

end WantedExt.Biology.ComputationalBiology.TranspositionWanted.CycleGraph
