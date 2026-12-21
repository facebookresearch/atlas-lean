/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.OneSidedCrossing.Contributions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Tauto

/-!
# Exact subset optimization of an ordered-pair matrix

Each subset stores one best cost and one attaining order. On the next cardinality layer,
try each possible final vertex and look up the already finished subset with that vertex
removed. A materialized binary trie indexes subsets by their membership decisions in the
original bank; tied optimal orders do not spawn additional states.
-/

public section

namespace Cslib.Algorithms.Lean.OneSidedCrossing

open Finset
variable {β : Type*} [DecidableEq β]

private inductive Cube (β : Type*) where
  | cell (z : (ℕ × List β))
  | fork (skip take : Cube β)

private def tabulate (f : Finset β → (ℕ × List β)) : List β → Finset β → Cube β
  | [],S => .cell (f S)
  | a::xs,S => .fork (tabulate f xs S) (tabulate f xs (insert a S))

private def readAt (S : Finset β) : List β → Cube β → (ℕ × List β)
  | a::xs,.fork l r => readAt S xs (if a ∈ S then r else l)
  | _,.cell z => z
  | [],.fork _ _ => (0,[])

private theorem read_tab (f : Finset β → (ℕ × List β)) (W : List β) (S acc : Finset β) :
    readAt S W (tabulate f W acc) = f (acc ∪ (S ∩ W.toFinset)) := by
  induction W generalizing acc with
  | nil => simp [readAt,tabulate]
  | cons x xs ih =>
    by_cases h : x ∈ S <;> simp only [tabulate,readAt,List.toFinset_cons,ite_eq_left,ite_eq_right,h,
      not_false_eq_true,ih] <;> congr 1 <;> ext y <;> simp <;> grind

private lemma lookup_done (f : Finset β → (ℕ × List β)) {W : List β} {S} (sub : S ⊆ W.toFinset) :
    readAt S W (tabulate f W ∅) = f S := by simp [read_tab,inter_eq_left.mpr sub]

private def trial (c : β → β → ℕ) (W : List β) (D : Cube β) (S : Finset β) (x : β) : (ℕ × List β) :=
  let R := S.erase x
  let old := readAt R W D
  (old.1 + ∑ a ∈ R, c a x, old.2 ++ [x])

private def stage (c : β → β → ℕ) (W : List β) : ℕ → Cube β
  | 0 => tabulate (fun _ => (0,[])) W ∅
  | k+1 =>
    let D := stage c W k
    tabulate (fun S => if S.card = k+1 then
      (((W.filter fun x => decide (x ∈ S)).map (trial c W D S)).minOn? Prod.fst).getD (0,[])
      else readAt S W D) W ∅

private def Good (c : β → β → ℕ) (S : Finset β) (z : (ℕ × List β)) := z.2.Nodup ∧ z.2.toFinset = S ∧
  value c z.2 = z.1 ∧ ∀ q : List β, q.Nodup → q.toFinset = S → z.1 ≤ value c q

private theorem prefix_sum (c : β → β → ℕ) (l : List β) (nd : l.Nodup) (x : β) :
    (l.map (fun a => c a x)).sum = ∑ a ∈ l.toFinset, c a x := (List.sum_toFinset _ nd).symm

private theorem stage_ok (c : β → β → ℕ) (W : List β) (k : ℕ) (S : Finset β) (sub : S ⊆ W.toFinset)
    (cards : S.card ≤ k) : Good c S (readAt S W (stage c W k)) := by
  induction k generalizing S with
  | zero =>
    have eq := card_eq_zero.mp (show S.card = 0 by omega); subst S
    rw [stage,lookup_done _ sub]; refine ⟨by simp,rfl,rfl,fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [stage,lookup_done _ sub]
    split
    next size =>
      let D := stage c W k; let opts := (W.filter (fun x => decide (x ∈ S))).map (trial c W D S)
      have present {x} (hx : x ∈ S) : trial c W D S x ∈ opts := List.mem_map_of_mem
        (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hx),decide_eq_true hx⟩)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
      have ne := List.ne_nil_of_mem (present hy); let win := opts.minOn Prod.fst ne
      change Good c S ((opts.minOn? Prod.fst).getD (0,[])); rw [List.minOn?_eq_some_minOn ne]
      change Good c S win
      obtain ⟨x,m,eq⟩ := List.mem_map.mp (show win ∈ opts from List.minOn_mem)
      have hx := of_decide_eq_true (List.mem_filter.mp m).2
      have child {t} (ht : t ∈ S) : Good c (S.erase t) (readAt (S.erase t) W D) :=
        ih _ ((erase_subset ..).trans sub) (by rw [card_erase_of_mem ht,size]; omega)
      obtain ⟨nd,used,cost,_⟩ := child hx
      have fresh : x ∉ (readAt (S.erase x) W D).2 := by
        intro mem; have := List.mem_toFinset.mpr mem; rw [used] at this; simp at this
      refine ⟨?_,?_,?_,?_⟩
      · rw [← eq]; exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨fresh,nd⟩)
      · rw [← eq]; simp [trial,used,insert_erase hx]
      · rw [← eq]; simp only [trial,value_snoc,prefix_sum c _ nd,cost,used]
      · intro q distinct cover
        induction q using List.reverseRecOn with
        | nil => simp at cover; subst S; simp at size
        | append_singleton l t _ =>
          obtain ⟨new,tail⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp distinct)
          have ins : insert t l.toFinset = S := by simpa using cover
          have ht : t ∈ S := ins ▸ mem_insert_self ..
          have setEq : l.toFinset = S.erase t := by rw [← ins,erase_insert (by simpa using new)]
          have best := (child ht).2.2.2 l tail setEq
          have cmp := List.apply_minOn_le_of_mem (f := Prod.fst) (present ht)
          rw [value_snoc,prefix_sum c l tail,setEq]
          exact cmp.trans (Nat.add_le_add_right best _)
    next neq => exact ih S sub (by omega)

/-- **Read one cardinality-layer optimum.** Query the materialized table through the
layer for the given subset. Its members must come from the free bank for the cell to
have its mathematical interpretation.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Eq. (3), p.
6](https://arxiv.org/pdf/2409.01942v1#page=6), for the optimum on a free subset; the routed
table and witness are supplied here. -/
def subsetOrder (c : β → β → ℕ) (W : List β) (S : Finset β) : ℕ × List β :=
  readAt S W (stage c W S.card)

/-- **The subset cell is attained and optimal on precisely its labels.** Every other
nonrepeating order of these labels is a competitor, not only prefixes of a selected
full-bank optimum.

Source: classical subset recurrence of S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum
Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Eq. (3), p.
6](https://arxiv.org/pdf/2409.01942v1#page=6). -/
theorem subsetOrder_spec (c : β → β → ℕ) (W : List β) (S : Finset β) (sub : S ⊆ W.toFinset) :
    let z := subsetOrder c W S
    z.2.Nodup ∧ z.2.toFinset = S ∧ value c z.2 = z.1 ∧
      ∀ q : List β, q.Nodup → q.toFinset = S → z.1 ≤ value c q := stage_ok c W _ S sub le_rfl

/-- **A minimum order for a directed matrix on the free bank.** Store one witness per
subset, appending each possible last vertex to an optimal order of the remainder. Labels
in the result are the supplied labels, not re-numbered positions.

Source: S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum Algorithms for One-Sided Crossing
Minimization*, arXiv:2409.01942v1 (2024), [Eq. (3), p.
6](https://arxiv.org/pdf/2409.01942v1#page=6), with the second block a singleton; this is a
classical, not quantum, table. -/
def minimumOrder (c : β → β → ℕ) (W : List β) : ℕ × List β :=
  readAt W.toFinset W (stage c W W.length)

/-- **Optimality over every permutation of a duplicate-free bank.** The recovered order
contains every supplied label, including isolates, and attains the reported cost. No
competing permutation has lower cost. Repeated input labels are not covered by this claim.

Source: the singleton-last recurrence of S. Caroppo, G. Da Lozzo and G. Di Battista, *Quantum
Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1 (2024), [Eq.
(3)](https://arxiv.org/pdf/2409.01942v1#page=6). The original-label reconstruction and
all-permutations proof are given here. -/
theorem minimumOrder_spec (c : β → β → ℕ) {W : List β} (nd : W.Nodup) :
    let z := minimumOrder c W
    z.2.Perm W ∧ value c z.2 = z.1 ∧ ∀ q, q.Perm W → z.1 ≤ value c q := by
  obtain ⟨distinct,used,cost,all⟩ := stage_ok c W W.length W.toFinset Subset.rfl W.toFinset_card_le
  have same : ∀ x, x ∈ (minimumOrder c W).2 ↔ x ∈ W := by
    intro x; simpa [minimumOrder] using Finset.ext_iff.mp used x
  exact ⟨List.perm_ext_iff_of_nodup distinct nd |>.mpr same,cost,fun q perm =>
    all q (perm.nodup_iff.mpr nd) (by ext x; simpa using (perm.mem_iff (a := x)))⟩

/-- **Certificate for achieving the cheaper-direction bound.** The minimum equals the
sum of the cheaper pair costs exactly when one permutation respects all strict pair
preferences simultaneously; ties impose no constraint.

Source: criterion derived here from the ordered-block identity of S. Caroppo, G. Da Lozzo and G.
Di Battista, *Quantum Algorithms for One-Sided Crossing Minimization*, arXiv:2409.01942v1
(2024), [Lemma 3, p. 5](https://arxiv.org/pdf/2409.01942v1#page=5). -/
theorem optimum_hits_bound_iff (c : β → β → ℕ) (W : List β) (nd : W.Nodup) :
    (minimumOrder c W).1 = value (fun a b => min (c a b) (c b a)) W ↔
      ∃ q : List β, q.Perm W ∧ q.Pairwise (fun a b => c a b ≤ c b a) := by
  obtain ⟨perm,eq,best⟩ := minimumOrder_spec c nd; constructor
  · intro hit; exact ⟨_,perm,(hits_bound_iff c perm).mp (eq.trans hit)⟩
  · rintro ⟨q,pq,order⟩; apply le_antisymm
    · exact (best q pq).trans_eq ((hits_bound_iff c pq).mpr order)
    · exact (pair_lower_bound c perm.symm).trans_eq eq

end Cslib.Algorithms.Lean.OneSidedCrossing
