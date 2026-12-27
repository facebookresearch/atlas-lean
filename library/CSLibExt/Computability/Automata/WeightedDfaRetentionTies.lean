/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Highest retained reward of an accepted subsequence, with ties -/

@[expose] public section
namespace RetainedScore

/-- **List the rewards of all accepted retention masks, with multiplicity.**
A mask either omits or retains each position of the input. Retaining advances the DFA
and adds that position's natural reward. Equal words or rewards from different masks
have separate list entries. The empty mask tests the current state for acceptance.
`scores_eq_masks` identifies this list with the rewards of the accepted sublists.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, DFA evaluation, pp. 23–25; §2.10, subsequences, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines DFA
acceptance and deletion subsequences. Proved here. -/
def scores {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    List (A × Nat) → Q → List Nat
  | [],q => if q ∈ M.accept then [0] else []
  | (a,z)::w,q => scores M w q ++ (scores M w (M.step q a)).map (z+·)

/-- **Return the number of accepted masks of exactly the specified reward.**
A zero-weight position may be retained or omitted. The two possibilities remain distinct
when their continuation states coincide. The state space need not be finite.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, DFA evaluation, pp. 23–25; §2.10, subsequences, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines DFA
acceptance and deletion subsequences. Proved here. -/
def count {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] :
    List (A × Nat) → Q → Nat → Nat
  | [],q,k => if q ∈ M.accept ∧ k=0 then 1 else 0
  | (a,z)::w,q,k => count M w q k + if z≤k then count M w (M.step q a) (k-z) else 0

/-- **Report the highest feasible reward and the number of masks achieving it.**
The reward search is bounded by the total input weight. None denotes infeasibility;
a successful zero score always has a positive count.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, DFA evaluation, pp. 23–25; §2.10, subsequences, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines DFA
acceptance and deletion subsequences. Proved here. -/
def optimum {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List (A × Nat))
    (q : Q) : Option (Nat × Nat) :=
  let candidates := (Finset.range ((w.map Prod.snd).sum+1)).filter (fun k => 0<count M w q k)
  if h : candidates.Nonempty then some (candidates.max' h,count M w q (candidates.max' h)) else none

/-- **The reported maximum is attained, and its multiplicity is the exact number of optimal masks.**
For every weighted input and starting state of a DFA with a decidable acceptance test,
each exact-score count equals its multiplicity in `scores`, which by `scores_eq_masks` is the
number of accepted masks of that reward. The maximum result is absent precisely when no
retention mask is accepted. For an attained maximum all smaller scores
are irrelevant to the number of ties.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, DFA evaluation, pp. 23–25; §2.10, subsequences, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines DFA
acceptance and deletion subsequences. Proved here. -/
theorem ties {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List (A × Nat))
    (q : Q) :
    (∀ k, count M w q k=(scores M w q).count k) ∧
    (optimum M w q=none ↔ scores M w q=[]) ∧ ∀ k n, optimum M w q=some (k,n) ↔
      k ∈ scores M w q ∧ (∀ x ∈ scores M w q,x≤k) ∧ n=(scores M w q).count k := by
  have law (s : List (A × Nat)) (p : Q) (k : Nat) : count M s p k=(scores M s p).count k := by
    induction s generalizing p k with
    | nil => by_cases e : p ∈ M.accept <;> by_cases z : k=0 <;> simp [count,scores,e,z,eq_comm]
    | cons b s ih => rcases b with ⟨a,z⟩
                     have shifted (xs : List Nat) : (xs.map (z+·)).count k=
                         if z≤k then xs.count (k-z) else 0 := by
                       induction xs with
                       | nil => simp
                       | cons u xs hyp => by_cases eq : z+u=k <;> by_cases le : z≤k <;>
                           simp_all [List.count_cons] <;> grind
                     simp [count,scores,ih,shifted]
  have cap (s : List (A × Nat)) (p : Q) (k : Nat) (mem : k ∈ scores M s p) :
      k≤(s.map Prod.snd).sum := by
    induction s generalizing p k with
    | nil => by_cases e : p ∈ M.accept <;> simp_all [scores]
    | cons x s ih => obtain ⟨a,z⟩ := x; simp only [scores,List.mem_append,List.mem_map] at mem
                     simp only [List.map_cons,List.sum_cons]
                     rcases mem with m|⟨u,m,rfl⟩ <;> have := ih _ _ m <;> omega
  let C := (Finset.range ((w.map Prod.snd).sum+1)).filter (fun k => 0<count M w q k)
  have mem (k : Nat) : k ∈ C ↔ k ∈ scores M w q := by
    simpa [C,law,List.count_pos_iff] using (cap w q k)
  refine ⟨law w q,?_⟩
  by_cases exists' : C.Nonempty
  · let k := C.max' exists'; have hit := (mem k).1 (C.max'_mem exists')
    have bound (x) (m : x ∈ scores M w q) : x≤k := C.le_max' x ((mem x).2 m)
    have val : optimum M w q=some (k,count M w q k) := by
      unfold optimum; exact dite_eq_left exists'
    have ne : scores M w q ≠ [] := by rintro e; simp [e] at hit
    rw [val]; refine ⟨by simp [ne],?_⟩
    intro j n; simp only [Option.some.injEq,Prod.mk.injEq]; constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨hit,bound,law ..⟩
    · rintro ⟨hj,b,num⟩; have eq := le_antisymm (b k hit) (bound j hj)
      exact ⟨eq,(law w q k).trans (by rw [eq,num])⟩
  · have nil : scores M w q=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr; intro k hk; exact exists' ⟨_,(mem k).2 hk⟩
    have val : optimum M w q=none := by unfold optimum; exact dite_eq_right exists'
    simp [val,nil]

/-- **`scores` lists the rewards of the accepted retention masks.** A retention mask is a
sublist of the input positions, one entry of `List.sublists'` per mask; it is accepted when the
DFA, started at `q`, accepts the retained letters. `scores M w q` is the list of the rewards of
the accepted masks, one entry per mask, in the order of `List.sublists'`.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, DFA evaluation, pp. 23–25; §2.10, subsequences, p. 77,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines DFA
acceptance and deletion subsequences. Proved here. -/
theorem scores_eq_masks {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)]
    (w : List (A × Nat)) (q : Q) :
    scores M w q = ((w.sublists').filter fun s => decide (M.evalFrom q (s.map Prod.fst) ∈
      M.accept)).map fun s => (s.map Prod.snd).sum := by
  induction w generalizing q with
  | nil => by_cases e : q ∈ M.accept <;> simp [scores, e]
  | cons x w ih =>
    obtain ⟨a, z⟩ := x
    rw [scores, List.sublists'_cons, List.filter_append, List.map_append, ih, ih]
    congr 1
    rw [List.filter_map, List.map_map, List.map_map]
    simp only [Function.comp_def, List.map_cons, List.sum_cons, DFA.evalFrom_cons]

end RetainedScore
