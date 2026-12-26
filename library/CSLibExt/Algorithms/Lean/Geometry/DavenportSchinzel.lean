/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Chain
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Flatten

/-!
# Davenport–Schinzel sequences

For positive alphabet size `n` and order `s`, a list over `Fin n` is Davenport–Schinzel if
consecutive symbols differ and no two distinct symbols alternate along a subsequence of length
`s + 2`. The alphabet may contain unused symbols, and the empty list is allowed. The extremal
length `λₛ(n)` is the greatest length of such a list; it is zero if `n` or `s` is zero.

## References

* Dan Halperin and Micha Sharir, *Arrangements*, Chapter 28 of the *Handbook of Discrete and
  Computational Geometry*, 3rd ed., CRC Press, 2017, §28.10 (definitions of the sequences and
  `λₛ(n)`).
* *Computational Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 136,
  Definition 12.1 and the following definition of `λₛ(n)`.
  <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

open scoped BigOperators

/-- **Davenport–Schinzel sequence.** A finite list `xs` over `Fin n` is an order-`s`
Davenport–Schinzel sequence if `1 ≤ n`, `1 ≤ s`, its consecutive symbols differ, and for every
ordered pair of distinct symbols `a, b`, it has no subsequence of length `s + 2` alternating
between `a` and `b` and starting with `a`. The pattern is the first `s + 2` entries of repeated
copies of `[a, b]`; `List.Sublist` allows gaps. Not every symbol has to appear, and for positive
`n` and `s` the empty list and all singleton lists qualify. The maximum possible length is
`extremalLength n s`. See Halperin and Sharir, *Arrangements*, §28.10, and the ETH Zürich
*Computational Geometry* notes (autumn 2013), Definition 12.1, p. 136. -/
def IsDavenportSchinzel {n : ℕ} (s : ℕ) (xs : List (Fin n)) : Prop :=
  1 ≤ n ∧ 1 ≤ s ∧ xs.IsChain (· ≠ ·) ∧
    ∀ a b : Fin n, a ≠ b → ¬ (((List.replicate (s + 2) [a, b]).flatten).take (s + 2)).Sublist xs

/-- **Extremal Davenport–Schinzel length.** For positive `n` and `s`, `extremalLength n s`
is `λₛ(n)`, the largest length of an order-`s` Davenport–Schinzel sequence over `Fin n`.
It is the natural-number supremum of all lengths of such lists. This set is nonempty and its
supremum is attained for positive parameters (`isGreatest_extremalLength`); for `n = 0` or
`s = 0` the set is empty and the value is zero. See Halperin and Sharir, *Arrangements*, §28.10,
and the paragraph immediately after Definition 12.1 in the ETH Zürich *Computational Geometry*
notes (autumn 2013), p. 136. -/
noncomputable def extremalLength (n s : ℕ) : ℕ :=
  sSup {k | ∃ xs : List (Fin n), IsDavenportSchinzel s xs ∧ xs.length = k}

-- Pair positions 0 and 1, then 2 and 3, and so on, omitting any unpaired final entry.
private def disjointPairs {α : Type*} : List α → List (α × α)
  | a :: b :: xs => (a, b) :: disjointPairs xs
  | _ => []

private theorem length_le_disjointPairs {α : Type*} : ∀ xs : List α,
    xs.length ≤ 2 * (disjointPairs xs).length + 1
  | [] => by simp [disjointPairs]
  | [_] => by simp [disjointPairs]
  | _ :: _ :: xs => by
    have ih := length_le_disjointPairs xs
    simp only [disjointPairs, List.length_cons]
    omega

private theorem flatMap_disjointPairs_sublist {α : Type*} : ∀ xs : List α,
    ((disjointPairs xs).flatMap fun p => [p.1, p.2]).Sublist xs
  | [] => List.Sublist.slnil
  | [a] => List.Sublist.cons a List.Sublist.slnil
  | a :: b :: xs => (flatMap_disjointPairs_sublist xs).cons_cons b |>.cons_cons a

private theorem ne_of_mem_disjointPairs {α : Type*} {p : α × α} : ∀ {xs : List α},
    xs.IsChain (· ≠ ·) → p ∈ disjointPairs xs → p.1 ≠ p.2
  | [], _, hp => by simp [disjointPairs] at hp
  | [_], _, hp => by simp [disjointPairs] at hp
  | a :: b :: xs, hc, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (List.isChain_cons_cons.mp hc).1
    · exact ne_of_mem_disjointPairs hc.tail.tail hp

private theorem length_le {n s : ℕ} {xs : List (Fin n)} (h : IsDavenportSchinzel s xs) :
    xs.length ≤ 2 * (n * n * (s + 1)) + 1 := by
  let pairs := disjointPairs xs
  have hcount (p : Fin n × Fin n) : pairs.count p ≤ s + 1 := by
    by_contra! hlarge
    have hrepl : (List.replicate (s + 2) p).Sublist pairs :=
      List.replicate_sublist_iff.mpr (by omega)
    have hmem : p ∈ pairs := hrepl.subset (by simp)
    have hne := ne_of_mem_disjointPairs h.2.2.1 hmem
    have hsub : ((List.replicate (s + 2) [p.1, p.2]).flatten).Sublist xs := by
      simpa only [List.flatMap_replicate] using
        (hrepl.flatMap fun q => [q.1, q.2]).trans (flatMap_disjointPairs_sublist xs)
    exact h.2.2.2 p.1 p.2 hne ((List.take_sublist _ _).trans hsub)
  have hpairs : pairs.length ≤ n * n * (s + 1) := by
    let m : Multiset (Fin n × Fin n) := pairs
    have hsum : ∑ p : Fin n × Fin n, m.count p = pairs.length :=
      Multiset.sum_count_eq_card (fun p _ => Finset.mem_univ p)
    rw [← hsum]
    calc
      ∑ p : Fin n × Fin n, m.count p ≤ ∑ _p : Fin n × Fin n, (s + 1) :=
        Finset.sum_le_sum (fun p _ => by simpa [m] using hcount p)
      _ = n * n * (s + 1) := by simp [Fintype.card_prod]
  exact (length_le_disjointPairs xs).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpairs) 1)

/-- **Attainment of the extremal Davenport–Schinzel length.** If `1 ≤ n` and `1 ≤ s`, some
order-`s` Davenport–Schinzel list over `Fin n` has length `extremalLength n s`, and no such
list is longer. -/
theorem isGreatest_extremalLength {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    IsGreatest {k | ∃ xs : List (Fin n), IsDavenportSchinzel s xs ∧ xs.length = k}
      (extremalLength n s) := by
  let lengths : Set ℕ := {k | ∃ xs : List (Fin n), IsDavenportSchinzel s xs ∧ xs.length = k}
  have hne : lengths.Nonempty := ⟨0, [], ⟨hn, hs, List.IsChain.nil, by simp⟩, rfl⟩
  have hb : BddAbove lengths := ⟨2 * (n * n * (s + 1)) + 1, by
    rintro _ ⟨xs, hxs, rfl⟩
    exact length_le hxs⟩
  exact ⟨Nat.sSup_mem hne hb, fun _ hk => le_csSup hb hk⟩

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
