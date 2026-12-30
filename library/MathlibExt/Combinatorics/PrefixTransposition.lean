/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Lattice.Nat
import Mathlib.Data.List.Range
import Mathlib.Tactic.IntervalCases

/-!
# Sorting permutations by prefix transpositions

A move exchanges the first two nonempty blocks, leaving the remaining suffix alone.
To put the largest remaining entry last, take the prefix ending there and exchange it with
what follows. The already sorted suffix never moves. This gives the upper bound `n - 1`;
for lengths two through seven the reverse order realizes it.

* Z. Dias and J. Meidanis, *Sorting by prefix transpositions*, SPIRE 2002, LNCS 2476,
  pp. 65–76, §4, Theorem 4 (upper bound), and §4.1, Table 1 (reverse permutations).
-/

@[expose] public section

namespace PrefixTransposition

variable {α : Type*}

/-- All results of moving a nonempty prefix past the next nonempty block. The suffix after
both blocks may be empty. The list enumerates cuts, not distinct outputs for repeated entries. -/
def neighbors (p : List α) : List (List α) :=
  (List.range p.length).flatMap fun i =>
    (List.range (p.length - (i + 1))).map fun j =>
      let rest := p.drop (i + 1)
      rest.take (j + 1) ++ (p.take (i + 1) ++ rest.drop (j + 1))

private theorem take_ne_nil {p : List α} {k : ℕ} (hk : 0 < k) (hl : k ≤ p.length) :
    p.take k ≠ [] := by
  intro h
  have he := congrArg List.length h
  simp only [List.length_take, List.length_nil] at he
  omega

/-- The cut enumeration is exactly the relation `A B C ↦ B A C`, with `A` and `B` nonempty. -/
theorem mem_neighbors_iff {p q : List α} : q ∈ neighbors p ↔
    ∃ a b c : List α, a ≠ [] ∧ b ≠ [] ∧ p = a ++ (b ++ c) ∧ q = b ++ (a ++ c) := by
  simp only [neighbors, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨p.take (i + 1), (p.drop (i + 1)).take (j + 1), (p.drop (i + 1)).drop (j + 1),
      take_ne_nil (by omega) (by omega), take_ne_nil (by omega) ?_, ?_, rfl⟩
    · simp only [List.length_drop]
      omega
    · simp only [List.take_append_drop]
  · rintro ⟨a, b, c, ha, hb, rfl, rfl⟩
    have h₁ : 0 < a.length := by cases a <;> simp_all
    have h₂ : 0 < b.length := by cases b <;> simp_all
    refine ⟨a.length - 1, ?_, b.length - 1, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · simp only [List.length_append]
      omega
    · simp only [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂, List.take_left, List.drop_left]

/-- Every legal prefix transposition preserves the multiset of entries. -/
theorem perm_of_mem_neighbors {p q : List α} (h : q ∈ neighbors p) : p.Perm q := by
  obtain ⟨a, b, c, _, _, rfl, rfl⟩ := mem_neighbors_iff.mp h
  simpa only [← List.append_assoc] using
    (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c

private theorem mem_stay_or_swap (a b c : List α) :
    b ++ (a ++ c) ∈ (a ++ (b ++ c)) :: neighbors (a ++ (b ++ c)) := by
  by_cases ha : a = []
  · simp [ha]
  by_cases hb : b = []
  · simp [hb]
  exact List.mem_cons_of_mem _ (mem_neighbors_iff.mpr ⟨a, b, c, ha, hb, rfl, rfl⟩)

private theorem mem_stay_symm {p q : List α} (h : q ∈ p :: neighbors p) :
    p ∈ q :: neighbors q := by
  rcases List.mem_cons.mp h with rfl | hm
  · simp
  · obtain ⟨a, b, c, _, _, rfl, rfl⟩ := mem_neighbors_iff.mp hm
    exact mem_stay_or_swap b a c

/-- `Within k p q` means at most `k` legal moves take `p` to `q`. At each successor budget
one may stay put instead of spending a move. -/
def Within : ℕ → List α → List α → Prop
  | 0, p, q => p = q
  | k + 1, p, q => ∃ r ∈ p :: neighbors p, Within k r q

private theorem within_mono {i j : ℕ} {p q : List α} (hij : i ≤ j) (h : Within i p q) :
    Within j p q := by
  induction hij with
  | refl => exact h
  | step _ ih => exact ⟨p, by simp, ih⟩

-- The induction acts only on the unsorted prefix; `s` stays fixed throughout.
private theorem sortWithTail (n : ℕ) : ∀ p s : List ℕ, p.Perm (List.range n) →
    Within (n - 1) (p ++ s) (List.range n ++ s) := by
  induction n with
  | zero =>
    intro p s hp
    obtain rfl := List.perm_nil.mp (show p.Perm [] from hp)
    rfl
  | succ n ih =>
    intro p s hp
    cases n with
    | zero =>
      obtain rfl := List.perm_singleton.mp (show p.Perm [0] from hp)
      rfl
    | succ k =>
      rw [List.range_succ] at hp ⊢
      have hmem : k + 1 ∈ p := hp.mem_iff.mpr (by simp)
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hmem
      have hrot : ((v ++ u) ++ [k + 1]).Perm (u ++ (k + 1) :: v) := by
        simpa [List.append_assoc] using (List.perm_append_comm (l₁ := v) (l₂ := u ++ [k + 1]))
      have hrest := (List.perm_append_right_iff [k + 1]).mp (hrot.trans hp)
      refine ⟨(v ++ u) ++ ((k + 1) :: s), ?_, ?_⟩
      · simpa [List.append_assoc] using mem_stay_or_swap (u ++ [k + 1]) v s
      · simpa [List.append_assoc] using ih (v ++ u) ((k + 1) :: s) hrest

/-- Any list permutation of `0, …, n - 1` can be sorted in at most `n - 1` prefix moves. -/
theorem sortWithin {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    Within (n - 1) p (List.range n) := by
  simpa using sortWithTail n p [] hp

open Classical in
/-- The least prefix-move budget for sorting a permutation. The permutation hypothesis ensures
that a sorting path exists, so this minimum needs no convention for an unreachable target. -/
noncomputable def distance {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) : ℕ :=
  Nat.find (show ∃ k, Within k p (List.range n) from ⟨_, sortWithin hp⟩)

/-- A budget bounds the sorting distance exactly when it admits a sorting path. -/
theorem distance_le_iff {n k : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    distance hp ≤ k ↔ Within k p (List.range n) := by
  classical
  have hex : ∃ m, Within m p (List.range n) := ⟨_, sortWithin hp⟩
  change Nat.find hex ≤ k ↔ Within k p (List.range n)
  exact ⟨fun h => within_mono h (Nat.find_spec hex), Nat.find_min' hex⟩

/-- The maximum sorting distance among all list permutations of `0, …, n - 1`. -/
noncomputable def diameter (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (p : List ℕ) (hp : p.Perm (List.range n)), distance hp = k}

/-- The supremum in `diameter` is a maximum, including at `n = 0`. -/
theorem diameter_isGreatest (n : ℕ) :
    IsGreatest {k : ℕ | ∃ (p : List ℕ) (hp : p.Perm (List.range n)), distance hp = k}
      (diameter n) := by
  let s := {k : ℕ | ∃ (p : List ℕ) (hp : p.Perm (List.range n)), distance hp = k}
  change IsGreatest s (sSup s)
  have hne : s.Nonempty := ⟨_, List.range n, List.Perm.refl _, rfl⟩
  have hb : BddAbove s := by
    refine ⟨n - 1, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (distance_le_iff hp).mpr (sortWithin hp)
  exact ⟨Nat.sSup_mem hne hb, fun _ hk => le_csSup hb hk⟩

/-- Dias–Meidanis, Theorem 4 (upper bound): the diameter is at most `n - 1`. -/
theorem diameter_le (n : ℕ) : diameter n ≤ n - 1 := by
  obtain ⟨p, hp, he⟩ := (diameter_isGreatest n).1
  exact he ▸ (distance_le_iff hp).mpr (sortWithin hp)

/-! ### Certifying the reverse permutations

A path of at most `a + b` moves has a midpoint within `a` of its start and `b` of its end.
We separate those two balls by a Boolean test on the ends of increasing consecutive runs.
Only its values on the balls matter: there is no assumption that it recognizes a ball exactly.
-/

private theorem snoc {k : ℕ} {p q r : List α} (h : Within k p q) (e : r ∈ q :: neighbors q) :
    Within (k + 1) p r := by
  induction k generalizing p with
  | zero =>
    change p = q at h
    subst p
    exact ⟨r, e, rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, ht⟩ := h
    exact ⟨z, hz, ih (p := z) ht⟩

private theorem within_symm {k : ℕ} {p q : List α} (h : Within k p q) : Within k q p := by
  induction k generalizing p q with
  | zero => exact Eq.symm h
  | succ k ih =>
    obtain ⟨z, hz, ht⟩ := h
    exact snoc (ih (p := z) (q := q) ht) (mem_stay_symm hz)

private theorem midpoint {a b : ℕ} {p q : List α} (h : Within (a + b) p q) :
    ∃ r, Within a p r ∧ Within b q r := by
  induction a generalizing p with
  | zero => exact ⟨p, rfl, within_symm (by simpa using h : Within b p q)⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    obtain ⟨z, hz, ht⟩ := h
    obtain ⟨r, hr, hq⟩ := ih (p := z) ht
    exact ⟨r, ⟨z, hz, hr⟩, hq⟩

private def allWithin (f : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, p => f p
  | k + 1, p => (p :: neighbors p).all (allWithin f k)

private theorem allWithin_sound {f : List ℕ → Bool} {k : ℕ} {p q : List ℕ}
    (hc : allWithin f k p = true) (h : Within k p q) : f q = true := by
  induction k generalizing p with
  | zero =>
    change p = q at h
    subst p
    exact hc
  | succ k ih =>
    obtain ⟨r, hr, ht⟩ := h
    change (p :: neighbors p).all (allWithin f k) = true at hc
    exact ih (p := r) (List.all_eq_true.mp hc r hr) ht

private theorem separate {a b : ℕ} {p q : List ℕ} (f : List ℕ → Bool)
    (hp : allWithin (fun r => !(f r)) a p = true) (hq : allWithin f b q = true) :
    ¬ Within (a + b) p q := by
  intro h
  obtain ⟨r, hr, hs⟩ := midpoint h
  have h₁ := allWithin_sound hp hr
  have h₂ := allWithin_sound hq hs
  change !(f r) = true at h₁
  simp [h₂] at h₁

-- Record the letters not followed by their successor; after the last letter use sentinel `n`.
private def runEnds (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x + 1 = xs.headD n then runEnds n xs else x :: runEnds n xs

-- At the four-end boundary the reverse ball can have the patterns 3210 and 1032.
-- The two comparisons of disjoint descending pairs distinguish these from the identity ball.
private def separator (b : ℕ) (p : List ℕ) : Bool :=
  match runEnds p.length p with
  | [w, x, y, z] => decide (2 ≤ b ∧ ¬ (x < w ∧ z < y ∧ (y < x ∨ w < z)))
  | xs => decide (xs.length ≤ 2 * b)

-- At length seven the largest check has 22³ leaves instead of 22⁵ full paths.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- The extra heartbeats let the kernel evaluate the separator at every leaf of both search trees.
private theorem reverse_not_within {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 7) :
    ¬ Within (n - 2) (List.range n).reverse (List.range n) := by
  interval_cases n
  · exact separate (a := 0) (b := 0) (separator 0) (by decide +kernel) (by decide +kernel)
  · exact separate (a := 0) (b := 1) (separator 1) (by decide +kernel) (by decide +kernel)
  · exact separate (a := 0) (b := 2) (separator 2) (by decide +kernel) (by decide +kernel)
  · exact separate (a := 1) (b := 2) (separator 2) (by decide +kernel) (by decide +kernel)
  · exact separate (a := 2) (b := 2) (separator 2) (by decide +kernel) (by decide +kernel)
  · exact separate (a := 3) (b := 2) (separator 2) (by decide +kernel) (by decide +kernel)

/-- Dias–Meidanis, Table 1: in lengths two through seven the reverse order takes exactly
`n - 1` prefix transpositions to sort. -/
theorem distance_reverse_eq {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 7) :
    distance (List.reverse_perm (List.range n)) = n - 1 := by
  have hp := List.reverse_perm (List.range n)
  have hu : distance hp ≤ n - 1 := (distance_le_iff hp).mpr (sortWithin hp)
  have hl : ¬ distance hp ≤ n - 2 := fun h => reverse_not_within lo hi ((distance_le_iff hp).mp h)
  omega

/-- The upper bound on the prefix-transposition diameter is sharp for `2 ≤ n ≤ 7`. -/
theorem diameter_eq_of_two_le_of_le_seven {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 7) :
    diameter n = n - 1 := by
  apply le_antisymm (diameter_le n)
  exact (diameter_isGreatest n).2 ⟨(List.range n).reverse, List.reverse_perm _,
    distance_reverse_eq lo hi⟩

end PrefixTransposition
