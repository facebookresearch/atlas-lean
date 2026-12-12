/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.LruPagingInclusion
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Dist

/-!
# Dynamic-finger and working-set bounds

The working-set number is the rank in the LRU recency stack for a previously seen key, and
is the key-universe size for a cold key. This gives a finite weighted sum formula for the
working-set bound in terms of the miss counts of initially empty LRU caches of capacities `1`
through `n`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- The number of distinct keys strictly after the latest occurrence of `key` in the
preceding request history, or the universe size `n` if there is no such occurrence. -/
def workingSetNumber {n : ℕ} (history : List (Fin n)) (key : Fin n) : ℕ :=
  if key ∈ history then
    (history.reverse.takeWhile (fun x => x != key)).dedup.length
  else n

/-- **Dynamic finger and working-set bounds.** For a finite request sequence
`X = (x₁, …, xₘ)` on the `n` keys, the first component is
`DF(X) = ∑ t = 2, …, m, log₂(|xₜ - xₜ₋₁| + 2)` and the second is
`WS(X) = ∑ t = 1, …, m, log₂(ωₜ + 2)`. Here `ωₜ` counts distinct keys strictly
between the latest previous occurrence of `xₜ` and the current request, or equals `n`
if there is no previous occurrence. Both logarithms are real-valued.
Keys of `Fin n` represent `1, …, n` by `key.val + 1`, preserving distances.
These are sequence-bound definitions; they assert no execution-cost guarantee for `Serves`.

Sources: Richard Cole, *On the Dynamic Finger Conjecture for Splay Trees. Part II:
The Proof*, SIAM Journal on Computing 30(1), 2000; Daniel D. Sleator and Robert E. Tarjan,
*Self-Adjusting Binary Search Trees*, Journal of the ACM 32(3), 1985. -/
noncomputable def dynamicFingerWorkingSetBounds (n : ℕ) :
    { bounds : List (Fin n) → ℝ × ℝ // ∀ requests : List (Fin n),
      (bounds requests).1 =
        ((requests.zip requests.tail).map fun pair =>
          Real.logb 2 ((Nat.dist pair.2.val pair.1.val : ℝ) + 2)).sum ∧
      (bounds requests).2 =
        (requests.zipIdx.map fun entry =>
          Real.logb 2 ((workingSetNumber (requests.take entry.2) entry.1 : ℝ) + 2)).sum } := by
  let bounds (requests : List (Fin n)) : ℝ × ℝ :=
    (((requests.zip requests.tail).map fun pair =>
      Real.logb 2 ((Nat.dist pair.2.val pair.1.val : ℝ) + 2)).sum,
      (requests.zipIdx.map fun e =>
        Real.logb 2 ((workingSetNumber (requests.take e.2) e.1 : ℝ) + 2)).sum)
  exact ⟨bounds, fun _ => ⟨rfl, rfl⟩⟩

open Cslib.Algorithms.Lean.Online.Paging

private theorem split_last {α : Type*} {p : α} (xs : List α) (hp : p ∈ xs) :
    ∃ pre post, xs = pre ++ p :: post ∧ p ∉ post := by
  classical
  induction xs with
  | nil => simp at hp
  | cons x xs ih =>
    by_cases h : p ∈ xs
    · obtain ⟨a, b, rfl, hb⟩ := ih h
      exact ⟨x :: a, b, rfl, hb⟩
    · obtain rfl : p = x := (List.mem_cons.mp hp).resolve_right h
      exact ⟨[], xs, rfl, h⟩

private theorem dedup_suffix {α : Type*} [DecidableEq α] (a b : List α) :
    ∃ c, (a ++ b).dedup = c ++ b.dedup := by
  induction a with
  | nil => exact ⟨[], rfl⟩
  | cons x a ih =>
    obtain ⟨c, hc⟩ := ih
    rw [List.cons_append, List.dedup_cons]
    split
    · exact ⟨c, hc⟩
    · exact ⟨x :: c, congrArg (x :: ·) hc⟩

private theorem before_first {α : Type*} [DecidableEq α] (p : α) (a b : List α) (h : p ∉ a) :
    (a ++ p :: b).takeWhile (fun q => q != p) = a := by
  induction a with
  | nil => simp
  | cons x a ih =>
    have hx : x ≠ p := fun e => h (List.mem_cons.mpr (Or.inl e.symm))
    have ha : p ∉ a := fun ha => h (List.mem_cons_of_mem _ ha)
    simp [hx, ih ha]

/-- **Working-set number is recency rank on a hit to the history.** For a key that appeared
before, its working-set number is its zero-based index among distinct keys in decreasing
order of last access. Cold keys instead use the universe-size convention in `workingSetNumber`.

Source: [Sleator and Tarjan, §2 before Theorem
4](https://www.cs.cmu.edu/~sleator/papers/self-adjusting.pdf#page=8), identify one plus the
number of distinct intervening keys with the position in a move-to-front list. On first access
they count distinct keys since the start, whereas this definition uses the universe size.
[Bădoiu, Cole, Demaine and Iacono, pp.
4–7](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=4), describe the recency list for
the working-set number. [Ding and Zhong,
§1](https://www.cs.rochester.edu/~cding/Documents/Publications/pldi03.pdf#page=1), identify
reuse distance with LRU stack distance and credit Mattson, Gecsei, Slutz and Traiger. -/
theorem workingSetNumber_eq_idxOf {n : ℕ} (history : List (Fin n)) (p : Fin n) (hp : p ∈ history) :
    workingSetNumber history p = history.dedup.reverse.idxOf p := by
  obtain ⟨pre, post, eq, hn⟩ := split_last history hp
  rw [workingSetNumber, ite_eq_left hp, eq]
  obtain ⟨c, hc⟩ := dedup_suffix pre (p :: post)
  rw [hc, List.dedup_cons_of_notMem hn]
  have hrev : (pre ++ p :: post).reverse = post.reverse ++ p :: pre.reverse := by simp
  have stack : (c ++ p :: post.dedup).reverse = post.dedup.reverse ++ p :: c.reverse := by simp
  rw [hrev, stack, before_first _ _ _ (by simpa using hn),
    List.idxOf_append_of_notMem (by simpa using hn : p ∉ post.dedup.reverse)]
  simpa using (List.Perm.dedup post.reverse_perm).length_eq

/-- **Exact LRU hit criterion from the working-set number.** In an initially empty cache
of capacity $k$ no greater than the key universe, the next key is resident exactly when its
working-set number is strictly less than $k$. Equality is a miss, including a cold access
at full capacity.

Source: [Ding and Zhong,
§1](https://www.cs.rochester.edu/~cding/Documents/Publications/pldi03.pdf#page=1), and [Byrne,
Table 2, (1) and §3.1](https://arxiv.org/pdf/1804.01972v2#page=2), credit the LRU stack method
to Mattson, Gecsei, Slutz and Traiger. Byrne counts positions starting at one and assigns
infinity to a cold access: a hit has position at most the capacity. Here the rank starts at zero
and a cold key has rank $n$, so the strict test is valid for capacities at most $n$. -/
theorem lru_hit_iff_workingSetNumber_lt {n k : ℕ} (hk : k ≤ n) (history : List (Fin n))
    (p : Fin n) : p ∈ lruCache k [] history ↔ workingSetNumber history p < k := by
  rw [(lru_inclusion history).1]
  by_cases h : p ∈ history
  · rw [workingSetNumber_eq_idxOf _ _ h, List.mem_take_iff_idxOf_lt (by simpa using h)]
  · have no : p ∉ history.dedup.reverse.take k := fun hp =>
      h (by simpa using List.mem_of_mem_take hp)
    simp [no, workingSetNumber, h, Nat.not_lt.mpr hk]

private theorem number_le {n : ℕ} (h : List (Fin n)) (p : Fin n) : workingSetNumber h p ≤ n := by
  unfold workingSetNumber
  split
  · exact (List.nodup_dedup (h.reverse.takeWhile (fun x => x != p))).length_le_card.trans_eq
      (Fintype.card_fin n)
  · exact le_rfl

private noncomputable def weight (k : ℕ) :=
  Real.logb 2 ((k : ℝ) + 3) - Real.logb 2 ((k : ℝ) + 2)

private theorem telescope (r : ℕ) :
    Real.logb 2 ((r : ℝ) + 2) = 1 + ∑ k ∈ Finset.range r, weight k := by
  have h := Finset.sum_range_sub (fun i : ℕ => Real.logb 2 ((i : ℝ) + 2)) r
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] at h
  simp_rw [show ∀ a : ℝ, a + 1 + 2 = a + 3 from fun a => by ring] at h
  rw [show Real.logb 2 2 = 1 by norm_num] at h
  unfold weight; linarith only [h]

private theorem one_charge {n : ℕ} (h : List (Fin n)) (p : Fin n) :
    Real.logb 2 ((workingSetNumber h p : ℝ) + 2) = 1 + ∑ k ∈ Finset.range n,
      if p ∈ lruCache (k + 1) [] h then 0 else weight k := by
  let r := workingSetNumber h p
  have hr : r ≤ n := number_le h p
  rw [telescope]
  congr 1
  have filt : (Finset.range n).filter (· < r) = Finset.range r := by
    ext k; simp; omega
  change (∑ k ∈ Finset.range r, weight k) = _
  rw [← filt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [lru_hit_iff_workingSetNumber_lt (Finset.mem_range.mp hk)]
  change (if k < r then _ else _) = if r < k + 1 then _ else _
  split_ifs <;> first | rfl | omega

private theorem working_snoc {n : ℕ} (X : List (Fin n)) (p : Fin n) :
    ((dynamicFingerWorkingSetBounds n).val (X ++ [p])).2 =
      ((dynamicFingerWorkingSetBounds n).val X).2 +
        Real.logb 2 ((workingSetNumber X p : ℝ) + 2) := by
  rw [((dynamicFingerWorkingSetBounds n).property _).2,
    ((dynamicFingerWorkingSetBounds n).property X).2, List.zipIdx_append, List.map_append,
    List.sum_append]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro e he
    rw [List.take_append_of_le_length (by have := List.snd_lt_of_mem_zipIdx he; omega)]
  · simp

/-- **The working-set bound from exact LRU miss counts.** Over $n$ keys, the logarithmic
working-set charge of a trace equals its length plus a sum over cache capacities $1$ to $n$.
At capacity $k+1$ each miss has weight $\log_2(k+3)-\log_2(k+2)$. All caches start empty;
a cold request misses at every capacity and contributes exactly $\log_2(n+2)$ in total.
This is a sequence identity, not a bound on the execution cost of a particular search tree.

Source: [Bădoiu, Cole, Demaine and Iacono, pp.
4–7](https://erikdemaine.org/papers/Unified_TCS/paper.pdf#page=4), give the logarithmic
working-set and dynamic-finger bounds, crediting the dynamic-finger theorem to Cole and
collaborators. [Sleator and Tarjan, §2 before Theorem
4](https://www.cs.cmu.edu/~sleator/papers/self-adjusting.pdf#page=8), prove an amortized
working-set theorem, not this identity. [Ding and Zhong,
§1](https://www.cs.rochester.edu/~cding/Documents/Publications/pldi03.pdf#page=1), and [Byrne,
Table 2, (1) and §3.1](https://arxiv.org/pdf/1804.01972v2#page=2), describe the stack-distance
method of Mattson, Gecsei, Slutz and Traiger. The length term and logarithmic weights follow
here by summing the exact capacity-miss indicators. -/
theorem workingSetBound_eq_weighted_lruMisses {n : ℕ} (X : List (Fin n)) :
    ((dynamicFingerWorkingSetBounds n).val X).2 = (X.length : ℝ) + ∑ k ∈ Finset.range n,
      (Real.logb 2 ((k : ℝ) + 3) - Real.logb 2 ((k : ℝ) + 2)) * lruMisses (k + 1) [] X := by
  change _ = (X.length : ℝ) + ∑ k ∈ Finset.range n, weight k * (lruMisses (k + 1) [] X : ℝ)
  induction X using List.reverseRecOn with
  | nil => rw [((dynamicFingerWorkingSetBounds n).property []).2]; simp [lruMisses]
  | append_singleton X p ih =>
    have step (k : ℕ) : weight k * (lruMisses (k + 1) [] (X ++ [p]) : ℝ) =
        weight k * (lruMisses (k + 1) [] X : ℝ) + if p ∈ lruCache (k + 1) [] X then 0 else
          weight k := by
      rw [lruMisses_append]; simp only [lruMisses, Nat.add_zero]
      split_ifs <;> push_cast <;> ring
    rw [working_snoc, ih, one_charge, Finset.sum_congr rfl (fun k _ => step k),
      Finset.sum_add_distrib]
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    ring

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
