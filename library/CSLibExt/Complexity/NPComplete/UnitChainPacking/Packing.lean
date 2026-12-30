/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Soundness
public import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.Reduction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact four-item bins from completed prefixes

Encode the item count in a low digit and multiply all lengths by a common
scale larger than twice the number of cuts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

/-- Scale for a packing of `P+1` bins. -/
def scale (P : ℕ) := 2 * P + 3

/-- Radix greater than the total number of items in `P+1` four-item bins. -/
def radix (P : ℕ) := 4 * (P + 1) + 1

/-- Chain length for item value `x` with `P` cuts. -/
def size (P x : ℕ) := scale P * (radix P * x + 1)

/-- Required subtotal for four items of sum `b`, after scaling for `P` cuts. -/
def target (P b : ℕ) := scale P * (radix P * b + 4)

/-- Every scaled length exceeds the number of cuts. -/
theorem size_gt (P x : ℕ) : P < size P x := by
  unfold size scale
  rw [Nat.mul_succ]
  omega

/-- Every scaled bin length is at least three. -/
theorem target_ge (P b : ℕ) : 3 ≤ target P b := by
  unfold target scale
  rw [Nat.mul_add]
  omega

variable {P B b : ℕ} {as : List ℕ}

/-- For any subset `s` of item indices with unscaled sum `S`, the scaled lengths
sum to `scale P * (radix P * S + s.card)` by `Finset.sum_add_distrib` and `Finset.mul_sum`. -/
theorem sum_size (P : ℕ) (as : List ℕ) (s : Finset (Fin as.length)) :
    (∑ j ∈ s, size P (as.get j)) = scale P * (radix P * (∑ j ∈ s, as.get j) + s.card) := by
  simp [size, ← mul_sum, sum_add_distrib]

/-- For `4*(P+1)` items, a scaled subtotal is the target exactly when the subset
has four elements and unscaled subtotal `b`. -/
theorem sum_size_iff (hn : as.length = 4 * (P + 1)) (s : Finset (Fin as.length)) :
    (∑ j ∈ s, size P (as.get j)) = target P b ↔
      s.card = 4 ∧ (∑ j ∈ s, as.get j) = b := by
  rw [sum_size, target, Nat.mul_right_inj (show scale P ≠ 0 by unfold scale; omega)]
  constructor
  · intro h
    have hs := card_le_univ s
    rw [Fintype.card_fin] at hs
    have hr : s.card < radix P := by unfold radix; omega
    have hf : 4 < radix P := by unfold radix; omega
    have he := congrArg (· % radix P) h
    rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hf] at he
    rw [he] at h
    exact ⟨he, Nat.eq_of_mul_eq_mul_left (by omega : 0 < radix P) (Nat.add_right_cancel h)⟩
  · rintro ⟨hl, hs⟩
    rw [hl, hs]

/-- For `4*(P+1)` items of total value `(P+1)*b`, their scaled lengths sum
to the total capacity of the scaled bins. -/
theorem total_size (hn : as.length = 4 * (P + 1)) (hs : as.sum = (P + 1) * b) :
    ∑ j, size P (as.get j) = (P + 1) * target P b := by
  rw [sum_size, ← List.sum_ofFn, List.ofFn_get, hs, card_univ, Fintype.card_fin, hn, target]
  ring

variable {α : Type*} [Fintype α] {a s : α → ℕ}

/-- Nested subsets starting empty and ending full, of weight `i*B` at index
`i ≤ P+1`, give a bin assignment with weight `B` in each of `P+1` bins. -/
theorem partition_prefixes (c : ℕ → Finset α) (h₀ : c 0 = ∅) (h₁ : c (P + 1) = univ)
    (hm : ∀ i j, i ≤ j → j ≤ P + 1 → c i ⊆ c j)
    (hs : ∀ i ≤ P + 1, ∑ j ∈ c i, a j = i * B) :
    ∃ f : α → Fin (P + 1), ∀ i, ∑ j ∈ univ.filter (fun j => f j = i), a j = B := by
  classical
  have he (j : α) : ∃ i, j ∈ c (i + 1) := ⟨P, by rw [h₁]; exact mem_univ _⟩
  let f (j : α) : Fin (P + 1) :=
    ⟨Nat.find (he j), Nat.lt_succ_of_le (Nat.find_min' (he j) (by simp [h₁] : j ∈ c (P + 1)))⟩
  have ha (j : α) (i : ℕ) (hi : i ≤ P + 1) : (f j).val < i ↔ j ∈ c i := by
    constructor
    · exact fun h => hm _ _ h hi (Nat.find_spec (he j))
    · cases i with
      | zero => simp [h₀]
      | succ i => exact fun h => Nat.lt_succ_of_le (Nat.find_min' (he j) h)
  refine ⟨f, fun i => ?_⟩
  have hf : univ.filter (fun j => f j = i) = c (i.val + 1) \ c i.val := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, ← ha j _ i.isLt,
      ← ha j _ i.isLt.le, Fin.ext_iff]
    omega
  rw [hf]
  have ht := sum_sdiff (f := a) (hm i.val (i.val + 1) (by omega) i.isLt)
  rw [hs _ i.isLt.le, hs _ i.isLt, Nat.succ_mul] at ht
  omega

/-- For positive total bin count `P+1`, nested completion times whose item
subtotals are `(i+1)*B` for all `i < P` give a packing if total length is `(P+1)*B`. -/
theorem partition_finished (t : ℕ → ℕ) (ht : ∀ i j, i ≤ j → j < P → t i ≤ t j)
    (h : ∀ i < P, (∑ j ∈ finished a s (t i), a j) = (i + 1) * B)
    (hs : ∑ j, a j = (P + 1) * B) :
    ∃ f : α → Fin (P + 1), ∀ i, ∑ j ∈ univ.filter (fun j => f j = i), a j = B := by
  let c (i : ℕ) : Finset α := if i = 0 then ∅ else if i ≤ P then finished a s (t (i - 1)) else univ
  apply partition_prefixes c (by simp [c]) (by simp [c])
  · intro i j hij hj
    dsimp only [c]
    split_ifs <;> try first | omega | exact empty_subset _ | exact subset_univ (α := α) _
    have hh := ht (i - 1) (j - 1) (by omega) (by omega)
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans hh⟩
  · intro i hi
    cases i with
    | zero => simp [c]
    | succ i =>
      by_cases hlt : i < P
      · simpa [c, show i + 1 ≤ P from hlt] using h i hlt
      · have := show i = P by omega
        subst i
        simpa [c] using hs

/-- For the scaled instance of `4*(P+1)` items of sum `(P+1)*b`, an ordered guard
and the exact subtotals at all its cuts give an exact four-bin packing. -/
theorem exact_of_cuts (hn : as.length = 4 * (P + 1)) (hs : as.sum = (P + 1) * b)
    {g : ℕ → ℕ} {s : Fin as.length → ℕ} (hg : Steps (guardSize P (target P b)) g)
    (hc : ∀ i < P, (∑ j ∈ finished (fun j => size P (as.get j)) s
      (g (mark (target P b) i + 1)), size P (as.get j)) = (i + 1) * target P b) :
    ExactFourBin (P + 1) b as := by
  have ht (i j : ℕ) (hij : i ≤ j) (hj : j < P) :
      g (mark (target P b) i + 1) ≤ g (mark (target P b) j + 1) := by
    have hm : mark (target P b) i + 1 ≤ mark (target P b) j + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hij))
    have := hg.distance hm (mark_lt _ hj)
    omega
  obtain ⟨f, hf⟩ := partition_finished _ ht hc (total_size hn hs)
  exact ⟨f, fun i => ((sum_size_iff hn _).mp (hf i)).1,
    fun i => ((sum_size_iff hn _).mp (hf i)).2⟩

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
