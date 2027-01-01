/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.FiniteMask

/-!
# Split recurrence on six-bit subsets

The ordered component recurrence counts singleton leaves and has two recursive cases:
a legal unary head, or a binary fork that partitions the marks into two nonempty sets.
Each forbidden-ancestor row is stored in one word.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation.NormalFast

open NormalCoreCensus NormalForestCensus

/-- Bitwise intersection agrees with intersection of mark sets. -/
theorem decode_meet (s t : Word) : decode (s &&& t) = decode s ∩ decode t := by
  ext a
  simp only [Finset.mem_inter, mem_decode, bit, Fin.and_val, Nat.testBit_and, Bool.and_eq_true]

private theorem compatible {s t : Word} : s &&& t = 0 ↔ ∀ a ∈ decode s, bit t a = false := by
  rw [← decode_inj.eq_iff, decode_meet, decode_zero, ← Finset.disjoint_iff_inter_eq_empty,
    Finset.disjoint_left]
  simp only [mem_decode, Bool.not_eq_true]

private def slower (s : Word) : List Word :=
  (List.finRange 64).filter (fun t => t != 0 && t != s && (t &&& s) == t)

/-- Step to the previous subword of `s` in numeric order. -/
def previous (s w : Word) : Word := ⟨(w.val - 1) &&& s.val, Nat.and_le_right.trans_lt s.isLt⟩

/-- Visit only subwords; stop at zero instead of traversing the unused bit patterns. -/
def descend (s : Word) : ℕ → Word → List Word
  | 0, _ => []
  | n+1, w => if w = 0 then [] else w :: descend s n (previous s w)

/-- All nonempty proper subwords in descending numeric order. -/
def subwords (s : Word) := if s = 0 then [] else descend s s.val (previous s s)

private theorem ordered_masks : ∀ s : Word, subwords s = (slower s).reverse := by decide +kernel

private theorem subwords_nodup (s : Word) : (subwords s).Nodup := by
  rw [ordered_masks, List.nodup_reverse]
  exact (List.nodup_finRange _).filter _

/-- Proper subwords correspond exactly to nonempty ordered splits. -/
theorem mem_subwords {t s : Word} : t ∈ subwords s ↔ decode t ∈ parts (decode s) := by
  have ne (a b : Word) : a = b ↔ decode a = decode b := decode_inj.eq_iff.symm
  simp only [ordered_masks, List.mem_reverse, slower, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true,
    bne_iff_ne, beq_iff_eq, parts, Finset.mem_filter, Finset.mem_powerset,
    Finset.nonempty_iff_ne_empty, ne, decode_zero, decode_meet, Finset.inter_eq_left,
    ne_eq, Finset.sdiff_eq_empty_iff_subset]
  grind [Finset.Subset.antisymm]

private theorem split_sum (s : Word) (F : Finset (Mark 3) → ℕ) :
    ∑ t ∈ parts (decode s), F t = ((subwords s).map (fun t => F (decode t))).sum := by
  rw [← List.sum_toFinset _ (subwords_nodup _)]
  refine (Finset.sum_bij (fun w _ => decode w) (fun w h => mem_subwords.mp (List.mem_toFinset.mp h))
    (fun _ _ _ _ eq => decode_inj eq) ?_ (fun _ _ => rfl)).symm
  intro t ht
  exact ⟨encode t, List.mem_toFinset.mpr (mem_subwords.mpr (by rwa [decode_encode])),
    decode_encode _⟩

/-- The singleton contribution to the recurrence. -/
def leafCount (s : Word) : ℕ := if s.val ≠ 0 ∧ s.val &&& (s.val - 1) = 0 then 1 else 0

private theorem leaves : ∀ s : Word,
    ((decode s).filter fun i => decode s = {i}).card = leafCount s := by decide +kernel

/-- One recurrence equation, using an already computed value for each child subset. -/
def node (x : ℕ) (ban : Mark 3 → Word) (s : Word) (child : Word → ℕ) :=
  leafCount s + ((members s).map fun a =>
    let rest := minus s (oneBit a)
    if rest &&& ban a = 0 then child rest else 0).sum +
  ((subwords s).map fun t => x * (child t * child (minus s t))).sum

/-- Evaluate a component by testing head compatibility and partitioning its bit set. -/
def evaluate (x : ℕ) (ban : Mark 3 → Word) : ℕ → Word → ℕ
  | 0, _ => 0
  | d+1, s => node x ban s (evaluate x ban d)

/-- Packed evaluation counts the very same trees as the finite-set recurrence. -/
theorem evaluate_eq (x : ℕ) (ban : Mark 3 → Word) (d : ℕ) (s : Word) :
    evaluate x ban d s = tally x (fun a j => bit (ban a) j) d (decode s) := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [evaluate, node, tally, Nat.cast_id, leaves, Finset.sum_filter, split_sum]
    apply congrArg₂ Nat.add
    · apply congrArg (leafCount s + ·)
      rw [← List.sum_toFinset _ (members_nodup s)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [compatible, ih, decode_minus, decode_single, Finset.sdiff_singleton_eq_erase]
      split_ifs <;> rfl
    · congr 1
      apply List.map_congr_left
      intro t _
      simp only [ih, decode_minus]

/-- Check an optional component, including the unique empty core on no marks. -/
def optValue (x : ℕ) (ban : Mark 3 → Word) (s : Word) :=
  if s = 0 then 1 else evaluate x ban (members s).length s

/-- Optional components have the same value in the two representations. -/
theorem optValue_eq (x : ℕ) (ban : Mark 3 → Word) (s : Word) :
    optValue x ban s = componentValue x (fun a j => bit (ban a) j) (decode s) := by
  have empty : decode s = ∅ ↔ s = 0 := by rw [← decode_zero, decode_inj.eq_iff]
  simp only [optValue, componentValue, empty, evaluate_eq,
    show (decode s).card = (members s).length from List.toFinset_card_of_nodup (members_nodup _)]

end Domains.Biology.Phylogenetics.FewReticulation.NormalFast
