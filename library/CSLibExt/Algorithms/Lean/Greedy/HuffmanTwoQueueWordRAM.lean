/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.HuffmanPrefixFree
public import CSLibExt.Algorithms.Lean.Greedy.HuffmanTwoQueue
public import CSLibExt.Computability.Machines.WordRAMStructured
import CSLibExt.Algorithms.Lean.Sort.MergeSortWordRAM
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.ModEq

/-!
# The two-queue Huffman construction on the word-RAM

Two word-RAM programs that build the tree of the two-queue Huffman construction as a linked tree in
memory. On a nonempty list of `n` weights the first takes the weights in list order and runs in
`O(n)` instructions. The second sorts pointers to the weights first and runs in `O(n log n)`
instructions. Both work whenever, at every input length, the memory has at least seven cells per
input word and the words can address it. Each weight must fit in a word; sums of weights need not,
since the programs keep them in two words.

## Main definitions

* `huffmanWords`: the machine input of a weighted alphabet.
* `HuffmanTree.StoredAt`: a pointer denotes a linked tree in the memory of a machine state.
* `BuildsHuffmanTree`: a program halts within a number of instructions with the tree in memory.

## Main results

* `twoQueueHuffman_construction`: for a nonempty list of nonnegative weights in nondecreasing order,
  the second queue stays sorted and the construction returns an optimal tree, which for natural
  weights of distinct symbols is the tree of Huffman's algorithm. Under the conditions above, the
  first program builds the tree of the construction, and the second that of a rearrangement of the
  list with weights in nondecreasing order, within the two bounds.

## Implementation notes

For `n` weights, cell 0 first holds `n` and cells `1, …, n` the weights, so a pointer to a weight is
also the pointer that denotes its leaf. Cells `n + 1, …, 3 * n` hold two arrays of `n` pointers, one
of which is the first queue. From cell `3 * n + 1` on, the second queue is a sequence of records of
four cells: the pointers to the left and the right subtree, and the high and the low word of the
total weight. At the end cell 0 holds the pointer to the root.

The registers are: 0 holds zero and 1 one, 2 the number `n`, 3 and 4 the ends of the first queue,
5 and 6 those of the second queue, 13, 14 and 15 the constants two, three and four, 16 the number of
merges plus one. A removed tree is described by registers 8, 9 and 10: its pointer and the low and
high word of its weight. Registers 11 and 12 keep the weight of the first removed tree; 7, 17 and 18
are scratch.

## References

* J. van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976 (not read; unverified)
-/

@[expose] public section

namespace Cslib.Algorithms.Lean

universe u

open Cslib.Computability.Machines.WordRAM

namespace HuffmanTwoQueue

variable {α : Type u}

/-! ### The two-queue phase -/

/-- Remove the front of the first queue. -/
private def takeLeaf : List Instruction :=
  [.load 8 3, .load 9 8, .literal 10 0, .compute 3 .add 3 1]

/-- Remove the front of the second queue. -/
private def takeMerged : List Instruction :=
  [.compute 8 .add 5 0, .compute 17 .add 5 13, .load 10 17, .compute 17 .add 5 14, .load 9 17,
    .compute 5 .add 5 15]

/-- Load the weights of the two fronts and compare them as words. -/
private def compareFronts : List Instruction :=
  [.load 8 3, .load 9 8, .compute 17 .add 5 13, .load 10 17, .compute 17 .add 5 14, .load 18 17,
    .compute 7 .le 9 18]

/-- Remove the lighter front when both queues are nonempty. A front of the second queue whose weight
has a nonzero high word is heavier than every leaf. -/
private def popBoth : Code :=
  .seq (.block compareFronts) <|
    .ite 10 (.block takeLeaf) <| .ite 7 (.block takeLeaf) (.block takeMerged)

/-- Remove the lighter front when at least one queue is nonempty. -/
private def popCode : Code :=
  .seq (.block [.compute 7 .eq 3 4]) <|
    .ite 7 (.block takeMerged) <|
      .seq (.block [.compute 7 .eq 5 6]) <|
        .ite 7 (.block takeLeaf) popBoth

/-- Store the pointer of the first removed tree in the new record and keep its weight. -/
private def saveFirst : List Instruction :=
  [.store 6 8, .compute 11 .add 9 0, .compute 12 .add 10 0]

/-- Complete the new record with the second pointer and the sum of the two weights, with carry. -/
private def writeMerge : List Instruction :=
  [.compute 17 .add 6 1, .store 17 8, .compute 9 .add 11 9, .compute 7 .lt 9 11,
    .compute 10 .add 10 12, .compute 10 .add 10 7, .compute 17 .add 6 13, .store 17 10,
    .compute 17 .add 6 14, .store 17 9, .compute 6 .add 6 15, .compute 16 .add 16 1]

/-- One step of the two-queue construction. -/
private def mergeCode : Code :=
  .seq popCode <| .seq (.block saveFirst) <| .seq popCode (.block writeMerge)

/-- Set up the empty second queue, the constants and the counter. -/
private def setup : List Instruction :=
  [.compute 5 .add 2 2, .compute 5 .add 5 2, .compute 5 .add 5 1, .compute 6 .add 5 0,
    .literal 13 2, .literal 14 3, .literal 15 4, .literal 16 1]

/-- The two-queue construction on a first queue of `n` leaf pointers. -/
private def queueCode : Code :=
  .seq (.block setup) <| .seq (.while [.compute 7 .lt 16 2] 7 mergeCode) <|
    .seq popCode (.block [.store 0 8])

/-- The pointer `p` denotes the tree as a linked tree over `input`, with every fork stored in cells
above `input.length` and below `B`. -/
private def Linked (input : List (α × ℕ)) (B : ℕ) (mem : ℕ → ℕ) : HuffmanTree α → ℕ → Prop
  | .leaf a v, p => 0 < p ∧ input[p - 1]? = some (a, v)
  | .fork l r, p => input.length < p ∧ p + 1 < B ∧ Linked input B mem l (mem p) ∧
      Linked input B mem r (mem (p + 1))

private lemma Linked.congr {input : List (α × ℕ)} {B B' : ℕ} {mem mem' : ℕ → ℕ} (hB : B ≤ B')
    (hmem : ∀ a, 0 < a → a < B → mem' a = mem a) {t : HuffmanTree α} {p : ℕ}
    (h : Linked input B mem t p) : Linked input B' mem' t p := by
  induction t generalizing p with
  | leaf => exact h
  | fork l r ihl ihr =>
      obtain ⟨h₁, h₂, hl, hr⟩ := h
      refine ⟨h₁, by omega, ?_, ?_⟩
      · rw [hmem p (by omega) (by omega)]
        exact ihl hl
      · rw [hmem (p + 1) (by omega) (by omega)]
        exact ihr hr

/-- The store holds the two queues, listed from the front, as the implementation notes describe: the
first of leaves of `input`, the second of trees over `input` with their weights in two words. The
free cells begin at the address in register 6, which is below `S`. -/
private structure QueueStore (w S : ℕ) (input : List (α × ℕ)) (σ : Store)
    (leaves merged : List (HuffmanTree α)) : Prop where
  zero : σ.reg 0 = 0
  one : σ.reg 1 = 1
  two : σ.reg 13 = 2
  three : σ.reg 14 = 3
  four : σ.reg 15 = 4
  length : σ.reg 2 = input.length
  weight : ∀ p x, 0 < p → input[p - 1]? = some x → σ.mem p = x.2
  leavesEnd : σ.reg 3 + leaves.length = σ.reg 4
  leavesStart : input.length < σ.reg 3
  leavesCap : σ.reg 4 ≤ 3 * input.length + 1
  leaves : ∀ k t, leaves[k]? = some t → ∃ x, 0 < σ.mem (σ.reg 3 + k) ∧
    input[σ.mem (σ.reg 3 + k) - 1]? = some x ∧ t = .leaf x.1 x.2
  mergedEnd : σ.reg 5 + 4 * merged.length = σ.reg 6
  mergedStart : 3 * input.length < σ.reg 5
  mergedCap : σ.reg 6 < S
  merged : ∀ k t, merged[k]? = some t → Linked input (σ.reg 6) σ.mem t (σ.reg 5 + 4 * k) ∧
    σ.mem (σ.reg 5 + 4 * k + 2) = t.totalWeight / 2 ^ w ∧
    σ.mem (σ.reg 5 + 4 * k + 3) = t.totalWeight

private lemma lt_length_of_getElem? {β : Type*} {l : List β} {k : ℕ} {x : β}
    (h : l[k]? = some x) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

-- The invariant depends only on its registers and on the nonzero cells below the free ones.
private lemma QueueStore.congr {w S : ℕ} {input : List (α × ℕ)} {σ σ' : Store}
    {leaves merged : List (HuffmanTree α)} (h : QueueStore w S input σ leaves merged)
    (hreg : ∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 13, 14, 15], σ'.reg r = σ.reg r)
    (hmem : ∀ a, 0 < a → a < σ.reg 6 → σ'.mem a = σ.mem a) :
    QueueStore w S input σ' leaves merged := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hreg
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h13, h14, h15⟩ := hreg
  have hm := h.mergedEnd
  have hs := h.mergedStart
  constructor
  · rw [h0, h.zero]
  · rw [h1, h.one]
  · rw [h13, h.two]
  · rw [h14, h.three]
  · rw [h15, h.four]
  · rw [h2, h.length]
  · intro p x hp hx
    have := lt_length_of_getElem? hx
    rw [hmem p hp (by omega)]
    exact h.weight p x hp hx
  · rw [h3, h4, h.leavesEnd]
  · rw [h3]; exact h.leavesStart
  · rw [h4]; exact h.leavesCap
  · intro k t ht
    have := lt_length_of_getElem? ht
    have := h.leavesEnd
    have := h.leavesCap
    have := h.leavesStart
    rw [h3, hmem _ (by omega) (by omega)]
    exact h.leaves k t ht
  · rw [h5, h6, h.mergedEnd]
  · rw [h5]; exact h.mergedStart
  · rw [h6]; exact h.mergedCap
  · intro k t ht
    have := lt_length_of_getElem? ht
    rw [h5, h6, hmem _ (by omega) (by omega), hmem _ (by omega) (by omega)]
    exact ⟨(h.merged k t ht).1.congr le_rfl hmem, (h.merged k t ht).2⟩

-- Appending a record at the first free cell appends its tree to the second queue.
private lemma QueueStore.append {w S : ℕ} {input : List (α × ℕ)} {σ σ' : Store}
    {leaves merged : List (HuffmanTree α)} {m : HuffmanTree α}
    (h : QueueStore w S input σ leaves merged)
    (hreg : ∀ r ∈ [0, 1, 2, 3, 4, 5, 13, 14, 15], σ'.reg r = σ.reg r)
    (h6 : σ'.reg 6 = σ.reg 6 + 4) (hcap : σ.reg 6 + 4 < S)
    (hmem : ∀ a, 0 < a → a < σ.reg 6 → σ'.mem a = σ.mem a)
    (hm : Linked input (σ.reg 6 + 4) σ'.mem m (σ.reg 6))
    (hhi : σ'.mem (σ.reg 6 + 2) = m.totalWeight / 2 ^ w)
    (hlo : σ'.mem (σ.reg 6 + 3) = m.totalWeight) :
    QueueStore w S input σ' leaves (merged ++ [m]) := by
  have h' : QueueStore w S input { σ' with reg := Function.update σ'.reg 6 (σ.reg 6) } leaves
      merged := by
    refine h.congr (fun r hr => ?_) hmem
    by_cases hr6 : r = 6
    · subst hr6
      simp
    · simp only [Function.update_of_ne hr6]
      refine hreg r ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      omega
  have he := h'.mergedEnd
  have hs := h'.mergedStart
  have hc := h'.merged
  simp only [Function.update_apply, Nat.reduceEqDiff, ite_false, ite_true] at he hs hc
  exact {
    zero := by simpa [Function.update_apply] using h'.zero
    one := by simpa [Function.update_apply] using h'.one
    two := by simpa [Function.update_apply] using h'.two
    three := by simpa [Function.update_apply] using h'.three
    four := by simpa [Function.update_apply] using h'.four
    length := by simpa [Function.update_apply] using h'.length
    weight := h'.weight
    leavesEnd := by simpa [Function.update_apply] using h'.leavesEnd
    leavesStart := by simpa [Function.update_apply] using h'.leavesStart
    leavesCap := by simpa [Function.update_apply] using h'.leavesCap
    leaves := by simpa [Function.update_apply] using h'.leaves
    mergedEnd := by rw [h6, List.length_append, List.length_singleton]; omega
    mergedStart := hs
    mergedCap := by rw [h6]; exact hcap
    merged := by
      intro k t ht
      rcases Nat.lt_or_ge k merged.length with hk | hk
      · rw [List.getElem?_append_left hk] at ht
        rw [h6]
        exact ⟨(hc k t ht).1.congr (by omega) fun _ _ _ => rfl, (hc k t ht).2⟩
      · rw [List.getElem?_append_right hk, List.getElem?_singleton] at ht
        split at ht
        · simp only [Option.some.injEq] at ht
          subst ht
          rw [show σ'.reg 5 + 4 * k = σ.reg 6 by omega, h6]
          exact ⟨hm, hhi, hlo⟩
        · contradiction }

private lemma QueueStore.tail₁ {w S : ℕ} {input : List (α × ℕ)} {σ σ' : Store} {x : HuffmanTree α}
    {leaves merged : List (HuffmanTree α)} (h : QueueStore w S input σ (x :: leaves) merged)
    (hreg : ∀ r ∈ [0, 1, 2, 4, 5, 6, 13, 14, 15], σ'.reg r = σ.reg r)
    (h3 : σ'.reg 3 = σ.reg 3 + 1) (hmem : σ'.mem = σ.mem) :
    QueueStore w S input σ' leaves merged := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hreg
  obtain ⟨h0, h1, h2, h4, h5, h6, h13, h14, h15⟩ := hreg
  have he := h.leavesEnd
  have hs := h.leavesStart
  rw [List.length_cons] at he
  constructor
  · rw [h0, h.zero]
  · rw [h1, h.one]
  · rw [h13, h.two]
  · rw [h14, h.three]
  · rw [h15, h.four]
  · rw [h2, h.length]
  · rw [hmem]; exact h.weight
  · omega
  · omega
  · rw [h4]; exact h.leavesCap
  · intro k t ht
    rw [h3, hmem, Nat.add_assoc, Nat.add_comm 1]
    exact h.leaves (k + 1) t ht
  · rw [h5, h6, h.mergedEnd]
  · rw [h5]; exact h.mergedStart
  · rw [h6]; exact h.mergedCap
  · rw [h5, h6, hmem]; exact h.merged

private lemma QueueStore.tail₂ {w S : ℕ} {input : List (α × ℕ)} {σ σ' : Store} {x : HuffmanTree α}
    {leaves merged : List (HuffmanTree α)} (h : QueueStore w S input σ leaves (x :: merged))
    (hreg : ∀ r ∈ [0, 1, 2, 3, 4, 6, 13, 14, 15], σ'.reg r = σ.reg r)
    (h5 : σ'.reg 5 = σ.reg 5 + 4) (hmem : σ'.mem = σ.mem) :
    QueueStore w S input σ' leaves merged := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hreg
  obtain ⟨h0, h1, h2, h3, h4, h6, h13, h14, h15⟩ := hreg
  have he := h.mergedEnd
  have hs := h.mergedStart
  rw [List.length_cons] at he
  constructor
  · rw [h0, h.zero]
  · rw [h1, h.one]
  · rw [h13, h.two]
  · rw [h14, h.three]
  · rw [h15, h.four]
  · rw [h2, h.length]
  · rw [hmem]; exact h.weight
  · rw [h3, h4, h.leavesEnd]
  · rw [h3]; exact h.leavesStart
  · rw [h4]; exact h.leavesCap
  · rw [h3, hmem]; exact h.leaves
  · omega
  · omega
  · rw [h6]; exact h.mergedCap
  · intro k t ht
    rw [h5, h6, hmem, show σ.reg 5 + 4 + 4 * k = σ.reg 5 + 4 * (k + 1) by omega]
    exact h.merged (k + 1) t ht

/-- From the store `σ` to the store `σ'` the tree `x` was removed: registers 8, 9 and 10 of `σ'`
hold its pointer, its weight and the high word of its weight. Registers 6, 11, 12 and 16 and the
memory are unchanged. -/
private structure Popped (w : ℕ) (input : List (α × ℕ)) (σ : Store) (x : HuffmanTree α)
    (σ' : Store) : Prop where
  pointer : Linked input (σ.reg 6) σ.mem x (σ'.reg 8)
  low : σ'.reg 9 = x.totalWeight
  high : σ'.reg 10 = x.totalWeight / 2 ^ w
  mem : σ'.mem = σ.mem
  reg : ∀ r ∈ [6, 11, 12, 16], σ'.reg r = σ.reg r

section Pop

variable {w S : ℕ} {input : List (α × ℕ)} {σ σ₁ : Store} {x : HuffmanTree α}
  {leaves merged leaves' merged' : List (HuffmanTree α)}

private lemma takeLeaf_spec (h : QueueStore w S input σ (x :: leaves) merged)
    (hbound : ∀ a ∈ input, a.2 < 2 ^ w) :
    RunsWithin w S (.block takeLeaf) σ 6 fun σ' =>
      QueueStore w S input σ' leaves merged ∧ Popped w input σ x σ' := by
  obtain ⟨a, hp, ha, rfl⟩ := h.leaves 0 _ rfl
  have hlt := lt_length_of_getElem? ha
  have h₁ := h.leavesEnd
  have h₂ := h.leavesCap
  have h₃ := h.leavesStart
  have h₄ := h.mergedStart
  have h₅ := h.mergedCap
  have h₆ := h.mergedEnd
  have hw := h.weight _ _ hp ha
  rw [Nat.add_zero] at hp ha hlt hw
  rw [List.length_cons] at h₁
  refine (RunsWithin.block ?_ ?_).mono (by simp [takeLeaf]) fun _ h => h
  · simp only [takeLeaf, BlockOk, Store.apply, Function.update_apply]
    simp
    omega
  · have hzero : a.2 / 2 ^ w = 0 := Nat.div_eq_of_lt (hbound a (List.mem_of_getElem? ha))
    refine ⟨h.tail₁ ?_ ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [takeLeaf, runBlock, Store.apply, Function.update_apply]
    · simp [takeLeaf, runBlock, Store.apply, h.one]
    · simp [takeLeaf, runBlock, Store.apply]
    · simpa [takeLeaf, runBlock, Store.apply, Function.update_apply, Linked] using ⟨hp, ha⟩
    · simpa [takeLeaf, runBlock, Store.apply, Function.update_apply, HuffmanTree.totalWeight]
        using hw
    · simpa [takeLeaf, runBlock, Store.apply, Function.update_apply, HuffmanTree.totalWeight]
        using hzero.symm
    · simp [takeLeaf, runBlock, Store.apply]
    · simp [takeLeaf, runBlock, Store.apply, Function.update_apply]

private lemma takeMerged_spec (h : QueueStore w S input σ leaves (x :: merged)) :
    RunsWithin w S (.block takeMerged) σ 6 fun σ' =>
      QueueStore w S input σ' leaves merged ∧ Popped w input σ x σ' := by
  obtain ⟨hp, hhi, hlo⟩ := h.merged 0 _ rfl
  have h₅ := h.mergedCap
  have h₆ := h.mergedEnd
  rw [List.length_cons] at h₆
  rw [Nat.mul_zero, Nat.add_zero] at hp hhi hlo
  refine (RunsWithin.block ?_ ?_).mono (by simp [takeMerged]) fun _ h => h
  · simp only [takeMerged, BlockOk, Store.apply, Function.update_apply]
    simp [h.two, h.three]
    omega
  · refine ⟨h.tail₂ ?_ ?_ ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [takeMerged, runBlock, Store.apply, Function.update_apply]
    · simp [takeMerged, runBlock, Store.apply, h.four]
    · simp [takeMerged, runBlock, Store.apply]
    · simpa [takeMerged, runBlock, Store.apply, Function.update_apply, h.zero] using hp
    · simpa [takeMerged, runBlock, Store.apply, Function.update_apply, h.three] using hlo
    · simpa [takeMerged, runBlock, Store.apply, Function.update_apply, h.two] using hhi
    · simp [takeMerged, runBlock, Store.apply]
    · simp [takeMerged, runBlock, Store.apply, Function.update_apply]

private lemma Popped.trans {σ' : Store} (h : Popped w input σ₁ x σ') (hmem : σ₁.mem = σ.mem)
    (hreg : ∀ r ∈ [6, 11, 12, 16], σ₁.reg r = σ.reg r) : Popped w input σ x σ' where
  pointer := by
    have := h.pointer
    rwa [hmem, hreg 6 (by simp)] at this
  low := h.low
  high := h.high
  mem := h.mem.trans hmem
  reg r hr := (h.reg r hr).trans (hreg r hr)

-- Loading and comparing two fronts: register 10 holds the high word of the weight of the front of
-- the second queue, and register 7 the comparison of the two weights as words.
private lemma compareFronts_spec {a : α × ℕ} {z : HuffmanTree α}
    (h : QueueStore w S input σ (.leaf a.1 a.2 :: leaves) (z :: merged)) :
    BlockOk w S compareFronts σ ∧
      (runBlock w compareFronts σ).reg 10 = z.totalWeight / 2 ^ w ∧
      (runBlock w compareFronts σ).reg 7 = evalNat w .le a.2 z.totalWeight ∧
      (runBlock w compareFronts σ).mem = σ.mem ∧
      ∀ r ∈ [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16],
        (runBlock w compareFronts σ).reg r = σ.reg r := by
  obtain ⟨b, hp, hb, hab⟩ := h.leaves 0 _ rfl
  obtain ⟨-, hhi, hlo⟩ := h.merged 0 _ rfl
  have hweight := h.weight _ _ hp hb
  have hlt := lt_length_of_getElem? hb
  have h₁ := h.leavesEnd
  have h₂ := h.leavesCap
  have h₃ := h.leavesStart
  have h₄ := h.mergedStart
  have h₅ := h.mergedCap
  have h₆ := h.mergedEnd
  rw [List.length_cons] at h₁ h₆
  simp only [Nat.add_zero, Nat.mul_zero, HuffmanTree.leaf.injEq] at hp hb hhi hlo hweight hlt hab
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [compareFronts, BlockOk, Store.apply, Function.update_apply]
    simp [h.two, h.three]
    omega
  · simp [compareFronts, runBlock, Store.apply, h.two, hhi]
  · simp [compareFronts, runBlock, Store.apply, h.three, hlo, hweight, hab.2]
  · simp [compareFronts, runBlock, Store.apply]
  · simp [compareFronts, runBlock, Store.apply, Function.update_apply]

-- Removing the lighter of two existing fronts.
private lemma popBoth_spec (hw : 0 < w) {y z : HuffmanTree α}
    (h : QueueStore w S input σ (y :: leaves) (z :: merged)) (hbound : ∀ a ∈ input, a.2 < 2 ^ w)
    (hheavy : z.totalWeight < 2 ^ w * 2 ^ w)
    (hx : popLighter? HuffmanTree.totalWeight (y :: leaves) (z :: merged) =
      some (x, leaves', merged')) :
    RunsWithin w S popBoth σ 17 fun σ' =>
      QueueStore w S input σ' leaves' merged' ∧ Popped w input σ x σ' := by
  obtain ⟨a, -, ha, rfl⟩ := h.leaves 0 _ rfl
  have ha' := hbound a (List.mem_of_getElem? ha)
  obtain ⟨hok, hhi, hle, hmem, hreg⟩ := compareFronts_spec h
  generalize hσ₁ : runBlock w compareFronts σ = σ₁ at hhi hle hmem hreg
  have hflag₁ : σ₁.reg 7 % 2 ^ w = 0 ↔ ¬a.2 ≤ z.totalWeight % 2 ^ w := by
    rw [hle, evalNat_le hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt ha']
  have hq : QueueStore w S input σ₁ (.leaf a.1 a.2 :: leaves) (z :: merged) := h.congr
    (fun r hr => hreg r (by simp only [List.mem_cons] at hr ⊢; tauto)) fun _ _ _ => by rw [hmem]
  have hback : ∀ {t σ'}, Popped w input σ₁ t σ' → Popped w input σ t σ' := fun h =>
    h.trans hmem fun r hr => hreg r (by simp only [List.mem_cons] at hr ⊢; tauto)
  have hdiv : z.totalWeight / 2 ^ w < 2 ^ w := Nat.div_lt_of_lt_mul hheavy
  rw [popLighter?] at hx
  refine RunsWithin.mono (T₁ := 7 + (8 + 2)) (.seq (P := (· = σ₁)) (.block hok hσ₁)
    fun _ hσ => ?_) (by omega) fun _ h => h
  subst hσ
  refine .ite (fun hflag => ?_) fun hflag => (RunsWithin.ite (T := 6) (fun hflag' => ?_)
    fun hflag' => ?_)
  · rw [hhi, Nat.mod_eq_of_lt hdiv] at hflag
    have hle : 2 ^ w ≤ z.totalWeight := by
      by_contra hlt
      exact hflag (Nat.div_eq_of_lt (not_le.mp hlt))
    rw [ite_eq_left (show (HuffmanTree.leaf a.1 a.2).totalWeight ≤ _ from ha'.le.trans hle)] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact (takeLeaf_spec hq hbound).mono (by omega) fun _ h => ⟨h.1, hback h.2⟩
  all_goals
    rw [hhi, Nat.mod_eq_of_lt hdiv, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos w)] at hflag
    rw [Nat.mod_eq_of_lt hflag] at hflag₁
  · rw [ite_eq_left (show (HuffmanTree.leaf a.1 a.2).totalWeight ≤ _ from
      not_not.mp (mt hflag₁.mpr hflag'))] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact (takeLeaf_spec hq hbound).mono (by omega) fun _ h => ⟨h.1, hback h.2⟩
  · rw [ite_eq_right (show ¬(HuffmanTree.leaf a.1 a.2).totalWeight ≤ _ from hflag₁.mp hflag')] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact (takeMerged_spec hq).mono (by omega) fun _ h => ⟨h.1, hback h.2⟩

-- Removing the lighter front.
private lemma popCode_spec (hw : 0 < w) (hS : S ≤ 2 ^ w)
    (h : QueueStore w S input σ leaves merged) (hbound : ∀ a ∈ input, a.2 < 2 ^ w)
    (hheavy : ∀ t ∈ merged, t.totalWeight < 2 ^ w * 2 ^ w)
    (hx : popLighter? HuffmanTree.totalWeight leaves merged = some (x, leaves', merged')) :
    RunsWithin w S popCode σ 23 fun σ' =>
      QueueStore w S input σ' leaves' merged' ∧ Popped w input σ x σ' := by
  have h₁ := h.leavesEnd
  have h₂ := h.leavesCap
  have h₃ := h.leavesStart
  have h₄ := h.mergedStart
  have h₅ := h.mergedCap
  have h₆ := h.mergedEnd
  -- The first test finds whether the first queue is empty.
  let σ₁ := runBlock w [.compute 7 .eq 3 4] σ
  have hreg₁ : ∀ r, r ≠ 7 → σ₁.reg r = σ.reg r := fun r hr => Function.update_of_ne hr _ _
  have hflag₁ : σ₁.reg 7 % 2 ^ w = 0 ↔ leaves ≠ [] := by
    simp only [σ₁, runBlock_compute, Function.update_self]
    rw [evalNat_eq hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega),
      ← List.length_pos_iff]
    omega
  have hq₁ : QueueStore w S input σ₁ leaves merged := h.congr
    (fun r hr => hreg₁ r (by rintro rfl; simp at hr)) fun _ _ _ => rfl
  refine RunsWithin.mono (T₁ := 1 + (20 + 2)) (.seq (P := (· = σ₁))
    (.block ⟨trivial, trivial⟩ rfl) fun _ hσ => ?_) (by omega) fun _ h => h
  subst hσ
  refine .ite (fun hflag => ?_) fun hflag => ?_
  · -- Only the second queue is nonempty.
    have hnil : leaves = [] := not_not.mp fun hne => hflag (hflag₁.mpr hne)
    subst hnil
    rcases merged with _ | ⟨z, merged⟩
    · simp [popLighter?] at hx
    · obtain ⟨rfl, rfl, rfl⟩ : z = x ∧ [] = leaves' ∧ merged = merged' := by
        simpa [popLighter?] using hx
      exact (takeMerged_spec hq₁).mono (by omega) fun _ h =>
        ⟨h.1, h.2.trans rfl fun r hr => hreg₁ r (by rintro rfl; simp at hr)⟩
  rcases leaves with _ | ⟨y, leaves⟩
  · exact absurd rfl (hflag₁.mp hflag)
  -- The second test finds whether the second queue is empty.
  let σ₂ := runBlock w [.compute 7 .eq 5 6] σ₁
  have hreg₂ : ∀ r, r ≠ 7 → σ₂.reg r = σ.reg r := fun r hr =>
    (Function.update_of_ne hr _ _).trans (hreg₁ r hr)
  have hflag₂ : σ₂.reg 7 % 2 ^ w = 0 ↔ merged ≠ [] := by
    simp only [σ₂, runBlock_compute, Function.update_self]
    rw [hreg₁ 5 (by omega), hreg₁ 6 (by omega), evalNat_eq hw, truthValue_mod_eq_zero_iff hw,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), ← List.length_pos_iff]
    omega
  have hq₂ : QueueStore w S input σ₂ (y :: leaves) merged := h.congr
    (fun r hr => hreg₂ r (by rintro rfl; simp at hr)) fun _ _ _ => rfl
  refine RunsWithin.mono (T₁ := 1 + (17 + 2)) (.seq (P := (· = σ₂))
    (.block ⟨trivial, trivial⟩ rfl) fun _ hσ => ?_) (by omega) fun _ h => h
  subst hσ
  refine .ite (fun hflag => ?_) fun hflag => ?_
  · -- Only the first queue is nonempty.
    have hnil : merged = [] := not_not.mp fun hne => hflag (hflag₂.mpr hne)
    subst hnil
    obtain ⟨rfl, rfl, rfl⟩ : y = x ∧ leaves = leaves' ∧ [] = merged' := by
      simpa [popLighter?] using hx
    exact (takeLeaf_spec hq₂ hbound).mono (by omega) fun _ h =>
      ⟨h.1, h.2.trans rfl fun r hr => hreg₂ r (by rintro rfl; simp at hr)⟩
  rcases merged with _ | ⟨z, merged⟩
  · exact absurd rfl (hflag₂.mp hflag)
  · exact (popBoth_spec hw hq₂ hbound (hheavy z List.mem_cons_self) hx).mono (by omega)
      fun _ h => ⟨h.1, h.2.trans rfl fun r hr => hreg₂ r (by rintro rfl; simp at hr)⟩

/-- The total weight of the trees in the two queues. -/
private def queued (leaves merged : List (HuffmanTree α)) : ℕ :=
  ((leaves ++ merged).map HuffmanTree.totalWeight).sum

private lemma queued_pop
    (h : popLighter? HuffmanTree.totalWeight leaves merged = some (x, leaves', merged')) :
    x.totalWeight + queued leaves' merged' = queued leaves merged := by
  simpa [queued] using ((popLighter?_perm h).map HuffmanTree.totalWeight).sum_eq

private lemma le_queued {t : HuffmanTree α} (h : t ∈ merged) :
    t.totalWeight ≤ queued leaves merged :=
  List.le_sum_of_mem (List.mem_map_of_mem (List.mem_append_right _ h))

/-- The first removed tree `x` is saved: its pointer is in the first free cell, its weight and the
high word of its weight in registers 11 and 12. -/
private structure Saved (w : ℕ) (input : List (α × ℕ)) (x : HuffmanTree α) (σ : Store) : Prop where
  pointer : Linked input (σ.reg 6) σ.mem x (σ.mem (σ.reg 6))
  low : σ.reg 11 = x.totalWeight
  high : σ.reg 12 = x.totalWeight / 2 ^ w

private lemma saveFirst_spec (h : QueueStore w S input σ₁ leaves merged)
    (hx : Popped w input σ x σ₁) :
    RunsWithin w S (.block saveFirst) σ₁ 3 fun σ' => QueueStore w S input σ' leaves merged ∧
      Saved w input x σ' ∧ σ'.reg 6 = σ.reg 6 ∧ σ'.reg 16 = σ.reg 16 := by
  have h6 := hx.reg 6 (by simp)
  have h16 := hx.reg 16 (by simp)
  have hcap := h.mergedCap
  refine (RunsWithin.block ?_ ?_).mono (by simp [saveFirst]) fun _ h => h
  · simpa [saveFirst, BlockOk, Store.apply] using hcap
  · have hmem : (runBlock w saveFirst σ₁).mem = Function.update σ₁.mem (σ₁.reg 6) (σ₁.reg 8) := by
      simp [saveFirst, runBlock, Store.apply]
    have hreg : ∀ r, r ≠ 11 → r ≠ 12 → (runBlock w saveFirst σ₁).reg r = σ₁.reg r := by
      intro r h1 h2
      simp [saveFirst, runBlock, Store.apply, Function.update_of_ne h1, Function.update_of_ne h2]
    have hkeep : ∀ a, 0 < a → a < σ₁.reg 6 → (runBlock w saveFirst σ₁).mem a = σ₁.mem a :=
      fun a _ ha => by rw [hmem, Function.update_of_ne (by omega)]
    refine ⟨h.congr (fun r hr => hreg r ?_ ?_) hkeep, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro rfl; simp at hr
    · rintro rfl; simp at hr
    · rw [hreg 6 (by omega) (by omega), hmem, Function.update_self, ← hmem]
      have := hx.pointer
      rw [← hx.mem, ← h6] at this
      exact this.congr le_rfl hkeep
    · simp [saveFirst, runBlock, Store.apply, h.zero, hx.low]
    · simp [saveFirst, runBlock, Store.apply, h.zero, hx.high]
    · rw [hreg 6 (by omega) (by omega), h6]
    · rw [hreg 16 (by omega) (by omega), h16]

private lemma carry (hw : 0 < w) (a b : ℕ) :
    b / 2 ^ w + a / 2 ^ w + evalNat w .lt (a + b) a = (a + b) / 2 ^ w := by
  have hpos := Nat.two_pow_pos w
  have ha := Nat.mod_lt a hpos
  have hb := Nat.mod_lt b hpos
  rw [evalNat_lt hw, Nat.add_div hpos]
  rcases Nat.lt_or_ge (a % 2 ^ w + b % 2 ^ w) (2 ^ w) with h | h
  · rw [Nat.add_mod_of_add_mod_lt h, ite_eq_right (by omega), ite_eq_right (by omega)]
    omega
  · have := Nat.add_mod_add_of_le_add_mod h
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    omega

private lemma writeMerge_spec (hw : 0 < w) {y : HuffmanTree α}
    (h : QueueStore w S input σ leaves merged) (hx : Saved w input x σ)
    (hy : Linked input (σ.reg 6) σ.mem y (σ.reg 8)) (hlow : σ.reg 9 = y.totalWeight)
    (hhigh : σ.reg 10 = y.totalWeight / 2 ^ w) (hcap : σ.reg 6 + 4 < S) :
    RunsWithin w S (.block writeMerge) σ 12 fun σ' =>
      QueueStore w S input σ' leaves (merged ++ [.fork x y]) ∧ σ'.reg 6 = σ.reg 6 + 4 ∧
        σ'.reg 16 = σ.reg 16 + 1 := by
  have hstart := h.mergedStart
  have hend := h.mergedEnd
  refine (RunsWithin.block ?_ ?_).mono (by simp [writeMerge]) fun _ h => h
  · simp only [writeMerge, BlockOk, Store.apply, Function.update_apply]
    simp [h.one, h.two, h.three]
    omega
  · have hmem : (runBlock w writeMerge σ).mem = Function.update (Function.update (Function.update
        σ.mem (σ.reg 6 + 1) (σ.reg 8)) (σ.reg 6 + 2) ((x.totalWeight + y.totalWeight) / 2 ^ w))
        (σ.reg 6 + 3) (x.totalWeight + y.totalWeight) := by
      rw [← carry hw]
      simp [writeMerge, runBlock, Store.apply, h.one, h.two, h.three,
        hx.low, hx.high, hlow, hhigh]
    have h6 : (runBlock w writeMerge σ).reg 6 = σ.reg 6 + 4 := by
      simp [writeMerge, runBlock, Store.apply, h.four]
    have hkeep : ∀ a, 0 < a → a < σ.reg 6 + 1 → (runBlock w writeMerge σ).mem a = σ.mem a := by
      intro a _ ha
      rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    refine ⟨h.append ?_ h6 hcap (fun a h₁ h₂ => hkeep a h₁ (by omega)) ?_ ?_ ?_, h6, ?_⟩
    · simp [writeMerge, runBlock, Store.apply, Function.update_apply]
    · refine ⟨by omega, by omega, ?_, ?_⟩
      · rw [hkeep _ (by omega) (by omega)]
        exact hx.pointer.congr (by omega) fun a h₁ h₂ => hkeep a h₁ (by omega)
      · rw [show (runBlock w writeMerge σ).mem (σ.reg 6 + 1) = σ.reg 8 by
          rw [hmem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_self]]
        exact hy.congr (by omega) fun a h₁ h₂ => hkeep a h₁ (by omega)
    · rw [hmem, Function.update_of_ne (by omega), Function.update_self]
      rfl
    · rw [hmem, Function.update_self]
      rfl
    · simp [writeMerge, runBlock, Store.apply, h.one]

-- One two-queue step.
private lemma mergeCode_spec (hw : 0 < w) (hS : S ≤ 2 ^ w) {y : HuffmanTree α}
    {leaves₁ merged₁ : List (HuffmanTree α)}
    (h : QueueStore w S input σ leaves merged) (hbound : ∀ a ∈ input, a.2 < 2 ^ w)
    (hsum : queued leaves merged < 2 ^ w * 2 ^ w) (hcap : σ.reg 6 + 4 < S)
    (hx : popLighter? HuffmanTree.totalWeight leaves merged = some (x, leaves₁, merged₁))
    (hy : popLighter? HuffmanTree.totalWeight leaves₁ merged₁ = some (y, leaves', merged')) :
    RunsWithin w S mergeCode σ 61 fun σ' =>
      QueueStore w S input σ' leaves' (merged' ++ [.fork x y]) ∧ σ'.reg 6 = σ.reg 6 + 4 ∧
        σ'.reg 16 = σ.reg 16 + 1 := by
  have hsum₁ := queued_pop hx
  refine RunsWithin.mono (T₁ := 23 + (3 + (23 + 12)))
    (.seq (popCode_spec hw hS h hbound (fun t ht => (le_queued ht).trans_lt hsum) hx)
      fun σ₁ ⟨hq₁, hp₁⟩ => .seq (saveFirst_spec hq₁ hp₁) fun σ₂ ⟨hq₂, hsaved, h6, h16⟩ =>
        .seq (popCode_spec hw hS hq₂ hbound
          (fun t ht => (le_queued (leaves := leaves₁) ht).trans_lt (by omega)) hy)
            fun σ₃ ⟨hq₃, hp₃⟩ => ?_) (by omega) fun _ h => h
  have h6' := hp₃.reg 6 (by simp)
  have h16' := hp₃.reg 16 (by simp)
  refine (writeMerge_spec hw (x := x) (y := y) hq₃ ⟨?_, ?_, ?_⟩ ?_ hp₃.low hp₃.high
    (by omega)).mono le_rfl fun σ' ⟨hq, hq6, hq16⟩ => ⟨hq, by omega, by omega⟩
  · rw [hp₃.mem, h6']
    exact hsaved.pointer
  · rw [hp₃.reg 11 (by simp), hsaved.low]
  · rw [hp₃.reg 12 (by simp), hsaved.high]
  · rw [hp₃.mem, h6']
    exact hp₃.pointer

-- The main loop performs all two-queue steps.
private lemma mergeLoop_spec (hw : 0 < w) (hS : S ≤ 2 ^ w) (hbound : ∀ a ∈ input, a.2 < 2 ^ w)
    (hn : input.length < 2 ^ w) (k : ℕ) :
    ∀ {σ : Store} {leaves merged : List (HuffmanTree α)}, QueueStore w S input σ leaves merged →
      (leaves ++ merged).length = k + 1 → σ.reg 16 + k = input.length →
      queued leaves merged < 2 ^ w * 2 ^ w → σ.reg 6 + 4 * k < S →
      ∃ leaves' merged', twoQueueRun? HuffmanTree.totalWeight .fork k leaves merged =
          some (leaves', merged') ∧
        (leaves' ++ merged').length = 1 ∧ queued leaves' merged' < 2 ^ w * 2 ^ w ∧
        RunsWithin w S (.while [.compute 7 .lt 16 2] 7 mergeCode) σ (64 * k + 2) fun σ' =>
          QueueStore w S input σ' leaves' merged' := by
  have hguard : ∀ {σ : Store} {leaves merged : List (HuffmanTree α)},
      QueueStore w S input σ leaves merged →
      QueueStore w S input (runBlock w [.compute 7 .lt 16 2] σ) leaves merged := fun h =>
    h.congr (fun r hr => Function.update_of_ne (by rintro rfl; simp at hr) _ _) fun _ _ _ => rfl
  have hflag : ∀ {σ : Store}, σ.reg 2 = input.length → σ.reg 16 ≤ input.length →
      ((runBlock w [.compute 7 .lt 16 2] σ).reg 7 % 2 ^ w = 0 ↔ ¬σ.reg 16 < input.length) := by
    intro σ h2 h16
    rw [runBlock_compute]
    simp only [Function.update_self]
    rw [evalNat_lt hw, truthValue_mod_eq_zero_iff hw, h2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hn]
  induction k with
  | zero =>
      intro σ leaves merged h hlen h16 hsum hcap
      exact ⟨leaves, merged, rfl, hlen, hsum, .whileDone ⟨trivial, trivial⟩
        ((hflag h.length (by omega)).mpr (by omega)) (hguard h)⟩
  | succ k ih =>
      intro σ leaves merged h hlen h16 hsum hcap
      obtain ⟨x, leaves₁, merged₁, hx⟩ := popLighter?_isSome HuffmanTree.totalWeight
        (leaves := leaves) (merged := merged) (by omega)
      have hlen₁ := (popLighter?_perm hx).length_eq
      rw [List.length_cons] at hlen₁
      obtain ⟨y, leaves₂, merged₂, hy⟩ := popLighter?_isSome HuffmanTree.totalWeight
        (leaves := leaves₁) (merged := merged₁) (by omega)
      have hlen₂ := (popLighter?_perm hy).length_eq
      rw [List.length_cons] at hlen₂
      have hsum₁ := queued_pop hx
      have hsum₂ := queued_pop hy
      have hsum' : queued leaves₂ (merged₂ ++ [HuffmanTree.fork x y]) = queued leaves merged := by
        rw [← hsum₁, ← hsum₂]
        simp only [queued, ← List.append_assoc, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, HuffmanTree.totalWeight]
        omega
      have h6 : (runBlock w [.compute 7 .lt 16 2] σ).reg 6 = σ.reg 6 := by
        simp [runBlock_compute]
      have h16' : (runBlock w [.compute 7 .lt 16 2] σ).reg 16 = σ.reg 16 := by
        simp [runBlock_compute]
      obtain ⟨t, σ', ht, hexec, hq, hq6, hq16⟩ :=
        mergeCode_spec hw hS (hguard h) hbound hsum (by omega) hx hy
      obtain ⟨leaves', merged', hrun, hone, hsum'', hloop⟩ := ih hq (by
        rw [← List.append_assoc, List.length_append, List.length_singleton]
        omega) (by omega) (by omega) (by omega)
      have hstep := RunsWithin.whileStep (σ := σ) (g := [.compute 7 .lt 16 2]) (r := 7)
        (P := (· = σ')) ⟨trivial, trivial⟩ (fun h0 => (hflag h.length (by omega)).mp h0 (by omega))
        ⟨t, σ', ht, hexec, rfl⟩ (by rintro _ rfl; exact hloop)
      exact ⟨leaves', merged', by simp only [twoQueueRun?, hx, hy, hrun], hone, hsum'',
        hstep.mono (by rw [List.length_singleton]; omega) fun _ h => h⟩

-- The two-queue phase: from a first queue of $n$ leaf pointers, it leaves in cell zero a pointer
-- to the tree of the two-queue construction.
private lemma queueCode_spec (hS : S ≤ 2 ^ w) (hcap : 7 * (input.length + 1) ≤ S)
    (hpos : 0 < input.length) (hbound : ∀ a ∈ input, a.2 < 2 ^ w)
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1) (h2 : σ.reg 2 = input.length)
    (hweight : ∀ p x, 0 < p → input[p - 1]? = some x → σ.mem p = x.2)
    (hend : σ.reg 3 + leaves.length = σ.reg 4) (hstart : input.length < σ.reg 3)
    (hlast : σ.reg 4 ≤ 3 * input.length + 1) (hlen : leaves.length = input.length)
    (hleaves : ∀ k t, leaves[k]? = some t → ∃ x, 0 < σ.mem (σ.reg 3 + k) ∧
      input[σ.mem (σ.reg 3 + k) - 1]? = some x ∧ t = .leaf x.1 x.2) :
    ∃ tree, twoQueue? HuffmanTree.totalWeight .fork leaves = some tree ∧
      RunsWithin w S queueCode σ (64 * input.length) fun σ' =>
        Linked input S σ'.mem tree (σ'.mem 0) := by
  have hw : 0 < w := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hS
    omega
  -- The state after the setup block.
  have h6 : (runBlock w setup σ).reg 6 = 3 * input.length + 1 := by
    simp [setup, runBlock, Store.apply, h0, h1, h2]
    omega
  have h16 : (runBlock w setup σ).reg 16 = 1 := by
    simp [setup, runBlock, Store.apply]
  have hq : QueueStore w S input (runBlock w setup σ) leaves [] := by
    have hreg : ∀ r ∈ [0, 1, 2, 3, 4], (runBlock w setup σ).reg r = σ.reg r := by
      simp [setup, runBlock, Store.apply]
    have h3 := hreg 3 (by simp)
    have h4 := hreg 4 (by simp)
    have h5 : (runBlock w setup σ).reg 5 = (runBlock w setup σ).reg 6 := by
      simp [setup, runBlock, Store.apply, h0]
    have hmem : (runBlock w setup σ).mem = σ.mem := by simp [setup, runBlock, Store.apply]
    constructor
    · rw [hreg 0 (by simp), h0]
    · rw [hreg 1 (by simp), h1]
    · simp [setup, runBlock, Store.apply]
    · simp [setup, runBlock, Store.apply]
    · simp [setup, runBlock, Store.apply]
    · rw [hreg 2 (by simp), h2]
    · rwa [hmem]
    · rw [h3, h4, hend]
    · rwa [h3]
    · rwa [h4]
    · rwa [h3, hmem]
    · rw [h5]
      rfl
    · omega
    · omega
    · simp
  have hsum : queued leaves [] < 2 ^ w * 2 ^ w := by
    have hle : ∀ v ∈ (leaves ++ []).map HuffmanTree.totalWeight, v ≤ 2 ^ w := by
      intro v hv
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
      rw [List.append_nil] at ht
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨x, -, hx, rfl⟩ := hleaves k t hk
      exact (hbound x (List.mem_of_getElem? hx)).le
    have h := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, List.append_nil, hlen, smul_eq_mul] at h
    rw [queued, List.append_nil]
    exact h.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos w))
  obtain ⟨leaves₁, merged₁, hrun, hone, hsum₁, hloop⟩ :=
    mergeLoop_spec hw hS hbound (by omega) (input.length - 1) hq
      (by rw [List.append_nil]; omega) (by omega) hsum (by omega)
  obtain ⟨tree, leaves₂, merged₂, hpop⟩ := popLighter?_isSome HuffmanTree.totalWeight
    (leaves := leaves₁) (merged := merged₁) (by omega)
  refine ⟨tree, by rw [twoQueue?, hlen, hrun, Option.bind_some, hpop]; rfl, ?_⟩
  refine RunsWithin.mono (T₁ := 8 + ((64 * (input.length - 1) + 2) + (23 + 1)))
    (.seq (P := (· = runBlock w setup σ)) (.block (by simp [setup, BlockOk]) rfl) ?_)
      (by omega) fun _ h => h
  rintro _ rfl
  refine .seq hloop fun σ₂ hq₂ => .seq (popCode_spec hw hS hq₂ hbound
    (fun t ht => (le_queued ht).trans_lt hsum₁) hpop) fun σ₃ ⟨hq₃, hp₃⟩ => .block ?_ ?_
  · simpa [BlockOk, hq₃.zero] using (by omega : 0 < S)
  · have h6₃ := hp₃.reg 6 (by simp)
    have hcap₃ := hq₂.mergedCap
    have hmem : (runBlock w [.store 0 8] σ₃).mem = Function.update σ₃.mem 0 (σ₃.reg 8) := by
      simp [runBlock, Store.apply, hq₃.zero]
    rw [hmem, Function.update_self]
    refine hp₃.pointer.congr (by omega) fun a ha _ => ?_
    rw [Function.update_of_ne (by omega), hp₃.mem]

end Pop

/-! ### The leaf pointers -/

/-- Load `n` and compute the ends of the first pointer array. -/
private def readLength : List Instruction :=
  [.literal 1 1, .load 2 0, .compute 3 .add 2 1, .compute 4 .add 3 2]

/-- Write the pointers `1, …, n` to the first pointer array. -/
private def fillCode : Code :=
  .while [.compute 7 .lt 8 2] 7 (.block [.compute 8 .add 8 1, .compute 17 .add 2 8, .store 17 8])

-- The filling loop writes the pointers `i + 1, …, n` to the cells `n + i + 1, …, n + n`.
private lemma fillCode_spec {w S n : ℕ} (hw : 0 < w) (hS : S ≤ 2 ^ w) (hcap : 2 * n < S) (k : ℕ) :
    ∀ {σ : Store}, σ.reg 1 = 1 → σ.reg 2 = n → σ.reg 8 + k = n →
      RunsWithin w S fillCode σ (6 * k + 2) fun σ' =>
        (∀ p, σ.reg 8 < p → p ≤ n → σ'.mem (n + p) = p) ∧
          (∀ c, c ≤ n + σ.reg 8 → σ'.mem c = σ.mem c) ∧
          ∀ r ∈ [0, 1, 2, 3, 4], σ'.reg r = σ.reg r := by
  have hflag : ∀ {σ : Store}, σ.reg 2 = n → σ.reg 8 ≤ n →
      ((runBlock w [.compute 7 .lt 8 2] σ).reg 7 % 2 ^ w = 0 ↔ ¬σ.reg 8 < n) := by
    intro σ h2 h8
    rw [runBlock_compute]
    simp only [Function.update_self]
    rw [evalNat_lt hw, truthValue_mod_eq_zero_iff hw, h2, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  induction k with
  | zero =>
      intro σ h1 h2 h8
      refine .whileDone ⟨trivial, trivial⟩ ((hflag h2 (by omega)).mpr (by omega))
        ⟨fun p h₁ h₂ => by omega, fun _ _ => rfl, fun r hr =>
          Function.update_of_ne (by rintro rfl; simp at hr) _ _⟩
  | succ k ih =>
      intro σ h1 h2 h8
      let σ₁ := runBlock w [.compute 8 .add 8 1, .compute 17 .add 2 8, .store 17 8]
        (runBlock w [.compute 7 .lt 8 2] σ)
      have h8₁ : σ₁.reg 8 = σ.reg 8 + 1 := by simp [σ₁, runBlock, Store.apply, h1]
      have hmem₁ : σ₁.mem = Function.update σ.mem (n + (σ.reg 8 + 1)) (σ.reg 8 + 1) := by
        simp [σ₁, runBlock, Store.apply, h1, h2]
      have hreg₁ : ∀ r ∈ [0, 1, 2, 3, 4], σ₁.reg r = σ.reg r := by
        simp [σ₁, runBlock, Store.apply]
      have hok : BlockOk w S [.compute 8 .add 8 1, .compute 17 .add 2 8, .store 17 8]
          (runBlock w [.compute 7 .lt 8 2] σ) := by
        simp [BlockOk, Store.apply, runBlock_compute, h1, h2]
        omega
      have hstep := RunsWithin.whileStep (w := w) (S := S) (σ := σ) (g := [.compute 7 .lt 8 2])
        (r := 7) (T₁ := 3) (P := (· = σ₁)) ⟨trivial, trivial⟩
        (fun hf => (hflag h2 (by omega)).mp hf (by omega))
        (.block hok rfl)
        (by
          rintro _ rfl
          exact ih (by rw [hreg₁ 1 (by simp), h1]) (by rw [hreg₁ 2 (by simp), h2]) (by omega))
      refine hstep.mono (by rw [List.length_singleton]; omega)
        fun σ' ⟨hnew, hold, hkept⟩ => ⟨fun p h₁ h₂ => ?_, fun c hc => ?_, fun r hr =>
          (hkept r hr).trans (hreg₁ r hr)⟩
      · rcases Nat.lt_or_ge (σ.reg 8 + 1) p with h | h
        · exact hnew p (by omega) h₂
        · obtain rfl : p = σ.reg 8 + 1 := by omega
          rw [hold _ (by omega), hmem₁, Function.update_self]
      · rw [hold c (by omega), hmem₁, Function.update_of_ne (by omega)]

/-- The entries of `input` at the one-based positions in `l`, in the order of `l`. Positions past
the end are skipped. Zero is treated as one. -/
private def pointedTo {α : Type u} (input : List (α × ℕ)) (l : List ℕ) : List (α × ℕ) :=
  l.filterMap fun p => input[p - 1]?

private lemma pointedTo_getElem? {α : Type u} {input : List (α × ℕ)} :
    ∀ {l : List ℕ}, (∀ p ∈ l, p ∈ List.range' 1 input.length) → ∀ {k : ℕ} {x : α × ℕ},
      (pointedTo input l)[k]? = some x → ∃ p, l[k]? = some p ∧ input[p - 1]? = some x
  | [], _, k, x, h => by simp [pointedTo] at h
  | p :: l, hl, k, x, h => by
      have hp := hl p List.mem_cons_self
      rw [List.mem_range'_1] at hp
      have hget : input[p - 1]? = some input[p - 1] := List.getElem?_eq_getElem (by omega)
      rw [pointedTo, List.filterMap_cons_some (f := fun p => input[p - 1]?) hget] at h
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        exact ⟨p, rfl, by rw [hget, h]⟩
      · exact pointedTo_getElem? (fun q hq => hl q (List.mem_cons_of_mem _ hq)) h

private lemma pointedTo_length {α : Type u} {input : List (α × ℕ)} :
    ∀ {l : List ℕ}, (∀ p ∈ l, p ∈ List.range' 1 input.length) →
      (pointedTo input l).length = l.length
  | [], _ => rfl
  | p :: l, hl => by
      have hp := hl p List.mem_cons_self
      rw [List.mem_range'_1] at hp
      have hget : input[p - 1]? = some input[p - 1] := List.getElem?_eq_getElem (by omega)
      rw [pointedTo, List.filterMap_cons_some (f := fun p => input[p - 1]?) hget,
        List.length_cons, List.length_cons]
      exact congrArg (· + 1) (pointedTo_length fun q hq => hl q (List.mem_cons_of_mem _ hq))

private lemma pointedTo_range {α : Type u} (input : List (α × ℕ)) :
    pointedTo input (List.range' 1 input.length) = input := by
  have hlen : (pointedTo input (List.range' 1 input.length)).length = input.length := by
    rw [pointedTo_length fun _ h => h, List.length_range']
  refine List.ext_getElem hlen fun k h₁ h₂ => ?_
  obtain ⟨p, hp, hx⟩ := pointedTo_getElem? (fun _ h => h) (List.getElem?_eq_getElem h₁)
  rw [List.getElem?_range' h₂] at hp
  simp only [Nat.one_mul, Option.some.injEq] at hp
  subst hp
  rw [Nat.add_sub_cancel_left, List.getElem?_eq_getElem h₂, Option.some.injEq] at hx
  exact hx.symm

end HuffmanTwoQueue

/-- **Machine input of a weighted alphabet.** For a list of $n$ pairs of a symbol and a
natural-number weight, the list of $n + 1$ natural numbers consisting of $n$ and then the $n$
weights in list order. The symbols are not part of the machine input. -/
def huffmanWords {α : Type u} (input : List (α × ℕ)) : List ℕ :=
  input.length :: input.map Prod.snd

/-- **Linked tree in the memory of a word-RAM.** For a list of $n$ pairs of a symbol and a weight,
a machine state and a natural number $p$, the pointer $p$ denotes a leaf when $1 \le p \le n$ and
the leaf carries the $p$-th pair of the list, counted from one. It denotes a fork when $p > n$, the
memory contains cells $p$ and $p + 1$, and these cells hold a pointer that denotes the left subtree
and a pointer that denotes the right subtree. -/
def HuffmanTree.StoredAt {α : Type u} (input : List (α × ℕ)) {w S : ℕ} (s : State w S) :
    HuffmanTree α → ℕ → Prop
  | .leaf symbol weight, p => 0 < p ∧ input[p - 1]? = some (symbol, weight)
  | .fork left right, p => input.length < p ∧ ∃ h : p + 1 < S,
      left.StoredAt input s (s.mem ⟨p, Nat.lt_of_succ_lt h⟩).toNat ∧
        right.StoredAt input s (s.mem ⟨p + 1, h⟩).toNat

/-- **Building a Huffman tree on a word-RAM.** Let the word width $w$ and the number $S$ of memory
cells be functions of the input length, let $T$ be a natural number, and let a list of $n$ pairs of
a symbol and a weight be given. A program builds a tree within $T$ instructions when
$m \le S(m) \le 2^{w(m)}$ for every natural number $m$, and the program, run with $S(n+1)$ cells of
$w(n+1)$ bits on the $n + 1$ numbers consisting of $n$ and the $n$ weights, each reduced modulo
$2^{w(n+1)}$, halts after at most $T$ instructions with cell zero holding a pointer that denotes the
tree as a linked tree over the list. -/
def BuildsHuffmanTree {α : Type u} (program : List Instruction) (w S : ℕ → ℕ) (input : List (α × ℕ))
    (T : ℕ) (tree : HuffmanTree α) : Prop :=
  ∃ t ≤ T, ∃ s : State (w (huffmanWords input).length) (S (huffmanWords input).length),
    RunsIn program w S (fun i : Fin (huffmanWords input).length =>
      BitVec.ofNat _ (huffmanWords input)[i]) t s ∧
    ∃ h : 0 < S (huffmanWords input).length, tree.StoredAt input s (s.mem ⟨0, h⟩).toNat

namespace HuffmanTwoQueue

private lemma Linked.storedAt {α : Type u} {input : List (α × ℕ)} {w S : ℕ} (hS : S ≤ 2 ^ w)
    (hlen : input.length < S) {σ : Store} {s : State w S} (hs : σ.Represents s)
    {t : HuffmanTree α} {p : ℕ} (h : Linked input S σ.mem t p) :
    t.StoredAt input s p ∧ p < 2 ^ w := by
  induction t generalizing p with
  | leaf a v =>
      have := lt_length_of_getElem? h.2
      exact ⟨h, by omega⟩
  | fork l r ihl ihr =>
      obtain ⟨h₁, h₂, hl, hr⟩ := h
      obtain ⟨hl, hl'⟩ := ihl hl
      obtain ⟨hr, hr'⟩ := ihr hr
      refine ⟨⟨h₁, h₂, ?_, ?_⟩, by omega⟩
      · rw [hs.mem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl']
        exact hl
      · rw [hs.mem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr']
        exact hr

section Assembly

variable {α : Type u} {input : List (α × ℕ)} {w S : ℕ}

/-- The leaf pointers are in place: the weights of `input` are in cells `1, …, n`, and registers 0
to 4 describe a first queue whose cells hold the list `l`, a permutation of the pointers
`1, …, n`. -/
private structure Ready (input : List (α × ℕ)) (σ : Store) (l : List ℕ) : Prop where
  zero : σ.reg 0 = 0
  one : σ.reg 1 = 1
  count : σ.reg 2 = input.length
  start : input.length < σ.reg 3
  stop : σ.reg 4 = σ.reg 3 + input.length
  last : σ.reg 4 ≤ 3 * input.length + 1
  weight : ∀ p x, 0 < p → input[p - 1]? = some x → σ.mem p = x.2
  pointers : ∀ k p, l[k]? = some p → σ.mem (σ.reg 3 + k) = p
  perm : l.Perm (List.range' 1 input.length)

-- Reading the input length and filling the pointer array.
private lemma prepare_spec (hw : 0 < w) (hS : S ≤ 2 ^ w) (hcap : 7 * (input.length + 1) ≤ S) :
    RunsWithin w S (.seq (.block readLength) fillCode) (.initial (huffmanWords input))
      (4 + (6 * input.length + 2)) fun σ =>
        Ready input σ (List.range' 1 input.length) ∧ σ.reg 3 = input.length + 1 := by
  let σ₁ := runBlock w readLength (.initial (huffmanWords input))
  have h0 : σ₁.reg 0 = 0 := by simp [σ₁, readLength, runBlock, Store.apply, Store.initial]
  have h1 : σ₁.reg 1 = 1 := by simp [σ₁, readLength, runBlock, Store.apply, Store.initial]
  have h2 : σ₁.reg 2 = input.length := by
    simp [σ₁, readLength, runBlock, Store.apply, Store.initial, huffmanWords]
  have h3 : σ₁.reg 3 = input.length + 1 := by
    simp [σ₁, readLength, runBlock, Store.apply, Store.initial, huffmanWords]
  have h4 : σ₁.reg 4 = input.length + 1 + input.length := by
    simp [σ₁, readLength, runBlock, Store.apply, Store.initial, huffmanWords]
  have h8 : σ₁.reg 8 = 0 := by simp [σ₁, readLength, runBlock, Store.apply, Store.initial]
  have hmem : σ₁.mem = (Store.initial (huffmanWords input)).mem := by
    simp [σ₁, readLength, runBlock, Store.apply]
  refine .seq (P := (· = σ₁))
    (.block (by simp [readLength, BlockOk, Store.apply, Store.initial]; omega) rfl) ?_
  rintro _ rfl
  refine (fillCode_spec hw hS (by omega) input.length h1 h2 (by omega)).mono le_rfl
    fun σ ⟨hnew, hold, hkept⟩ => ?_
  have h3' := (hkept 3 (by simp)).trans h3
  refine ⟨?_, h3'⟩
  constructor
  · rw [hkept 0 (by simp), h0]
  · rw [hkept 1 (by simp), h1]
  · rw [hkept 2 (by simp), h2]
  · omega
  · rw [hkept 4 (by simp), h4, h3']
  · rw [hkept 4 (by simp), h4]
    omega
  · intro p x hp hx
    have hlt := lt_length_of_getElem? hx
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hold _ (by omega), hmem]
    rw [Nat.add_sub_cancel] at hx
    simp [Store.initial, huffmanWords, hx]
  · intro k p hp
    have hlt := lt_length_of_getElem? hp
    rw [List.length_range'] at hlt
    rw [List.getElem?_range' hlt, Option.some.injEq] at hp
    rw [h3', Nat.add_assoc, hnew _ (by omega) (by omega)]
    omega
  · exact .refl _

-- The two-queue phase on prepared leaf pointers.
private lemma queueCode_ready {σ : Store} {l : List ℕ} (h : Ready input σ l) (hS : S ≤ 2 ^ w)
    (hcap : 7 * (input.length + 1) ≤ S) (hne : input ≠ [])
    (hbound : ∀ a ∈ input, a.2 < 2 ^ w) :
    ∃ tree, twoQueueHuffman (pointedTo input l) = some tree ∧
      RunsWithin w S queueCode σ (64 * input.length) fun σ' =>
        Linked input S σ'.mem tree (σ'.mem 0) := by
  have hmem : ∀ p ∈ l, p ∈ List.range' 1 input.length := fun p hp => h.perm.mem_iff.mp hp
  have hlen : (pointedTo input l).length = input.length := by
    rw [pointedTo_length hmem, h.perm.length_eq, List.length_range']
  refine queueCode_spec (leaves := (pointedTo input l).map fun x => .leaf x.1 x.2) hS hcap
    (List.length_pos_iff.mpr hne) hbound h.zero h.one h.count h.weight
    (by rw [List.length_map, hlen, h.stop]) h.start h.last (by rw [List.length_map, hlen])
    fun k t ht => ?_
  rw [List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨x, hx, rfl⟩ := ht
  obtain ⟨p, hp, hpx⟩ := pointedTo_getElem? hmem hx
  have hrange := hmem p (List.mem_of_getElem? hp)
  rw [List.mem_range'_1] at hrange
  rw [h.pointers k p hp]
  exact ⟨x, by omega, hpx, rfl⟩

/-- The linear-time program: fill the pointer array and run the two-queue construction. -/
private def sortedProgram : Code := .seq (.seq (.block readLength) fillCode) queueCode

/-- The program for weights in any order: fill the pointer array, sort it, and run the two-queue
construction. -/
private def unsortedProgram : Code :=
  .seq (.seq (.block readLength) fillCode) (.seq wordRAMMergeSort queueCode)

-- From a structured program that leaves a linked tree to a program that builds it.
private lemma RunsWithin.buildsHuffmanTree {w S : ℕ → ℕ} (hwS : ∀ m, 7 * m ≤ S m ∧ S m ≤ 2 ^ w m)
    {c : Code} {T : ℕ} {tree : HuffmanTree α}
    (h : RunsWithin (w (huffmanWords input).length) (S (huffmanWords input).length) c
      (.initial (huffmanWords input)) T fun σ =>
        Linked input (S (huffmanWords input).length) σ.mem tree (σ.mem 0)) :
    BuildsHuffmanTree (c.compile 0) w S input T tree := by
  obtain ⟨t, σ, ht, hexec, hlinked⟩ := h
  obtain ⟨s, hrun, hs⟩ := hexec.runsIn fun m => ⟨by have := (hwS m).1; omega, (hwS m).2⟩
  have hcap := (hwS (huffmanWords input).length).1
  have hlen : (huffmanWords input).length = input.length + 1 := by simp [huffmanWords]
  obtain ⟨hstored, hlt⟩ := hlinked.storedAt (hwS _).2 (by omega) hs
  refine ⟨t, ht, s, hrun, by omega, ?_⟩
  rw [hs.mem, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact hstored

-- With the leaf pointers in list order the two-queue phase builds the two-queue tree.
private lemma sortedProgram_spec {w S : ℕ → ℕ} (hwS : ∀ m, 7 * m ≤ S m ∧ S m ≤ 2 ^ w m)
    (hne : input ≠ []) (hbound : ∀ x ∈ input, x.2 < 2 ^ w (huffmanWords input).length) :
    ∃ tree, twoQueueHuffman input = some tree ∧
      BuildsHuffmanTree (sortedProgram.compile 0) w S input (76 * input.length) tree := by
  have hlen : (huffmanWords input).length = input.length + 1 := by simp [huffmanWords]
  have hcap : 7 * (input.length + 1) ≤ S (huffmanWords input).length := by
    have := (hwS (huffmanWords input).length).1
    omega
  have hS := (hwS (huffmanWords input).length).2
  have hpos := List.length_pos_iff.mpr hne
  have hw : 0 < w (huffmanWords input).length := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hS
    omega
  obtain ⟨t, σ, ht, hexec, hready, -⟩ := prepare_spec (input := input) hw hS hcap
  obtain ⟨tree, htree, hrun⟩ := queueCode_ready hready hS hcap hne hbound
  rw [pointedTo_range] at htree
  refine ⟨tree, htree, RunsWithin.buildsHuffmanTree hwS ?_⟩
  exact RunsWithin.mono (.seq (P := (· = σ)) ⟨t, σ, ht, hexec, rfl⟩
    (by rintro _ rfl; exact hrun)) (by omega) fun _ h => h

-- Sorting the leaf pointers first builds the two-queue tree of a sorted rearrangement.
private lemma unsortedProgram_spec {w S : ℕ → ℕ} (hwS : ∀ m, 7 * m ≤ S m ∧ S m ≤ 2 ^ w m)
    (hne : input ≠ []) (hbound : ∀ x ∈ input, x.2 < 2 ^ w (huffmanWords input).length) :
    ∃ sorted tree, sorted.Perm input ∧ (sorted.map Prod.snd).Pairwise (· ≤ ·) ∧
      twoQueueHuffman sorted = some tree ∧ BuildsHuffmanTree (unsortedProgram.compile 0) w S input
        (133 * (input.length * (Nat.log2 input.length + 1))) tree := by
  have hlen : (huffmanWords input).length = input.length + 1 := by simp [huffmanWords]
  have hcap : 7 * (input.length + 1) ≤ S (huffmanWords input).length := by
    have := (hwS (huffmanWords input).length).1
    omega
  have hS := (hwS (huffmanWords input).length).2
  have hpos := List.length_pos_iff.mpr hne
  have hw : 0 < w (huffmanWords input).length := by
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at hS
    omega
  obtain ⟨t, σ, ht, hexec, hready, h3⟩ := prepare_spec (input := input) hw hS hcap
  have hrange : (List.range' 1 input.length).length = input.length := List.length_range'
  have hget : ∀ p ∈ List.range' 1 input.length, ∃ x ∈ input, input[p - 1]? = some x ∧
      σ.mem p = x.2 := fun p hp => by
    rw [List.mem_range'_1] at hp
    have hx : input[p - 1]? = some input[p - 1] := List.getElem?_eq_getElem (by omega)
    exact ⟨_, List.getElem_mem _, hx, hready.weight p _ (by omega) hx⟩
  obtain ⟨t', σ', ht', hexec', l, hperm, hsorted, hpointers, hstart, hstop, hsame, hkept⟩ :=
    wordRAMMergeSort_spec (σ := σ) (l := List.range' 1 input.length) (a := input.length + 1) hS
      (by rw [hrange]; omega) (by rw [← List.length_pos_iff, hrange]; exact hpos) hready.zero
      hready.one (by rw [hrange]; exact hready.count) h3 (by rw [hrange, hready.stop, h3])
      (fun k p hp => by rw [← h3]; exact hready.pointers k p hp) fun p hp => by
        obtain ⟨x, hx, -, hweight⟩ := hget p hp
        rw [List.mem_range'_1] at hp
        exact ⟨by omega, by rw [hweight]; exact hbound x hx⟩
  rw [hrange] at hstart hstop ht'
  have hready' : Ready input σ' l := by
    constructor
    · rw [hkept 0 (by simp), hready.zero]
    · rw [hkept 1 (by simp), hready.one]
    · rw [hkept 2 (by simp), hready.count]
    · omega
    · exact hstop
    · omega
    · intro p x hp hx
      have := lt_length_of_getElem? hx
      rw [hsame p (by omega)]
      exact hready.weight p x hp hx
    · exact hpointers
    · exact hperm
  obtain ⟨tree, htree, hrun⟩ := queueCode_ready hready' hS hcap hne hbound
  refine ⟨pointedTo input l, tree, ?_, ?_, htree, RunsWithin.buildsHuffmanTree hwS ?_⟩
  · have := hperm.filterMap fun p => input[p - 1]?
    exact this.trans (.of_eq (pointedTo_range input))
  · rw [List.pairwise_map, pointedTo, List.pairwise_filterMap]
    refine hsorted.imp_of_mem fun {p q} hp hq hpq x hx y hy => ?_
    obtain ⟨x', -, hx', hpx⟩ := hget p (hperm.mem_iff.mp hp)
    obtain ⟨y', -, hy', hqy⟩ := hget q (hperm.mem_iff.mp hq)
    rw [hx', Option.some.injEq] at hx
    rw [hy', Option.some.injEq] at hy
    rw [hpx, hqy, hx, hy] at hpq
    exact hpq
  · have hmul : input.length ≤ input.length * (Nat.log2 input.length + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    exact RunsWithin.mono (.seq (P := (· = σ)) ⟨t, σ, ht, hexec, rfl⟩ (by
      rintro _ rfl
      exact .seq (P := (· = σ')) ⟨t', σ', ht', hexec', rfl⟩ (by rintro _ rfl; exact hrun)))
        (by omega) fun _ h => h

end Assembly

end HuffmanTwoQueue

open HuffmanTwoQueue in
/-- **Van Leeuwen's two-queue Huffman construction.** Keep the leaves in one first-in first-out
queue in the given order and the merged trees in a second one in creation order. A step twice
removes the lighter of the two fronts, the front of the first queue on equal weights and the only
front when one queue is empty, and appends the merge of the two removed trees to the second queue.
The construction performs steps until one tree is left.

(1) For every nonempty list of nonnegative real weights in nondecreasing order, the total leaf
weights in the second queue are in nondecreasing order after every number of steps that can be
performed, and the construction returns a tree whose multiset of leaf weights is that of the list
and whose weighted external path length is at most that of every full binary tree with the same
multiset of leaf weights.

(2) For every nonempty list of pairs of a symbol and a natural-number weight, over symbols with
decidable equality, in which the symbols are distinct and the weights are in nondecreasing order,
the second queue stays sorted in the same way, and the construction returns the tree that Huffman's
algorithm with a priority queue returns. Its weighted path length is at most the weighted codeword
length of every binary code that is prefix-free on the symbols of the list.

(3) There are a word-RAM program and a constant $C$ with the following property. Let the word width
$w$ and the memory size $S$ be functions of the input length with $7m \le S(m) \le 2^{w(m)}$ for
every natural number $m$, and let a nonempty list of $n$ pairs of a symbol and a weight less than
$2^{w(n+1)}$ be given. On the $n + 1$ words consisting of $n$ and the $n$ weights, the program
builds the tree that the two-queue construction returns on the list within $C n$ instructions. By
(2) this is the tree of Huffman's algorithm when the symbols are distinct and the weights are in
nondecreasing order.

(4) There are a word-RAM program and a constant $C$ such that, for the same functions $w$ and $S$
and the same lists, with the weights in any order, the program builds within
$C n (\lfloor \log_2 n \rfloor + 1)$ instructions the tree that the two-queue construction returns
on some rearrangement of the list with weights in nondecreasing order. By (2) this is the tree of
Huffman's algorithm on the rearrangement when the symbols are distinct. The weighted leaves of the
tree are a permutation of the list, and its weighted path length is at most that of every full
binary tree with this property.

In (3) and (4) the word width need not be logarithmic, sums of weights need not fit in a word,
symbols may repeat, and the built tree is a linked tree in memory whose leaves point to positions in
the list.

Source: J. van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976 (not read; unverified).

The formulation for real and for natural-number weights, the programs with their memory layout and
constants, and the proof are derived here. -/
theorem twoQueueHuffman_construction :
    (∀ weights : List ℝ, weights ≠ [] → (∀ x ∈ weights, 0 ≤ x) → weights.Pairwise (· ≤ ·) →
      (∀ k leaves merged, twoQueueRun? HuffmanWeightTree.totalWeight HuffmanWeightTree.fork k
          (weights.map HuffmanWeightTree.leaf) [] = some (leaves, merged) →
        merged.Pairwise fun x y => x.totalWeight ≤ y.totalWeight) ∧
      ∃ tree : HuffmanWeightTree, twoQueue? HuffmanWeightTree.totalWeight HuffmanWeightTree.fork
          (weights.map HuffmanWeightTree.leaf) = some tree ∧
        tree.weights = weights ∧
        ∀ competitor : HuffmanWeightTree, competitor.weights = weights →
          tree.pathCost ≤ competitor.pathCost) ∧
    (∀ (α : Type u) [DecidableEq α] (input : List (α × ℕ)), input ≠ [] →
      (input.map Prod.fst).Nodup → (input.map Prod.snd).Pairwise (· ≤ ·) →
      (∀ k leaves merged, twoQueueRun? HuffmanTree.totalWeight HuffmanTree.fork k
          (input.map fun x => HuffmanTree.leaf x.1 x.2) [] = some (leaves, merged) →
        merged.Pairwise fun x y => x.totalWeight ≤ y.totalWeight) ∧
      ∃ tree, twoQueueHuffman input = some tree ∧ huffman input = some tree ∧
        ∀ code : α → List Bool, MathlibExt.InformationTheory.IsPrefixFree
            (fun symbol : {a // a ∈ input.map Prod.fst} => code symbol.1) →
          tree.weightedPathLength ≤ (input.map fun x => x.2 * (code x.1).length).sum) ∧
    (∃ (program : List Instruction) (C : ℕ), ∀ w S : ℕ → ℕ, (∀ m, 7 * m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (α : Type u) (input : List (α × ℕ)), input ≠ [] →
        (∀ x ∈ input, x.2 < 2 ^ w (input.length + 1)) →
        ∃ tree, twoQueueHuffman input = some tree ∧
          BuildsHuffmanTree program w S input (C * input.length) tree) ∧
    ∃ (program : List Instruction) (C : ℕ), ∀ w S : ℕ → ℕ, (∀ m, 7 * m ≤ S m ∧ S m ≤ 2 ^ w m) →
      ∀ (α : Type u) (input : List (α × ℕ)), input ≠ [] →
        (∀ x ∈ input, x.2 < 2 ^ w (input.length + 1)) →
        ∃ sorted tree, sorted.Perm input ∧ (sorted.map Prod.snd).Pairwise (· ≤ ·) ∧
          twoQueueHuffman sorted = some tree ∧
          BuildsHuffmanTree program w S input
            (C * (input.length * (Nat.log2 input.length + 1))) tree ∧
          tree.Admissible input ∧ ∀ competitor : HuffmanTree α, competitor.Admissible input →
            tree.weightedPathLength ≤ competitor.weightedPathLength := by
  have hlen : ∀ (α : Type u) (input : List (α × ℕ)),
      (huffmanWords input).length = input.length + 1 := fun α input => by simp [huffmanWords]
  refine ⟨fun weights hne hnonneg hsorted => ⟨fun k leaves merged h => ?_,
    twoQueue?_weightTree_optimal hne hnonneg hsorted⟩, fun α _ input hne hnodup hsorted =>
      ⟨fun k leaves merged h => ?_, ?_⟩,
    ⟨sortedProgram.compile 0, 76, fun w S hwS α input hne hbound => ?_⟩,
    ⟨unsortedProgram.compile 0, 133, fun w S hwS α input hne hbound => ?_⟩⟩
  · exact twoQueueRun?_sorted (fun _ _ => rfl) (by simpa [List.pairwise_map] using hsorted)
      (by simpa using hnonneg) h
  · exact twoQueueRun?_sorted (fun _ _ => rfl)
      (List.pairwise_map.mpr (List.pairwise_map.mp hsorted)) (fun _ _ => Nat.zero_le _) h
  · obtain ⟨tree, htree⟩ := Option.isSome_iff_exists.mp (huffman_isSome hne hnodup)
    exact ⟨tree, (twoQueueHuffman_eq_huffman hnodup hsorted).trans htree, htree,
      fun code hcode => huffman_optimal_prefixFree htree hcode⟩
  · exact sortedProgram_spec hwS hne (by rwa [hlen])
  · obtain ⟨sorted, tree, hperm, hsorted, htree, hbuilds⟩ :=
      unsortedProgram_spec hwS hne (by rwa [hlen])
    obtain ⟨tree', htree', hadmissible, hopt⟩ := twoQueueHuffman_optimal
      (fun h => hne (List.perm_nil.mp (h ▸ hperm).symm)) hsorted
    obtain rfl : tree = tree' := Option.some.inj (htree.symm.trans htree')
    exact ⟨sorted, tree, hperm, hsorted, htree, hbuilds, hadmissible.trans hperm,
      fun competitor h => hopt competitor (h.trans hperm.symm)⟩

end Cslib.Algorithms.Lean
