/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAMStructured
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Merge sort of pointers on the word-RAM

Bottom-up merge sort of an array of `n` pointers by the words they point to, as a structured
program of `CSLibExt.Computability.Machines.WordRAMStructured`. A second array of `n` cells is the
working space. `wordRAMMergeSort_spec` proves that the program sorts a nonempty array within
`57 * (n * (Nat.log2 n + 1))` instructions if registers 0 to 4 start as described below, the keys
fit in a word, the pointers lie below the array, and the memory can be addressed by words and
extends more than `3 * n` cells past the start of the array.

The proof keeps the array as a list of sorted runs. A pass merges neighbouring runs in pairs into
the other array (`mergePairs`), and the run length doubles until one run is left.

The registers are: 0 holds zero, 1 one, 2 the number `n`, 3 and 4 the ends of the current array, 20
the start of the other array, 21 the run length, 22 and 23 the ends of the rest of the left run, 24
and 25 those of the right run, 26 the next output cell; 7 to 12 and 17 are scratch.
-/

public section

namespace Cslib.Algorithms.Lean

open Cslib.Computability.Machines.WordRAM

namespace WordRAMMergeSort

/-- Copy the word that register `src` points to and advance `src` and the output register. -/
private def take (src : ℕ) : List Instruction :=
  [.load 9 src, .store 26 9, .compute src .add src 1, .compute 26 .add 26 1]

/-- Load the two front pointers, then their keys, and compare the keys. -/
private def loadKeys : List Instruction :=
  [.load 9 22, .load 10 9, .load 11 24, .load 12 11, .compute 7 .le 10 12]

/-- Output the front pointer with the smaller key, the left one on equal keys. -/
private def mergeFronts : Code :=
  .seq (.block loadKeys) (.ite 7 (.block (take 22)) (.block (take 24)))

/-- Output one pointer from two runs of which at least one is nonempty. -/
private def mergeBody : Code :=
  .seq (.block [.compute 7 .lt 22 23]) <|
    .ite 7 (.seq (.block [.compute 7 .lt 24 25]) (.ite 7 mergeFronts (.block (take 22))))
      (.block (take 24))

/-- Test whether one of the two runs is nonempty. -/
private def mergeGuard : List Instruction :=
  [.compute 7 .lt 22 23, .compute 8 .lt 24 25, .compute 7 .add 7 8]

/-- The word cells from `a` on hold the list `l`. -/
private def Segment (mem : ℕ → ℕ) (a : ℕ) (l : List ℕ) : Prop :=
  ∀ k p, l[k]? = some p → mem (a + k) = p

private lemma lt_length {l : List ℕ} {k p : ℕ} (h : l[k]? = some p) : k < l.length :=
  (List.getElem?_eq_some_iff.mp h).1

private lemma segment_cons {mem : ℕ → ℕ} {a p : ℕ} {l : List ℕ} :
    Segment mem a (p :: l) ↔ mem a = p ∧ Segment mem (a + 1) l := by
  constructor
  · refine fun h => ⟨h 0 p rfl, fun k q hq => ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact h (k + 1) q hq
  · rintro ⟨h₀, h⟩ (_ | k) q hq
    · simpa [h₀] using hq
    · rw [Nat.add_comm k 1, ← Nat.add_assoc]
      exact h k q hq

private lemma segment_append {mem : ℕ → ℕ} {a : ℕ} {l₁ l₂ : List ℕ} :
    Segment mem a (l₁ ++ l₂) ↔ Segment mem a l₁ ∧ Segment mem (a + l₁.length) l₂ := by
  induction l₁ generalizing a with
  | nil => simp [Segment]
  | cons p l₁ ih =>
      rw [List.cons_append, segment_cons, segment_cons, ih, List.length_cons, and_assoc,
        Nat.add_right_comm, Nat.add_assoc a]

private lemma Segment.congr {mem mem' : ℕ → ℕ} {a : ℕ} {l : List ℕ} (h : Segment mem a l)
    (hmem : ∀ c, a ≤ c → c < a + l.length → mem' c = mem c) : Segment mem' a l := fun k p hp => by
  have := lt_length hp
  rw [hmem _ (by omega) (by omega)]
  exact h k p hp

/-- The store is ready to merge the runs `l₁` at `x` and `l₂` at `y` into the cells from `o` on:
the registers point to the runs, the output range overlaps neither run and fits in the memory, and
the pointers lie below `o` and point to their keys, which are words. -/
private structure Merging (w S : ℕ) (key : ℕ → ℕ) (σ : Store) (x y o : ℕ) (l₁ l₂ : List ℕ) :
    Prop where
  one : σ.reg 1 = 1
  left : σ.reg 22 = x
  leftEnd : σ.reg 23 = x + l₁.length
  right : σ.reg 24 = y
  rightEnd : σ.reg 25 = y + l₂.length
  out : σ.reg 26 = o
  seg₁ : Segment σ.mem x l₁
  seg₂ : Segment σ.mem y l₂
  apart₁ : o + l₁.length + l₂.length ≤ x ∨ x + l₁.length ≤ o
  apart₂ : o + l₁.length + l₂.length ≤ y ∨ y + l₂.length ≤ o
  keys : ∀ p ∈ l₁ ++ l₂, σ.mem p = key p ∧ p < o ∧ key p < 2 ^ w
  cap₁ : x + l₁.length < S
  cap₂ : y + l₂.length < S
  cap₃ : o + l₁.length + l₂.length ≤ S

/-- Two stores agree on the registers that merging leaves alone. -/
private def Kept (σ σ' : Store) : Prop :=
  ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 23, 25], σ'.reg r = σ.reg r

variable {w S : ℕ} {key : ℕ → ℕ} {σ : Store} {x y o p : ℕ} {l₁ l₂ : List ℕ}

private lemma takeLeft_spec (h : Merging w S key σ x y o (p :: l₁) l₂) :
    RunsWithin w S (.block (take 22)) σ 4 fun σ' => Merging w S key σ' (x + 1) y (o + 1) l₁ l₂ ∧
      σ'.mem = Function.update σ.mem o p ∧ Kept σ σ' := by
  obtain ⟨one, left, leftEnd, right, rightEnd, out, seg₁, seg₂, apart₁, apart₂, keys, cap₁, cap₂,
    cap₃⟩ := h
  rw [segment_cons] at seg₁
  rw [List.length_cons] at leftEnd apart₁ apart₂ cap₁ cap₃
  have hp := keys p (by simp)
  have hmem : (runBlock w (take 22) σ).mem = Function.update σ.mem o p := by
    simp [take, runBlock, Store.apply, left, out, seg₁.1]
  refine (RunsWithin.block ?_ ⟨?_, hmem, ?_⟩).mono (by simp [take]) fun _ h => h
  · simp [take, BlockOk, Store.apply, left, out]
    omega
  · constructor
    · simp [take, runBlock, Store.apply, one]
    · simp [take, runBlock, Store.apply, one, left]
    · simp [take, runBlock, Store.apply, leftEnd]
      omega
    · simp [take, runBlock, Store.apply, right]
    · simp [take, runBlock, Store.apply, rightEnd]
    · simp [take, runBlock, Store.apply, one, out]
    · exact seg₁.2.congr fun c h₁ h₂ => by rw [hmem, Function.update_of_ne (by omega)]
    · exact seg₂.congr fun c h₁ h₂ => by rw [hmem, Function.update_of_ne (by omega)]
    · omega
    · omega
    · intro q hq
      have hq := keys q (by simp only [List.cons_append, List.mem_cons]; exact .inr hq)
      rw [hmem, Function.update_of_ne (by omega)]
      exact ⟨hq.1, by omega, hq.2.2⟩
    · omega
    · omega
    · omega
  · simp [Kept, take, runBlock, Store.apply]

private lemma takeRight_spec (h : Merging w S key σ x y o l₁ (p :: l₂)) :
    RunsWithin w S (.block (take 24)) σ 4 fun σ' => Merging w S key σ' x (y + 1) (o + 1) l₁ l₂ ∧
      σ'.mem = Function.update σ.mem o p ∧ Kept σ σ' := by
  obtain ⟨one, left, leftEnd, right, rightEnd, out, seg₁, seg₂, apart₁, apart₂, keys, cap₁, cap₂,
    cap₃⟩ := h
  rw [segment_cons] at seg₂
  rw [List.length_cons] at rightEnd apart₁ apart₂ cap₂ cap₃
  have hp := keys p (by simp)
  have hmem : (runBlock w (take 24) σ).mem = Function.update σ.mem o p := by
    simp [take, runBlock, Store.apply, right, out, seg₂.1]
  refine (RunsWithin.block ?_ ⟨?_, hmem, ?_⟩).mono (by simp [take]) fun _ h => h
  · simp [take, BlockOk, Store.apply, right, out]
    omega
  · constructor
    · simp [take, runBlock, Store.apply, one]
    · simp [take, runBlock, Store.apply, left]
    · simp [take, runBlock, Store.apply, leftEnd]
    · simp [take, runBlock, Store.apply, one, right]
    · simp [take, runBlock, Store.apply, rightEnd]
      omega
    · simp [take, runBlock, Store.apply, one, out]
    · exact seg₁.congr fun c h₁ h₂ => by rw [hmem, Function.update_of_ne (by omega)]
    · exact seg₂.2.congr fun c h₁ h₂ => by rw [hmem, Function.update_of_ne (by omega)]
    · omega
    · omega
    · intro q hq
      have hq := keys q (by
        simp only [List.mem_append, List.mem_cons] at hq ⊢
        tauto)
      rw [hmem, Function.update_of_ne (by omega)]
      exact ⟨hq.1, by omega, hq.2.2⟩
    · omega
    · omega
    · omega
  · simp [Kept, take, runBlock, Store.apply]

-- Merging does not depend on the scratch registers.
private lemma Merging.congr {σ' : Store} (h : Merging w S key σ x y o l₁ l₂)
    (hreg : ∀ r ∈ [1, 22, 23, 24, 25, 26], σ'.reg r = σ.reg r) (hmem : σ'.mem = σ.mem) :
    Merging w S key σ' x y o l₁ l₂ := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hreg
  obtain ⟨h1, h22, h23, h24, h25, h26⟩ := hreg
  obtain ⟨one, left, leftEnd, right, rightEnd, out, seg₁, seg₂, apart₁, apart₂, keys, cap₁, cap₂,
    cap₃⟩ := h
  exact ⟨by rw [h1, one], by rw [h22, left], by rw [h23, leftEnd], by rw [h24, right],
    by rw [h25, rightEnd], by rw [h26, out], by rwa [hmem], by rwa [hmem], apart₁, apart₂,
    by rwa [hmem], cap₁, cap₂, cap₃⟩

-- The flag of a strict comparison of two registers holding words.
private lemma flag_lt (hw : 0 < w) {a b : ℕ} (ha : σ.reg a < 2 ^ w) (hb : σ.reg b < 2 ^ w)
    (dst : ℕ) : (runBlock w [.compute dst .lt a b] σ).reg dst % 2 ^ w = 0 ↔
      ¬σ.reg a < σ.reg b := by
  rw [runBlock_compute]
  simp only [Function.update_self]
  rw [evalNat_lt hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- The merge of `l₁` and `l₂` by key starts with `p` and goes on with the merge of `l₁'` and `l₂'`,
which together are one shorter. -/
private def Emits (key : ℕ → ℕ) (l₁ l₂ : List ℕ) (p : ℕ) (l₁' l₂' : List ℕ) : Prop :=
  l₁.merge l₂ (fun p q => key p ≤ key q) = p :: l₁'.merge l₂' (fun p q => key p ≤ key q) ∧
    l₁'.length + l₂'.length + 1 = l₁.length + l₂.length

private lemma mergeFronts_spec (hw : 0 < w) {p q : ℕ}
    (h : Merging w S key σ x y o (p :: l₁) (q :: l₂)) :
    ∃ p' x' y' l₁' l₂', Emits key (p :: l₁) (q :: l₂) p' l₁' l₂' ∧
      RunsWithin w S mergeFronts σ 11 fun σ' => Merging w S key σ' x' y' (o + 1) l₁' l₂' ∧
        σ'.mem = Function.update σ.mem o p' ∧ Kept σ σ' := by
  have hx := h.left
  have hy := h.right
  have hp := h.keys p (by simp)
  have hq := h.keys q (by simp)
  have hs₁ := (segment_cons.mp h.seg₁).1
  have hs₂ := (segment_cons.mp h.seg₂).1
  have hc₁ := h.cap₁
  have hc₂ := h.cap₂
  have hc₃ := h.cap₃
  rw [List.length_cons] at hc₁ hc₂ hc₃
  have hflag : (runBlock w loadKeys σ).reg 7 % 2 ^ w = 0 ↔ ¬key p ≤ key q := by
    have : (runBlock w loadKeys σ).reg 7 = evalNat w .le (key p) (key q) := by
      simp [loadKeys, runBlock, Store.apply, hx, hy, hs₁, hs₂, hp.1, hq.1]
    rw [this, evalNat_le hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt hp.2.2,
      Nat.mod_eq_of_lt hq.2.2]
  have hok : BlockOk w S loadKeys σ := by
    simp [loadKeys, BlockOk, Store.apply, hx, hy, hs₁, hs₂]
    omega
  have hreg : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26],
      (runBlock w loadKeys σ).reg r = σ.reg r := by
    simp [loadKeys, runBlock, Store.apply]
  have hmem : (runBlock w loadKeys σ).mem = σ.mem := by
    simp [loadKeys, runBlock, Store.apply]
  have hm : Merging w S key (runBlock w loadKeys σ) x y o (p :: l₁) (q :: l₂) :=
    h.congr (fun r hr => hreg r ((by decide : ∀ r ∈ [1, 22, 23, 24, 25, 26],
      r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26]) r hr)) hmem
  have hkept : ∀ {σ'}, Kept (runBlock w loadKeys σ) σ' → Kept σ σ' := fun h r hr =>
    (h r hr).trans (hreg r ((by decide : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 23, 25],
      r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26]) r hr))
  have hrun : ∀ {Q : Store → Prop},
      RunsWithin w S (.ite 7 (.block (take 22)) (.block (take 24))) (runBlock w loadKeys σ) 6 Q →
      RunsWithin w S mergeFronts σ 11 Q := fun h =>
    .seq (T₁ := 5) (T₂ := 6) (P := (· = runBlock w loadKeys σ)) (.block hok rfl)
      (by rintro _ rfl; exact h)
  by_cases hpq : key p ≤ key q
  · refine ⟨p, x + 1, y, l₁, q :: l₂, ⟨by rw [List.cons_merge_cons, ite_eq_left (by simpa)],
      by simp only [List.length_cons]; omega⟩, hrun (.ite (T := 4) (fun _ => ?_) fun hf => ?_)⟩
    · exact (takeLeft_spec hm).mono le_rfl fun σ' ⟨h₁, h₂, h₃⟩ => ⟨h₁, by rw [h₂, hmem], hkept h₃⟩
    · exact absurd hpq (hflag.mp hf)
  · refine ⟨q, x, y + 1, p :: l₁, l₂,
      ⟨by rw [List.cons_merge_cons, ite_eq_right (by simpa using hpq)],
        by simp only [List.length_cons]; omega⟩, hrun (.ite (T := 4) (fun hf => ?_) fun _ => ?_)⟩
    · exact absurd (hflag.mpr hpq) hf
    · exact (takeRight_spec hm).mono le_rfl fun σ' ⟨h₁, h₂, h₃⟩ => ⟨h₁, by rw [h₂, hmem], hkept h₃⟩

-- A comparison into register 7 leaves the rest of the store alone.
private lemma compare_spec (h : Merging w S key σ x y o l₁ l₂) (op : Op) (a b : ℕ) :
    Merging w S key (runBlock w [.compute 7 op a b] σ) x y o l₁ l₂ ∧
      Kept σ (runBlock w [.compute 7 op a b] σ) ∧
        ∀ {T : ℕ} {Q : Store → Prop} {c : Code},
          RunsWithin w S c (runBlock w [.compute 7 op a b] σ) T Q →
            RunsWithin w S (.seq (.block [.compute 7 op a b]) c) σ (1 + T) Q :=
  ⟨h.congr (fun r hr => Function.update_of_ne (by rintro rfl; simp at hr) _ _) rfl,
    fun r hr => Function.update_of_ne (by rintro rfl; simp at hr) _ _,
    fun h => .seq (P := (· = runBlock w [.compute 7 op a b] σ)) (.block ⟨trivial, trivial⟩ rfl)
      (by rintro _ rfl; exact h)⟩

private lemma mergeBody_spec (hw : 0 < w) (hS : S ≤ 2 ^ w) (h : Merging w S key σ x y o l₁ l₂)
    (hne : 0 < l₁.length + l₂.length) :
    ∃ p x' y' l₁' l₂', Emits key l₁ l₂ p l₁' l₂' ∧ RunsWithin w S mergeBody σ 17 fun σ' =>
      Merging w S key σ' x' y' (o + 1) l₁' l₂' ∧ σ'.mem = Function.update σ.mem o p ∧
        Kept σ σ' := by
  have hx := h.left
  have hxe := h.leftEnd
  have hc₁ := h.cap₁
  have hflag₁ := flag_lt (σ := σ) hw (a := 22) (b := 23) (by omega) (by omega) 7
  obtain ⟨hm₁, hk₁, hrun₁⟩ := compare_spec h .lt 22 23
  have hmem₁ : (runBlock w [.compute 7 .lt 22 23] σ).mem = σ.mem := rfl
  generalize runBlock w [.compute 7 .lt 22 23] σ = σ₁ at *
  rw [hx, hxe] at hflag₁
  rcases l₁ with _ | ⟨p, l₁⟩
  · -- The left run is empty.
    rcases l₂ with _ | ⟨q, l₂⟩
    · simp at hne
    refine ⟨q, x, y + 1, [], l₂, ⟨by simp, by simp⟩, ?_⟩
    refine (hrun₁ (.ite (T := 4) (fun hf => absurd (hflag₁.mpr (by simp)) hf) fun _ =>
      (takeRight_spec hm₁).mono le_rfl fun σ' ⟨h₁, h₂, h₃⟩ => ?_)).mono (by omega) fun _ h => h
    exact ⟨h₁, by rw [h₂, hmem₁], fun r hr => (h₃ r hr).trans (hk₁ r hr)⟩
  have hy := hm₁.right
  have hye := hm₁.rightEnd
  have hc₂ := h.cap₂
  have hflag₂ := flag_lt (σ := σ₁) hw (a := 24) (b := 25) (by omega) (by omega) 7
  obtain ⟨hm₂, hk₂, hrun₂⟩ := compare_spec hm₁ .lt 24 25
  have hmem₂ : (runBlock w [.compute 7 .lt 24 25] σ₁).mem = σ.mem := hmem₁
  generalize runBlock w [.compute 7 .lt 24 25] σ₁ = σ₂ at *
  rw [hy, hye] at hflag₂
  have hrun : ∀ {T : ℕ} {Q : Store → Prop},
      RunsWithin w S (.ite 7 mergeFronts (.block (take 22))) σ₂ T Q →
      RunsWithin w S mergeBody σ (1 + (1 + T + 2)) Q := fun h =>
    hrun₁ (.ite (fun _ => hrun₂ h) fun hf => absurd (hflag₁.mp hf) (by
      rw [List.length_cons]; omega))
  rcases l₂ with _ | ⟨q, l₂⟩
  · -- The right run is empty.
    refine ⟨p, x + 1, y, l₁, [], ⟨by simp, by simp⟩, ?_⟩
    refine (hrun (.ite (T := 4) (fun hf => absurd (hflag₂.mpr (by simp)) hf) fun _ =>
      (takeLeft_spec hm₂).mono le_rfl fun σ' ⟨h₁, h₂, h₃⟩ => ?_)).mono (by omega) fun _ h => h
    exact ⟨h₁, by rw [h₂, hmem₂], fun r hr => ((h₃ r hr).trans (hk₂ r hr)).trans (hk₁ r hr)⟩
  · obtain ⟨p', x', y', l₁', l₂', hemits, hfronts⟩ := mergeFronts_spec hw hm₂
    refine ⟨p', x', y', l₁', l₂', hemits, ?_⟩
    refine (hrun (.ite (fun _ => hfronts.mono le_rfl fun σ' ⟨h₁, h₂, h₃⟩ => ?_) fun hf =>
      absurd (hflag₂.mp hf) (by rw [List.length_cons]; omega))).mono (by omega) fun _ h => h
    exact ⟨h₁, by rw [h₂, hmem₂], fun r hr => ((h₃ r hr).trans (hk₂ r hr)).trans (hk₁ r hr)⟩

-- Merging two sorted runs.
private lemma mergeLoop_spec (hw : 1 < w) (hS : S ≤ 2 ^ w) (n : ℕ) :
    ∀ {σ : Store} {x y o : ℕ} {l₁ l₂ : List ℕ}, Merging w S key σ x y o l₁ l₂ →
      l₁.length + l₂.length = n →
      RunsWithin w S (.while mergeGuard 7 mergeBody) σ (22 * n + 4) fun σ' =>
        Segment σ'.mem o (l₁.merge l₂ fun p q => key p ≤ key q) ∧
          (∀ c, c < o ∨ o + n ≤ c → σ'.mem c = σ.mem c) ∧ Kept σ σ' ∧ σ'.reg 26 = o + n := by
  induction n with
  | zero =>
      intro σ x y o l₁ l₂ h hn
      obtain rfl : l₁ = [] := List.length_eq_zero_iff.mp (by omega)
      obtain rfl : l₂ = [] := List.length_eq_zero_iff.mp (by omega)
      have hok : BlockOk w S mergeGuard σ := ⟨trivial, trivial, trivial, trivial⟩
      refine (RunsWithin.whileDone hok ?_ ⟨?_, ?_, ?_, ?_⟩).mono
        (by simp [mergeGuard]) fun _ h => h
      · have hx := h.left
        have hxe := h.leftEnd
        have hy := h.right
        have hye := h.rightEnd
        simp at hxe hye
        simp [mergeGuard, runBlock, Store.apply, evalNat_lt (by omega : 0 < w), hx, hxe, hy, hye]
      · simp [Segment]
      · simp [mergeGuard, runBlock, Store.apply]
      · simp [mergeGuard, runBlock, Store.apply, Kept]
      · simp [mergeGuard, runBlock, Store.apply, h.out]
  | succ n ih =>
      intro σ x y o l₁ l₂ h hn
      have hguard : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26],
          (runBlock w mergeGuard σ).reg r = σ.reg r := by
        simp [mergeGuard, runBlock, Store.apply]
      have hmem : (runBlock w mergeGuard σ).mem = σ.mem := by
        simp [mergeGuard, runBlock, Store.apply]
      have hm := h.congr (σ' := runBlock w mergeGuard σ) (fun r hr => hguard r
        ((by decide : ∀ r ∈ [1, 22, 23, 24, 25, 26],
          r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26]) r hr)) hmem
      obtain ⟨p, x', y', l₁', l₂', ⟨hemits, hlen⟩, t, σ', ht, hexec, hm', hmem', hkept⟩ :=
        mergeBody_spec (by omega) hS hm (by omega)
      have hflag : (runBlock w mergeGuard σ).reg 7 % 2 ^ w ≠ 0 := by
        have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : 2 ≤ w)
        have hx := h.left
        have hxe := h.leftEnd
        have hy := h.right
        have hye := h.rightEnd
        have hc₁ := h.cap₁
        have hc₂ := h.cap₂
        have hval : (runBlock w mergeGuard σ).reg 7 =
            (if x < x + l₁.length then 1 else 0) + if y < y + l₂.length then 1 else 0 := by
          simp only [mergeGuard, runBlock, Store.apply, Function.update_apply]
          simp only [evalNat_lt (by omega : 0 < w), hx, hxe, hy, hye, evalNat_add, ite_true,
            Nat.reduceEqDiff, ite_false]
          rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ w), Nat.mod_eq_of_lt (by omega : y < 2 ^ w),
            Nat.mod_eq_of_lt (by omega : x + l₁.length < 2 ^ w),
            Nat.mod_eq_of_lt (by omega : y + l₂.length < 2 ^ w)]
        rw [hval, Nat.mod_eq_of_lt (by split <;> split <;> omega)]
        split <;> split <;> omega
      have hstep := RunsWithin.whileStep (σ := σ) (g := mergeGuard) (r := 7) (P := (· = σ'))
        ⟨trivial, trivial, trivial, trivial⟩ hflag ⟨t, σ', ht, hexec, rfl⟩
        (by rintro _ rfl; exact ih hm' (by omega))
      refine hstep.mono (by simp only [mergeGuard, List.length_cons, List.length_nil]; omega)
        fun σ'' ⟨hseg, hrest, hk, hout⟩ => ⟨?_, fun c hc => ?_, fun r hr => ?_, by omega⟩
      · rw [hemits, segment_cons]
        refine ⟨?_, hseg⟩
        rw [hrest o (.inl (by omega)), hmem', Function.update_self]
      · rw [hrest c (by omega), hmem', Function.update_of_ne (by omega), hmem]
      · exact ((hk r hr).trans (hkept r hr)).trans (hguard r
          ((by decide : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 23, 25],
            r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 24, 25, 26]) r hr))

/-- Merge neighbouring runs by key in pairs; an unpaired last run stays. -/
private def mergePairs (key : ℕ → ℕ) : List (List ℕ) → List (List ℕ)
  | r₁ :: r₂ :: runs => r₁.merge r₂ (fun p q => key p ≤ key q) :: mergePairs key runs
  | runs => runs

/-- Every run is nonempty with at most `W` words, and every run but the last has `W` words. -/
private def IsRuns (W : ℕ) : List (List ℕ) → Prop
  | [] => True
  | r :: runs => r ≠ [] ∧ r.length ≤ W ∧ (runs ≠ [] → r.length = W) ∧ IsRuns W runs

private lemma mergePairs_isRuns {W : ℕ} : ∀ {runs : List (List ℕ)}, IsRuns W runs →
    IsRuns (W + W) (mergePairs key runs)
  | [], _ => trivial
  | [r], h => ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), fun hne => absurd rfl hne, trivial⟩
  | r₁ :: r₂ :: runs, ⟨h₁, _, h₃, _, h₅, h₆, h₇⟩ => by
      have hlen := h₃ (by simp)
      refine ⟨fun hnil => ?_, ?_, fun hne => ?_, mergePairs_isRuns h₇⟩
      · have := congrArg List.length hnil
        have := List.length_pos_iff.mpr h₁
        rw [List.length_merge] at *
        simp only [List.length_nil] at *
        omega
      · rw [List.length_merge]
        omega
      · rw [List.length_merge, hlen, h₆ (by rintro rfl; exact hne rfl)]

private lemma mergePairs_flatten : ∀ runs : List (List ℕ),
    (mergePairs key runs).flatten.Perm runs.flatten
  | [] => .refl _
  | [_] => .refl _
  | r₁ :: r₂ :: runs => by
      rw [mergePairs, List.flatten_cons, List.flatten_cons, List.flatten_cons, ← List.append_assoc]
      exact (List.merge_perm_append ..).append (mergePairs_flatten runs)

private lemma mergePairs_sorted : ∀ {runs : List (List ℕ)},
    (∀ r ∈ runs, r.Pairwise (key · ≤ key ·)) → ∀ r ∈ mergePairs key runs,
      r.Pairwise (key · ≤ key ·)
  | [], h => h
  | [_], h => h
  | r₁ :: r₂ :: runs, h => by
      rw [mergePairs]
      refine List.forall_mem_cons.mpr ⟨?_, mergePairs_sorted fun r hr => h r (by simp [hr])⟩
      have := List.pairwise_merge (le := fun p q => key p ≤ key q)
        (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) r₁ r₂
        ((h r₁ (by simp)).imp fun h => by simpa using h)
        ((h r₂ (by simp)).imp fun h => by simpa using h)
      exact this.imp fun h => by simpa using h

/-- Lower register `r` to the end of the array if register 7 says that it lies beyond. -/
private def clamp (r : ℕ) : Code := .ite 7 (.block [.compute r .add 4 0]) (.block [])

/-- Set the ends of the next two runs, at most the run length apart and within the array. -/
private def bounds : Code :=
  .seq (.block [.compute 23 .add 22 21, .compute 7 .lt 4 23]) <| .seq (clamp 23) <|
    .seq (.block [.compute 24 .add 23 0, .compute 25 .add 23 21, .compute 7 .lt 4 25]) (clamp 25)

/-- Merge the next two runs into the other array. -/
private def passBody : Code :=
  .seq bounds <| .seq (.while mergeGuard 7 mergeBody) (.block [.compute 22 .add 25 0])

/-- One pass over the array; then swap the two arrays and double the run length. -/
private def sortBody : Code :=
  .seq (.block [.compute 22 .add 3 0, .compute 26 .add 20 0]) <|
    .seq (.while [.compute 7 .lt 22 4] 7 passBody) <|
      .block [.compute 17 .add 3 0, .compute 3 .add 20 0, .compute 20 .add 17 0,
        .compute 4 .add 3 2, .compute 21 .add 21 21]

private lemma clamp_spec {r : ℕ} (h0 : σ.reg 0 = 0)
    (hflag : σ.reg 7 % 2 ^ w = 0 ↔ ¬σ.reg 4 < σ.reg r) :
    RunsWithin w S (clamp r) σ 3 fun σ' => σ'.mem = σ.mem ∧
      σ'.reg r = min (σ.reg r) (σ.reg 4) ∧ ∀ q, q ≠ r → σ'.reg q = σ.reg q := by
  refine .ite (T := 1) (fun hf => ?_) fun hf => ?_
  · have hlt := not_not.mp (mt hflag.mpr hf)
    refine .block ⟨trivial, trivial⟩ ⟨rfl, ?_, fun q hq => Function.update_of_ne hq _ _⟩
    simp only [runBlock_compute, Function.update_self, evalNat_add, h0]
    omega
  · have hge := hflag.mp hf
    exact (RunsWithin.block (l := []) trivial ⟨rfl, by rw [runBlock]; omega, fun _ _ => rfl⟩).mono
      (Nat.zero_le _) fun _ h => h

private lemma bounds_spec (hw : 0 < w) (hS : S ≤ 2 ^ w) {a b c W : ℕ} (h0 : σ.reg 0 = 0)
    (hstop : σ.reg 4 = x + a + b + c) (hwidth : σ.reg 21 = W) (hx : σ.reg 22 = x)
    (ha : a ≤ W) (hb : b ≤ W) (ha' : 0 < b + c → a = W) (hb' : 0 < c → b = W)
    (hcap : x + a + b + c + W < S) :
    RunsWithin w S bounds σ 11 fun σ' => σ'.mem = σ.mem ∧ σ'.reg 23 = x + a ∧
      σ'.reg 24 = x + a ∧ σ'.reg 25 = x + a + b ∧
        ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 26], σ'.reg r = σ.reg r := by
  let g : List Instruction := [.compute 23 .add 22 21, .compute 7 .lt 4 23]
  let g' : List Instruction := [.compute 24 .add 23 0, .compute 25 .add 23 21, .compute 7 .lt 4 25]
  have hflag : (runBlock w g σ).reg 7 % 2 ^ w = 0 ↔ ¬x + a + b + c < x + W := by
    have : (runBlock w g σ).reg 7 = evalNat w .lt (x + a + b + c) (x + W) := by
      simp [g, runBlock, Store.apply, hstop, hwidth, hx]
    rw [this, evalNat_lt hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h23 : (runBlock w g σ).reg 23 = x + W := by
    simp [g, runBlock, Store.apply, hwidth, hx]
  have hkeep : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 26], (runBlock w g σ).reg r = σ.reg r := by
    simp [g, runBlock, Store.apply]
  have h4 := hkeep 4 (by simp)
  refine RunsWithin.mono (T₁ := 2 + (3 + (3 + 3))) (.seq (P := (· = runBlock w g σ))
    (.block ⟨trivial, trivial, trivial⟩ rfl) ?_) (by omega) fun _ h => h
  rintro _ rfl
  refine .seq (clamp_spec (by rw [hkeep 0 (by simp), h0]) (by rw [hflag, h4, h23, hstop]))
    fun σ₂ ⟨hmem₂, hmid, hreg₂⟩ => ?_
  have hmid' : σ₂.reg 23 = x + a := by
    rw [hmid, h23, h4, hstop]
    omega
  have hreg₂' : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 26], σ₂.reg r = σ.reg r := fun r hr =>
    (hreg₂ r (by rintro rfl; simp at hr)).trans (hkeep r hr)
  have h0₂ : σ₂.reg 0 = 0 := by rw [hreg₂' 0 (by simp), h0]
  have h4₂ : σ₂.reg 4 = x + a + b + c := by rw [hreg₂' 4 (by simp), hstop]
  have h21₂ : σ₂.reg 21 = W := by rw [hreg₂' 21 (by simp), hwidth]
  have hflag' : (runBlock w g' σ₂).reg 7 % 2 ^ w = 0 ↔ ¬x + a + b + c < x + a + W := by
    have : (runBlock w g' σ₂).reg 7 = evalNat w .lt (x + a + b + c) (x + a + W) := by
      simp [g', runBlock, Store.apply, h4₂, h21₂, hmid']
    rw [this, evalNat_lt hw, truthValue_mod_eq_zero_iff hw, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h25 : (runBlock w g' σ₂).reg 25 = x + a + W := by
    simp [g', runBlock, Store.apply, h21₂, hmid']
  have h24 : (runBlock w g' σ₂).reg 24 = x + a := by
    simp [g', runBlock, Store.apply, h0₂, hmid']
  have hkeep' : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 26],
      (runBlock w g' σ₂).reg r = σ₂.reg r := by
    simp [g', runBlock, Store.apply]
  have h4' := hkeep' 4 (by simp)
  refine .seq (P := (· = runBlock w g' σ₂)) (.block ⟨trivial, trivial, trivial, trivial⟩ rfl) ?_
  rintro _ rfl
  refine (clamp_spec (by rw [hkeep' 0 (by simp), h0₂]) (by rw [hflag', h4', h25, h4₂])).mono le_rfl
    fun σ₃ ⟨hmem₃, hend, hreg₃⟩ => ⟨hmem₃.trans hmem₂, ?_, ?_, ?_, fun r hr => ?_⟩
  · rw [hreg₃ 23 (by omega), hkeep' 23 (by simp), hmid']
  · rw [hreg₃ 24 (by omega), h24]
  · rw [hend, h25, h4', h4₂]
    omega
  · rw [hreg₃ r (by rintro rfl; simp at hr), hkeep' r ((by decide :
      ∀ r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 26], r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 23, 26]) r hr),
      hreg₂' r hr]

private lemma passBody_spec (hw : 1 < w) (hS : S ≤ 2 ^ w) {r₁ r₂ : List ℕ} {c W : ℕ}
    (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1)
    (hstop : σ.reg 4 = x + r₁.length + r₂.length + c) (hwidth : σ.reg 21 = W)
    (hx : σ.reg 22 = x) (ho : σ.reg 26 = o) (hseg₁ : Segment σ.mem x r₁)
    (hseg₂ : Segment σ.mem (x + r₁.length) r₂) (ha : r₁.length ≤ W) (hb : r₂.length ≤ W)
    (ha' : 0 < r₂.length + c → r₁.length = W) (hb' : 0 < c → r₂.length = W)
    (hapart : o + r₁.length + r₂.length + c ≤ x ∨ x + r₁.length + r₂.length + c ≤ o)
    (hkeys : ∀ p ∈ r₁ ++ r₂, σ.mem p = key p ∧ p < o ∧ key p < 2 ^ w)
    (hcap₁ : x + r₁.length + r₂.length + c + W < S) (hcap₂ : o + r₁.length + r₂.length ≤ S) :
    RunsWithin w S passBody σ (22 * (r₁.length + r₂.length) + 16) fun σ' =>
      Segment σ'.mem o (r₁.merge r₂ fun p q => key p ≤ key q) ∧
        (∀ a, a < o ∨ o + (r₁.length + r₂.length) ≤ a → σ'.mem a = σ.mem a) ∧
        (∀ r ∈ [0, 1, 2, 3, 4, 20, 21], σ'.reg r = σ.reg r) ∧
        σ'.reg 22 = x + r₁.length + r₂.length ∧ σ'.reg 26 = o + (r₁.length + r₂.length) := by
  refine RunsWithin.mono (T₁ := 11 + ((22 * (r₁.length + r₂.length) + 4) + 1))
    (.seq (bounds_spec (by omega) hS h0 hstop hwidth hx ha hb ha' hb' hcap₁)
      fun σ₁ ⟨hmem₁, h23, h24, h25, hreg₁⟩ => ?_) (by omega) fun _ h => h
  have hm : Merging w S key σ₁ x (x + r₁.length) o r₁ r₂ := by
    constructor
    · rw [hreg₁ 1 (by simp), h1]
    · rw [hreg₁ 22 (by simp), hx]
    · exact h23
    · exact h24
    · exact h25
    · rw [hreg₁ 26 (by simp), ho]
    · rwa [hmem₁]
    · rwa [hmem₁]
    · omega
    · omega
    · rwa [hmem₁]
    · omega
    · omega
    · exact hcap₂
  refine .seq (mergeLoop_spec hw hS _ hm rfl) fun σ₂ ⟨hseg, hrest, hkept, hout⟩ =>
    .block ⟨trivial, trivial⟩ ⟨hseg, fun a h => (hrest a h).trans (by rw [hmem₁]),
      fun r hr => ?_, ?_, ?_⟩
  · rw [runBlock_compute]
    simp only [Function.update_of_ne (show r ≠ 22 by rintro rfl; simp at hr)]
    exact (hkept r ((by decide : ∀ r ∈ [0, 1, 2, 3, 4, 20, 21],
      r ∈ [0, 1, 2, 3, 4, 20, 21, 23, 25]) r hr)).trans (hreg₁ r ((by decide :
        ∀ r ∈ [0, 1, 2, 3, 4, 20, 21], r ∈ [0, 1, 2, 3, 4, 20, 21, 22, 26]) r hr))
  · simp only [runBlock_compute, Function.update_self, evalNat_add]
    rw [hkept 25 (by simp), hkept 0 (by simp), h25, hreg₁ 0 (by simp), h0, Nat.add_zero]
  · simpa [runBlock_compute] using hout

/-- The store is ready to merge the runs `runs`, of length `W` and stored from cell `x` on, in pairs
into the cells from `o` on. The two ranges are disjoint and fit in the memory with `W` cells to
spare after the runs, and the pointers lie below `o` and point to their keys, which are words. -/
private structure Passing (w S : ℕ) (key : ℕ → ℕ) (W : ℕ) (σ : Store) (x o : ℕ)
    (runs : List (List ℕ)) : Prop where
  zero : σ.reg 0 = 0
  one : σ.reg 1 = 1
  stop : σ.reg 4 = x + runs.flatten.length
  width : σ.reg 21 = W
  cursor : σ.reg 22 = x
  out : σ.reg 26 = o
  seg : Segment σ.mem x runs.flatten
  isRuns : IsRuns W runs
  apart : o + runs.flatten.length ≤ x ∨ x + runs.flatten.length ≤ o
  keys : ∀ p ∈ runs.flatten, σ.mem p = key p ∧ p < o ∧ key p < 2 ^ w
  cap₁ : x + runs.flatten.length + W < S
  cap₂ : o + runs.flatten.length ≤ S

private lemma passLoop_step (hw : 1 < w) (hS : S ≤ 2 ^ w) {W T : ℕ} {r₁ r₂ : List ℕ}
    {runs rest : List (List ℕ)} (h : Passing w S key W σ x o runs)
    (hruns : runs.flatten = r₁ ++ r₂ ++ rest.flatten) (hrest : IsRuns W rest)
    (hpos : 0 < r₁.length) (ha : r₁.length ≤ W) (hb : r₂.length ≤ W)
    (ha' : 0 < r₂.length + rest.flatten.length → r₁.length = W)
    (hb' : 0 < rest.flatten.length → r₂.length = W)
    (hloop : ∀ {σ' : Store} {x' o' : ℕ}, Passing w S key W σ' x' o' rest →
      RunsWithin w S (.while [.compute 7 .lt 22 4] 7 passBody) σ' T fun σ'' =>
        Segment σ''.mem o' (mergePairs key rest).flatten ∧
          (∀ c, c < o' ∨ o' + rest.flatten.length ≤ c → σ''.mem c = σ'.mem c) ∧
          ∀ r ∈ [0, 1, 2, 3, 20, 21], σ''.reg r = σ'.reg r) :
    RunsWithin w S (.while [.compute 7 .lt 22 4] 7 passBody) σ
      (41 * (r₁.length + r₂.length) + T) fun σ'' =>
        Segment σ''.mem o
            (r₁.merge r₂ (fun p q => key p ≤ key q) ++ (mergePairs key rest).flatten) ∧
          (∀ c, c < o ∨ o + runs.flatten.length ≤ c → σ''.mem c = σ.mem c) ∧
          ∀ r ∈ [0, 1, 2, 3, 20, 21], σ''.reg r = σ.reg r := by
  obtain ⟨h0, h1, hstop, hwidth, hcursor, hout, hseg, -, hapart, hkeys, hcap₁, hcap₂⟩ := h
  rw [hruns] at hseg hkeys
  have hlen : runs.flatten.length = r₁.length + r₂.length + rest.flatten.length := by
    rw [hruns, List.length_append, List.length_append]
  rw [hlen] at hstop hapart hcap₁ hcap₂
  rw [segment_append, segment_append, List.length_append] at hseg
  obtain ⟨⟨hseg₁, hseg₂⟩, hseg₃⟩ := hseg
  -- The guard changes only register 7.
  have hreg : ∀ r, r ≠ 7 → (runBlock w [.compute 7 .lt 22 4] σ).reg r = σ.reg r := fun r hr =>
    Function.update_of_ne hr _ _
  have hflag := flag_lt (σ := σ) (by omega : 0 < w) (a := 22) (b := 4) (by omega) (by omega) 7
  have hmem : (runBlock w [.compute 7 .lt 22 4] σ).mem = σ.mem := rfl
  obtain ⟨t, σ', ht, hexec, hseg', hsame, hkept, h22, h26⟩ := passBody_spec (key := key)
    (σ := runBlock w [.compute 7 .lt 22 4] σ) hw hS (r₁ := r₁) (r₂ := r₂)
    (c := rest.flatten.length) (W := W) (x := x) (o := o)
    (by rw [hreg _ (by omega), h0]) (by rw [hreg _ (by omega), h1])
    (by rw [hreg _ (by omega), hstop]; omega) (by rw [hreg _ (by omega), hwidth])
    (by rw [hreg _ (by omega), hcursor]) (by rw [hreg _ (by omega), hout])
    hseg₁ hseg₂ ha hb ha' hb' (by omega)
    (fun p hp => hkeys p (List.mem_append_left _ hp)) (by omega) (by omega)
  rw [hmem] at hsame
  have hpass : Passing w S key W σ' (x + (r₁.length + r₂.length)) (o + (r₁.length + r₂.length))
      rest := by
    constructor
    · rw [hkept 0 (by simp), hreg _ (by omega), h0]
    · rw [hkept 1 (by simp), hreg _ (by omega), h1]
    · rw [hkept 4 (by simp), hreg _ (by omega), hstop]
      omega
    · rw [hkept 21 (by simp), hreg _ (by omega), hwidth]
    · omega
    · exact h26
    · exact hseg₃.congr fun c h₁ h₂ => hsame c (by omega)
    · exact hrest
    · omega
    · intro p hp
      have := hkeys p (List.mem_append_right _ hp)
      rw [hsame p (.inl this.2.1)]
      exact ⟨this.1, by omega, this.2.2⟩
    · omega
    · omega
  have hstep := RunsWithin.whileStep (σ := σ) (g := [.compute 7 .lt 22 4]) (r := 7) (P := (· = σ'))
    ⟨trivial, trivial⟩ (fun hf => hflag.mp hf (by omega)) ⟨t, σ', ht, hexec, rfl⟩
    (by rintro _ rfl; exact hloop hpass)
  refine hstep.mono (by simp only [List.length_singleton]; omega)
    fun σ'' ⟨hs, hr, hk⟩ => ⟨?_, fun c hc => ?_, fun r hr' => ?_⟩
  · rw [segment_append, List.length_merge]
    exact ⟨hseg'.congr fun c h₁ h₂ => hr c (.inl (by
      rw [List.length_merge] at h₂
      omega)), hs⟩
  · rw [hr c (by omega), hsame c (by omega)]
  · rw [hk r hr', hkept r ((by decide : ∀ r ∈ [0, 1, 2, 3, 20, 21],
      r ∈ [0, 1, 2, 3, 4, 20, 21]) r hr'), hreg r (by rintro rfl; simp at hr')]

private lemma passLoop_spec (hw : 1 < w) (hS : S ≤ 2 ^ w) {W : ℕ} :
    ∀ (runs : List (List ℕ)) {σ : Store} {x o : ℕ}, Passing w S key W σ x o runs →
      RunsWithin w S (.while [.compute 7 .lt 22 4] 7 passBody) σ (41 * runs.flatten.length + 2)
        fun σ' => Segment σ'.mem o (mergePairs key runs).flatten ∧
          (∀ c, c < o ∨ o + runs.flatten.length ≤ c → σ'.mem c = σ.mem c) ∧
          ∀ r ∈ [0, 1, 2, 3, 20, 21], σ'.reg r = σ.reg r := by
  have hnil : ∀ {σ : Store} {x o : ℕ}, Passing w S key W σ x o [] →
      RunsWithin w S (.while [.compute 7 .lt 22 4] 7 passBody) σ 2
        fun σ' => Segment σ'.mem o (mergePairs key []).flatten ∧
          (∀ c, c < o ∨ o + ([] : List (List ℕ)).flatten.length ≤ c → σ'.mem c = σ.mem c) ∧
          ∀ r ∈ [0, 1, 2, 3, 20, 21], σ'.reg r = σ.reg r := by
    intro σ x o h
    have h4 := h.stop
    have h22 := h.cursor
    have hcap := h.cap₁
    rw [List.flatten_nil, List.length_nil] at h4 hcap
    have hflag := flag_lt (σ := σ) (by omega : 0 < w) (a := 22) (b := 4) (by omega) (by omega) 7
    refine .whileDone ⟨trivial, trivial⟩ (hflag.mpr (by omega)) ⟨?_, fun _ _ => rfl, fun r hr => ?_⟩
    · simp [mergePairs, Segment]
    · exact Function.update_of_ne (by rintro rfl; simp at hr) _ _
  intro runs
  induction runs using mergePairs.induct with
  | case1 r₁ r₂ runs ih =>
      intro σ x o h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h.isRuns
      have hr₁ := h₃ (by simp)
      have := passLoop_step hw hS h (r₁ := r₁) (r₂ := r₂) (rest := runs) (by simp) h₇
        (List.length_pos_iff.mpr h₁) h₂ h₅ (fun _ => hr₁)
        (fun hpos => h₆ (by rintro rfl; simp at hpos)) ih
      rw [mergePairs, List.flatten_cons]
      exact this.mono (by simp only [List.flatten_cons, List.length_append]; omega) fun _ h => h
  | case2 runs hne =>
      intro σ x o h
      rcases runs with _ | ⟨r, _ | ⟨r₂, runs⟩⟩
      · exact (hnil h).mono (by omega) fun _ h => h
      · obtain ⟨h₁, h₂, -, -⟩ := h.isRuns
        have := passLoop_step hw hS h (r₁ := r) (r₂ := []) (rest := []) (by simp) trivial
          (List.length_pos_iff.mpr h₁) h₂ (Nat.zero_le _) (by simp) (by simp) hnil
        rw [mergePairs]
        · refine this.mono (by simp) fun σ' ⟨h₁, h₂, h₃⟩ => ⟨?_, h₂, h₃⟩
          simpa [mergePairs] using h₁
        · simp
      · exact (hne r r₂ runs rfl).elim

/-- The `n` cells from `A` on hold the runs `runs`, of length `W` and each sorted by key, and the
array from `B` on is free. One of the two arrays starts at `a` and the other at `a + n`. The
pointers lie below `a` and point to their keys, which are words. -/
private structure Sorting (w : ℕ) (key : ℕ → ℕ) (a n W : ℕ) (σ : Store) (A B : ℕ)
    (runs : List (List ℕ)) : Prop where
  zero : σ.reg 0 = 0
  one : σ.reg 1 = 1
  count : σ.reg 2 = n
  start : σ.reg 3 = A
  stop : σ.reg 4 = A + n
  free : σ.reg 20 = B
  width : σ.reg 21 = W
  seg : Segment σ.mem A runs.flatten
  length : runs.flatten.length = n
  isRuns : IsRuns W runs
  sorted : ∀ r ∈ runs, r.Pairwise (key · ≤ key ·)
  keys : ∀ p ∈ runs.flatten, σ.mem p = key p ∧ p < a ∧ key p < 2 ^ w
  place : (A = a ∧ B = a + n) ∨ (A = a + n ∧ B = a)

private lemma sortBody_spec (hw : 1 < w) (hS : S ≤ 2 ^ w) {a n W A B : ℕ}
    {runs : List (List ℕ)} (hcap : a + 3 * n < S) (hW : W < n)
    (h : Sorting w key a n W σ A B runs) :
    RunsWithin w S sortBody σ (41 * n + 9) fun σ' =>
      Sorting w key a n (W + W) σ' B A (mergePairs key runs) ∧ (∀ c < a, σ'.mem c = σ.mem c) ∧
        ∀ r ∈ [0, 1, 2], σ'.reg r = σ.reg r := by
  let g : List Instruction := [.compute 22 .add 3 0, .compute 26 .add 20 0]
  have hplace := h.place
  have hlen := h.length
  have hpass : Passing w S key W (runBlock w g σ) A B runs := by
    constructor
    · simp [g, runBlock, Store.apply, h.zero]
    · simp [g, runBlock, Store.apply, h.one]
    · simp [g, runBlock, Store.apply, h.stop, hlen]
    · simp [g, runBlock, Store.apply, h.width]
    · simp [g, runBlock, Store.apply, h.zero, h.start]
    · simp [g, runBlock, Store.apply, h.zero, h.free]
    · exact h.seg
    · exact h.isRuns
    · omega
    · exact fun p hp => ⟨(h.keys p hp).1, by have := (h.keys p hp).2.1; omega, (h.keys p hp).2.2⟩
    · omega
    · omega
  have hkeep : ∀ r ∈ [0, 1, 2, 3, 20, 21], (runBlock w g σ).reg r = σ.reg r := by
    simp [g, runBlock, Store.apply]
  refine RunsWithin.mono (T₁ := 2 + ((41 * runs.flatten.length + 2) + 5))
    (.seq (P := (· = runBlock w g σ)) (.block ⟨trivial, trivial, trivial⟩ rfl) ?_) (by omega)
      fun _ h => h
  rintro _ rfl
  refine .seq (passLoop_spec hw hS runs hpass) fun σ' ⟨hseg, hsame, hkept⟩ =>
    .block ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨?_, fun c hc => ?_, ?_⟩
  · have hreg : ∀ r ∈ [0, 1, 2, 3, 20, 21], σ'.reg r = σ.reg r := fun r hr =>
      (hkept r hr).trans (hkeep r hr)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hreg
    obtain ⟨r0, r1, r2, r3, r20, r21⟩ := hreg
    constructor
    · simp [runBlock, Store.apply, r0, h.zero]
    · simp [runBlock, Store.apply, r1, h.one]
    · simp [runBlock, Store.apply, r2, h.count]
    · simp [runBlock, Store.apply, r0, r20, h.zero, h.free]
    · simp [runBlock, Store.apply, r0, r2, r20, h.zero, h.free, h.count]
    · simp [runBlock, Store.apply, r0, r3, h.zero, h.start]
    · simp [runBlock, Store.apply, r21, h.width]
    · exact hseg
    · rw [(mergePairs_flatten runs).length_eq, hlen]
    · exact mergePairs_isRuns h.isRuns
    · exact mergePairs_sorted h.sorted
    · intro p hp
      have := h.keys p ((mergePairs_flatten runs).mem_iff.mp hp)
      refine ⟨(hsame p (.inl (by omega))).trans this.1, this.2⟩
    · omega
  · exact hsame c (.inl (by omega))
  · have hreg : ∀ r ∈ [0, 1, 2, 3, 20, 21], σ'.reg r = σ.reg r := fun r hr =>
      (hkept r hr).trans (hkeep r hr)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true] at hreg ⊢
    simp [runBlock, Store.apply, hreg]

private lemma sortLoop_spec (hw : 1 < w) (hS : S ≤ 2 ^ w) {a n : ℕ} (hcap : a + 3 * n < S)
    (hn : 0 < n) (d : ℕ) :
    ∀ {W A B : ℕ} {σ : Store} {runs : List (List ℕ)}, Sorting w key a n W σ A B runs →
      n ≤ W * 2 ^ d → W < 2 * n →
      RunsWithin w S (.while [.compute 7 .lt 21 2] 7 sortBody) σ (53 * (n * d) + 2) fun σ' =>
        ∃ l, l.Perm runs.flatten ∧ l.Pairwise (key · ≤ key ·) ∧ Segment σ'.mem (σ'.reg 3) l ∧
          (σ'.reg 3 = a ∨ σ'.reg 3 = a + n) ∧ σ'.reg 4 = σ'.reg 3 + n ∧
          (∀ c < a, σ'.mem c = σ.mem c) ∧ ∀ r ∈ [0, 1, 2], σ'.reg r = σ.reg r := by
  have hguard : ∀ {W A B : ℕ} {σ : Store} {runs : List (List ℕ)},
      Sorting w key a n W σ A B runs →
      Sorting w key a n W (runBlock w [.compute 7 .lt 21 2] σ) A B runs := fun h =>
    ⟨h.zero, h.one, h.count, h.start, h.stop, h.free, h.width, h.seg, h.length, h.isRuns,
      h.sorted, h.keys, h.place⟩
  have hflag : ∀ {W A B : ℕ} {σ : Store} {runs : List (List ℕ)},
      Sorting w key a n W σ A B runs → W < 2 * n →
      ((runBlock w [.compute 7 .lt 21 2] σ).reg 7 % 2 ^ w = 0 ↔ ¬W < n) := by
    intro W A B σ runs h hW
    have h21 := h.width
    have h2 := h.count
    rw [flag_lt (by omega) (by omega) (by omega), h21, h2]
  -- At width at least `n` a single run is left, and the loop stops.
  have hdone : ∀ {W A B : ℕ} {σ : Store} {runs : List (List ℕ)},
      Sorting w key a n W σ A B runs → n ≤ W → W < 2 * n →
      RunsWithin w S (.while [.compute 7 .lt 21 2] 7 sortBody) σ 2 fun σ' =>
        ∃ l, l.Perm runs.flatten ∧ l.Pairwise (key · ≤ key ·) ∧ Segment σ'.mem (σ'.reg 3) l ∧
          (σ'.reg 3 = a ∨ σ'.reg 3 = a + n) ∧ σ'.reg 4 = σ'.reg 3 + n ∧
          (∀ c < a, σ'.mem c = σ.mem c) ∧ ∀ r ∈ [0, 1, 2], σ'.reg r = σ.reg r := by
    intro W A B σ runs h hWn hW
    refine .whileDone ⟨trivial, trivial⟩ ((hflag h hW).mpr (by omega)) ?_
    have h' := hguard h
    refine ⟨runs.flatten, .refl _, ?_, by rw [h'.start]; exact h'.seg, ?_, by
      rw [h'.start, h'.stop], fun _ _ => rfl, fun r hr =>
        Function.update_of_ne (by rintro rfl; simp at hr) _ _⟩
    · rcases runs with _ | ⟨r, _ | ⟨r₂, runs⟩⟩
      · simp
      · simpa using h.sorted r (by simp)
      · obtain ⟨-, -, h₃, h₄, -⟩ := h.isRuns
        have h₅ := List.length_pos_iff.mpr h₄
        have h₆ := h₃ (by simp)
        have h₇ := h.length
        simp only [List.flatten_cons, List.length_append] at h₇
        omega
    · rw [h'.start]
      have := h.place
      omega
  induction d with
  | zero =>
      intro W A B σ runs h hWn hW
      exact (hdone h (by simpa using hWn) hW).mono (by omega) fun _ h => h
  | succ d ih =>
      intro W A B σ runs h hWn hW
      by_cases hlt : W < n
      · obtain ⟨t, σ', ht, hexec, hsort, hsame, hkept⟩ :=
          sortBody_spec hw hS hcap hlt (hguard h)
        have hnext := ih hsort (by rw [Nat.pow_succ] at hWn; linarith) (by omega)
        have hstep := RunsWithin.whileStep (σ := σ) (g := [.compute 7 .lt 21 2]) (r := 7)
          (P := (· = σ')) ⟨trivial, trivial⟩ (fun hf => (hflag h hW).mp hf hlt)
          ⟨t, σ', ht, hexec, rfl⟩ (by rintro _ rfl; exact hnext)
        refine hstep.mono (by rw [List.length_singleton, Nat.mul_succ]; omega)
          fun σ'' ⟨l, hperm, hsorted, hseg, h3, h4, hsame', hkept'⟩ =>
            ⟨l, hperm.trans (mergePairs_flatten runs), hsorted, hseg, h3, h4,
              fun c hc => (hsame' c hc).trans (hsame c hc),
              fun r hr => ((hkept' r hr).trans (hkept r hr)).trans
                (Function.update_of_ne (by rintro rfl; simp at hr) _ _)⟩
      · exact (hdone h (by omega) hW).mono (by omega) fun _ h => h

private lemma isRuns_singletons : ∀ l : List ℕ, IsRuns 1 (l.map ([·]))
  | [] => trivial
  | _ :: l => ⟨List.cons_ne_nil _ _, le_rfl, fun _ => rfl, isRuns_singletons l⟩

end WordRAMMergeSort

open WordRAMMergeSort in
/-- **Merge sort program for the word-RAM.** Bottom-up merge sort of an array of pointers by the
words they point to, as a structured program. It expects zero in register 0, one in register 1, the
number of pointers in register 2, the first address of the array in register 3 and the address after
its last entry in register 4, and it uses the cells after the array, as many as the array has, as a
second array. From such a start it repeatedly merges neighbouring sorted runs in pairs from one
array to the other, doubles the run length, and moves registers 3 and 4 to the array that holds the
result, until the run length is at least the number of pointers. Registers 7 to 12, 17 and 20 to 26
are scratch registers. The hypotheses under which it sorts are those of `wordRAMMergeSort_spec`. -/
def wordRAMMergeSort : Code :=
  .seq (.block [.compute 20 .add 4 0, .literal 21 1]) (.while [.compute 7 .lt 21 2] 7 sortBody)

open WordRAMMergeSort in
/-- **Merge sort on the word-RAM takes $O(n \log n)$ instructions.** Let words have $w$ bits and
let the memory have $S \le 2^w$ cells. Let $\ell$ be a nonempty list of $n$ pointers stored from
cell $a$ on, with $a + 3n < S$, where every pointer is less than $a$ and points to a cell whose
content is less than $2^w$; let registers 0, 1, 2, 3 and 4 hold $0$, $1$, $n$, $a$ and $a + n$. Then
the word-RAM merge sort ends within $57\, n (\lfloor \log_2 n \rfloor + 1)$ instructions. At the
end, register 3 holds $a$ or $a + n$, register 4 holds $n$ more, and the $n$ cells from the address
in register 3 on hold a permutation of $\ell$ whose pointers point to contents in nondecreasing
order. The cells below $a$ and registers 0, 1 and 2 are unchanged. -/
theorem wordRAMMergeSort_spec {w S a : ℕ} {σ : Store} {l : List ℕ} (hS : S ≤ 2 ^ w)
    (hcap : a + 3 * l.length < S) (hne : l ≠ []) (h0 : σ.reg 0 = 0) (h1 : σ.reg 1 = 1)
    (h2 : σ.reg 2 = l.length) (h3 : σ.reg 3 = a) (h4 : σ.reg 4 = a + l.length)
    (hl : ∀ k p, l[k]? = some p → σ.mem (a + k) = p)
    (hkeys : ∀ p ∈ l, p < a ∧ σ.mem p < 2 ^ w) :
    RunsWithin w S wordRAMMergeSort σ (57 * (l.length * (Nat.log2 l.length + 1))) fun σ' =>
      ∃ l' : List ℕ, l'.Perm l ∧ l'.Pairwise (fun p q => σ.mem p ≤ σ.mem q) ∧
        (∀ k p, l'[k]? = some p → σ'.mem (σ'.reg 3 + k) = p) ∧
        (σ'.reg 3 = a ∨ σ'.reg 3 = a + l.length) ∧ σ'.reg 4 = σ'.reg 3 + l.length ∧
        (∀ c < a, σ'.mem c = σ.mem c) ∧ ∀ r ∈ [0, 1, 2], σ'.reg r = σ.reg r := by
  have hn : 0 < l.length := List.length_pos_iff.mpr hne
  have hw : 1 < w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hflat : ∀ l : List ℕ, (l.map ([·])).flatten = l := fun l => by
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.map_cons, List.flatten_cons, ih, List.singleton_append]
  let g : List Instruction := [.compute 20 .add 4 0, .literal 21 1]
  have hsort : Sorting w σ.mem a l.length 1 (runBlock w g σ) a (a + l.length) (l.map ([·])) := by
    constructor
    · simp [g, runBlock, Store.apply, h0]
    · simp [g, runBlock, Store.apply, h1]
    · simp [g, runBlock, Store.apply, h2]
    · simp [g, runBlock, Store.apply, h3]
    · simp [g, runBlock, Store.apply, h4]
    · simp [g, runBlock, Store.apply, h0, h4]
    · simp [g, runBlock, Store.apply]
    · rw [hflat]
      exact hl
    · rw [hflat]
    · exact isRuns_singletons l
    · simp
    · rw [hflat]
      exact fun p hp => ⟨rfl, hkeys p hp⟩
    · exact .inl ⟨rfl, rfl⟩
  have hkeep : ∀ r ∈ [0, 1, 2], (runBlock w g σ).reg r = σ.reg r := by
    simp [g, runBlock, Store.apply]
  have hmul : 0 < l.length * (Nat.log2 l.length + 1) := Nat.mul_pos hn (by omega)
  refine RunsWithin.mono (T₁ := 2 + (53 * (l.length * (Nat.log2 l.length + 1)) + 2))
    (.seq (P := (· = runBlock w g σ)) (.block ⟨trivial, trivial, trivial⟩ rfl) ?_) (by omega)
      fun _ h => h
  rintro _ rfl
  refine (sortLoop_spec hw hS hcap hn _ hsort
    (by rw [Nat.one_mul]; exact Nat.lt_log2_self.le) (by omega)).mono le_rfl
      fun σ' ⟨l', hperm, hsorted, hseg, h₃, h₄, hsame, hkept⟩ =>
        ⟨l', by rwa [hflat] at hperm, hsorted, hseg, h₃, h₄, hsame,
          fun r hr => (hkept r hr).trans (hkeep r hr)⟩

end Cslib.Algorithms.Lean
