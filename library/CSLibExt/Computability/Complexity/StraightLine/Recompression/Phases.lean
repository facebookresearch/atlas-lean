/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Block and pair compression
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Uncross
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Block and pair compression

The two phases of a round of recompression. The block phase replaces every maximal block `a ^ ℓ` of
equal letters by one letter. For a partition of the letters into left letters (`isL a = true`) and
right letters, the pair phase replaces every left letter followed by a right letter by one letter.
After the block phase no two adjacent letters are equal (`isChain_recode_blockJoiner`). For strings
with this property, `length_le_sum_cntLR` bounds from below the number of pairs that the partitions
by one binary digit of the letters make together.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-! ### Blocks -/

/-- **Joining equal letters**: the adjacent letter symbols `(a, k)` and `(a, ℓ)` become
`(a, k + ℓ)`. The tokens of a string are its maximal blocks `a ^ ℓ` of equal letters, as pairs
`(a, ℓ)`. -/
def blockJoiner : Joiner where
  test s t := decide (s.2 ≠ 0) && (decide (t.2 ≠ 0) && decide (s.1 = t.1))
  glue s t := (s.1, s.2 + t.2)

private theorem blockJoiner_test {s t : Sym} :
    blockJoiner.test s t = true ↔ s.2 ≠ 0 ∧ t.2 ≠ 0 ∧ s.1 = t.1 := by simp [blockJoiner]

theorem exact_blockJoiner : blockJoiner.Exact where
  fst_ne h := (blockJoiner_test.mp h).1
  snd_ne h := (blockJoiner_test.mp h).2.1
  glue_ne h := by have := (blockJoiner_test.mp h).1; simp only [blockJoiner]; omega
  glue_fst _ := rfl
  single h := by simp [blockJoiner, (blockJoiner_test.mp h).2.2]
  replicate h := by simp only [blockJoiner, List.replicate_add, (blockJoiner_test.mp h).2.2]

private theorem joinCons_blockJoiner (s t : Sym) (m : List Sym) :
    joinCons blockJoiner s (t :: m) =
      if s.2 ≠ 0 ∧ t.2 ≠ 0 ∧ s.1 = t.1 then (s.1, s.2 + t.2) :: m else s :: t :: m := by
  simp [joinCons, blockJoiner]

private theorem power_blockJoiner (s : Sym) : blockJoiner.Power s := by
  obtain ⟨a, k⟩ := s
  intro hk w
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 1 + (k + 1) = k + 1 + 1 := by omega
    rw [List.replicate_succ, List.cons_append, tokens_cons, ih (Nat.succ_ne_zero k)]
    rcases tokens blockJoiner w with _ | ⟨t, m⟩
    · simp [joinCons, blockJoiner, e]
    · by_cases h : t.2 ≠ 0 ∧ a = t.1
      · simp [joinCons_blockJoiner, h.1, h.2, ← Nat.add_assoc, e]
      · have h' : ∀ n, joinCons blockJoiner (a, n) (t :: m) = (a, n) :: t :: m := fun n => by
          rw [joinCons_blockJoiner, ite_eq_right fun h' => h h'.2]
        rw [h', h']
        simp [joinCons_blockJoiner, e]

/-- **Joining equal letters separates blocks.** If letters of two adjacent symbols are equal across
the boundary only when both are letter symbols, then after joining no two adjacent symbols have
equal letters across the boundary. -/
private theorem isChain_joinAll_blockJoiner {G : Grammar} : ∀ {b : List Sym},
    b.IsChain (fun s t => crosses blockJoiner G s t = true → s.2 ≠ 0 ∧ t.2 ≠ 0) →
    (joinAll blockJoiner b).IsChain fun s t => crosses blockJoiner G s t = false
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | s :: t :: b, h => by
    obtain ⟨hst, hb⟩ := List.isChain_cons_cons.mp h
    have ih := isChain_joinAll_blockJoiner hb
    obtain ⟨ℓ, m, hm, hℓ⟩ := exists_joinCons exact_blockJoiner.toProper t (joinAll blockJoiner b)
    rw [joinAll_cons, joinAll_cons, hm, joinCons_cons]
    rw [joinAll_cons, hm] at ih
    split_ifs with hj
    · obtain ⟨-, hl, he⟩ := blockJoiner_test.mp hj
      refine List.isChain_cons.mpr ⟨fun u hu => ?_, (List.isChain_cons.mp ih).2⟩
      rw [crosses, lastL_letter G (exact_blockJoiner.glue_ne hj), exact_blockJoiner.glue_fst hj, he,
        ← lastL_letter G hl]
      exact (List.isChain_cons.mp ih).1 u hu
    · refine List.isChain_cons_cons.mpr ⟨Bool.eq_false_iff.mpr fun hc => hj ?_, ih⟩
      have ht : firstL G (t.1, ℓ) = firstL G t := by
        by_cases h0 : t.2 = 0
        · obtain ⟨x, k⟩ := t
          obtain rfl : k = 0 := h0
          rw [hℓ.mpr rfl]
        · rw [firstL_letter G h0, firstL_letter G fun h' => h0 (hℓ.mp h')]
      obtain ⟨hs, ht'⟩ := hst (by rwa [crosses, ← ht])
      have := (blockJoiner_test.mp hc).2.2
      rw [lastL_letter G hs, ht, firstL_letter G ht'] at this
      exact blockJoiner_test.mpr ⟨hs, fun h' => ht' (hℓ.mp h'), this⟩

/-- **The scheme of the block phase**: join equal letters, take the first and the last block of
every body, and join equal letters again. -/
def blockScheme : Scheme := ⟨blockJoiner, fun _ => true, fun _ => true, blockJoiner⟩

theorem sound_blockScheme : blockScheme.Sound where
  pre := exact_blockJoiner
  join := exact_blockJoiner.toProper
  first _ h := absurd h (by simp [blockScheme])
  last _ h := absurd h (by simp [blockScheme])
  prepare _ _ h := (isChain_joinAll_blockJoiner h.sep.2).imp fun _ _ h h' =>
    absurd (h.symm.trans h') Bool.false_ne_true

/-- **The block phase compresses the blocks of the strings of the rules from `R` on.** -/
theorem eval_blockPhase {R : ℕ} {G : Grammar} (hG : RefsBelow R G) {k : ℕ} (hk : R ≤ k) :
    eval (phase blockScheme R G) k = recode blockJoiner (eval G k) :=
  eval_phase sound_blockScheme hG (fun _ _ s _ => power_blockJoiner s)
    (fun _ _ _ _ _ => power_blockJoiner _) hk

theorem recode_blockJoiner_injective : Function.Injective (recode blockJoiner) :=
  recode_injective (tokens_injective (word := fun s => List.replicate s.2 s.1) (fun _ => rfl)
    fun _ _ => exact_blockJoiner.replicate)

/-- **After block compression, no two adjacent letters are equal.** -/
theorem isChain_recode_blockJoiner (w : List ℕ) : (recode blockJoiner w).IsChain (· ≠ ·) := by
  have h : (tokens blockJoiner w).IsChain fun s t => crosses blockJoiner [] s t = false :=
    isChain_joinAll_blockJoiner (List.Pairwise.isChain
      (List.pairwise_of_forall_mem_list (by simp)))
  have h₀ : ∀ s ∈ tokens blockJoiner w, s.2 ≠ 0 :=
    forall_mem_joinAll (fun _ _ h _ _ => exact_blockJoiner.glue_ne h) (by simp)
  refine (List.isChain_map _).mpr (h.imp_of_mem_imp fun s t hs ht hst he => ?_)
  have := (Nat.pair_eq_pair.mp he).1
  simp [crosses, lastL_letter _ (h₀ s hs), firstL_letter _ (h₀ t ht), blockJoiner, this] at hst

/-! ### Pairs -/

/-- **Joining pairs**: for the partition `isL`, a single left letter `a` and a single right letter
`b` after it become `(a, b + 2)`. So the tokens of a string are `(a, b + 2)` for every left letter
`a` followed by a right letter `b`, and `(a, 1)` for every other letter `a`. -/
def pairJoiner (isL : ℕ → Bool) : Joiner where
  test s t := decide (s.2 = 1) && (decide (t.2 = 1) && (isL s.1 && !isL t.1))
  glue s t := (s.1, t.1 + 2)

private theorem pairJoiner_test {isL : ℕ → Bool} {s t : Sym} : (pairJoiner isL).test s t = true ↔
    s.2 = 1 ∧ t.2 = 1 ∧ isL s.1 = true ∧ isL t.1 = false := by simp [pairJoiner]

private theorem proper_pairJoiner (isL : ℕ → Bool) : (pairJoiner isL).Proper where
  fst_ne h := by simp [(pairJoiner_test.mp h).1]
  snd_ne h := by simp [(pairJoiner_test.mp h).2.1]
  glue_ne _ := Nat.succ_ne_zero _
  glue_fst _ := rfl
  single h := pairJoiner_test.mpr ⟨rfl, rfl, (pairJoiner_test.mp h).2.2⟩

/-- The joiner that joins nothing. -/
def noJoiner : Joiner := ⟨fun _ _ => false, fun s _ => s⟩

private theorem joinAll_noJoiner : ∀ b : List Sym, joinAll noJoiner b = b
  | [] => rfl
  | s :: b => by
    rw [joinAll_cons, joinAll_noJoiner b]
    cases b <;> rfl

/-- **The scheme of the pair phase** for the partition `isL`: take the first symbol of a body when
it is a right letter and its last symbol when it is a left letter, and join pairs. -/
def pairScheme (isL : ℕ → Bool) : Scheme := ⟨noJoiner, fun a => !isL a, isL, pairJoiner isL⟩

theorem sound_pairScheme (isL : ℕ → Bool) : (pairScheme isL).Sound where
  pre := ⟨⟨by simp [pairScheme, noJoiner], by simp [pairScheme, noJoiner],
    by simp [pairScheme, noJoiner], by simp [pairScheme, noJoiner],
    by simp [pairScheme, noJoiner]⟩, by simp [pairScheme, noJoiner]⟩
  join := proper_pairJoiner isL
  first a h c := by simp_all [pairScheme, pairJoiner]
  last a h c := by simp_all [pairScheme, pairJoiner]
  prepare G b h := by
    rw [pairScheme, joinAll_noJoiner]
    refine h.sep.2.imp fun s t h hst => ⟨h hst, ?_⟩
    have := pairJoiner_test.mp hst
    rw [lastL_letter G (h hst).1, firstL_letter G (h hst).2] at this
    simp [this]

/-- **Single letters.** Every letter symbol of `G` is a single letter. -/
def SingleLetters (G : Grammar) : Prop := ∀ b ∈ G, ∀ s ∈ b, s.2 ≤ 1

theorem singleLetters_phase (S : Scheme) (R : ℕ) (G : Grammar) : SingleLetters (phase S R G) := by
  intro b hb s hs
  obtain ⟨b', -, rfl⟩ := List.mem_map.mp hb
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hs
  unfold nameSym
  split_ifs with h <;> simp [h]

/-- **The pair phase compresses the pairs of the strings of the rules from `R` on**, when the letter
symbols of the grammar are single letters. -/
theorem eval_pairPhase (isL : ℕ → Bool) {R : ℕ} {G : Grammar} (hG : RefsBelow R G)
    (h1 : SingleLetters G) {k : ℕ} (hk : R ≤ k) :
    eval (phase (pairScheme isL) R G) k = recode (pairJoiner isL) (eval G k) := by
  refine eval_phase (sound_pairScheme isL) hG (fun b hb s hs h0 w => ?_)
    (fun _ _ h => absurd h Bool.false_ne_true) hk
  obtain ⟨a, ℓ⟩ := s
  obtain rfl : ℓ = 1 := le_antisymm (h1 b hb _ hs) (Nat.pos_of_ne_zero h0)
  rfl

theorem recode_pairJoiner_injective (isL : ℕ → Bool) :
    Function.Injective (recode (pairJoiner isL)) :=
  recode_injective (tokens_injective
    (word := fun s => if s.2 = 1 then [s.1] else [s.1, s.2 - 2]) (fun _ => rfl) fun s t h => by
      obtain ⟨h₁, h₂, -⟩ := pairJoiner_test.mp h
      simp [pairJoiner, h₁, h₂])

/-- **The number of left letters followed by a right letter.** -/
def cntLR (isL : ℕ → Bool) : List ℕ → ℕ
  | a :: b :: w => (if isL a && !isL b then 1 else 0) + cntLR isL (b :: w)
  | _ => 0

theorem length_recode_pairJoiner (isL : ℕ → Bool) : ∀ w : List ℕ,
    (recode (pairJoiner isL) w).length + cntLR isL w = w.length
  | [] => rfl
  | [a] => rfl
  | a :: b :: w => by
    have ih := length_recode_pairJoiner isL (b :: w)
    -- A right letter `b` starts no pair, so its token is `(b, 1)`.
    obtain ⟨ℓ, m, hm, hb⟩ : ∃ ℓ m, tokens (pairJoiner isL) (b :: w) = (b, ℓ) :: m ∧
        (isL b = false → ℓ = 1) := by
      rw [tokens_cons]
      rcases tokens (pairJoiner isL) w with _ | ⟨t, m⟩
      · exact ⟨1, [], rfl, fun _ => rfl⟩
      · rw [joinCons_cons]
        split_ifs with h
        · exact ⟨_, _, rfl, fun h' => absurd h' (by simp [(pairJoiner_test.mp h).2.2.1])⟩
        · exact ⟨1, _, rfl, fun _ => rfl⟩
    rw [recode, List.length_map, hm] at ih
    rw [recode, List.length_map, tokens_cons, hm, joinCons_cons, cntLR]
    by_cases h : isL a = true ∧ isL b = false
    · rw [ite_eq_left (pairJoiner_test.mpr ⟨rfl, hb h.2, h⟩)]
      simp only [h.1, h.2, Bool.not_false, Bool.and_self, ↓reduceIte, List.length_cons] at ih ⊢
      omega
    · rw [ite_eq_right fun h' => h (pairJoiner_test.mp h').2.2, ite_eq_right (by simpa using h)]
      simp only [List.length_cons] at ih ⊢
      omega

/-! ### Partitions by binary digits -/

/-- The partition putting the letters whose binary digit `j` is `o` on the left. -/
def bitPart (j : ℕ) (o : Bool) (a : ℕ) : Bool := a.testBit j == o

/-- **Averaging over the partitions by binary digits.** If no two adjacent letters of `w` are
equal and its letters are below `2 ^ B`, the `2 B` partitions by one binary digit together count
at least `|w| - 1` left letters followed by a right letter. -/
theorem length_le_sum_cntLR (B : ℕ) : ∀ w : List ℕ, (∀ a ∈ w, a < 2 ^ B) →
    w.IsChain (· ≠ ·) →
    w.length ≤ 1 + ∑ j ∈ Finset.range B, (cntLR (bitPart j true) w + cntLR (bitPart j false) w)
  | [], _, _ => by simp
  | [a], _, _ => by simp
  | a :: b :: w, hw, hc => by
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.mp hc
    have ih := length_le_sum_cntLR B (b :: w) (fun x hx => hw x (by simp [hx])) hc'
    simp only [cntLR] at ih ⊢
    rw [Finset.sum_congr rfl fun j _ => show
      ((if bitPart j true a && !bitPart j true b then 1 else 0) + cntLR (bitPart j true) (b :: w) +
        ((if bitPart j false a && !bitPart j false b then 1 else 0) +
          cntLR (bitPart j false) (b :: w))) =
        ((if bitPart j true a && !bitPart j true b then 1 else 0) +
          (if bitPart j false a && !bitPart j false b then 1 else 0)) +
        (cntLR (bitPart j true) (b :: w) + cntLR (bitPart j false) (b :: w)) by ring,
      Finset.sum_add_distrib]
    -- Some binary digit below `B` tells `a` and `b` apart.
    obtain ⟨j, hj⟩ : ∃ j, a.testBit j ≠ b.testBit j := by
      by_contra hcon
      exact hab (Nat.eq_of_testBit_eq fun j => by
        by_contra hne
        exact hcon ⟨j, hne⟩)
    have hjB : j < B := by
      by_contra hjB'
      have hjB : B ≤ j := Nat.le_of_not_lt hjB'
      have h₁ : a.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hw a (by simp)) (Nat.pow_le_pow_right
          (by norm_num) hjB))
      have h₂ : b.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hw b (by simp)) (Nat.pow_le_pow_right
          (by norm_num) hjB))
      exact hj (h₁.trans h₂.symm)
    have hone : 1 ≤ ∑ j ∈ Finset.range B,
        ((if bitPart j true a && !bitPart j true b then 1 else 0) +
          (if bitPart j false a && !bitPart j false b then 1 else 0)) := by
      calc 1 ≤ (if bitPart j true a && !bitPart j true b then 1 else 0) +
            (if bitPart j false a && !bitPart j false b then 1 else 0) := by
            cases ha : a.testBit j <;> cases hb : b.testBit j <;> simp_all [bitPart]
        _ ≤ _ := Finset.single_le_sum (f := fun j => ((if bitPart j true a && !bitPart j true b
            then 1 else 0) + (if bitPart j false a && !bitPart j false b then 1 else 0)))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hjB)
    simp only [List.length_cons] at ih ⊢
    omega

end Cslib.Complexity.StraightLine.Recompression
