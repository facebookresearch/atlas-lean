/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A round of recompression
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Rename
public import CSLibExt.Computability.Complexity.StraightLine.Weigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A round of recompression

A round compresses the blocks of a grammar and renames its letters, then compresses pairs for the
partition by one binary digit that leaves the two root strings shortest, and renames again. It keeps
the equality of the strings of the two roots `R` and `R + 1`, and shrinks their total length `n` to
at most `n - (n - 2) / (2 B)` for the number `B` of binary digits of the letters.
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-- The partitions by one of the first `B` binary digits: `(j, o)` puts the letters whose digit `j`
is `o` on the left. -/
def parts (B : ℕ) : List (ℕ × Bool) := (List.range B).flatMap fun j => [(j, true), (j, false)]

/-- The total length of the strings of the roots `R` and `R + 1`. -/
def rootLen (R : ℕ) (G : Grammar) : ℕ := (lens G).getD R 0 + (lens G).getD (R + 1) 0

/-- The entry of `cs` with the least value of `f`, the first one on ties; `b` when `cs` is
empty or no entry beats it. -/
def argminBy {α : Type} (f : α → ℕ) (cs : List α) (b : α) : α :=
  cs.foldl (fun best c => if f c < f best then c else best) b

private theorem argminBy_le {α : Type} (f : α → ℕ) : ∀ (cs : List α) (b : α),
    f (argminBy f cs b) ≤ f b ∧ ∀ c ∈ cs, f (argminBy f cs b) ≤ f c
  | [], b => ⟨le_rfl, by simp⟩
  | c :: cs, b => by
    obtain ⟨h₁, h₂⟩ := argminBy_le f cs (if f c < f b then c else b)
    have h₃ : f (if f c < f b then c else b) ≤ f b ∧ f (if f c < f b then c else b) ≤ f c := by
      split_ifs <;> omega
    exact ⟨h₁.trans h₃.1, List.forall_mem_cons.mpr ⟨h₁.trans h₃.2, h₂⟩⟩

/-- **The best partition** for the pair phase on `G`: the partition by one binary digit of the
letters that leaves the strings of the roots `R` and `R + 1` shortest in total. -/
def bestPart (R : ℕ) (G : Grammar) : ℕ × Bool :=
  argminBy (fun c => rootLen R (phase (pairScheme (bitPart c.1 c.2)) R G))
    (parts (letterList G).length.size) (0, true)

/-- **The first half of a round**: the block phase, and renaming. -/
def blockHalf (R : ℕ) (G : Grammar) : Grammar := rename (phase blockScheme R G)

/-- **The second half of a round**: the pair phase for the best partition, and renaming. -/
def pairHalf (R : ℕ) (G : Grammar) : Grammar :=
  rename (phase (pairScheme (bitPart (bestPart R G).1 (bestPart R G).2)) R G)

/-- **A round of recompression.** -/
def round (R : ℕ) (G : Grammar) : Grammar := pairHalf R (blockHalf R G)

/-! ### References and letters -/

private theorem refsBelow_rename {R : ℕ} {G : Grammar} (hG : RefsBelow R G) :
    RefsBelow R (rename G) := fun k hk s hs h0 =>
  hG k (by rwa [length_rename] at hk) s (refs_rename hs h0) h0

theorem refsBelow_blockHalf {R : ℕ} {G : Grammar} (hG : RefsBelow R G) :
    RefsBelow R (blockHalf R G) := refsBelow_rename (refsBelow_phase sound_blockScheme hG)

private theorem singleLetters_blockHalf (R : ℕ) (G : Grammar) : SingleLetters (blockHalf R G) :=
  singleLetters_rename (singleLetters_phase _ R G)

theorem refsBelow_round {R : ℕ} {G : Grammar} (hG : RefsBelow R G) : RefsBelow R (round R G) :=
  refsBelow_rename (refsBelow_phase (sound_pairScheme _) (refsBelow_blockHalf hG))

theorem length_round (R : ℕ) (G : Grammar) : (round R G).length = G.length := by
  rw [round, pairHalf, length_rename, length_phase, blockHalf, length_rename, length_phase]

/-! ### The strings of the roots -/

/-- **A round keeps the strings of the roots up to an injective recoding.** For the roots `R` and
`R + 1`, the strings after a round are equal exactly when they were equal before. -/
theorem round_eq_iff {R : ℕ} {G : Grammar} (hG : RefsBelow R G) :
    eval (round R G) R = eval (round R G) (R + 1) ↔ eval G R = eval G (R + 1) := by
  have hG' := refsBelow_blockHalf hG
  have h1 := singleLetters_blockHalf R G
  rw [round, pairHalf, eval_rename_inj, eval_pairPhase _ hG' h1 le_rfl,
    eval_pairPhase _ hG' h1 (Nat.le_add_right R 1), (recode_pairJoiner_injective _).eq_iff,
    blockHalf, eval_rename_inj, eval_blockPhase hG le_rfl,
    eval_blockPhase hG (Nat.le_add_right R 1), recode_blockJoiner_injective.eq_iff]

theorem rootLen_eq (R : ℕ) (G : Grammar) :
    rootLen R G = (eval G R).length + (eval G (R + 1)).length := by
  rw [rootLen, getD_lens, getD_lens]

private theorem rootLen_rename (R : ℕ) (G : Grammar) : rootLen R (rename G) = rootLen R G := by
  simp only [rootLen_eq, eval_rename, List.length_map]

/-- The strings of the roots after the block phase and renaming: they are no longer than before, no
two adjacent letters are equal, and the letters have few binary digits. -/
private theorem eval_blockHalf {R r : ℕ} {G : Grammar} (hG : RefsBelow R G) (hr : R ≤ r) :
    (eval (blockHalf R G) r).length ≤ (eval G r).length ∧
      (eval (blockHalf R G) r).IsChain (· ≠ ·) ∧
      ∀ a ∈ eval (blockHalf R G) r, a < 2 ^ (letterList (blockHalf R G)).length.size := by
  have h := eval_blockPhase hG hr
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rw [blockHalf, eval_rename, h, List.length_map, recode, List.length_map]
    exact (length_joinAll_le _ _).trans_eq (List.length_map _)
  · rw [blockHalf, eval_rename, h]
    refine (List.isChain_map _).mpr
      ((isChain_recode_blockJoiner _).imp_of_mem_imp fun a b ha _ hab heq => hab ?_)
    exact (List.idxOf_inj (mem_letterList (by rwa [h]))).mp heq
  · rw [blockHalf, length_letterList_rename]
    exact (lt_of_mem_eval_rename ha).trans (Nat.lt_size_self _)

private theorem length_mul_add_sum_le {α : Type} (f : α → ℕ) {x n : ℕ} : ∀ {cs : List α},
    (∀ c ∈ cs, x + f c ≤ n) → cs.length * x + (cs.map f).sum ≤ cs.length * n
  | [], _ => by simp
  | c :: cs, h => by
    obtain ⟨h₁, h₂⟩ := List.forall_mem_cons.mp h
    have ih := length_mul_add_sum_le f h₂
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem length_parts (B : ℕ) : (parts B).length = 2 * B := by
  simp [parts, List.length_flatMap, Nat.mul_comm]

private theorem sum_map_parts (f : ℕ × Bool → ℕ) (B : ℕ) :
    ((parts B).map f).sum = ∑ j ∈ Finset.range B, (f (j, true) + f (j, false)) := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [parts, List.range_succ, List.flatMap_append, List.map_append, List.sum_append, ← parts, ih,
      Finset.sum_range_succ]
    simp

/-- **A round shrinks the roots.** If `B ≥ 1` bounds the number of binary digits of the letter
count after the block phase, the total length `n` of the root strings becomes `n'` with
`2 B (n' - 2) ≤ (2 B - 1) (n - 2)`. -/
theorem round_rootLen {R : ℕ} {G : Grammar} (hG : RefsBelow R G) {B : ℕ} (hB : 1 ≤ B)
    (hBL : (letterList (blockHalf R G)).length.size ≤ B) :
    2 * B * (rootLen R (round R G) - 2) ≤ (2 * B - 1) * (rootLen R G - 2) := by
  obtain ⟨u₁, u₂, u₃⟩ := eval_blockHalf hG (le_refl R)
  obtain ⟨v₁, v₂, v₃⟩ := eval_blockHalf hG (Nat.le_add_right R 1)
  set G₁ := blockHalf R G with hG₁
  set b := (letterList G₁).length.size
  -- The pairs in the root strings, for each partition.
  let cnt : ℕ × Bool → ℕ := fun c =>
    cntLR (bitPart c.1 c.2) (eval G₁ R) + cntLR (bitPart c.1 c.2) (eval G₁ (R + 1))
  have hcnt : ∀ c : ℕ × Bool, rootLen R (phase (pairScheme (bitPart c.1 c.2)) R G₁) + cnt c =
      rootLen R G₁ := fun c => by
    have hG' : RefsBelow R G₁ := refsBelow_blockHalf hG
    have h1 : SingleLetters G₁ := singleLetters_blockHalf R G
    have h₁ := length_recode_pairJoiner (bitPart c.1 c.2) (eval G₁ R)
    have h₂ := length_recode_pairJoiner (bitPart c.1 c.2) (eval G₁ (R + 1))
    rw [rootLen_eq, rootLen_eq, eval_pairPhase _ hG' h1 le_rfl,
      eval_pairPhase _ hG' h1 (Nat.le_add_right R 1)]
    simp only [cnt]
    omega
  -- The best partition leaves the least length.
  have hx : ∀ c ∈ parts b, rootLen R (round R G) + cnt c ≤ rootLen R G₁ := fun c hc => by
    have := (argminBy_le (fun c => rootLen R (phase (pairScheme (bitPart c.1 c.2)) R G₁)) (parts b)
      (0, true)).2 c hc
    rw [← hcnt c, round, pairHalf, rootLen_rename]
    exact Nat.add_le_add_right this _
  have hsum := length_mul_add_sum_le cnt hx
  rw [length_parts, sum_map_parts] at hsum
  have havg : rootLen R G₁ ≤ 2 + ∑ j ∈ Finset.range b, (cnt (j, true) + cnt (j, false)) := by
    have h₁ := length_le_sum_cntLR b _ u₃ u₂
    have h₂ := length_le_sum_cntLR b _ v₃ v₂
    have e : ∑ j ∈ Finset.range b, (cnt (j, true) + cnt (j, false)) =
        ∑ j ∈ Finset.range b, (cntLR (bitPart j true) (eval G₁ R) +
          cntLR (bitPart j false) (eval G₁ R)) +
        ∑ j ∈ Finset.range b, (cntLR (bitPart j true) (eval G₁ (R + 1)) +
          cntLR (bitPart j false) (eval G₁ (R + 1))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [cnt]; omega
    rw [rootLen_eq, e]
    omega
  have hle : rootLen R (round R G) ≤ rootLen R G₁ := by
    rw [round, pairHalf, rootLen_rename, ← hcnt (bestPart R G₁)]
    exact Nat.le_add_right _ _
  have hle' : rootLen R G₁ ≤ rootLen R G := by
    rw [rootLen_eq, rootLen_eq]
    exact Nat.add_le_add u₁ v₁
  -- Arithmetic.
  generalize rootLen R (round R G) = x at hsum hle ⊢
  generalize rootLen R G₁ = y at hsum havg hle hle'
  generalize rootLen R G = n at hle' ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hBL
  rcases Nat.lt_or_ge x 2 with h | h
  · simp [Nat.sub_eq_zero_of_le h.le]
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (h.trans hle)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ((h.trans hle).trans hle')
  obtain ⟨c, hc⟩ : ∃ c, 2 * (b + d) = c + 1 := ⟨2 * (b + d) - 1, by omega⟩
  have h₁ : d * x ≤ d * y := Nat.mul_le_mul_left _ (by omega)
  have h₂ : c * y ≤ c * n := Nat.mul_le_mul_left _ (by omega)
  have h₃ : (c + 1) * x + y ≤ (c + 1) * y := by
    rw [← hc]
    nlinarith
  rw [hc, Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
  nlinarith

end Cslib.Complexity.StraightLine.Recompression
