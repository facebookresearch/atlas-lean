/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

/-- Expand each part `a` into `X` followed by `(a - X) / m` copies of `m`.
The forward map uses `(X, m) = (1, k)` and the backward map uses `(k, 1)`. -/
private def expandBlocks (X m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => X :: (List.replicate ((a - X) / m) m ++ expandBlocks X m as)

/-- Parse a sequence by cutting before every occurrence of `X`, accumulating
the other elements into the current open part. -/
private def parseAux (X cur : ℕ) : List ℕ → List ℕ
  | [] => [cur]
  | y :: ys => if y = X then cur :: parseAux X y ys else parseAux X (cur + y) ys

/-- Parse a nonempty sequence with `parseAux`, and `[]` to `[]`. -/
private def parseBefore (X : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => parseAux X x xs

/-- Expand the parts of `l`, replace the initial `X` by `m` if present, then cut before `m`. -/
private def reblock (X m : ℕ) (l : List ℕ) : List ℕ :=
  parseBefore m ((expandBlocks X m l).set 0 m)

/-- Every letter `y` in the expansion of `l` is either `X` or `m`. -/
private theorem mem_expandBlocks (X m : ℕ) (l : List ℕ) (y : ℕ) (hy : y ∈ expandBlocks X m l) :
    y = X ∨ y = m := by
  induction l with
  | nil => simp [expandBlocks] at hy
  | cons a as ih =>
    rw [expandBlocks, List.mem_cons, List.mem_append, List.mem_replicate] at hy
    rcases hy with h | ⟨_, h⟩ | h
    · exact Or.inl h
    · exact Or.inr h
    · exact ih h

/-- Cutting before `X` preserves the sum of the open part `cur` and the remaining word `s`. -/
private theorem sum_parseAux (X cur : ℕ) (s : List ℕ) :
    (parseAux X cur s).sum = cur + s.sum := by
  induction s generalizing cur with
  | nil => simp [parseAux]
  | cons y ys ih =>
    rw [parseAux]
    by_cases hy : y = X
    · rw [ite_eq_left hy, List.sum_cons, ih, List.sum_cons]
    · rw [ite_eq_right hy, ih, List.sum_cons, Nat.add_assoc]

/-- Consuming a run of `t` copies of a letter `m ≠ X` adds `t * m` to the open part of a
cut-before-`X` parse. -/
private theorem parseAux_replicate_append (X m : ℕ) (hm : m ≠ X) (cur t : ℕ) (s : List ℕ) :
    parseAux X cur (List.replicate t m ++ s) = parseAux X (cur + t * m) s := by
  induction t generalizing cur with
  | zero => simp
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, parseAux, ite_eq_right hm]
    rw [ih]
    have h : (cur + m) + t * m = cur + (t + 1) * m := by ring
    rw [h]

/-- For `m ≠ X`, parsing at `X` inverts expansion on lists `l` whose parts are at least
`X` and congruent to `X` modulo `m`. -/
private theorem parseBefore_expand (X m : ℕ) (hm : m ≠ X) (l : List ℕ)
    (hl : ∀ a ∈ l, X ≤ a ∧ a % m = X % m) : parseBefore X (expandBlocks X m l) = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨⟨ha, hmod⟩, has⟩ := List.forall_mem_cons.mp hl
    have hdvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hmod)
    rw [expandBlocks, parseBefore, parseAux_replicate_append X m hm, Nat.div_mul_cancel hdvd,
      Nat.add_sub_of_le ha]
    have htail := ih has
    cases as with
    | nil => rfl
    | cons b bs =>
      rw [expandBlocks, parseAux, ite_eq_left rfl]
      exact congrArg (a :: ·) htail

/-- For `m > 0` and a word `s` over `{X, m}`, parsing with an open part `X + t * m`
produces parts at least `X` and congruent to `X` modulo `m`. Expanding them recovers
`X`, the `t` copies of `m` already consumed, and `s`. -/
private theorem parseAux_spec (X m : ℕ) (hm : 0 < m) (t : ℕ) (s : List ℕ)
    (hs : ∀ y ∈ s, y = X ∨ y = m) :
    (∀ p ∈ parseAux X (X + t * m) s, X ≤ p ∧ p % m = X % m) ∧
      expandBlocks X m (parseAux X (X + t * m) s) = X :: (List.replicate t m ++ s) := by
  have hpart (q : ℕ) : X ≤ X + q * m ∧ (X + q * m) % m = X % m :=
    ⟨Nat.le_add_right _ _, Nat.add_mul_mod_self_right _ _ _⟩
  induction s generalizing t with
  | nil =>
    rw [parseAux, expandBlocks, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hm, expandBlocks]
    exact ⟨by simp, rfl⟩
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.forall_mem_cons.mp hs
    rw [parseAux]
    by_cases h : y = X
    · rw [ite_eq_left h, h]
      have htail := ih 0 hys
      simp only [Nat.zero_mul, Nat.add_zero, List.replicate_zero, List.nil_append] at htail
      rw [List.forall_mem_cons, expandBlocks, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hm,
        htail.2]
      exact ⟨⟨hpart t, htail.1⟩, rfl⟩
    · rw [ite_eq_right h, hy.resolve_left h, Nat.add_assoc, ← Nat.succ_mul]
      simpa only [List.replicate_succ', List.append_assoc, List.singleton_append] using
        ih (t + 1) hys

/-- For `X > 0`, reblocking `l` gives parts at least `m` and congruent to `m` modulo `X`.
Expanding with the letters exchanged recovers the expansion of `l` with its first letter
set to `m` if present. -/
private theorem reblock_spec (X m : ℕ) (hX : 0 < X) (l : List ℕ) :
    (∀ p ∈ reblock X m l, m ≤ p ∧ p % X = m % X) ∧
      expandBlocks m X (reblock X m l) = (expandBlocks X m l).set 0 m := by
  cases l with
  | nil => exact ⟨by simp [reblock, expandBlocks, parseBefore], rfl⟩
  | cons a as =>
    have h := parseAux_spec m X hX 0 (expandBlocks X m (a :: as)).tail
      (fun y hy => (mem_expandBlocks X m _ y (List.mem_of_mem_tail hy)).symm)
    rw [Nat.zero_mul, Nat.add_zero] at h
    exact h

/-- For `X > 0` and `m ≠ X`, swapping the letters and reblocking again recovers `l`
if every part is at least `X` and congruent to `X` modulo `m`. -/
private theorem reblock_reblock (X m : ℕ) (hX : 0 < X) (hm : m ≠ X) (l : List ℕ)
    (hl : ∀ a ∈ l, X ≤ a ∧ a % m = X % m) : reblock m X (reblock X m l) = l := by
  have h : ((expandBlocks X m l).set 0 m).set 0 X = expandBlocks X m l := by cases l <;> rfl
  rw [reblock, (reblock_spec X m hX l).2, h, parseBefore_expand X m hm l hl]

/-- For `m ≠ X` and a nonempty `l` with parts at least `X` and congruent to `X` modulo `m`,
reblocking changes the sum only by replacing the initial `X` with `m`. -/
private theorem sum_reblock (X m : ℕ) (hm : m ≠ X) (l : List ℕ) (hne : l ≠ [])
    (hl : ∀ a ∈ l, X ≤ a ∧ a % m = X % m) : (reblock X m l).sum + X = l.sum + m := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h := congrArg List.sum (parseBefore_expand X m hm (a :: as) hl)
  rw [expandBlocks, parseBefore, sum_parseAux] at h
  rw [reblock, expandBlocks, List.set_cons_zero, parseBefore, sum_parseAux, ← h]
  omega

/--
**Munagi's theorem on restricted compositions.** For positive integers $n$ and $k$, the number
of compositions of $n$ all of whose parts are congruent to $1$ modulo $k$ equals the number of
compositions of $n + k - 1$ all of whose parts are at least $k$.

Proves `Wanted` entry `munagi_restricted_compositions`.

Source: Jia Huang, "Even and Odd Compositions with Restricted Parts", Journal of Integer Sequences
27 (2024), Article 24.6.5, Theorem `thm:comp2` (Munagi), lines 160-162,
<https://cs.uwaterloo.ca/journals/JIS/VOL27/Huang/huang9.tex>.
-/
theorem munagi_restricted_compositions
    (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    Fintype.card {c : Composition n // ∀ a ∈ c.blocks, a % k = 1 % k} =
      Fintype.card {c : Composition (n + k - 1) // ∀ a ∈ c.blocks, k ≤ a} := by
  by_cases hk1 : k = 1
  · subst hk1
    have hnn : n + 1 - 1 = n := by omega
    rw [hnn]
    exact Fintype.card_congr
      ((Equiv.subtypeUnivEquiv (fun c _ _ => by omega)).trans
        (Equiv.subtypeUnivEquiv (fun c a ha => c.blocks_pos ha)).symm)
  · have hA (c : {c : Composition n // ∀ a ∈ c.blocks, a % k = 1 % k}) :
        ∀ a ∈ c.val.blocks, 1 ≤ a ∧ a % k = 1 % k :=
      fun a ha => ⟨c.val.one_le_blocks ha, c.2 a ha⟩
    have hB (c : {c : Composition (n + k - 1) // ∀ a ∈ c.blocks, k ≤ a}) :
        ∀ a ∈ c.val.blocks, k ≤ a ∧ a % 1 = k % 1 :=
      fun a ha => ⟨c.2 a ha, (Nat.mod_one a).trans (Nat.mod_one k).symm⟩
    refine Fintype.card_congr
      { toFun := fun c => by
          have hp := (reblock_spec 1 k Nat.one_pos c.val.blocks).1
          refine ⟨⟨reblock 1 k c.val.blocks, fun {p} h => hk.trans_le (hp p h).1, ?_⟩,
            fun p h => (hp p h).1⟩
          have hs := sum_reblock 1 k hk1 c.val.blocks (mt c.val.blocks_eq_nil.mp hn.ne') (hA c)
          rw [c.val.blocks_sum] at hs
          omega
        invFun := fun c => by
          have hp := (reblock_spec k 1 hk c.val.blocks).1
          refine ⟨⟨reblock k 1 c.val.blocks, fun {p} h => (hp p h).1, ?_⟩,
            fun p h => (hp p h).2⟩
          have hs := sum_reblock k 1 (Ne.symm hk1) c.val.blocks
            (mt c.val.blocks_eq_nil.mp (by omega)) (hB c)
          rw [c.val.blocks_sum] at hs
          omega
        left_inv := ?_, right_inv := ?_ }
    · intro c
      exact Subtype.ext (Composition.ext (reblock_reblock 1 k Nat.one_pos hk1 _ (hA c)))
    · intro c
      exact Subtype.ext (Composition.ext (reblock_reblock k 1 hk (Ne.symm hk1) _ (hB c)))

end MetaMathlibExt
