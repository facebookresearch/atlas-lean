/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.PositionalColoredCompositions
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Infix

/-!
# Even colored compositions and ternary strings

The number of even colored compositions of `k` equals the number of ternary strings of length
`k` that avoid `01` and `12`, begin with a letter other than `2`, and end with a letter other
than `0`, with the empty string included at `k = 0`.
-/

namespace MetaMathlibExt

open PositionalColoredCompositions

namespace even_eq_ternaryStrings_avoiding

/-- Two consecutive letters in a ternary word are allowed unless they form `01` or `12`. -/
private def step (a b : Fin 3) : Prop :=
  ¬ (a = 0 ∧ b = 1) ∧ ¬ (a = 1 ∧ b = 2)

private instance stepDecidable (a b : Fin 3) : Decidable (step a b) := by
  unfold step
  infer_instance

/-- Valid suffixes of length `n` after a given preceding letter. -/
private def Words (n : ℕ) (a : Fin 3) :=
  {w : List (Fin 3) // w.length = n ∧ ¬ [0, 1] <:+: a :: w ∧ ¬ [1, 2] <:+: a :: w ∧
    (a :: w).getLast? ≠ some 0}

private theorem cons_valid (a b : Fin 3) (w : List (Fin 3)) :
    (¬ [0, 1] <:+: a :: b :: w ∧ ¬ [1, 2] <:+: a :: b :: w ∧
      (a :: b :: w).getLast? ≠ some 0) ↔
    (¬ [0, 1] <:+: b :: w ∧ ¬ [1, 2] <:+: b :: w ∧ (b :: w).getLast? ≠ some 0) ∧
      step a b := by
  rw [List.infix_cons_iff (a := a), List.infix_cons_iff (l₁ := [1, 2]) (a := a),
    List.getLast?_cons_cons]
  simp only [List.cons_prefix_cons, List.nil_prefix, and_true, not_or, eq_comm (a := a),
    eq_comm (a := b), step]
  tauto

private theorem words_finite (n : ℕ) (a : Fin 3) : Finite (Words n a) := by
  apply Finite.of_injective
    (fun w : Words n a => fun i : Fin n => w.val.get (i.cast w.property.1.symm))
  intro v w h
  apply Subtype.ext
  apply List.ext_get (v.property.1.trans w.property.1.symm)
  intro i hi _
  exact congrFun h ⟨i, v.property.1 ▸ hi⟩

/-- Split a nonempty suffix into its first letter and the suffix that follows it. -/
private def wordsSuccEquiv (n : ℕ) (a : Fin 3) :
    Words (n + 1) a ≃ Σ b : Fin 3, {_w : Words n b // step a b} where
  toFun
    | ⟨[], hl, _⟩ => by simp at hl
    | ⟨b :: w, hl, hw⟩ =>
      let h := (cons_valid a b w).mp hw
      ⟨b, ⟨⟨w, Nat.succ.inj hl, h.1⟩, h.2⟩⟩
  invFun
    | ⟨b, ⟨⟨w, hl, hw⟩, hab⟩⟩ =>
      ⟨b :: w, congrArg Nat.succ hl, (cons_valid a b w).mpr ⟨hw, hab⟩⟩
  left_inv := by
    rintro ⟨_ | ⟨b, w⟩, hl, hw⟩
    · simp at hl
    · rfl
  right_inv := by rintro ⟨b, ⟨w, hl, hw⟩, hab⟩; rfl

private theorem words_zero (a : Fin 3) :
    Nat.card (Words 0 a) = if a = 0 then 0 else 1 := by
  split_ifs with ha
  · subst a
    have : IsEmpty (Words 0 0) := ⟨fun w => by
      have hw := w.property.2.2.2
      rw [List.length_eq_zero_iff.mp w.property.1] at hw
      exact hw rfl⟩
    simp
  · apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨[], ?_⟩, fun w => Subtype.ext (List.length_eq_zero_iff.mp w.property.1)⟩
    simp [List.infix_cons_iff, List.cons_prefix_cons, ha]

private theorem words_succ (n : ℕ) (a : Fin 3) :
    Nat.card (Words (n + 1) a) =
      ∑ b : Fin 3, if step a b then Nat.card (Words n b) else 0 := by
  classical
  let (b : Fin 3) : Finite (Words n b) := words_finite n b
  rw [Nat.card_congr (wordsSuccEquiv n a), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : step a b
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => h)]
    simp [h]
  · have : IsEmpty {_w : Words n b // step a b} := ⟨fun w => h w.property⟩
    simp [h]

/-- The suffix counts after letters `1`, `0`, and `2` satisfy the same recurrences as
the even weight, the odd weight, and the even weight plus the tail weight, respectively. -/
private theorem words_card_eq (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Words n 1) = total (weight false) n ∧
    Nat.card (Words n 0) = total (weight true) n ∧
    Nat.card (Words n 2) = total (weight false) n + total tailWeight n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [words_succ 0, Fin.sum_univ_three, step, words_zero, total_one, weight, tailWeight]
  | succ n hn ih =>
    obtain ⟨he, ho, ht⟩ := ih
    obtain ⟨re, ro, rt⟩ := composition_succ hn
    simp [words_succ n, Fin.sum_univ_three, step, he, ho, ht, re, ro, rt]
    omega

end even_eq_ternaryStrings_avoiding

open even_eq_ternaryStrings_avoiding in
/-- **Even colored compositions and ternary strings.** For every $k \ge 0$, the number
$e(k) = c_{2,0}(k)$ of even colored compositions of $k$, in which only the parts at even
positions are colored, equals the number of strings of length $k$ over the alphabet
$\{0, 1, 2\}$ that contain neither $01$ nor $12$ as two consecutive letters, do not begin with
$2$ and do not end with $0$.

At $k = 0$ both sides equal $1$, the empty string being counted.

Source: Andrew Li and Hua Wang, *Combinatorics of Positional Colored Compositions*, INTEGERS 26
(2026), Article A49, Theorem 3 (`integers-2026-A49-thm-3`). -/
public theorem even_eq_ternaryStrings_avoiding (k : ℕ) :
    positionalColoredCompositionCount 2 0 k =
      {w : List (Fin 3) | w.length = k ∧ ¬ [0, 1] <:+: w ∧ ¬ [1, 2] <:+: w ∧
        w.head? ≠ some 2 ∧ w.getLast? ≠ some 0}.ncard := by
  -- A preceding 1 rules out an initial 2 by the forbidden transition 12.
  have hWords : {w : List (Fin 3) | w.length = k ∧ ¬ [0, 1] <:+: w ∧
      ¬ [1, 2] <:+: w ∧ w.head? ≠ some 2 ∧ w.getLast? ≠ some 0}.ncard =
        Nat.card (Words k 1) := by
    rw [Set.ncard_ofPred]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro w
    cases w with
    | nil => simp [List.infix_cons_iff, List.cons_prefix_cons]
    | cons a w =>
      simp only [cons_valid, List.head?_cons, ne_eq, Option.some.injEq, step]
      simp
      tauto
  rw [hWords]
  cases k with
  | zero => simp [positionalColoredCompositionCount_zero, words_zero]
  | succ n =>
    rw [(words_card_eq (n + 1) (by omega)).1]
    apply Finset.sum_congr rfl
    intro c _
    simpa using (weight_eq_mapIdx c.blocks 1).symm

end MetaMathlibExt
