/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Reduced words and directions in a free group of finite rank

Letters and words of the free group `FreeRank n`, the splitting of two reduced words along the part
that cancels in their product, and the direction from one element to another in the Cayley tree.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ}

/-- The free group of rank `n`, on the generators `Fin n`. -/
abbrev FreeRank (n : ℕ) : Type := FreeGroup (Fin n)

/-- A letter: a generator `i` with a sign, where `(i, true)` stands for the generator and
`(i, false)` for its inverse. -/
abbrev Letter (n : ℕ) : Type := Fin n × Bool

/-- A word in the letters; it need not be reduced. -/
abbrev Word (n : ℕ) : Type := List (Letter n)

/-- The inverse letter: the same generator with the opposite sign. -/
def invLetter (a : Letter n) : Letter n := (a.1, !a.2)

/-! ### Reduced words of products and images -/

/-- Two reduced words `x` and `y` have splittings `x = a ++ b` and `y = invRev b ++ c` for which
`a ++ c` is reduced. -/
private lemma exists_tripod_words (x y : Word n) (hx : IsReduced x) (hy : IsReduced y) :
    ∃ a b c : Word n, x = a ++ b ∧ y = invRev b ++ c ∧ IsReduced (a ++ c) := by
  induction y generalizing x with
  | nil => exact ⟨x, [], [], by simp, rfl, by simpa⟩
  | cons d y ih =>
    induction x using List.reverseRecOn with
    | nil => exact ⟨[], [], d :: y, rfl, rfl, hy⟩
    | append_singleton t u _ =>
      by_cases h : u.1 = d.1 → u.2 = d.2
      · have h₂ : IsReduced (u :: d :: y) := isReduced_cons_cons.mpr ⟨h, hy⟩
        exact ⟨t ++ [u], [], d :: y, by simp, rfl,
          hx.append_overlap (L₃ := d :: y) h₂ (by simp)⟩
      · push Not at h
        have he : invRev [u] = [d] := by
          obtain ⟨u, b⟩ := u
          obtain ⟨d, e⟩ := d
          simp only at h
          cases b <;> cases e <;> simp_all [invRev]
        obtain ⟨a, b, c, h₁, h₂, h₃⟩ := ih t (hx.infix ⟨[], [u], rfl⟩)
          (hy.infix ⟨[d], [], by simp⟩)
        exact ⟨a, b ++ [u], c, by simp [h₁], by simp [invRev_append, he, h₂], h₃⟩

/-- For any `x` and `y` there are words `a`, `b`, `c` such that the reduced words of `x`, `y` and
`x * y` are `a ++ b`, `invRev b ++ c` and `a ++ c`. -/
lemma exists_tripod (x y : FreeRank n) :
    ∃ a b c : Word n, x.toWord = a ++ b ∧ y.toWord = invRev b ++ c ∧ (x * y).toWord = a ++ c := by
  obtain ⟨a, b, c, h₁, h₂, h₃⟩ :=
    exists_tripod_words x.toWord y.toWord isReduced_toWord isReduced_toWord
  refine ⟨a, b, c, h₁, h₂, ?_⟩
  have he : x * y = FreeGroup.mk (a ++ c) := by
    calc
      x * y = FreeGroup.mk x.toWord * FreeGroup.mk y.toWord := by rw [mk_toWord, mk_toWord]
      _ = FreeGroup.mk (a ++ c) := by
        rw [h₁, h₂, ← mul_mk, ← mul_mk, ← mul_mk, ← inv_mk, mul_assoc, mul_inv_cancel_left]
  rw [he, toWord_mk, h₃.reduce_eq]

/-- For every automorphism `e` there is a constant `C` such that the word length of `e g` is at most
`C` times that of `g`, for every `g`. -/
lemma exists_norm_le_mul_norm (e : FreeRank n ≃* FreeRank n) :
    ∃ C : ℕ, ∀ g, norm (e g) ≤ C * norm g := by
  let C := Finset.univ.sup fun a : Letter n => norm (e (FreeGroup.mk [a]))
  have h (w : Word n) : norm (e (FreeGroup.mk w)) ≤ C * w.length := by
    induction w with
    | nil => simp [show (FreeGroup.mk [] : FreeRank n) = 1 from rfl]
    | cons a w ih =>
      have ha : norm (e (FreeGroup.mk [a])) ≤ C := Finset.le_sup
        (f := fun a : Letter n => norm (e (FreeGroup.mk [a]))) (Finset.mem_univ a)
      rw [show a :: w = [a] ++ w from rfl, ← mul_mk, map_mul, List.length_append,
        List.length_singleton, Nat.mul_add, Nat.mul_one]
      exact (norm_mul_le ..).trans (Nat.add_le_add ha ih)
  refine ⟨C, fun g => ?_⟩
  simpa only [mk_toWord, norm] using h g.toWord

/-- If `w` is a reduced word, then `w ++ [a]` is reduced exactly when `a` is not the first letter of
`invRev w`. -/
lemma isReduced_append_singleton_iff {w : Word n} (hw : IsReduced w) (a : Letter n) :
    IsReduced (w ++ [a]) ↔ some a ≠ (invRev w).head? := by
  induction w using List.reverseRecOn with
  | nil => simp [invRev]
  | append_singleton l b _ =>
    have ht : IsReduced (l ++ [b] ++ [a]) ↔ IsReduced [b, a] := by
      constructor
      · intro hr
        exact hr.infix ⟨l, [], by simp⟩
      · intro hr
        exact hw.append_overlap (L₃ := [a]) hr (by simp)
    rw [ht, isReduced_cons_cons, invRev_append]
    obtain ⟨u, b⟩ := b
    obtain ⟨v, a⟩ := a
    cases a <;> cases b <;> simp [invRev] <;> grind

/-- Suppose that `x ≠ 1` and that the reduced words of `x` and `y` do not have the same first
letter, which includes the case `y = 1`. Then the reduced words of `x⁻¹ * y` and `x⁻¹` have the same
first letter. -/
lemma head?_inv_mul {x y : FreeRank n} (hx : x ≠ 1) (h : x.toWord.head? ≠ y.toWord.head?) :
    (x⁻¹ * y).toWord.head? = x⁻¹.toWord.head? := by
  obtain ⟨a, b, c, ha, hb, hc⟩ := exists_tripod x⁻¹ y
  have hh : x.toWord = invRev b ++ invRev a := by
    rw [← invRev_append, ← ha, toWord_inv, invRev_invRev]
  have he : invRev b = [] := by
    rw [hh, hb] at h
    cases heq : invRev b with
    | nil => rfl
    | cons d t => rw [heq] at h; exact False.elim (h rfl)
  have he' : b = [] := by rw [← invRev_invRev (L₁ := b), he]; rfl
  rw [he', List.append_nil] at ha
  rw [hc, ha]
  cases a with
  | nil => exact False.elim (hx (toWord_eq_nil_iff.mp (by rw [hh, he]; rfl)))
  | cons => rfl

/-! ### Directions in the Cayley tree -/

/-- The direction from `v` to `g`: the first letter of the reduced word of `v⁻¹ * g`. It is `none`
when `g = v`. -/
def direction (v g : FreeRank n) : Option (Letter n) := (v⁻¹ * g).toWord.head?

/-- The reduced word of an element other than `1` has a first letter. -/
lemma exists_head?_eq_some {g : FreeRank n} (h : g ≠ 1) : ∃ d, g.toWord.head? = some d := by
  cases h₁ : g.toWord with
  | nil => exact False.elim (h (toWord_eq_nil_iff.mp h₁))
  | cons a w => exact ⟨a, rfl⟩

/-- For every letter `a` and every `N` there is an element of length greater than `N` whose reduced
word starts with `a`. -/
lemma exists_lt_norm_head?_eq (a : Letter n) (N : ℕ) :
    ∃ g : FreeRank n, N < norm g ∧ g.toWord.head? = some a := by
  obtain ⟨a, b⟩ := a
  cases b
  · refine ⟨((FreeGroup.of a) ^ (N + 1))⁻¹, by simp, ?_⟩
    rw [toWord_inv, toWord_of_pow]
    simp [invRev]
    cases N <;> simp [List.replicate_succ]
  · exact ⟨FreeGroup.of a ^ (N + 1), by simp, by simp [toWord_of_pow, List.replicate_succ]⟩

/-- The reduced word of `a⁻¹ * g`, for a letter `a`, starts with the inverse letter of `a` exactly
when the reduced word of `g` does not start with `a`. -/
lemma head?_inv_letter_mul_iff (a : Letter n) (g : FreeRank n) :
    ((FreeGroup.mk [a])⁻¹ * g).toWord.head? = some (invLetter a) ↔ g.toWord.head? ≠ some a := by
  by_cases h : g.toWord.head? = some a
  · obtain ⟨w, hw⟩ := List.head?_eq_some_iff.mp h
    have hr := isReduced_toWord (x := g)
    rw [hw] at hr
    have hg : (FreeGroup.mk [a])⁻¹ * g = FreeGroup.mk w := by
      have he : g = FreeGroup.mk [a] * FreeGroup.mk w := by
        rw [mul_mk, show [a] ++ w = g.toWord from hw.symm, mk_toWord]
      rw [he, inv_mul_cancel_left]
    rw [hg, toWord_mk, (hr.infix (L₁ := w) ⟨[a], [], by simp⟩).reduce_eq, h]
    cases w with
    | nil => simp
    | cons b w =>
      simp only [List.head?_cons, Option.some.injEq, ne_eq, not_true_eq_false, iff_false]
      intro he
      subst b
      simpa [invLetter] using (isReduced_cons_cons.mp hr).1 rfl
  · have he : FreeGroup.mk [a] ≠ 1 := by simp [← toWord_inj]
    have ht := head?_inv_mul (y := g) he (by simpa using Ne.symm h)
    rw [ht, inv_mk]
    simp [h, invLetter, invRev]

/-- If `n ≥ 3`, then for any two optional letters some letter differs from both. -/
lemma exists_letter_ne_ne (hn : 3 ≤ n) (a b : Option (Letter n)) :
    ∃ c : Letter n, some c ≠ a ∧ some c ≠ b := by
  let i : Letter n := (⟨0, by omega⟩, true)
  let j : Letter n := (⟨1, by omega⟩, true)
  let k : Letter n := (⟨2, by omega⟩, true)
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hik : i ≠ k := by simp [i, k, Fin.ext_iff]
  have hjk : j ≠ k := by simp [j, k, Fin.ext_iff]
  by_contra! h
  by_cases hi : some i = a
  · have hj : some j ≠ a := fun h => hij (Option.some.inj (hi.trans h.symm))
    have hk : some k ≠ a := fun h => hik (Option.some.inj (hi.trans h.symm))
    exact hjk (Option.some.inj ((h j hj).trans (h k hk).symm))
  · have hj : some j = a := by
      by_contra hh; exact hij (Option.some.inj ((h i hi).trans (h j hh).symm))
    have hk : some k ≠ a := fun h => hjk (Option.some.inj (hj.trans h.symm))
    exact hik (Option.some.inj ((h i hi).trans (h k hk).symm))

/-- If `u ≠ v` and the directions from `u` to `x` and to `v` differ, then the direction from `v` to
`x` is the direction from `v` to `u`. -/
lemma direction_eq_of_ne {u v x : FreeRank n} (h : u ≠ v) (he : direction u x ≠ direction u v) :
    direction v x = direction v u := by
  have ht := head?_inv_mul (x := u⁻¹ * v) (y := u⁻¹ * x)
    (by rw [Ne, inv_mul_eq_one]; exact h) he.symm
  simpa [direction, mul_assoc] using ht

end MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
