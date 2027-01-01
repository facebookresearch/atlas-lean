/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Device
import Mathlib.Tactic.Ring

/-!
# Sentences that refer to their own code

`quote d φ` is a raw formula whose code is `d.flatMap blk` followed by the code of `φ`, and which
applies `φ` to a number that codes the word `d`. With the code of `φ` for `d`, this gives a
sentence whose code the device of `Internal.Device` can write on its tape
(`exists_self_reference`). Codes can be prolonged by any number of at least 105 bits without
changing the meaning (`exists_pad`), and the length of `runF` grows linearly in `k`, with a slope
that does not depend on the device (`len_runF`).
-/

@[expose] public section

namespace Cslib.Logic.PresburgerLowerBound.Internal

open Tm Fm Cslib.Logic.FischerRabinWanted

/- The equation "the innermost variable is `8` times the next one plus the digit of `b`". -/
def digitF (b : Bool) : Fm :=
  eq (var 0) (add (smul 8 (var 1)) (add one (if b then one else zero)))

/- The code of the part of `quote d φ` that comes from the bit `b` of `d`. -/
def blk (b : Bool) : List Bool := [true, true, true, false] ++ (digitF b).enc

/- `quote d φ` appends the bits of `d` to the number in the innermost variable. -/
def quote : List Bool → Fm → Fm
  | [], φ => φ
  | b :: d, φ => all (imp (digitF b) (quote d φ))

theorem length_blk (b : Bool) : (blk b).length = (blk false).length := by
  cases b <;> simp [blk, digitF]

theorem enc_quote (d : List Bool) (φ : Fm) : (quote d φ).enc = d.flatMap blk ++ φ.enc := by
  induction d with
  | nil => rfl
  | cons b d ih => simp [quote, ih, blk]

theorem scoped_quote (d : List Bool) {φ : Fm} (hφ : φ.Scoped 1) (n : ℕ) :
    (quote d φ).Scoped (n + 1) := by
  induction d generalizing n with
  | nil => exact hφ.mono (by omega)
  | cons b d ih =>
    have h8 : (smul 8 (var 1)).Scoped (n + 1 + 1) := scoped_smul 8 (by simp)
    cases b <;> simp [quote, digitF, ih, h8]

theorem holds_quote (d : List Bool) (φ : Fm) (l e : List ℕ) :
    ∃ e', (quote d φ).Holds (Nat.ofDigits 8 l :: e) ↔
      φ.Holds (Nat.ofDigits 8 (d.reverse.map raw ++ l) :: e') := by
  induction d generalizing l e with
  | nil => exact ⟨e, by simp [quote]⟩
  | cons b d ih =>
    obtain ⟨e', he'⟩ := ih (raw b :: l) (Nat.ofDigits 8 l :: e)
    refine ⟨e', ?_⟩
    rw [show (b :: d).reverse.map raw ++ l = d.reverse.map raw ++ raw b :: l by simp, ← he']
    have h : (1 + if b then 1 else 0) = raw b := by cases b <;> rfl
    have h' : ∀ e, (if b then one else zero).val e = if b then 1 else 0 := by
      intro e; cases b <;> rfl
    simp only [quote, digitF, Holds, val, val_smul, List.getD_cons_zero, List.getD_cons_succ, h',
      h, Nat.ofDigits_cons, forall_eq, Nat.add_comm (raw b)]

/- Codes can be prolonged at the front by `m` bits, for every `m ≥ 105`, without changing the
meaning. -/
theorem exists_pad {m : ℕ} (hm : 105 ≤ m) : ∃ u : List Bool, u.length = m ∧ ∀ φ : Fm, ∃ ψ : Fm,
    ψ.enc = u ++ φ.enc ∧ (∀ e, ψ.Holds e ↔ φ.Holds e) ∧ ∀ n, ψ.Scoped n ↔ φ.Scoped n := by
  let P : ℕ → Prop := fun m => ∃ u : List Bool, u.length = m ∧ ∀ φ : Fm, ∃ ψ : Fm,
    ψ.enc = u ++ φ.enc ∧ (∀ e, ψ.Holds e ↔ φ.Holds e) ∧ ∀ n, ψ.Scoped n ↔ φ.Scoped n
  have step : ∀ χ : Fm, (∀ e, χ.Holds e) → (∀ n, χ.Scoped n) →
      ∀ m, P m → P (m + (χ.len + 2)) := by
    rintro χ h1 h2 m ⟨u, hu, h⟩
    refine ⟨[true, false] ++ χ.enc ++ u, by simp [len, hu]; omega, fun φ => ?_⟩
    obtain ⟨ψ, h3, h4, h5⟩ := h φ
    exact ⟨imp χ ψ, by simp [h3], fun e => by simp [h1, h4], fun n => by simp [h2, h5]⟩
  have h8 : ∀ a m, P m → P (m + 8 * a) := by
    intro a
    induction a with
    | zero => intro m hm; exact hm
    | succ a ih => intro m hm; exact step (imp bot bot) (by simp) (by simp) _ (ih m hm)
  have h15 : ∀ a m, P m → P (m + 15 * a) := by
    intro a
    induction a with
    | zero => intro m hm; exact hm
    | succ a ih =>
      intro m hm
      exact step (eq zero (add zero zero)) (by simp) (by simp) _ (ih m hm)
  have h := h15 (7 * m % 8) _ (h8 ((m - 15 * (7 * m % 8)) / 8) 0 ⟨[], rfl, fun φ => ⟨φ, by simp⟩⟩)
  rwa [show 0 + 8 * ((m - 15 * (7 * m % 8)) / 8) + 15 * (7 * m % 8) = m by omega] at h

/- The code of the quantifier and the hypothesis that start a self-referential sentence. -/
def start : List Bool := [true, true, true, false] ++ (eq (var 0) (num 5)).enc

/- For every `i ≥ 105` there is a word `pre` with `i` bits more than `start` such that, for every
raw formula `θ` with one variable, some sentence has the code `pre ++ d.flatMap blk ++ d`, where `d`
is the code of `θ`, and is true exactly when `θ` holds of the number `reg d` that codes `d`. -/
theorem exists_self_reference {i : ℕ} (hi : 105 ≤ i) :
    ∃ pre : List Bool, pre.length = i + start.length ∧ ∀ θ : Fm, θ.Scoped 1 →
      ∃ φ : FRLang.Sentence, encodeSentence φ = input blk pre θ.enc ∧
        ∃ e, φ ∈ PATheory ↔ θ.Holds (reg θ.enc :: e) := by
  obtain ⟨u, hu, hpad⟩ := exists_pad hi
  refine ⟨u ++ start, by rw [List.length_append, hu], fun θ hθ => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hpad (all (imp (eq (var 0) (num 5)) (quote θ.enc θ)))
  obtain ⟨φ, h4, h5⟩ := ψ.exists_sentence ((h3 0).2 (by simp [scoped_quote θ.enc hθ]))
  obtain ⟨e, he⟩ := holds_quote θ.enc θ [5] []
  refine ⟨φ, by simp [h4, h1, input, start, enc_quote], e, ?_⟩
  rw [h5, h2]
  simp only [Fm.Holds, val, List.getD_cons_zero, val_num, forall_eq]
  rw [show (5 : ℕ) = Nat.ofDigits 8 [5] by simp, he]
  rfl

theorem scoped_runF (k : ℕ) (R : List Rule) (F : List (ℕ × ℕ)) : (runF k R F).Scoped 1 := by
  have h1 : ∀ ρ : Rule, (ruleF ρ).Scoped 18 := fun ρ => by
    have h (n i m : ℕ) (hi : i < m) : (smul n (var i)).Scoped m := scoped_smul n hi
    simp [ruleF, h]
  have h2 : ∀ s : ℕ × ℕ, ((eq (var 1) (num s.1)).and (eq (var 0) (num s.2))).Scoped 10 := by
    simp
  simp only [runF, stepF, readF, scoped_ex, scoped_conj, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, scoped_prime, scoped_le, scoped_lt, scoped_mod,
    Fm.Scoped, Tm.Scoped, scoped_disj, scoped_neg, scoped_or, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, h1, h2]
  simp

/- The length of `runF` is affine in `k`, with a slope that does not depend on the device. -/
theorem len_runF : ∃ A : ℕ, ∀ R F, ∃ B : ℕ, ∀ k, (runF k R F).len = A * k + B := by
  obtain ⟨A, C, hA⟩ := len_mulF
  have h1 (k : ℕ) (x p r : Tm) : (mod k x p r).len = A * k + (mod 0 x p r).len := by
    simp only [mod, mul, conj, len_ex, len_and, len_bind, hA]
    ring
  have h2 (k : ℕ) (p : Tm) : (prime k p).len = 2 * (A * k) + (prime 0 p).len := by
    simp only [prime, mul, conj, len_all, len_imp, len_and, len_bind, hA]
    ring
  refine ⟨36 * A, fun R F => ⟨(runF 0 R F).len, fun k => ?_⟩⟩
  simp only [runF, stepF, readF, conj, len_ex, len_all, len_imp, len_and, len_or, len_neg, h1 k,
    h2 k]
  ring

end Cslib.Logic.PresburgerLowerBound.Internal
