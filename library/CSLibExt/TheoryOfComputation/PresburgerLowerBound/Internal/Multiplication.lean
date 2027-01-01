/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.TheoryOfComputation.PresburgerLowerBound.Internal.Syntax
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short formulas for bounded multiplication

`mulF k` is a raw Presburger formula whose length is affine in `k`. It defines the
multiplications `a * b = c` in which the first factor is at most `bd k`, a doubly exponential
bound (`holds_mulF`, `len_mulF`, `two_pow_two_pow_le_bd`). Remainders and primality below
`bd k` are defined from it.
-/

@[expose] public section

namespace Cslib.Logic.PresburgerLowerBound.Internal

open Tm

/- The bound on the first factor of the products defined by `mulF k`: `1`, `2`, `6`, `42`, ... -/
def bd : ℕ → ℕ
  | 0 => 1
  | k + 1 => bd k * bd k + bd k

/- The bound `bd` grows doubly exponentially. -/
theorem two_pow_two_pow_le_bd (k : ℕ) : 2 ^ 2 ^ k ≤ bd (k + 1) := by
  induction k with
  | zero => simp [bd]
  | succ k ih =>
    calc 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by rw [← pow_add]; congr 1; ring
      _ ≤ bd (k + 1) * bd (k + 1) := Nat.mul_le_mul ih ih
      _ ≤ bd (k + 2) := Nat.le_add_right _ _

namespace Fm

/- The three innermost variables equal the variables `i`, `j`, `l`. -/
def row (i j l : ℕ) : Fm :=
  conj [eq (var 0) (var i), eq (var 1) (var j), eq (var 2) (var l)]

/- One step of the recursion for `mulF`: from the products with first factor at most `n`,
defined by `φ`, to those with first factor at most `n * n + n`. Writing the first factor as
`a₁ * a₂ + a₃` leaves four products of the first kind, which share one occurrence of `φ`. -/
def mulStep (φ : Fm) : Fm :=
  ex (ex (ex (ex (ex (ex (ex (conj [
    eq (var 7) (add (var 3) (var 4)),
    eq (var 9) (add (var 1) (var 0)),
    all (all (all (imp (disj [row 9 8 6, row 8 11 5, row 9 5 4, row 7 11 3]) φ)))])))))))

/- The formula `c = a * b` for `a ≤ bd k`, in the three innermost variables `a`, `b`, `c`. -/
def mulF : ℕ → Fm
  | 0 => or (and (eq (var 0) zero) (eq (var 2) zero)) (and (eq (var 0) one) (eq (var 2) (var 1)))
  | k + 1 => mulStep (mulF k)

private theorem exists_split {n a : ℕ} (h : a ≤ n * n + n) :
    ∃ a₁ a₂ a₃, a₁ ≤ n ∧ a₂ ≤ n ∧ a₃ ≤ n ∧ a = a₁ * a₂ + a₃ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by omega⟩
  by_cases h1 : a / n ≤ n
  · exact ⟨n, a / n, a % n, le_rfl, h1, (Nat.mod_lt _ hn).le, (Nat.div_add_mod a n).symm⟩
  · have h2 : (n + 1) * n ≤ a := (Nat.le_div_iff_mul_le hn).mp (by omega)
    exact ⟨n, n, n, le_rfl, le_rfl, le_rfl, by linarith [Nat.succ_mul n n]⟩

/- `mulF k` defines multiplication with first factor at most `bd k`. -/
@[simp] theorem holds_mulF (k a b c : ℕ) (e : List ℕ) :
    (mulF k).Holds (a :: b :: c :: e) ↔ a ≤ bd k ∧ c = a * b := by
  induction k generalizing a b c e with
  | zero =>
    simp only [mulF, holds_or, holds_and, Holds, val, bd, List.getD_cons_zero,
      List.getD_cons_succ]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro ⟨h, rfl⟩
      interval_cases a <;> simp
  | succ k ih =>
    simp only [mulF, mulStep, row, holds_ex, holds_conj, holds_disj, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, exists_eq_or_imp,
      exists_eq_left, Holds, val, List.getD_cons_zero, List.getD_cons_succ, ih, bd]
    constructor
    · rintro ⟨a₁, a₂, a₃, u, v, w, t, h1, h2, h⟩
      obtain ⟨ha₁, hu⟩ := h _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
      obtain ⟨ha₂, hv⟩ := h _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩))
      obtain ⟨-, hw⟩ := h _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      obtain ⟨ha₃, ht⟩ := h _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
      subst h1 h2 hu hw hv ht
      exact ⟨Nat.add_le_add (Nat.mul_le_mul ha₁ ha₂) ha₃, by ring⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨a₁, a₂, a₃, h1, h2, h3, rfl⟩ := exists_split h
      refine ⟨a₁, a₂, a₃, a₁ * a₂, a₂ * b, a₁ * (a₂ * b), a₃ * b, rfl, by ring, ?_⟩
      rintro x y z (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        exact ⟨by assumption, rfl⟩

theorem scoped_mulF (k : ℕ) : (mulF k).Scoped 3 := by
  induction k with
  | zero => simp [mulF]
  | succ k ih =>
    have := ih.mono (n := 13) (by omega)
    simp [mulF, mulStep, row, this]

/- The length of `mulF k` is affine in `k`. -/
theorem len_mulF : ∃ A B : ℕ, ∀ k, (mulF k).len = A * k + B := by
  have key : ∀ φ : Fm, (mulStep φ).len = φ.len + ((mulStep bot).len - 2) := by
    intro φ
    simp only [mulStep, len, conj, disj, and, or, neg, ex, enc, List.length_append,
      List.length_cons, List.length_nil]
    omega
  refine ⟨(mulStep bot).len - 2, (mulF 0).len, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show mulF (k + 1) = mulStep (mulF k) from rfl, key (mulF k), ih, Nat.mul_succ]
    omega

/- The formula `u = s * t` for `s ≤ bd k`. -/
def mul (k : ℕ) (s t u : Tm) : Fm := bind u (bind t.up (bind s.up.up (mulF k)))

@[simp] theorem holds_mul (k : ℕ) (s t u : Tm) (e : List ℕ) :
    (mul k s t u).Holds e ↔ s.val e ≤ bd k ∧ u.val e = s.val e * t.val e := by
  simp [mul]

@[simp] theorem scoped_mul (k : ℕ) (s t u : Tm) (n : ℕ) :
    (mul k s t u).Scoped n ↔ s.Scoped n ∧ t.Scoped n ∧ u.Scoped n := by
  have := (scoped_mulF k).mono (n := n + 3) (by omega)
  simp [mul, this]
  tauto

/- The formula `s ≤ t`. -/
def le (s t : Tm) : Fm := ex (eq t.up (add s.up (var 0)))

/- The formula `s < t`. -/
def lt (s t : Tm) : Fm := le (add s one) t

@[simp] theorem holds_le (s t : Tm) (e : List ℕ) : (le s t).Holds e ↔ s.val e ≤ t.val e := by
  simp [le, le_iff_exists_add]

@[simp] theorem holds_lt (s t : Tm) (e : List ℕ) : (lt s t).Holds e ↔ s.val e < t.val e := by
  simp [lt, Nat.succ_le_iff]

@[simp] theorem scoped_le (s t : Tm) (n : ℕ) : (le s t).Scoped n ↔ s.Scoped n ∧ t.Scoped n := by
  simp [le, and_comm]

@[simp] theorem scoped_lt (s t : Tm) (n : ℕ) : (lt s t).Scoped n ↔ s.Scoped n ∧ t.Scoped n := by
  simp [lt]

/- The formula `x % p = r` for `0 < p ≤ bd k`. -/
def mod (k : ℕ) (x p r : Tm) : Fm :=
  ex (ex (conj [mul k p.up.up (var 1) (var 0), eq x.up.up (add (var 0) r.up.up),
    lt r.up.up p.up.up]))

@[simp] theorem holds_mod (k : ℕ) (x p r : Tm) (e : List ℕ) :
    (mod k x p r).Holds e ↔ (0 < p.val e ∧ p.val e ≤ bd k) ∧ x.val e % p.val e = r.val e := by
  simp only [mod, holds_ex, holds_conj, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, holds_mul, Holds, val, val_up, List.getD_cons_zero,
    List.getD_cons_succ, holds_lt]
  constructor
  · rintro ⟨q, _, ⟨h1, rfl⟩, h2, h3⟩
    refine ⟨⟨by omega, h1⟩, ?_⟩
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h3]
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨x.val e / p.val e, _, ⟨h1, rfl⟩, by rw [← h2, Nat.div_add_mod],
      by rw [← h2]; exact Nat.mod_lt _ h0⟩

@[simp] theorem scoped_mod (k : ℕ) (x p r : Tm) (n : ℕ) :
    (mod k x p r).Scoped n ↔ x.Scoped n ∧ p.Scoped n ∧ r.Scoped n := by
  simp [mod]
  tauto

/- The formula "`p` is a prime at most `bd k`". -/
def prime (k : ℕ) (p : Tm) : Fm :=
  conj [mul k p zero zero, lt one p,
    all (all (imp (mul k (var 1) (var 0) p.up.up) (or (eq (var 1) one) (eq (var 0) one))))]

@[simp] theorem holds_prime (k : ℕ) (p : Tm) (e : List ℕ) :
    (prime k p).Holds e ↔ (p.val e).Prime ∧ p.val e ≤ bd k := by
  simp only [prime, holds_conj, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, holds_mul, holds_lt, holds_or, Holds, val, val_up, List.getD_cons_zero,
    List.getD_cons_succ, Nat.mul_zero, and_true, Nat.prime_def]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h2, ?_⟩, h1⟩
    rintro m ⟨n, hn⟩
    have hp : 0 < p.val e := by omega
    refine (h3 m n ⟨(Nat.le_of_dvd hp ⟨n, hn⟩).trans h1, hn⟩).imp id ?_
    rintro rfl
    rw [hn, Nat.mul_one]
  · rintro ⟨⟨h2, h3⟩, h1⟩
    refine ⟨h1, h2, ?_⟩
    rintro m n ⟨-, hn⟩
    refine (h3 m ⟨n, hn⟩).imp id ?_
    rintro rfl
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p.val e) (by rw [← hn, Nat.mul_one])

@[simp] theorem scoped_prime (k : ℕ) (p : Tm) (n : ℕ) :
    (prime k p).Scoped n ↔ p.Scoped n := by
  simp [prime]

end Fm

end Cslib.Logic.PresburgerLowerBound.Internal
