/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import Mathlib.Tactic

/-!
# Two counters that are shifted when one of them overflows

On the right of the head is a binary counter with the digits `01` and `11`, lowest digit first, and
on the left a binary counter with the digits `0000` and `1000`. In each round a constant is added
to the right counter and one to the left counter. When the right counter overflows, it is reset with
one more digit, and the digits on the left are read with an offset of one cell; they are used up
one after the other, and a new counter on the left is built. The machines never halt because the
right counter cannot overflow again before all of the old digits are used up.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- The number `s` with `n` digits, followed by a cell `1`. -/
def pairs : ℕ → ℕ → List Bool
  | 0, _ => [true]
  | n + 1, s => decide (s % 2 = 1) :: true :: pairs n (s / 2)

theorem pairs_even (n u : ℕ) : pairs (n + 1) (2 * u) = false :: true :: pairs n u := by
  rw [pairs, show 2 * u % 2 = 0 by omega, show 2 * u / 2 = u by omega]
  rfl

theorem pairs_odd (n u : ℕ) : pairs (n + 1) (2 * u + 1) = true :: true :: pairs n u := by
  rw [pairs, show (2 * u + 1) % 2 = 1 by omega, show (2 * u + 1) / 2 = u by omega]
  rfl

theorem pairs_full (n : ℕ) : pairs n (2 ^ n - 1) = rep (2 * n + 1) [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := Nat.one_le_two_pow (n := n)
    rw [show 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 by rw [pow_succ]; omega, pairs_odd, ih]
    rfl

theorem pairs_zeros (k n s : ℕ) :
    pairs (n + k) (2 ^ k * s) = rep k [false, true] ++ pairs n s := by
  induction k generalizing s with
  | zero => simp [rep]
  | succ k ih =>
    rw [show 2 ^ (k + 1) * s = 2 * (2 ^ k * s) by ring, ← Nat.add_assoc, pairs_even, ih]
    rfl

theorem pairs_zero (n : ℕ) : pairs n 0 = rep n [false, true] ++ [true] := by
  have := pairs_zeros n 0 0
  rwa [Nat.mul_zero, Nat.zero_add] at this

theorem pairs_ones (k n s : ℕ) :
    pairs (n + k) (2 ^ k * s + (2 ^ k - 1)) = rep (2 * k) [true] ++ pairs n s := by
  induction k generalizing s with
  | zero => simp [rep]
  | succ k ih =>
    have := Nat.one_le_two_pow (n := k)
    rw [show 2 ^ (k + 1) * s + (2 ^ (k + 1) - 1) = 2 * (2 ^ k * s + (2 ^ k - 1)) + 1 by
      rw [pow_succ, show 2 ^ k * 2 * s = 2 * (2 ^ k * s) by ring]; omega, ← Nat.add_assoc,
      pairs_odd, ih]
    rfl

/-- The lowest digit `0` and the digits before it change when one is added. -/
theorem pairs_succ (n u : ℕ) (hu : u + 1 < 2 ^ n) : ∃ k r,
    pairs n u = rep (2 * k) [true] ++ false :: r ∧
      pairs n (u + 1) = rep k [false, true] ++ true :: r := by
  induction n generalizing u with
  | zero => exact absurd hu (by simp)
  | succ n ih =>
    rw [pow_succ] at hu
    obtain ⟨v, rfl | rfl⟩ : ∃ v, u = 2 * v ∨ u = 2 * v + 1 := ⟨u / 2, by omega⟩
    · exact ⟨0, _, pairs_even n v, pairs_odd n v⟩
    · obtain ⟨k, r, h₁, h₂⟩ := ih v (by omega)
      refine ⟨k + 1, r, ?_, ?_⟩
      · rw [pairs_odd, h₁]
        rfl
      · rw [show 2 * v + 1 + 1 = 2 * (v + 1) by omega, pairs_even, h₂]
        rfl

/-- The digits on the left, lowest digit next to the head. -/
def digits₄ : List Bool → List Bool
  | [] => []
  | b :: x => false :: false :: false :: b :: digits₄ x

/-- The digits on the left without the first cell, and with a blank cell at the end. -/
def shifted₄ : List Bool → List Bool
  | [] => []
  | b :: x => false :: false :: b :: false :: shifted₄ x

theorem digits₄_append (x : List Bool) : digits₄ x ++ [false] = false :: shifted₄ x := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [digits₄, shifted₄, ih]

theorem digits₄_ones (j : ℕ) (x : List Bool) :
    digits₄ (rep j [true] ++ x) = rep j [false, false, false, true] ++ digits₄ x := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (false :: false :: false :: true :: ·) ih

theorem digits₄_zeros (j : ℕ) (x : List Bool) :
    digits₄ (rep j [false] ++ x) = rep (4 * j) [false] ++ digits₄ x := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg (false :: false :: false :: false :: ·) ih

/-- Add one to a number that is given by its binary digits, lowest digit first. -/
def inc : List Bool → List Bool
  | [] => [true]
  | false :: x => true :: x
  | true :: x => false :: inc x

/-- The number with the binary digits `x`, lowest digit first. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: x => b.toNat + 2 * value x

theorem value_inc (x : List Bool) : value (inc x) = value x + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b
    · simp [inc, value, Nat.add_comm]
    · simp only [inc, value, ih, Bool.toNat_true, Bool.toNat_false]
      ring

theorem inc_split (x : List Bool) :
    (∃ j y, x = rep j [true] ++ false :: y ∧ inc x = rep j [false] ++ true :: y) ∨
      ∃ j, x = rep j [true] ∧ inc x = rep j [false] ++ [true] := by
  induction x with
  | nil => exact .inr ⟨0, rfl, rfl⟩
  | cons b x ih =>
    cases b with
    | false => exact .inl ⟨0, x, rfl, rfl⟩
    | true =>
      rcases ih with ⟨j, y, h₁, h₂⟩ | ⟨j, h₁, h₂⟩
      · exact .inl ⟨j + 1, y, congrArg (true :: ·) h₁, congrArg (false :: ·) h₂⟩
      · exact .inr ⟨j + 1, congrArg (true :: ·) h₁, congrArg (false :: ·) h₂⟩

theorem inc_top (y : List Bool) : ∃ z, inc (y ++ [true]) = z ++ [true] := by
  induction y with
  | nil => exact ⟨[false], rfl⟩
  | cons b y ih =>
    obtain ⟨z, hz⟩ := ih
    cases b
    · exact ⟨true :: y, rfl⟩
    · exact ⟨false :: z, congrArg (false :: ·) hz⟩

theorem le_value_top (y : List Bool) : 2 ^ y.length ≤ value (y ++ [true]) := by
  induction y with
  | nil => simp [value]
  | cons b y ih =>
    rw [List.length_cons, pow_succ, List.cons_append, value]
    omega

/-- The two highest digits are `1` when the number is close to a power of two. -/
theorem top_two (p : ℕ) (y : List Bool) (h₁ : 3 * 2 ^ p ≤ value (y ++ [true]))
    (h₂ : value (y ++ [true]) < 4 * 2 ^ p) :
    ∃ z : List Bool, z.length = p ∧ y ++ [true] = z ++ [true, true] := by
  induction p generalizing y with
  | zero =>
    cases y with
    | nil => simp [value] at h₁
    | cons b y =>
      cases y with
      | nil =>
        cases b
        · simp [value] at h₁
        · exact ⟨[], rfl, rfl⟩
      | cons c y =>
        have := le_value_top y
        have := Nat.one_le_two_pow (n := y.length)
        simp only [List.cons_append, value] at h₂
        omega
  | succ p ih =>
    have := Nat.one_le_two_pow (n := p)
    rw [pow_succ] at h₁ h₂
    cases y with
    | nil =>
      simp only [List.nil_append, value, Bool.toNat_true] at h₁
      omega
    | cons b y =>
      have := Bool.toNat_le b
      simp only [List.cons_append, value] at h₁ h₂
      obtain ⟨z, hz, hyz⟩ := ih y (by omega) (by omega)
      exact ⟨b :: z, congrArg (· + 1) hz, congrArg (b :: ·) hyz⟩

/-- What the machines have in common. The head moves to the left over cells `1` in the states `p`
and `q`, and `d` is the number that is added to the counter on the right. -/
structure Overflows (P : Program) (p q : Fin 5) (d : ℕ) : Prop where
  turn : ∀ l r, P.Reach₁ ⟨false :: false :: l, q, false :: r⟩ (back l p (true :: true :: true :: r))
  back₀ : ∀ l r, P.Reach (back (true :: l) p r) (back l q (true :: r))
  back₂ : ∀ l r, P.Reach (back (true :: l) q r) (back l p (false :: r))
  start : ∀ n u l, d ∣ u → u + d < 2 ^ n → P.Reach₁ ⟨l, p, false :: pairs (n + 1) (2 * u)⟩
    (back l q (true :: pairs (n + 1) (2 * (u + d))))
  write : ∀ n u k l, d ∣ u → u + d < 2 ^ n →
    P.Reach ⟨l, p, false :: (rep (k + 1) [true] ++ pairs (n + 1) (2 * u))⟩
      ⟨rep k [false] ++ true :: l, p, false :: pairs (n + 1) (2 * (u + d))⟩

namespace Overflows

variable {P : Program} {p q : Fin 5} {d : ℕ} (h : Overflows P p q d)

include h

/-- The head goes back over pairs `11` and turns them into `01`. -/
theorem backs (n : ℕ) (l r : List Bool) :
    P.Reach (back (rep n [true, true] ++ l) p r) (back l p (rep n [false, true] ++ r)) :=
  Reach.back (fun _ _ => (h.back₀ _ _).trans (h.back₂ _ _)) _ _ _

/-- The head moves over new digits `1` to the left. -/
theorem pass (j : ℕ) (l r : List Bool) :
    P.Reach (back (rep j [false, false, false, true] ++ l) q r)
      (back l q (rep (4 * j) [true] ++ r)) := by
  have := Reach.back (P := P) (q := q) (u := [false, false, false, true])
    (v := [true, true, true, true]) (fun l r => (h.turn (true :: l) r).reach.trans
      (h.back₀ _ _)) j l r
  have e : rep j [true, true, true, true] = rep (4 * j) [true] := by
    clear this
    induction j with
    | zero => rfl
    | succ j ih => rw [rep_succ, ih]; rfl
  rwa [e] at this

/-- The first digit `0` on the left becomes `1`, and the digits before it become `0`. -/
theorem round (n u j : ℕ) (hd : d ∣ u) (hu : u + 2 * d < 2 ^ n) (l : List Bool) :
    P.Reach ⟨rep j [false, false, false, true] ++ false :: false :: false :: false :: l, p,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨rep (4 * j) [false] ++ false :: false :: false :: true :: l, p,
        false :: pairs (n + 1) (2 * (u + 2 * d))⟩ := by
  refine (h.start n u _ hd (by omega)).reach.trans ((h.pass j _ _).trans
    ((h.turn (false :: l) _).reach.trans ?_))
  have h₁ := h.write n (u + d) (4 * j + 3) l (hd.add dvd_rfl) (by omega)
  have e₁ : rep (4 * j + 3) [false] ++ true :: l =
      rep (4 * j) [false] ++ false :: false :: false :: true :: l := by
    rw [rep_add]
    rfl
  have e₂ : true :: true :: true :: (rep (4 * j) [true] ++
      true :: pairs (n + 1) (2 * (u + d))) =
        rep (4 * j + 3 + 1) [true] ++ pairs (n + 1) (2 * (u + d)) := by
    rw [rep_cons]
    rfl
  rw [e₁, ← e₂, Nat.add_assoc, ← Nat.two_mul] at h₁
  exact h₁

/-- All of `j` digits `0` become `1`. -/
theorem fill (n j u v : ℕ) (hd : d ∣ u) (huv : v + 2 * d = u + 2 * d * 2 ^ j) (hv : v < 2 ^ n)
    (l : List Bool) : P.Reach ⟨rep (4 * j) [false] ++ l, p, false :: pairs (n + 1) (2 * u)⟩
      ⟨rep j [false, false, false, true] ++ l, p, false :: pairs (n + 1) (2 * v)⟩ := by
  induction j generalizing u v l with
  | zero =>
    obtain rfl : v = u := by omega
    exact .refl _
  | succ j ih =>
    have hj : 2 * d ≤ 2 * d * 2 ^ j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
    rw [show 2 * d * 2 ^ (j + 1) = 2 * (2 * d * 2 ^ j) by ring] at huv
    have hd₁ : d ∣ u + 2 * d * 2 ^ j - 2 * d :=
      Nat.dvd_sub (hd.add ⟨2 * 2 ^ j, by ring⟩) ⟨2, by ring⟩
    have h₁ := ih u (u + 2 * d * 2 ^ j - 2 * d) hd (by omega) (by omega)
      (false :: false :: false :: false :: l)
    have h₂ := h.round n (u + 2 * d * 2 ^ j - 2 * d) j hd₁ (by omega) l
    rw [Nat.sub_add_cancel (by omega)] at h₂
    have h₃ := ih (u + 2 * d * 2 ^ j) v (hd.add ⟨2 * 2 ^ j, by ring⟩) (by omega) hv
      (false :: false :: false :: true :: l)
    have h := h₁.trans (h₂.trans h₃)
    have e₁ : rep (4 * j) [false] ++ false :: false :: false :: false :: l =
        rep (4 * (j + 1)) [false] ++ l := by
      rw [show 4 * (j + 1) = 4 * j + 4 by ring, rep_add]
      rfl
    have e₂ : rep j [false, false, false, true] ++ false :: false :: false :: true :: l =
        rep (j + 1) [false, false, false, true] ++ l := by
      rw [rep_add]
      rfl
    rwa [e₁, e₂] at h

/-- An old digit `0` is used up. -/
theorem use₀ (n j u : ℕ) (hd : d ∣ u) (hu : u + 2 * d * 2 ^ j < 2 ^ n) (l : List Bool) :
    P.Reach ⟨rep j [false, false, false, true] ++ false :: false :: false :: false :: l, p,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨rep (j + 1) [false, false, false, true] ++ l, p,
        false :: pairs (n + 1) (2 * (u + 2 * d * 2 ^ j))⟩ := by
  have hj : 2 * d ≤ 2 * d * 2 ^ j := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j)
  have h₁ := h.round n u j hd (by omega) l
  have h₂ := h.fill n j (u + 2 * d) (u + 2 * d * 2 ^ j) (hd.add ⟨2, by ring⟩) (by omega) hu
    (false :: false :: false :: true :: l)
  rw [rep_add j 1]
  exact h₁.trans h₂

/-- The counter on the left goes up by one. -/
theorem step (n u : ℕ) (hd : d ∣ u) (hu : u + 2 * d < 2 ^ n) (x : List Bool) :
    P.Reach ⟨digits₄ x, p, false :: pairs (n + 1) (2 * u)⟩
      ⟨digits₄ (inc x), p, false :: pairs (n + 1) (2 * (u + 2 * d))⟩ := by
  rcases inc_split x with ⟨j, y, rfl, h₂⟩ | ⟨j, rfl, h₂⟩
  · rw [h₂, digits₄_ones, digits₄_zeros]
    exact h.round n u j hd hu (digits₄ y)
  · have h₁ := digits₄_ones j []
    rw [List.append_nil] at h₁
    rw [h₂, h₁, digits₄_zeros]
    have h₃ := h.round n u j hd hu []
    refine Reach.trans ?_ h₃
    have : ∀ l : List Bool, P.Reach ⟨l, p, false :: pairs (n + 1) (2 * u)⟩
        ⟨l ++ [false], p, false :: pairs (n + 1) (2 * u)⟩ := fun l _ _ _ hC =>
      ⟨0, hC.state, fun i => (hC.left i).trans (congrArg sym (getD_append_blank l i).symm),
        hC.right⟩
    refine (this _).trans ((this _).trans ((this _).trans ((this _).trans ?_)))
    simp only [digits₄, List.append_assoc, List.nil_append, List.cons_append]
    exact .refl _

/-- Between two overflows the counter on the left counts from zero. -/
theorem count (n u k : ℕ) (hd : d ∣ u) (hu : u + 2 * d * k < 2 ^ n) :
    ∃ x, value x = k ∧ (k = 0 ∧ x = [] ∨ ∃ y, x = y ++ [true]) ∧
      P.Reach ⟨[], p, false :: pairs (n + 1) (2 * u)⟩
        ⟨digits₄ x, p, false :: pairs (n + 1) (2 * (u + 2 * d * k))⟩ := by
  induction k with
  | zero => exact ⟨[], rfl, .inl ⟨rfl, rfl⟩, .refl _⟩
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at hu ⊢
    obtain ⟨x, hx, hxy, hr⟩ := ih (by omega)
    refine ⟨inc x, by rw [value_inc, hx], .inr ?_,
      hr.trans (h.step n _ (hd.add ⟨2 * k, by ring⟩) hu x)⟩
    rcases hxy with ⟨_, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨[], rfl⟩
    · exact inc_top y

omit h in
/-- After an overflow the digits on the left are read with an offset. -/
theorem shift (n : ℕ) (x : List Bool) :
    P.Reach (back (digits₄ x) p (pairs (n + 2) 0)) ⟨shifted₄ x, p, false :: pairs (n + 2) 0⟩ := by
  have h₂ : P.Reach (back (digits₄ x) p (pairs (n + 2) 0))
      (back (digits₄ x ++ [false]) p (pairs (n + 2) 0)) := by
    cases hx : digits₄ x with
    | nil => exact .refl _
    | cons b l =>
      exact fun _ _ _ hC => ⟨0, hC.state,
        fun i => (hC.left i).trans (congrArg sym (getD_append_blank l i).symm), hC.right⟩
  rw [digits₄_append] at h₂
  exact h₂

end Overflows

/-! ### The first two machines -/

/-- Conditions on the rules of a machine. -/
theorem Overflows.of_add {P : Program} {d : ℕ}
    (carry : ∀ l r, P.Reach ⟨false :: l, 2, true :: r⟩ ⟨false :: true :: l, 2, r⟩)
    (turn : ∀ l r, P.Reach₁ ⟨false :: false :: l, 2, false :: r⟩
      (back l 0 (true :: true :: true :: r)))
    (back₀ : ∀ l r, P.Reach (back (true :: l) 0 r) (back l 2 (true :: r)))
    (back₂ : ∀ l r, P.Reach (back (true :: l) 2 r) (back l 0 (false :: r)))
    (zeros : ∀ n l r, P.Reach ⟨l, 0, false :: (rep n [true] ++ false :: r)⟩
      ⟨false :: (rep n [false] ++ true :: l), 2, r⟩)
    (add : ∀ n u l, d ∣ u → u + d < 2 ^ n → P.Reach₁ ⟨false :: true :: l, 2, pairs n u⟩
      (back l 0 (false :: true :: pairs n (u + d)))) : Overflows P 0 2 d where
  turn := turn
  back₀ := back₀
  back₂ := back₂
  start n u l hd hu := by
    rw [pairs_even, pairs_even]
    exact (zeros 0 _ _).trans₁ ((carry _ _).trans₁ ((add n u _ hd hu).trans (back₀ _ _)))
  write n u k l hd hu := by
    rw [pairs_even, pairs_even]
    exact (zeros (k + 1) _ _).trans ((carry _ _).trans (add n u _ hd hu).reach)

/-- The property of the first two machines. -/
structure Overflows₁ (P : Program) : Prop extends Overflows P 0 2 1 where
  carry : ∀ l r, P.Reach ⟨false :: l, 2, true :: r⟩ ⟨false :: true :: l, 2, r⟩
  zeros : ∀ n l r, P.Reach ⟨l, 0, false :: (rep n [true] ++ false :: r)⟩
    ⟨false :: (rep n [false] ++ true :: l), 2, r⟩
  turn₁ : ∀ l r, P.Reach₁ ⟨false :: true :: l, 2, false :: r⟩
    (back l 0 (false :: true :: true :: r))

namespace Overflows₁

variable {P : Program} (h : Overflows₁ P)

include h

/-- An old digit `1` is used up. -/
theorem use₁ (n j u : ℕ) (hu : u + 1 < 2 ^ n) (l : List Bool) :
    P.Reach ⟨rep j [false, false, false, true] ++ false :: false :: true :: false :: l, 0,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨l, 0, false :: pairs (n + 2 * j + 2 + 1)
        (2 * (2 ^ (2 * j + 1) * (2 * (u + 1)) + (2 ^ (2 * j + 1) - 1)))⟩ := by
  refine (h.start n u _ (one_dvd u) hu).reach.trans ((h.pass j _ _).trans
    ((h.turn₁ (false :: l) _).reach.trans ?_))
  rw [show n + 2 * j + 2 + 1 = (n + 1 + (2 * j + 1)) + 1 by ring,
    pairs_even (n + 1 + (2 * j + 1)), pairs_ones]
  have e : false :: true :: true :: (rep (4 * j) [true] ++ true :: pairs (n + 1) (2 * (u + 1))) =
      false :: true :: (rep (2 * (2 * j + 1)) [true] ++ pairs (n + 1) (2 * (u + 1))) := by
    rw [rep_cons, show 2 * (2 * j + 1) = 4 * j + 2 by ring]
    rfl
  rw [e]
  exact .refl _

/-- The counter on the right is full. It gets one more digit and starts from zero. -/
theorem overflow (n : ℕ) (x : List Bool) :
    P.Reach₁ ⟨digits₄ x, 0, false :: pairs (n + 1) (2 * (2 ^ n - 1))⟩
      ⟨shifted₄ x, 0, false :: pairs (n + 2) 0⟩ := by
  have carries : ∀ m l, P.Reach ⟨false :: l, 2, rep m [true]⟩
      ⟨false :: (rep m [true] ++ l), 2, []⟩ := by
    intro m
    induction m with
    | zero => exact fun l => .refl _
    | succ m ih =>
      intro l
      have := (h.carry l (rep m [true])).trans (ih (true :: l))
      rwa [rep_cons] at this
  rw [pairs_even, pairs_full]
  refine (h.zeros 0 (digits₄ x) (true :: rep (2 * n + 1) [true])).trans₁
    ((carries (2 * n + 2) (true :: digits₄ x)).trans₁ ((Reach.unblank _ _ _).trans₁
      ((h.turn₁ _ _).trans ?_)))
  have e : rep (2 * n + 1) [true] ++ true :: digits₄ x = rep (n + 1) [true, true] ++ digits₄ x := by
    rw [rep_pair, rep_cons]
    rfl
  change P.Reach (back (rep (2 * n + 1) [true] ++ true :: digits₄ x) 0 [false, true, true]) _
  rw [e]
  refine (h.backs (n + 1) _ _).trans ?_
  have e : rep (n + 1) [false, true] ++ [false, true, true] = pairs (n + 2) 0 := by
    rw [rep_cons₂, pairs_zero]
    rfl
  rw [e]
  exact Overflows.shift n x

/-- All old digits are used up before the counter on the right is full again. -/
theorem useUp (y : List Bool) : ∀ n j u, u + 2 ^ (j + y.length + 2) < 2 ^ n + 2 ^ (j + 1) →
    ∃ n' u', u' % 2 = 1 ∧ u' + 1 < 2 ^ n' ∧
      P.Reach ⟨rep j [false, false, false, true] ++ shifted₄ (y ++ [true]), 0,
        false :: pairs (n + 1) (2 * u)⟩ ⟨[], 0, false :: pairs (n' + 1) (2 * u')⟩ := by
  have key : ∀ j u : ℕ, 2 ^ (2 * j + 1) * (2 * (u + 1)) + (2 ^ (2 * j + 1) - 1) + 1 =
      2 * (2 ^ j * 2 ^ j) * (2 * u + 3) := by
    intro j u
    have := Nat.one_le_two_pow (n := 2 * j + 1)
    rw [Nat.add_assoc, Nat.sub_add_cancel this]
    rw [show 2 ^ (2 * j + 1) = 2 * (2 ^ j * 2 ^ j) by ring]
    ring
  have pow : ∀ n j : ℕ, 2 ^ (n + 2 * j + 2) = 2 * (2 ^ j * 2 ^ j) * (2 * 2 ^ n) := by
    intro n j
    ring
  induction y with
  | nil =>
    intro n j u hu
    have hj := Nat.one_le_two_pow (n := j)
    have hj2 := Nat.one_le_two_pow (n := 2 * j)
    have hu' : u + 1 < 2 ^ n := by
      rw [List.length_nil, Nat.add_zero, pow_add 2 j 2, pow_succ] at hu
      omega
    refine ⟨n + 2 * j + 2, _, ?_, ?_, h.use₁ n j u hu' []⟩
    · rw [show 2 ^ (2 * j + 1) = 2 * 2 ^ (2 * j) by ring, Nat.mul_assoc]
      omega
    · rw [key, pow]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  | cons b y ih =>
    intro n j u hu
    have hj := Nat.one_le_two_pow (n := j)
    have hy := Nat.one_le_two_pow (n := y.length)
    have hu₁ : u + 8 * (2 ^ j * 2 ^ y.length) < 2 ^ n + 2 * 2 ^ j := by
      have e : 2 ^ (j + (b :: y).length + 2) = 8 * (2 ^ j * 2 ^ y.length) := by
        rw [List.length_cons]
        ring
      rw [e, pow_succ] at hu
      omega
    have hjy : 2 ^ j ≤ 2 ^ j * 2 ^ y.length := Nat.le_mul_of_pos_right _ (by omega)
    cases b with
    | false =>
      obtain ⟨n', u', h₁, h₂, h₃⟩ := ih n (j + 1) (u + 2 * 1 * 2 ^ j) (by
        have e : 2 ^ (j + 1 + y.length + 2) = 8 * (2 ^ j * 2 ^ y.length) := by ring
        rw [e, show 2 ^ (j + 1 + 1) = 4 * 2 ^ j by ring]
        omega)
      exact ⟨n', u', h₁, h₂, (h.use₀ n j u (one_dvd u) (by omega) _).trans h₃⟩
    | true =>
      obtain ⟨n', u', h₁, h₂, h₃⟩ := ih (n + 2 * j + 2) 0
        (2 ^ (2 * j + 1) * (2 * (u + 1)) + (2 ^ (2 * j + 1) - 1)) (by
          have e := key j u
          rw [pow, show 2 ^ (0 + y.length + 2) = 4 * 2 ^ y.length by ring]
          generalize 2 ^ (2 * j + 1) * (2 * (u + 1)) + (2 ^ (2 * j + 1) - 1) = U at *
          generalize 2 ^ j = a at *
          generalize 2 ^ y.length = b at *
          generalize 2 ^ n = B at *
          have h₁ : 2 * (a * a) * (2 * u + 3) + 2 * (a * a) * (16 * (a * b)) + 2 * (a * a) ≤
              2 * (a * a) * (2 * B) + 2 * (a * a) * (4 * a) + 2 * (a * a) * 2 := by
            nlinarith
          have h₂ : a * a ≤ a * a * (a * b) := Nat.le_mul_of_pos_right _ (by positivity)
          have h₃ : a * a * a ≤ a * a * (a * b) := Nat.mul_le_mul_left _ hjy
          have h₄ : b ≤ a * a * (a * b) := by
            calc b = 1 * b := (Nat.one_mul b).symm
              _ ≤ a * a * a * b := Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos hj hj) hj)
              _ = a * a * (a * b) := by ring
          rw [show 2 ^ (0 + 1) = 2 from rfl]
          linarith)
      exact ⟨n', u', h₁, h₂, (h.use₁ n j u (by omega) _).trans h₃⟩

theorem not_halts {M : Machine 5} (hM : P.Fits M) {q₀ : Fin 5} (n u : ℕ) (hodd : u % 2 = 1)
    (hu : u + 1 < 2 ^ n)
    (start : P.Reach ⟨[], q₀, []⟩ ⟨[], 0, false :: pairs (n + 1) (2 * u)⟩) : ¬ HaltsIn M q₀ := by
  refine hM.not_halts (fun c => ∃ n u, u % 2 = 1 ∧ u + 1 < 2 ^ n ∧
    c = ⟨[], 0, false :: pairs (n + 1) (2 * u)⟩) ⟨_, start, n, u, hodd, hu, rfl⟩ ?_
  rintro _ ⟨n, u, hodd, hu, rfl⟩
  have hn : 2 ^ n % 2 = 0 := by
    cases n with
    | zero => omega
    | succ n => rw [pow_succ]; omega
  obtain ⟨k, hk⟩ : ∃ k, u + 2 * 1 * k = 2 ^ n - 1 := ⟨(2 ^ n - 1 - u) / 2, by omega⟩
  obtain ⟨x, hx, hxy, h₁⟩ := h.count n u k (one_dvd u) (by omega)
  obtain ⟨y, rfl⟩ := hxy.resolve_left fun h => by omega
  have hy := le_value_top y
  rw [hk] at h₁
  obtain ⟨n', u', h₂, h₃, h₄⟩ := h.useUp y (n + 1) 0 0 (by
    rw [show 2 ^ (0 + y.length + 2) = 4 * 2 ^ y.length by ring, pow_succ]
    omega)
  exact ⟨_, h₁.trans₁ ((h.overflow n _).trans h₄), n', u', h₂, h₃, rfl⟩

end Overflows₁

/-- The rule for the counter on the right. -/
theorem add_one {P : Program}
    (carry : ∀ l r, P.Reach ⟨false :: l, 2, true :: r⟩ ⟨false :: true :: l, 2, r⟩)
    (turn₁ : ∀ l r, P.Reach₁ ⟨false :: true :: l, 2, false :: r⟩
      (back l 0 (false :: true :: true :: r)))
    (back₀ : ∀ l r, P.Reach (back (true :: l) 0 r) (back l 2 (true :: r)))
    (back₂ : ∀ l r, P.Reach (back (true :: l) 2 r) (back l 0 (false :: r)))
    (n u : ℕ) (l : List Bool) (hu : u + 1 < 2 ^ n) :
    P.Reach₁ ⟨false :: true :: l, 2, pairs n u⟩ (back l 0 (false :: true :: pairs n (u + 1))) := by
  induction n generalizing u l with
  | zero => exact absurd hu (by simp)
  | succ n ih =>
    rw [pow_succ] at hu
    obtain ⟨v, rfl | rfl⟩ : ∃ v, u = 2 * v ∨ u = 2 * v + 1 := ⟨u / 2, by omega⟩
    · rw [pairs_even, pairs_odd]
      exact turn₁ _ _
    · rw [pairs_odd, show 2 * v + 1 + 1 = 2 * (v + 1) by omega, pairs_even]
      refine (carry _ _).trans₁ ((carry _ _).trans₁ ((ih v _ (by omega)).trans ?_))
      exact (back₀ _ _).trans (back₂ _ _)

/-- `1RB1LC_0RC0RB_1LD0LA_1LE---_1LA0LA` -/
def overflow₁ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 2),
  some (false, true, 2), some (false, true, 1), some (true, false, 3), some (false, false, 0),
  some (true, false, 4), none, some (true, false, 0), some (false, false, 0)⟩

/-- `1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RA` -/
def overflow₂ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 2),
  some (false, true, 2), some (false, true, 1), some (true, false, 3), some (false, false, 0),
  some (true, false, 4), none, some (true, false, 0), some (true, true, 0)⟩

/-- `1RB1LC_0RC0RB_1LD0LA_1LE---_1LA1RE` -/
def overflow₃ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 2),
  some (false, true, 2), some (false, true, 1), some (true, false, 3), some (false, false, 0),
  some (true, false, 4), none, some (true, false, 0), some (true, true, 4)⟩

theorem zeros_of {P : Program} (h₁ : P 0 false = some (true, true, 1))
    (h₂ : P 1 true = some (false, true, 1)) (h₃ : P 1 false = some (false, true, 2)) (n : ℕ)
    (l r : List Bool) : P.Reach ⟨l, 0, false :: (rep n [true] ++ false :: r)⟩
      ⟨false :: (rep n [false] ++ true :: l), 2, r⟩ := by
  have a₁ : P.Reach ⟨l, 0, false :: (rep n [true] ++ false :: r)⟩
      ⟨true :: l, 1, rep n [true] ++ false :: r⟩ := .of 1 (by simp [go, next, act, h₁])
  have a₂ : P.Reach ⟨rep n [false] ++ true :: l, 1, false :: r⟩
      ⟨false :: (rep n [false] ++ true :: l), 2, r⟩ := .of 1 (by simp [go, next, act, h₃])
  exact a₁.trans ((Reach.right (fun _ _ => .of 1 (by simp [go, next, act, h₂])) _ _ _).trans a₂)

/-- Conditions on the rules of the first two machines. -/
theorem Overflows₁.of {P : Program}
    (carry : ∀ l r, P.Reach ⟨false :: l, 2, true :: r⟩ ⟨false :: true :: l, 2, r⟩)
    (turn : ∀ l r, P.Reach₁ ⟨false :: false :: l, 2, false :: r⟩
      (back l 0 (true :: true :: true :: r)))
    (turn₁ : ∀ l r, P.Reach₁ ⟨false :: true :: l, 2, false :: r⟩
      (back l 0 (false :: true :: true :: r)))
    (back₀ : ∀ l r, P.Reach (back (true :: l) 0 r) (back l 2 (true :: r)))
    (back₂ : ∀ l r, P.Reach (back (true :: l) 2 r) (back l 0 (false :: r)))
    (zeros : ∀ n l r, P.Reach ⟨l, 0, false :: (rep n [true] ++ false :: r)⟩
      ⟨false :: (rep n [false] ++ true :: l), 2, r⟩) : Overflows₁ P where
  toOverflows := .of_add carry turn back₀ back₂ zeros fun n u l _ =>
    add_one carry turn₁ back₀ back₂ n u l
  carry := carry
  zeros := zeros
  turn₁ := turn₁

theorem overflows₁ : Overflows₁ overflow₁ :=
  .of (fun _ _ => .of 3 rfl) (fun _ _ => .of 2 rfl) (fun _ _ => .of 2 rfl) (fun _ _ => .of 1 rfl)
    (fun _ _ => .of 1 rfl) (zeros_of rfl rfl rfl)

theorem overflows₂ : Overflows₁ overflow₂ :=
  .of (fun _ _ => .of 3 rfl) (fun _ _ => .of 2 rfl) (fun _ _ => .of 4 rfl) (fun _ _ => .of 1 rfl)
    (fun _ _ => .of 1 rfl) (zeros_of rfl rfl rfl)

theorem not_halts_overflow₁ {M : Machine 5} (hM : overflow₁.Fits M) : ¬ HaltsIn M 0 :=
  overflows₁.not_halts hM 11 833 (by decide) (by decide) (.of 535 (by decide +kernel))

theorem not_halts_overflow₂ {M : Machine 5} (hM : overflow₂.Fits M) : ¬ HaltsIn M 0 :=
  overflows₂.not_halts hM 11 833 (by decide) (by decide) (.of 589 (by decide +kernel))

/-! ### The third machine -/

namespace overflow₃

/-- The head moves over a block of cells `1` to the right and back to its left end. -/
theorem rise (m : ℕ) (l r : List Bool) :
    overflow₃.Reach₁ ⟨false :: true :: l, 2, false :: (rep m [true] ++ false :: r)⟩
      (back (rep (m + 3) [true] ++ l) 0 (true :: r)) := by
  have h₁ : overflow₃.Reach ⟨true :: l, 4, rep (m + 2) [true] ++ false :: r⟩
      ⟨rep (m + 2) [true] ++ true :: l, 4, false :: r⟩ :=
    Reach.right (fun _ _ => .of 1 rfl) _ _ _
  have h₂ : overflow₃.Reach₁ ⟨false :: true :: l, 2, false :: (rep m [true] ++ false :: r)⟩
      ⟨true :: l, 4, rep (m + 2) [true] ++ false :: r⟩ := .of 2 rfl
  refine h₂.trans (h₁.trans ?_)
  rw [rep_cons]
  exact .of 1 rfl

theorem overflows : Overflows overflow₃ 0 2 2 := by
  refine .of_add (fun _ _ => .of 3 rfl) (fun _ _ => .of 2 rfl) (fun _ _ => .of 1 rfl)
    (fun _ _ => .of 1 rfl) (zeros_of rfl rfl rfl) fun n u l hd hu => ?_
  obtain ⟨w, rfl⟩ := hd
  cases n with
  | zero => simp at hu
  | succ n =>
    rw [pow_succ] at hu
    obtain ⟨k, r, h₁, h₂⟩ := pairs_succ n w (by omega)
    rw [show 2 * w + 2 = 2 * (w + 1) by ring, pairs_even, pairs_even, h₁, h₂]
    have h₃ := rise (2 * k + 1) l r
    rw [show 2 * k + 1 + 3 = 2 * (k + 2) by ring, ← rep_pair] at h₃
    have h₄ : overflow₃.Reach (back (rep (k + 2) [true, true] ++ l) 0 (true :: r))
        (back l 0 (rep (k + 2) [false, true] ++ true :: r)) :=
      Reach.back (fun _ _ => .of 2 rfl) _ _ _
    exact h₃.trans h₄

/-- An old digit `1` is used up. -/
theorem use₁ (n j u : ℕ) (hd : 2 ∣ u) (hu : u + 2 < 2 ^ n) (l : List Bool) :
    overflow₃.Reach
      ⟨rep j [false, false, false, true] ++ false :: false :: true :: false :: l, 0,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨l, 0, false :: pairs (n + 2 * j + 2 + 1) (2 * (2 ^ (2 * j + 1) * (2 * u + 5)))⟩ := by
  refine (overflows.start n u _ hd hu).reach.trans ((overflows.pass j _ _).trans ?_)
  have h₁ := (rise (4 * j + 1) (false :: l) (true :: pairs n (u + 2))).reach
  rw [show 4 * j + 1 + 3 = 2 * (2 * j + 2) by ring, ← rep_pair] at h₁
  have h₂ := h₁.trans (overflows.backs (2 * j + 2) _ _)
  rw [show 2 * (2 ^ (2 * j + 1) * (2 * u + 5)) = 2 ^ (2 * j + 2) * (2 * (u + 2) + 1) by ring,
    show n + 2 * j + 2 + 1 = n + 1 + (2 * j + 2) by ring, pairs_zeros, pairs_odd]
  have e : rep (4 * j) [true] ++ true :: pairs (n + 1) (2 * (u + 2)) =
      rep (4 * j + 1) [true] ++ false :: true :: pairs n (u + 2) := by
    rw [pairs_even, rep_cons]
    rfl
  rw [e]
  exact h₂

/-- The counter on the right is full. It gets one more digit and starts from zero. -/
theorem overflow (n : ℕ) (x : List Bool) :
    overflow₃.Reach₁ ⟨digits₄ x, 0, false :: pairs (n + 2) (2 * (2 ^ (n + 1) - 2))⟩
      ⟨shifted₄ x, 0, false :: pairs (n + 3) 0⟩ := by
  have := Nat.one_le_two_pow (n := n)
  rw [pow_succ, show 2 ^ n * 2 - 2 = 2 * (2 ^ n - 1) by omega, pairs_even, pairs_even, pairs_full]
  have h₁ := rise (2 * n + 2) (true :: digits₄ x) []
  have e : rep (2 * n + 2 + 3) [true] ++ true :: digits₄ x =
      rep (n + 3) [true, true] ++ digits₄ x := by
    rw [rep_pair, rep_cons]
    rfl
  rw [e] at h₁
  have h₃ := h₁.trans (overflows.backs (n + 3) _ _)
  have h₄ : overflow₃.Reach _ _ := Overflows.shift (p := 0) (n + 1) x
  rw [pairs_zero] at h₄ ⊢
  refine (zeros_of rfl rfl rfl 0 (digits₄ x) _).trans₁ (Reach.trans₁ (.of 3 rfl) ?_)
  exact (Reach.unblank _ _ _).trans₁ (h₃.trans h₄)

/-- All old digits are used up before the counter on the right is full again. -/
theorem useUp (y : List Bool) : ∀ n j u, 2 ∣ u →
    4 * u + 16 * 2 ^ (j + y.length) + 13 ≤ 2 ^ n + 16 * 2 ^ j →
    ∃ n' u', u' % 4 = 2 ∧ 4 * u' + 8 ≤ 2 ^ n' ∧
      overflow₃.Reach ⟨rep j [false, false, false, true] ++ shifted₄ (y ++ [true, true]), 0,
        false :: pairs (n + 1) (2 * u)⟩ ⟨[], 0, false :: pairs (n' + 1) (2 * u')⟩ := by
  induction y with
  | nil =>
    intro n j u hd hu
    have hj := Nat.one_le_two_pow (n := j)
    simp only [List.length_nil, Nat.add_zero] at hu
    have h₁ := use₁ n j u hd (by omega) (shifted₄ [true])
    have h₂ := use₁ (n + 2 * j + 2) 0 (2 ^ (2 * j + 1) * (2 * u + 5))
      (Dvd.dvd.mul_right ⟨2 ^ (2 * j), by ring⟩ _) (by
        rw [show 2 ^ (n + 2 * j + 2) = 2 ^ (2 * j + 1) * (2 * 2 ^ n) by ring]
        have : 2 * 1 ≤ 2 ^ (2 * j + 1) := by
          rw [pow_succ, Nat.mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
        nlinarith) []
    refine ⟨_, _, ?_, ?_, h₁.trans h₂⟩
    · rw [show 2 ^ (2 * 0 + 1) = 2 from rfl]
      omega
    · rw [show 2 ^ (2 * 0 + 1) = 2 from rfl,
        show 2 ^ (n + 2 * j + 2 + 2 * 0 + 2) = 2 ^ (2 * j + 1) * (8 * 2 ^ n) by ring]
      have : 2 * 1 ≤ 2 ^ (2 * j + 1) := by
        rw [pow_succ, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (Nat.one_le_two_pow)
      nlinarith
  | cons b y ih =>
    intro n j u hd hu
    have hj := Nat.one_le_two_pow (n := j)
    have hy := Nat.one_le_two_pow (n := y.length)
    have hjy : 2 ^ j ≤ 2 ^ j * 2 ^ y.length := Nat.le_mul_of_pos_right _ (by omega)
    rw [List.length_cons, show 2 ^ (j + (y.length + 1)) = 2 * (2 ^ j * 2 ^ y.length) by ring] at hu
    cases b with
    | false =>
      obtain ⟨n', u', h₁, h₂, h₃⟩ := ih n (j + 1) (u + 2 * 2 * 2 ^ j)
        (hd.add ⟨2 * 2 ^ j, by ring⟩) (by
          rw [show 2 ^ (j + 1 + y.length) = 2 * (2 ^ j * 2 ^ y.length) by ring,
            show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
          omega)
      exact ⟨n', u', h₁, h₂, (overflows.use₀ n j u hd (by omega) _).trans h₃⟩
    | true =>
      obtain ⟨n', u', h₁, h₂, h₃⟩ := ih (n + 2 * j + 2) 0 (2 ^ (2 * j + 1) * (2 * u + 5))
        (Dvd.dvd.mul_right ⟨2 ^ (2 * j), by ring⟩ _) (by
          rw [show 2 ^ (n + 2 * j + 2) = 4 * (2 ^ j * 2 ^ j) * 2 ^ n by ring,
            show 2 ^ (2 * j + 1) = 2 * (2 ^ j * 2 ^ j) by ring, Nat.zero_add]
          generalize 2 ^ j = a at *
          generalize 2 ^ y.length = b at *
          generalize 2 ^ n = B at *
          have h₁ : 4 * (a * a) * (4 * u + 16 * (2 * (a * b)) + 13) ≤
              4 * (a * a) * (B + 16 * a) := Nat.mul_le_mul_left _ hu
          have h₂ : a * a * a ≤ a * a * (a * b) := Nat.mul_le_mul_left _ hjy
          have h₃ : 1 ≤ a * a := Nat.mul_pos hj hj
          have h₄ : b ≤ a * a * (a * b) := by
            calc b = 1 * b := (Nat.one_mul b).symm
              _ ≤ a * a * a * b := Nat.mul_le_mul_right _ (Nat.mul_pos h₃ hj)
              _ = a * a * (a * b) := by ring
          rw [show 16 * 2 ^ 0 = 16 from rfl]
          linarith)
      exact ⟨n', u', h₁, h₂, (use₁ n j u hd (by omega) _).trans h₃⟩

theorem not_halts {M : Machine 5} (hM : overflow₃.Fits M) : ¬ HaltsIn M 0 := by
  refine hM.not_halts (fun c => ∃ n u, u % 4 = 2 ∧ 4 * u + 8 ≤ 2 ^ n ∧
    c = ⟨[], 0, false :: pairs (n + 1) (2 * u)⟩)
    ⟨_, .of 186 (by decide +kernel), 7, 10, by decide, by decide, rfl⟩ ?_
  rintro _ ⟨n, u, hmod, hu, rfl⟩
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := by
    refine ⟨n - 4, (Nat.sub_add_cancel ?_).symm⟩
    by_contra hn
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : n ≤ 3)
    omega
  rw [show 2 ^ (p + 4) = 16 * 2 ^ p by ring] at hu
  obtain ⟨k, hk⟩ : ∃ k, u + 2 * 2 * k = 16 * 2 ^ p - 2 := ⟨(16 * 2 ^ p - 2 - u) / 4, by omega⟩
  obtain ⟨x, hx, hxy, h₁⟩ := overflows.count (p + 4) u k (by omega) (by
    rw [show 2 ^ (p + 4) = 16 * 2 ^ p by ring]
    omega)
  have hp := Nat.one_le_two_pow (n := p)
  obtain ⟨y, rfl⟩ := hxy.resolve_left fun h => by omega
  obtain ⟨z, hz, hyz⟩ := top_two p y (by omega) (by omega)
  rw [hk, hyz, show 16 * 2 ^ p = 2 ^ (p + 3 + 1) by ring] at h₁
  obtain ⟨n', u', h₂, h₃, h₄⟩ := useUp z (p + 5) 0 0 ⟨0, rfl⟩ (by
    simp only [hz, Nat.zero_add, Nat.mul_zero, pow_add, pow_zero]
    omega)
  exact ⟨_, h₁.trans₁ ((overflow (p + 3) _).trans h₄), n', u', h₂, h₃, rfl⟩

end overflow₃

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
