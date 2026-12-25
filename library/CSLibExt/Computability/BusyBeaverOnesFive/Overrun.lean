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
import all CSLibExt.Computability.BusyBeaverOnesFive.Overflow
import Mathlib.Tactic

/-!
# Another machine with two counters that are shifted at an overflow

The counters are those of the other machines, but the counter on the right overflows in the second
half of a round.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1LB---_1LC1RB_1RD1LE_1RB0RD_1LA0LC` -/
def overrun : Program := Ten.at ⟨some (true, false, 1), none,
  some (true, false, 2), some (true, true, 1), some (true, true, 3), some (true, false, 4),
  some (true, true, 1), some (false, true, 3), some (true, false, 0), some (false, false, 2)⟩

namespace overrun

/-- The head moves over a block of cells `1` to the right and turns back. -/
theorem rise (m : ℕ) (l r : List Bool) : overrun.Reach ⟨l, 1, rep m [true] ++ false :: r⟩
    (back (rep m [true] ++ l) 2 (true :: r)) :=
  (Reach.right (fun _ _ => .of 1 rfl) _ _ _).trans (.of 1 rfl)

/-- One is added to the counter on the right. -/
theorem add (n u : ℕ) (l : List Bool) (hu : u + 1 < 2 ^ n) :
    overrun.Reach ⟨true :: l, 1, pairs n u⟩ (back l 4 (true :: pairs n (u + 1))) := by
  obtain ⟨k, r, h₁, h₂⟩ := pairs_succ n u hu
  have h₃ : overrun.Reach (back (rep k [true, true] ++ true :: l) 2 (true :: r))
      (back (true :: l) 2 (rep k [false, true] ++ true :: r)) :=
    Reach.back (fun _ _ => .of 2 rfl) _ _ _
  have h₄ := rise (2 * k) (true :: l) r
  rw [← rep_pair] at h₄
  rw [h₁, h₂, ← rep_pair]
  exact h₄.trans (h₃.trans (.of 1 rfl))

theorem overflows : Overflows overrun 2 4 1 where
  turn _ _ := .of 2 rfl
  back₀ _ _ := .of 1 rfl
  back₂ _ _ := .of 1 rfl
  start n u l _ hu := by
    rw [pairs_even, pairs_even]
    have h₁ : overrun.Reach₁ ⟨l, 2, false :: false :: true :: pairs n u⟩
        ⟨true :: true :: true :: l, 1, pairs n u⟩ := .of 2 rfl
    exact h₁.trans ((add n u _ hu).trans (.of 2 rfl))
  write n u k l _ hu := by
    rw [pairs_even, pairs_even]
    have h₁ : overrun.Reach ⟨l, 2, false :: (rep (k + 1) [true] ++ false :: true :: pairs n u)⟩
        ⟨true :: l, 3, rep (k + 1) [true] ++ false :: true :: pairs n u⟩ := .of 1 rfl
    have h₂ : overrun.Reach ⟨true :: l, 3, rep (k + 1) [true] ++ false :: true :: pairs n u⟩
        ⟨rep (k + 1) [false] ++ true :: l, 3, false :: true :: pairs n u⟩ :=
      Reach.right (fun _ _ => .of 1 rfl) _ _ _
    have h₃ : overrun.Reach ⟨rep (k + 1) [false] ++ true :: l, 3, false :: true :: pairs n u⟩
        ⟨true :: true :: (rep (k + 1) [false] ++ true :: l), 1, pairs n u⟩ := .of 2 rfl
    exact h₁.trans (h₂.trans (h₃.trans ((add n u _ hu).trans (.of 1 rfl))))

/-- An old digit `1` is used up. -/
theorem use₁ (n j u : ℕ) (hu : u + 1 < 2 ^ n) (l : List Bool) :
    overrun.Reach
      ⟨rep j [false, false, false, true] ++ false :: false :: true :: false :: l, 2,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨l, 2, false :: pairs (n + 2 * j + 2 + 1) (2 * (2 ^ (2 * j + 1) * (2 * u + 3)))⟩ := by
  refine (overflows.start n u _ (one_dvd u) hu).reach.trans ((overflows.pass j _ _).trans ?_)
  have h₁ := rise (4 * j + 4) (false :: l) (true :: pairs n (u + 1))
  rw [show 4 * j + 4 = 2 * (2 * j + 2) by ring, ← rep_pair] at h₁
  have h₂ := h₁.trans (overflows.backs (2 * j + 2) _ _)
  rw [show 2 * (2 ^ (2 * j + 1) * (2 * u + 3)) = 2 ^ (2 * j + 2) * (2 * (u + 1) + 1) by ring,
    show n + 2 * j + 2 + 1 = n + 1 + (2 * j + 2) by ring, pairs_zeros, pairs_odd]
  have h₃ : overrun.Reach (back (false :: false :: true :: false :: l) 4
      (rep (4 * j) [true] ++ true :: pairs (n + 1) (2 * (u + 1))))
      ⟨false :: l, 1, rep (2 * j + 2) [true, true] ++ false :: true :: pairs n (u + 1)⟩ := by
    rw [pairs_even, rep_pair, show 2 * (2 * j + 2) = 4 * j + 1 + 1 + 1 + 1 by ring, rep_cons]
    exact .of 2 rfl
  exact h₃.trans h₂

/-- The first old digit `1` after an overflow is used up. -/
theorem first₁ (n j u : ℕ) (hu : u + 1 < 2 ^ n) (l : List Bool) :
    overrun.Reach
      ⟨rep j [false, false, false, true] ++ true :: false :: false :: false :: l, 2,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨false :: false :: l, 2, false :: pairs (n + 2 * j + 1 + 1)
        (2 * (2 ^ (2 * j) * (2 * (u + 1)) + (2 ^ (2 * j) - 1)))⟩ := by
  refine (overflows.start n u _ (one_dvd u) hu).reach.trans ((overflows.pass j _ _).trans
    ((overflows.back₂ _ _).trans ?_))
  rw [show n + 2 * j + 1 + 1 = n + 1 + 2 * j + 1 by ring, pairs_even (n + 1 + 2 * j), pairs_ones,
    show 2 * (2 * j) = 4 * j by ring, rep_cons]
  exact .refl _

/-- The counter on the right overflows in the second half of a round. -/
theorem overflow (n j : ℕ) (hn : 1 < 2 ^ n) (l : List Bool) :
    overrun.Reach₁
      ⟨rep j [false, false, false, true] ++ false :: false :: false :: false :: l, 2,
        false :: pairs (n + 1) (2 * (2 ^ n - 2))⟩
      ⟨false :: false :: false :: true :: (rep (4 * j) [false] ++ true :: l), 2,
        false :: pairs (n + 1) (2 * 1)⟩ := by
  refine (overflows.start n _ _ (one_dvd _) (by omega)).trans ((overflows.pass j _ _).trans
    ((overflows.turn _ _).reach.trans ?_))
  rw [show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega]
  have h₁ : overrun.Reach ⟨true :: l, 3, rep (4 * j + 4) [true] ++ pairs (n + 1) (2 * (2 ^ n - 1))⟩
      ⟨rep (4 * j + 4) [false] ++ true :: l, 3, pairs (n + 1) (2 * (2 ^ n - 1))⟩ :=
    Reach.right (fun _ _ => .of 1 rfl) _ _ _
  rw [pairs_even, pairs_full] at h₁ ⊢
  have h₂ : overrun.Reach ⟨rep (4 * j + 4) [false] ++ true :: l, 3,
      false :: true :: rep (2 * n + 1) [true]⟩
      ⟨true :: (rep (4 * j + 4) [false] ++ true :: l), 1, rep (2 * n + 2) [true] ++ [false]⟩ :=
    Reach.trans (.of 1 rfl) (Reach.unblank _ _ _)
  have h₃ := rise (2 * n + 2) (true :: (rep (4 * j + 4) [false] ++ true :: l)) []
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, ← rep_pair] at h₂ h₃
  have h₄ := overflows.backs (n + 1) (true :: (rep (4 * j + 4) [false] ++ true :: l)) [true]
  have h₅ : overrun.Reach (back (true :: (rep (4 * j + 4) [false] ++ true :: l)) 2
      (rep (n + 1) [false, true] ++ [true]))
      ⟨rep (4 * j) [false] ++ true :: l, 2,
        false :: (rep (3 + 1) [true] ++ pairs (n + 1) (2 * 0))⟩ := by
    rw [Nat.mul_zero, pairs_zero, Nat.add_comm (4 * j) 4, rep_add 4]
    exact .of 4 rfl
  have h₆ := overflows.write n 0 3 (rep (4 * j) [false] ++ true :: l) (one_dvd 0) hn
  refine Reach.trans ?_ (h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans h₆)))))
  rw [rep_cons (4 * j)]
  exact .of 1 rfl

/-- Several old digits `0` are used up. -/
theorem use₀s (n i : ℕ) : ∀ j u v, v + 2 * 2 ^ j = u + 2 * 2 ^ (j + i) → v < 2 ^ n →
    ∀ l, overrun.Reach ⟨rep j [false, false, false, true] ++ (rep (4 * i) [false] ++ l), 2,
        false :: pairs (n + 1) (2 * u)⟩
      ⟨rep (j + i) [false, false, false, true] ++ l, 2, false :: pairs (n + 1) (2 * v)⟩ := by
  induction i with
  | zero =>
    intro j u v huv _ l
    obtain rfl : v = u := by simpa using huv
    exact .refl _
  | succ i ih =>
    intro j u v huv hv l
    have hj := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : j + 1 ≤ j + (i + 1))
    rw [pow_succ] at hj
    have h₁ := overflows.use₀ n j u (one_dvd u) (by omega) (rep (4 * i) [false] ++ l)
    have h₂ := ih (j + 1) (u + 2 * 1 * 2 ^ j) v (by
      rw [show j + 1 + i = j + (i + 1) by ring, pow_succ 2 j]
      omega) hv l
    rw [show j + 1 + i = j + (i + 1) by ring] at h₂
    rw [show 4 * (i + 1) = 4 + 4 * i by ring, rep_add 4]
    exact h₁.trans h₂

/-- All old digits after the first `1` are used up, and the counter on the right stays below one
half. -/
theorem useUp (z : List Bool) : ∀ n j u, 2 * u + 4 * 2 ^ (j + z.length) + 4 ≤ 2 ^ n + 4 * 2 ^ j →
    ∃ n' u', u' % 2 = 0 ∧ 2 ≤ u' ∧ 2 * u' < 2 ^ n' ∧
      overrun.Reach ⟨rep j [false, false, false, true] ++ shifted₄ (z ++ [true]), 2,
        false :: pairs (n + 1) (2 * u)⟩ ⟨[], 2, false :: pairs (n' + 1) (2 * u')⟩ := by
  have pow : ∀ n j : ℕ, 2 ^ (n + 2 * j + 2) = 4 * (2 ^ j * 2 ^ j) * 2 ^ n := by
    intro n j
    ring
  have half : ∀ j : ℕ, 2 ^ (2 * j + 1) = 2 * (2 ^ j * 2 ^ j) := by
    intro j
    ring
  induction z with
  | nil =>
    intro n j u hu
    have hj := Nat.one_le_two_pow (n := j)
    simp only [List.length_nil, Nat.add_zero] at hu
    refine ⟨_, _, ?_, ?_, ?_, use₁ n j u (by omega) []⟩
    · rw [half, Nat.mul_assoc]
      omega
    · rw [half]
      have : 1 * 1 ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul hj hj
      nlinarith
    · rw [half, pow]
      have : 0 < 4 * (2 ^ j * 2 ^ j) := by positivity
      calc 2 * (2 * (2 ^ j * 2 ^ j) * (2 * u + 3)) = 4 * (2 ^ j * 2 ^ j) * (2 * u + 3) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) this
  | cons b z ih =>
    intro n j u hu
    have hj := Nat.one_le_two_pow (n := j)
    have hz := Nat.one_le_two_pow (n := z.length)
    have hjz : 2 ^ j ≤ 2 ^ j * 2 ^ z.length := Nat.le_mul_of_pos_right _ (by omega)
    rw [List.length_cons, show 2 ^ (j + (z.length + 1)) = 2 * (2 ^ j * 2 ^ z.length) by ring] at hu
    cases b with
    | false =>
      obtain ⟨n', u', h₁, h₂, h₃, h₄⟩ := ih n (j + 1) (u + 2 * 1 * 2 ^ j) (by
        rw [show 2 ^ (j + 1 + z.length) = 2 * (2 ^ j * 2 ^ z.length) by ring,
          show 2 ^ (j + 1) = 2 * 2 ^ j by ring]
        omega)
      exact ⟨n', u', h₁, h₂, h₃, (overflows.use₀ n j u (one_dvd u) (by omega) _).trans h₄⟩
    | true =>
      obtain ⟨n', u', h₁, h₂, h₃, h₄⟩ := ih (n + 2 * j + 2) 0 (2 ^ (2 * j + 1) * (2 * u + 3)) (by
        rw [pow, half, Nat.zero_add]
        generalize 2 ^ j = a at *
        generalize 2 ^ z.length = b at *
        generalize 2 ^ n = B at *
        have h₁ : 4 * (a * a) * (2 * u + 4 * (2 * (a * b)) + 4) ≤ 4 * (a * a) * (B + 4 * a) :=
          Nat.mul_le_mul_left _ hu
        have h₂ : a * a * a ≤ a * a * (a * b) := Nat.mul_le_mul_left _ hjz
        have h₃ : 1 ≤ a * a := Nat.mul_pos hj hj
        have h₄ : b ≤ a * a * (a * b) := by
          calc b = 1 * b := (Nat.one_mul b).symm
            _ ≤ a * a * a * b := Nat.mul_le_mul_right _ (Nat.mul_pos h₃ hj)
            _ = a * a * (a * b) := by ring
        rw [show 4 * 2 ^ 0 = 4 from rfl]
        linarith)
      exact ⟨n', u', h₁, h₂, h₃, (use₁ n j u (by omega) _).trans h₄⟩

theorem value_zeros (j : ℕ) (x : List Bool) : value (rep j [false] ++ x) = 2 ^ j * value x := by
  induction j with
  | zero => simp [rep]
  | succ j ih =>
    change 0 + 2 * value (rep j [false] ++ x) = _
    rw [ih]
    ring

/-- After an overflow all old digits are used up. -/
theorem finish (n j : ℕ) (z : List Bool) (hn : 8 * (2 ^ j * 2 ^ z.length) ≤ 2 ^ n) :
    ∃ n' u', u' % 2 = 0 ∧ 2 ≤ u' ∧ 2 * u' < 2 ^ n' ∧
      overrun.Reach ⟨false :: false :: false :: true ::
        (rep (4 * j) [false] ++ true :: digits₄ (z ++ [true])), 2, false :: pairs (n + 1) (2 * 1)⟩
        ⟨[], 2, false :: pairs (n' + 1) (2 * u')⟩ := by
  have hj := Nat.one_le_two_pow (n := j)
  have hz := Nat.one_le_two_pow (n := z.length)
  have hjz : 2 ^ j ≤ 2 ^ j * 2 ^ z.length := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨v, hv⟩ : ∃ v, v + 3 = 4 * 2 ^ j := ⟨4 * 2 ^ j - 3, by omega⟩
  have h₁ := use₀s n j 1 1 v (by rw [pow_one, Nat.add_comm 1 j, pow_succ 2 j]; omega) (by omega)
    (true :: digits₄ (z ++ [true]))
  obtain ⟨c, w, hw⟩ : ∃ c w, z ++ [true] = c :: w := by
    cases z with
    | nil => exact ⟨_, _, rfl⟩
    | cons c z => exact ⟨_, _, rfl⟩
  have h₂ := first₁ n (1 + j) v (by omega) (c :: digits₄ w)
  have h₃ : overrun.Reach
      ⟨false :: false :: c :: digits₄ w, 2, false :: pairs (n + 2 * (1 + j) + 1 + 1)
        (2 * (2 ^ (2 * (1 + j)) * (2 * (v + 1)) + (2 ^ (2 * (1 + j)) - 1)))⟩
      ⟨shifted₄ (z ++ [true]), 2, false :: pairs (n + 2 * (1 + j) + 1 + 1)
        (2 * (2 ^ (2 * (1 + j)) * (2 * (v + 1)) + (2 ^ (2 * (1 + j)) - 1)))⟩ := by
    rw [hw, shifted₄, ← digits₄_append]
    exact fun _ _ _ hC => ⟨0, hC.state, fun i => (hC.left i).trans
      (congrArg sym (getD_append_blank (false :: false :: c :: digits₄ w) i).symm), hC.right⟩
  obtain ⟨n', u', h₄, h₅, h₆, h₇⟩ := useUp z (n + 2 * (1 + j) + 1) 0
    (2 ^ (2 * (1 + j)) * (2 * (v + 1)) + (2 ^ (2 * (1 + j)) - 1)) (by
      have e : 2 ^ (2 * (1 + j)) = 4 * (2 ^ j * 2 ^ j) := by ring
      rw [show 2 ^ (n + 2 * (1 + j) + 1) = 8 * (2 ^ j * 2 ^ j) * 2 ^ n by ring, e, Nat.zero_add,
        show 4 * 2 ^ 0 = 4 from rfl]
      generalize 2 ^ j = a at *
      generalize 2 ^ z.length = b at *
      generalize 2 ^ n = B at *
      have h₁ : 1 ≤ a * a := Nat.mul_pos hj hj
      obtain ⟨U, hU⟩ : ∃ U, U + 1 = 4 * (a * a) * (2 * v + 3) :=
        ⟨4 * (a * a) * (2 * v + 3) - 1, Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))⟩
      have h₂ : 4 * (a * a) * (2 * (v + 1)) + (4 * (a * a) - 1) = U := by
        have : 4 * (a * a) * (2 * v + 3) = 4 * (a * a) * (2 * (v + 1)) + 4 * (a * a) := by ring
        omega
      rw [h₂]
      have h₃ : a * a * (v + 3) = a * a * (4 * a) := congrArg _ hv
      have h₄ : 8 * (a * a) * (8 * (a * b)) ≤ 8 * (a * a) * B := Nat.mul_le_mul_left _ hn
      have h₅ : 1 ≤ a * a * a := Nat.mul_pos h₁ hj
      have h₆ : a * a * a + b ≤ a * a * a * b + 1 := by nlinarith
      linarith)
  refine ⟨n', u', h₄, h₅, h₆, Reach.trans ?_ (h₁.trans (Reach.trans ?_ (h₂.trans (h₃.trans h₇))))⟩
  · exact .refl _
  · rw [hw]
    exact .refl _

theorem not_halts {M : Machine 5} (hM : overrun.Fits M) {q₀ : Fin 5} (n u : ℕ)
    (heven : u % 2 = 0) (hu₂ : 2 ≤ u) (hu : 2 * u < 2 ^ n)
    (start : overrun.Reach ⟨[], q₀, []⟩ ⟨[], 2, false :: pairs (n + 1) (2 * u)⟩) :
    ¬ HaltsIn M q₀ := by
  refine hM.not_halts (fun c => ∃ n u, u % 2 = 0 ∧ 2 ≤ u ∧ 2 * u < 2 ^ n ∧
    c = ⟨[], 2, false :: pairs (n + 1) (2 * u)⟩) ⟨_, start, n, u, heven, hu₂, hu, rfl⟩ ?_
  rintro _ ⟨n, u, heven, hu₂, hu, rfl⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    cases n with
    | zero => omega
    | succ m => exact ⟨m, rfl⟩
  have hm : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hm2 : 2 ^ m % 2 = 0 := by
    cases m with
    | zero => omega
    | succ m => rw [pow_succ]; omega
  obtain ⟨k, hk⟩ : ∃ k, u + 2 * 1 * k = 2 ^ (m + 1) - 2 := ⟨(2 ^ (m + 1) - 2 - u) / 2, by omega⟩
  obtain ⟨x, hx, hxy, h₁⟩ := overflows.count (m + 1) u k (one_dvd u) (by omega)
  obtain ⟨y, rfl⟩ := hxy.resolve_left fun h => by omega
  rw [hk] at h₁
  have hinc := value_inc (y ++ [true])
  rcases inc_split (y ++ [true]) with ⟨j, y', h₂, h₃⟩ | ⟨j, h₂, h₃⟩
  · obtain ⟨z, rfl⟩ : ∃ z, y' = z ++ [true] := by
      rcases List.eq_nil_or_concat y' with rfl | ⟨z, c, rfl⟩
      · exact absurd (List.append_inj_right' h₂ rfl) (by simp)
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h₂
        obtain rfl : true = c := by simpa using List.append_inj_right' h₂ rfl
        exact ⟨z, List.concat_eq_append⟩
    have hz := le_value_top z
    rw [h₃, value_zeros, hx, value, Bool.toNat_true] at hinc
    have hlt : 2 ^ (j + 1 + z.length) < 2 ^ m := by
      have h₄ : 2 ^ j * (2 * 2 ^ z.length) ≤ 2 ^ j * (1 + 2 * value (z ++ [true])) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [show 2 ^ (j + 1 + z.length) = 2 ^ j * (2 * 2 ^ z.length) by ring]
      omega
    have hle := Nat.pow_le_pow_right (by omega : 0 < 2)
      ((Nat.pow_lt_pow_iff_right (by omega)).mp hlt)
    obtain ⟨n', u', h₄, h₅, h₆, h₇⟩ := finish (m + 1) j z (by
      rw [show 2 ^ (j + 1 + z.length).succ = 4 * (2 ^ j * 2 ^ z.length) by
        rw [Nat.succ_eq_add_one]; ring] at hle
      omega)
    rw [h₂, digits₄_ones] at h₁
    exact ⟨_, h₁.trans₁ ((overflow (m + 1) j (by omega) _).trans h₇), n', u', h₄, h₅, h₆, rfl⟩
  · exfalso
    have h₄ := value_zeros j [true]
    rw [← h₃, hinc, hx, show value [true] = 1 from rfl, Nat.mul_one] at h₄
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
      cases m with
      | zero => omega
      | succ m => exact ⟨m, rfl⟩
    have h₅ : 2 ^ (m' + 1) = 2 * 2 ^ m' := by ring
    have h₆ := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ m' < 2 ^ j)
    have h₇ := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by omega : 2 ^ j < 2 ^ (m' + 1))
    omega

theorem not_halts₀ {M : Machine 5} (hM : overrun.Fits M) : ¬ HaltsIn M 0 :=
  not_halts hM 4 6 (by decide) (by decide) (by decide) (.of 65 (by decide +kernel))

theorem not_halts₂ {M : Machine 5} (hM : overrun.Fits M) : ¬ HaltsIn M 2 :=
  not_halts hM 11 152 (by decide) (by decide) (by decide) (.of 335 (by decide +kernel))

end overrun

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
