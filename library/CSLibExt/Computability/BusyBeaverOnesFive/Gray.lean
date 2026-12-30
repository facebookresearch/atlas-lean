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
# A machine that follows the Gray code

The tape is a list of numbers: the number `a` stands for `a` pairs `10`, and the numbers are
separated by single cells `1`. In one sweep the machine takes one from the last number, and it adds
one to the number before the last odd number. The parities of the numbers run through the Gray
code.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB---_0LC1RE_0LD1LC_1RA1LB_0RB0RA` -/
def gray : Program := Ten.at ⟨some (true, true, 1), none, some (false, false, 2),
  some (true, true, 4), some (false, false, 3), some (true, false, 2), some (true, true, 0),
  some (true, false, 1), some (false, true, 1), some (false, true, 0)⟩

namespace gray

/-- The cells of a list of numbers, last number first. -/
def line : List ℕ → List Bool
  | [] => []
  | [a] => rep a [false, true]
  | a :: b :: A => rep a [false, true] ++ true :: line (b :: A)

theorem line_cons (a : ℕ) {A : List ℕ} (hA : A ≠ []) :
    line (a :: A) = rep a [false, true] ++ true :: line A := by
  cases A with
  | nil => exact absurd rfl hA
  | cons b A => rfl

/-- Add one to the first number. -/
def inc : List ℕ → List ℕ
  | [] => []
  | b :: B => (b + 1) :: B

/-- The list after a sweep over the numbers `n :: A`. -/
def after : ℕ → List ℕ → List ℕ
  | n, [] => n :: if n % 2 = 0 then [0, 0] else [1, 0, 0]
  | n, a :: A => (n - 1) :: if n % 2 = 1 then (a + 1) :: A else inc (after a A)

/-- The sweep does not meet the number zero. -/
def Safe : ℕ → List ℕ → Prop
  | _, [] => True
  | n, a :: A => n % 2 = 1 ∨ 0 < n ∧ Safe a A

theorem after_ne_nil (n : ℕ) (A : List ℕ) : after n A ≠ [] := by
  cases A <;> simp [after]

theorem inc_ne_nil {A : List ℕ} (hA : A ≠ []) : inc A ≠ [] := by
  cases A with
  | nil => exact absurd rfl hA
  | cons b A => simp [inc]

theorem line_inc {A : List ℕ} (hA : A ≠ []) : line (inc A) = false :: true :: line A := by
  match A, hA with
  | [a], _ => rfl
  | a :: b :: A, _ => rfl

/-- The head moves to the left over an even number of pairs. -/
theorem toLeft₂ (m : ℕ) (l r : List Bool) :
    gray.Reach (back (rep (2 * m) [false, true] ++ l) 2 r)
      (back l 2 (rep (2 * m) [true, false] ++ r)) := by
  have h : gray.Reach (back (rep m [false, true, false, true] ++ l) 2 r)
      (back l 2 (rep m [true, false, true, false] ++ r)) :=
    Reach.back (fun _ _ => .of 4 rfl) _ _ _
  have e : ∀ a b : Bool, rep m [a, b, a, b] = rep (2 * m) [a, b] := by
    intro a b
    clear h
    induction m with
    | zero => rfl
    | succ m ih => rw [rep_succ, ih]; rfl
  rwa [e, e] at h

/-- The head moves to the right over pairs. -/
theorem toRight (m : ℕ) (l r : List Bool) : gray.Reach ⟨l, 1, rep m [true, false] ++ r⟩
    ⟨rep m [false, true] ++ l, 1, r⟩ :=
  Reach.right (fun _ _ => .of 2 rfl) _ _ _

theorem sweep (A : List ℕ) : ∀ n r, Safe n A →
    gray.Reach (back (line (n :: A)) 2 r) ⟨line (after n A), 1, r⟩ := by
  induction A with
  | nil =>
    intro n r _
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · have h₁ := toLeft₂ m [] r
      have h₂ := toRight (2 * m) [true, true] r
      rw [List.append_nil] at h₁
      rw [after, ite_eq_left (by omega)]
      exact h₁.trans (Reach.trans (.of 3 rfl) h₂)
    · have h₁ := toLeft₂ m [false, true] r
      have h₂ := toRight (2 * m + 1) [true, false, true, true, true] r
      rw [after, ite_eq_right (by omega)]
      have e : line [2 * m + 1] = rep (2 * m) [false, true] ++ [false, true] := by
        have := rep_append (2 * m) [false, true] []
        rw [List.append_nil, List.append_nil] at this
        exact this.symm
      rw [e]
      exact h₁.trans (Reach.trans (.of 15 rfl) h₂)
  | cons a A ih =>
    intro n r hn
    obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · obtain ⟨hm, hA⟩ := hn.resolve_left (by omega)
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h₁ := toLeft₂ (m + 1) (true :: line (a :: A)) r
      have h₂ := ih a (true :: (rep (2 * (m + 1)) [true, false] ++ r)) hA
      have h₃ := toRight (2 * m + 1) (true :: false :: true :: line (after a A)) r
      rw [after, ite_eq_right (by omega), line_cons _ (inc_ne_nil (after_ne_nil a A)),
        line_inc (after_ne_nil a A)]
      exact h₁.trans (Reach.trans (.of 1 rfl) (h₂.trans (Reach.trans (.of 3 rfl) h₃)))
    · have h₁ := toLeft₂ m (false :: true :: true :: line (a :: A)) r
      have h₂ := toRight (2 * m) (true :: false :: true :: line (a :: A)) r
      rw [after, ite_eq_left (by omega), line_cons (a := 2 * m + 1 - 1) (by simp)]
      have e₁ : line ((a + 1) :: A) = false :: true :: line (a :: A) :=
        line_inc (A := a :: A) (by simp)
      have e₂ : line ((2 * m + 1) :: a :: A) =
          rep (2 * m) [false, true] ++ false :: true :: true :: line (a :: A) := by
        rw [line, rep_cons₂]
        rfl
      rw [e₁, e₂]
      exact h₁.trans (Reach.trans (.of 5 rfl) h₂)

/-- The configuration with a list of numbers; the head is behind the last number. -/
def conf (A : List ℕ) : Conf := ⟨line A, 1, []⟩

/-- One is taken from the last number. -/
theorem tick {n : ℕ} {A : List ℕ} (hA : Safe n A) :
    gray.Reach₁ (conf (n :: A)) (conf (after n A)) :=
  Reach₁.trans (.of 0 rfl) ((sweep A n [false] hA).trans (Reach.blank _ [] _))

/-- The last number is zero and disappears. -/
theorem drop {a : ℕ} {A : List ℕ} (hA : Safe a A) :
    gray.Reach₁ (conf (0 :: a :: A)) (conf (inc (after a A))) := by
  have h := sweep A a [true, false] hA
  refine Reach₁.trans (.of 1 rfl) (h.trans ?_)
  rw [conf, line_inc (after_ne_nil a A)]
  exact .of 2 rfl

/-! ### Counting in the Gray code -/

/-- How often the digit with number `w` of the Gray code changes between `0` and `G`. -/
def ups (G w : ℕ) : ℕ := (G + 2 ^ w) / 2 ^ (w + 1)

theorem ups_half (G w : ℕ) : ups G (w + 1) = ups (G / 2) w := by
  rw [ups, ups, show 2 ^ (w + 1 + 1) = 2 * 2 ^ (w + 1) by ring, ← Nat.div_div_eq_div_mul,
    show G + 2 ^ (w + 1) = G + 2 * 2 ^ w by ring, Nat.add_mul_div_left _ _ (by omega)]

theorem ups_zero (G : ℕ) : ups G 0 = (G + 1) / 2 := rfl

theorem ups_mono {G H : ℕ} (h : G ≤ H) (w : ℕ) : ups G w ≤ ups H w :=
  Nat.div_le_div_right (by omega)

theorem ups_eq_zero {G w : ℕ} (h : G < 2 ^ w) : ups G w = 0 :=
  Nat.div_eq_of_lt (by rw [pow_succ]; omega)

/-- The numbers `S k, …, S 0`. -/
def dn (S : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [S 0]
  | k + 1 => S (k + 1) :: dn S k

theorem dn_congr {S T : ℕ → ℕ} {k : ℕ} (h : ∀ i ≤ k, S i = T i) : dn S k = dn T k := by
  induction k with
  | zero => rw [dn, dn, h 0 le_rfl]
  | succ k ih => rw [dn, dn, h _ le_rfl, ih fun i hi => h i (by omega)]

/-- The numbers after the Gray code has gone from `G` to `H` or back. -/
def go (S : ℕ → ℕ) (k G H i : ℕ) : ℕ := S i + (ups H (k - i) - ups G (k - i))

/-- The parities of the numbers are the digits of the Gray code of `c`. -/
def IsCode (S : ℕ → ℕ) (k c : ℕ) : Prop := ∀ i ≤ k, S i % 2 = ups c (k - i) % 2

/-- A number is zero only if its digit has not changed yet. -/
def IsPos (S : ℕ → ℕ) (k c : ℕ) : Prop := ∀ i ≤ k, 1 ≤ i → 0 < S i ∨ c < 2 ^ (k - i)

/-- One sweep changes one digit of the Gray code. -/
theorem after_dn (S : ℕ → ℕ) (k : ℕ) : ∀ n G c, (n + G) % 2 = 1 → (c = G ∨ c = G + 1) →
    G + 1 < 2 ^ (k + 1) → 0 < n → IsCode S k c → IsPos S k c →
    Safe n (dn S k) ∧ after n (dn S k) = (n - 1) :: dn (go S k G (G + 1)) k := by
  induction k with
  | zero =>
    intro n G c hn hc hG _ _ _
    obtain rfl : G = 0 := by omega
    refine ⟨.inl (by omega), ?_⟩
    rw [dn, after, ite_eq_left (by omega)]
    rfl
  | succ k ih =>
    intro n G c hn hc hG hn0 hcode hpos
    obtain ⟨g, rfl | rfl⟩ : ∃ g, G = 2 * g ∨ G = 2 * g + 1 := ⟨G / 2, by omega⟩
    · refine ⟨.inl (by omega), ?_⟩
      rw [dn, after, ite_eq_left (by omega), dn]
      congr 2
      · rw [go, Nat.sub_self, ups_zero, ups_zero]
        omega
      · refine dn_congr fun i hi => ?_
        rw [go, show k + 1 - i = k - i + 1 by omega, ups_half, ups_half,
          show (2 * g + 1) / 2 = 2 * g / 2 by omega, Nat.sub_self, Nat.add_zero]
    · have h₀ := hcode (k + 1) le_rfl
      rw [Nat.sub_self, ups_zero] at h₀
      have h₁ := hpos (k + 1) le_rfl (by omega)
      rw [Nat.sub_self, pow_zero] at h₁
      obtain ⟨hs, ha⟩ := ih (S (k + 1)) g (c / 2) (by omega) (by omega)
        (by rw [pow_succ] at hG; omega) (by omega)
        (fun i hi => by
          rw [hcode i (by omega), show k + 1 - i = k - i + 1 by omega, ups_half])
        (fun i hi hi1 => by
          have := hpos i (by omega) hi1
          rw [show k + 1 - i = k - i + 1 by omega, pow_succ] at this
          omega)
      refine ⟨.inr ⟨hn0, hs⟩, ?_⟩
      rw [dn, after, ite_eq_right (by omega), ha, inc, dn]
      congr 2
      · rw [go, Nat.sub_self, ups_zero, ups_zero]
        omega
      · refine dn_congr fun i hi => ?_
        rw [go, go, show k + 1 - i = k - i + 1 by omega, ups_half, ups_half,
          show (2 * g + 1 + 1) / 2 = g + 1 by omega, show (2 * g + 1) / 2 = g by omega]

theorem go_go (S : ℕ → ℕ) (k : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    go (go S k a b) k b c i = go S k a c i := by
  have := ups_mono hab (k - i)
  have := ups_mono hbc (k - i)
  simp only [go]
  omega

theorem go_go' (S : ℕ → ℕ) (k : ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (i : ℕ) :
    go (go S k b c) k a b i = go S k a c i := by
  have := ups_mono hab (k - i)
  have := ups_mono hbc (k - i)
  simp only [go]
  omega

theorem go_self (S : ℕ → ℕ) (k a i : ℕ) : go S k a a i = S i := by simp [go]

theorem IsCode.up {S : ℕ → ℕ} {k a b : ℕ} (hab : a ≤ b) (h : IsCode S k a) :
    IsCode (go S k a b) k b := by
  intro i hi
  have := ups_mono hab (k - i)
  have := h i hi
  rw [go]
  omega

theorem IsCode.down {S : ℕ → ℕ} {k a b : ℕ} (hab : a ≤ b) (h : IsCode S k b) :
    IsCode (go S k a b) k a := by
  intro i hi
  have := ups_mono hab (k - i)
  have := h i hi
  rw [go]
  omega

theorem IsPos.up {S : ℕ → ℕ} {k a b : ℕ} (h : IsPos S k a) :
    IsPos (go S k a b) k b := by
  intro i hi hi1
  rw [go]
  rcases h i hi hi1 with h | h
  · exact .inl (by omega)
  · rcases Nat.lt_or_ge b (2 ^ (k - i)) with hb | hb
    · exact .inr hb
    · left
      rw [ups_eq_zero h]
      have : 0 < ups b (k - i) := Nat.div_pos (by rw [pow_succ]; omega) (Nat.two_pow_pos _)
      omega

theorem IsPos.down {S : ℕ → ℕ} {k a b : ℕ} (hab : a ≤ b) (h : IsPos S k b) :
    IsPos (go S k a b) k a := by
  intro i hi hi1
  rw [go]
  rcases h i hi hi1 with h | h
  · exact .inl (by omega)
  · exact .inr (by omega)

/-- Several sweeps in which the Gray code is counted up. -/
theorem ticks_up (S : ℕ → ℕ) (k n G : ℕ) (hn : (n + G) % 2 = 1) (hcode : IsCode S k G)
    (hpos : IsPos S k G) (t : ℕ) (ht : t ≤ n) (hG : G + t < 2 ^ (k + 1)) :
    gray.Reach (conf (n :: dn S k)) (conf ((n - t) :: dn (go S k G (G + t)) k)) := by
  induction t with
  | zero =>
    rw [Nat.sub_zero, Nat.add_zero, dn_congr fun i _ => go_self S k G i]
    exact .refl _
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := after_dn (go S k G (G + t)) k (n - t) (G + t) (G + t) (by omega) (.inl rfl)
      (by omega) (by omega) (hcode.up (by omega)) hpos.up
    have h₃ := tick h₁
    rw [h₂, dn_congr fun i _ => go_go S k (by omega) (by omega) i] at h₃
    exact (ih (by omega) (by omega)).trans h₃.reach

/-- Several sweeps in which the Gray code is counted down. -/
theorem ticks_down (S : ℕ → ℕ) (k n G : ℕ) (hn : (n + G) % 2 = 0) (hcode : IsCode S k G)
    (hpos : IsPos S k G) (hG : G < 2 ^ (k + 1)) (t : ℕ) (ht : t ≤ n) (htG : t ≤ G) :
    gray.Reach (conf (n :: dn S k)) (conf ((n - t) :: dn (go S k (G - t) G) k)) := by
  induction t with
  | zero =>
    rw [Nat.sub_zero, Nat.sub_zero, dn_congr fun i _ => go_self S k G i]
    exact .refl _
  | succ t ih =>
    obtain ⟨h₁, h₂⟩ := after_dn (go S k (G - t) G) k (n - t) (G - (t + 1)) (G - t) (by omega)
      (.inr (by omega)) (by omega) (by omega) (hcode.down (by omega)) (hpos.down (by omega))
    have h₃ := tick h₁
    rw [h₂, show G - (t + 1) + 1 = G - t by omega,
      dn_congr fun i _ => go_go' S k (by omega) (by omega) i] at h₃
    exact (ih (by omega) (by omega)).trans h₃.reach

/-- The last number is zero and disappears, and one more digit of the Gray code changes. -/
theorem drop_dn (S : ℕ → ℕ) (k G c : ℕ) (hG : G % 2 = 1) (hc : c = G ∨ c = G + 1)
    (hG2 : G + 1 < 2 ^ (k + 2)) (hcode : IsCode S (k + 1) c) (hpos : IsPos S (k + 1) c) :
    gray.Reach₁ (conf (0 :: dn S (k + 1))) (conf (dn (go S (k + 1) G (G + 1)) (k + 1))) := by
  obtain ⟨g, rfl⟩ : ∃ g, G = 2 * g + 1 := ⟨G / 2, by omega⟩
  have h₀ := hcode (k + 1) le_rfl
  rw [Nat.sub_self, ups_zero] at h₀
  have h₁ := hpos (k + 1) le_rfl (by omega)
  rw [Nat.sub_self, pow_zero] at h₁
  obtain ⟨hs, ha⟩ := after_dn S k (S (k + 1)) g (c / 2) (by omega) (by omega)
    (by rw [pow_succ] at hG2; omega) (by omega)
    (fun i hi => by
      rw [hcode i (by omega), show k + 1 - i = k - i + 1 by omega, ups_half])
    (fun i hi hi1 => by
      have := hpos i (by omega) hi1
      rw [show k + 1 - i = k - i + 1 by omega, pow_succ] at this
      omega)
  have h₂ := drop hs
  rw [ha, inc] at h₂
  have e : dn (go S (k + 1) (2 * g + 1) (2 * g + 1 + 1)) (k + 1) =
      (S (k + 1) - 1 + 1) :: dn (go S k g (g + 1)) k := by
    rw [dn]
    congr 1
    · rw [go, Nat.sub_self, ups_zero, ups_zero]
      omega
    · refine dn_congr fun i hi => ?_
      rw [go, go, show k + 1 - i = k - i + 1 by omega, ups_half, ups_half,
        show (2 * g + 1 + 1) / 2 = g + 1 by omega, show (2 * g + 1) / 2 = g by omega]
  rw [e]
  exact h₂

/-- The last number is used up while the Gray code is counted up. -/
theorem phase_up (S : ℕ → ℕ) (k n G : ℕ) (hn : (n + G) % 2 = 1) (hcode : IsCode S (k + 1) G)
    (hpos : IsPos S (k + 1) G) (hG : G + n + 1 < 2 ^ (k + 2)) :
    gray.Reach₁ (conf (n :: dn S (k + 1))) (conf (dn (go S (k + 1) G (G + n + 1)) (k + 1))) := by
  have h₁ := ticks_up S (k + 1) n G hn hcode hpos n le_rfl (show G + n < 2 ^ (k + 2) by omega)
  have h₂ := drop_dn (go S (k + 1) G (G + n)) k (G + n) (G + n) (by omega) (.inl rfl) (by omega)
    (hcode.up (by omega)) hpos.up
  rw [dn_congr fun i _ => go_go S (k + 1) (by omega) (by omega) i] at h₂
  rw [Nat.sub_self] at h₁
  exact h₁.trans₁ h₂

/-- The last number is used up while the Gray code is counted down. -/
theorem phase_down (S : ℕ → ℕ) (k n G : ℕ) (hG1 : G % 2 = 1) (hcode : IsCode S (k + 1) (G + n + 1))
    (hpos : IsPos S (k + 1) (G + n + 1)) (hG : G + n + 1 < 2 ^ (k + 2)) :
    gray.Reach₁ (conf (n :: dn S (k + 1))) (conf (dn (go S (k + 1) G (G + n + 1)) (k + 1))) := by
  have h₁ := ticks_down S (k + 1) n (G + n + 1) (by omega) hcode hpos hG n le_rfl (by omega)
  rw [Nat.sub_self, show G + n + 1 - n = G + 1 by omega] at h₁
  have h₂ := drop_dn (go S (k + 1) (G + 1) (G + n + 1)) k G (G + 1) hG1 (.inr rfl) (by omega)
    (hcode.down (by omega)) (hpos.down (by omega))
  rw [dn_congr fun i _ => go_go' S (k + 1) (by omega) (by omega) i] at h₂
  exact h₁.trans₁ h₂

/-! ### Sweeps to the left end of the tape -/

/-- The numbers after a sweep over even numbers. -/
def shift₂ (S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => S 0 + 1
  | i + 3 => S (i + 1)

/-- The numbers after a sweep over numbers of which only the first is odd. -/
def shift₃ (S : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => S 0 + 1
  | i + 4 => S (i + 1)

theorem after_even (S : ℕ → ℕ) (k : ℕ) (heven : ∀ i ≤ k, S i % 2 = 0)
    (hpos : ∀ i ≤ k, 1 ≤ i → 0 < S i) (n : ℕ) (hn : n % 2 = 0) (hn0 : 0 < n) :
    Safe n (dn S k) ∧ after n (dn S k) = (n - 1) :: dn (shift₂ S) (k + 2) := by
  induction k generalizing n with
  | zero =>
    refine ⟨.inr ⟨hn0, trivial⟩, ?_⟩
    rw [dn, after, ite_eq_right (by omega), after, ite_eq_left (heven 0 le_rfl)]
    rfl
  | succ k ih =>
    obtain ⟨hs, ha⟩ := ih (fun i hi => heven i (by omega)) (fun i hi => hpos i (by omega))
      (S (k + 1)) (heven _ le_rfl) (hpos _ le_rfl (by omega))
    refine ⟨.inr ⟨hn0, hs⟩, ?_⟩
    rw [dn, after, ite_eq_right (by omega), ha, inc,
      Nat.sub_add_cancel (hpos _ le_rfl (by omega))]
    rfl

theorem after_odd (S : ℕ → ℕ) (k : ℕ) (h0 : S 0 % 2 = 1) (heven : ∀ i ≤ k, 1 ≤ i → S i % 2 = 0)
    (hpos : ∀ i ≤ k, 1 ≤ i → 0 < S i) (n : ℕ) (hn : n % 2 = 0) (hn0 : 0 < n) :
    Safe n (dn S k) ∧ after n (dn S k) = (n - 1) :: dn (shift₃ S) (k + 3) := by
  induction k generalizing n with
  | zero =>
    refine ⟨.inr ⟨hn0, trivial⟩, ?_⟩
    rw [dn, after, ite_eq_right (by omega), after, ite_eq_right (by omega)]
    rfl
  | succ k ih =>
    obtain ⟨hs, ha⟩ := ih (fun i hi => heven i (by omega)) (fun i hi => hpos i (by omega))
      (S (k + 1)) (heven _ le_rfl (by omega)) (hpos _ le_rfl (by omega))
    refine ⟨.inr ⟨hn0, hs⟩, ?_⟩
    rw [dn, after, ite_eq_right (by omega), ha, inc,
      Nat.sub_add_cancel (hpos _ le_rfl (by omega))]
    rfl

theorem ups_top {k w : ℕ} (hw : w < k) : ups (2 ^ k - 1) w = 2 ^ (k - 1 - w) := by
  have h₁ : 2 ^ k = 2 ^ (k - 1 - w) * 2 ^ (w + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h₂ := Nat.one_le_two_pow (n := w)
  have h₃ := Nat.one_le_two_pow (n := k)
  rw [ups, show 2 ^ k - 1 + 2 ^ w = 2 ^ w - 1 + 2 ^ k by omega, h₁,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by rw [pow_succ]; omega),
    Nat.zero_add]

/-- The Gray code of `2 ^ k - 1` read from the other end. -/
theorem ups_sub {k w x : ℕ} (hw : w < k) (hx : x < 2 ^ k) :
    ups (2 ^ k - 1) w = ups (2 ^ k - 1 - x) w + ups x w := by
  have h₁ : 2 ^ k = 2 ^ (k - 1 - w) * 2 ^ (w + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [ups_top hw, ups, ups]
  generalize 2 ^ (k - 1 - w) = m at *
  rw [h₁] at hx ⊢
  have h₂ : 0 < 2 ^ (w + 1) := Nat.two_pow_pos _
  have h₃ : 2 ^ (w + 1) = 2 * 2 ^ w := by ring
  generalize 2 ^ (w + 1) = b at *
  generalize 2 ^ w = a at *
  have h₄ := Nat.div_add_mod (x + a) b
  have h₅ := Nat.mod_lt (x + a) h₂
  generalize (x + a) / b = z at *
  generalize (x + a) % b = y at *
  have hz : z ≤ m := by
    by_contra hz
    have : b * (m + 1) ≤ b * z := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ, Nat.mul_comm b m] at this
    omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hz
  have : (z + d) * b - 1 - x + a = b * d + (b - 1 - y) := by
    have : (z + d) * b = b * z + b * d := by ring
    omega
  rw [this, Nat.mul_add_div h₂, Nat.div_eq_of_lt (by omega)]
  omega

theorem ups_add {k w x : ℕ} (hw : w < k) : ups (2 ^ k + x) w = 2 ^ (k - 1 - w) + ups x w := by
  have h₁ : 2 ^ k = 2 ^ (k - 1 - w) * 2 ^ (w + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [ups, ups, h₁, Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _)]

theorem ups_double (x w : ℕ) : ups (2 * x) (w + 1) = ups x w := by
  rw [ups_half, Nat.mul_div_cancel_left _ (by omega)]

theorem IsCode.tail {S : ℕ → ℕ} {k c : ℕ} (h : IsCode S (k + 1) c) : IsCode S k (c / 2) :=
  fun i hi => by rw [h i (by omega), show k + 1 - i = k - i + 1 by omega, ups_half]

theorem IsPos.tail {S : ℕ → ℕ} {k c : ℕ} (h : IsPos S (k + 1) c) : IsPos S k (c / 2) := by
  intro i hi hi1
  have := h i (by omega) hi1
  rw [show k + 1 - i = k - i + 1 by omega, pow_succ] at this
  omega

theorem isCode_shift₂ {S : ℕ → ℕ} {k : ℕ} (heven : ∀ i, i + 2 ≤ k + 1 → S i % 2 = 0) :
    IsCode (shift₂ S) (k + 1) (2 ^ k - 1) := by
  have hk := Nat.one_le_two_pow (n := k)
  intro i hi
  match i with
  | 0 => rw [ups_eq_zero (by rw [Nat.sub_zero, pow_succ]; omega)]; rfl
  | 1 => rw [Nat.add_sub_cancel, ups_eq_zero (by omega)]; rfl
  | 2 =>
    have := heven 0 hi
    rw [ups_top (by omega), show k - 1 - (k + 1 - 2) = 0 by omega, shift₂]
    omega
  | i + 3 =>
    have := heven (i + 1) hi
    rw [ups_top (by omega), show k - 1 - (k + 1 - (i + 3)) = i + 1 by omega, shift₂, pow_succ]
    omega

theorem isPos_shift₂ {S : ℕ → ℕ} {k : ℕ} (hpos : ∀ i, i + 2 ≤ k + 1 → 1 ≤ i → 0 < S i) :
    IsPos (shift₂ S) (k + 1) (2 ^ k - 1) := by
  have hk := Nat.one_le_two_pow (n := k)
  intro i hi hi1
  match i with
  | 0 => omega
  | 1 => exact .inr (by rw [Nat.add_sub_cancel]; omega)
  | 2 => exact .inl (Nat.succ_pos _)
  | i + 3 => exact .inl (hpos (i + 1) hi (by omega))

/-- The first of three phases: the Gray code is counted down. -/
theorem first_phase (S : ℕ → ℕ) (k : ℕ) (heven : ∀ i ≤ k + 2, S i % 2 = 0)
    (hpos : ∀ i ≤ k + 1, 1 ≤ i → 0 < S i) (hS : S (k + 2) < 2 ^ (k + 2)) :
    gray.Reach₁ (conf (dn S (k + 2))) (conf (dn (go (shift₂ S) (k + 3)
      (2 ^ (k + 2) - 1 - S (k + 2)) (2 ^ (k + 2) - 1)) (k + 3))) := by
  rcases Nat.eq_zero_or_pos (S (k + 2)) with h0 | h0
  · obtain ⟨hs, ha⟩ := after_even S k (fun i hi => heven i (by omega))
      (fun i hi => hpos i (by omega)) (S (k + 1)) (heven _ (by omega)) (hpos _ le_rfl (by omega))
    have h₁ := drop hs
    rw [ha, inc, Nat.sub_add_cancel (hpos _ le_rfl (by omega))] at h₁
    rw [h0, Nat.sub_zero, dn_congr fun i _ => go_self (shift₂ S) (k + 3) _ i, dn, h0]
    exact h₁
  · have h2 := heven _ le_rfl
    obtain ⟨hs, ha⟩ := after_even S (k + 1) (fun i hi => heven i (by omega))
      (fun i hi => hpos i (by omega)) (S (k + 2)) h2 h0
    have h₁ := tick hs
    rw [ha] at h₁
    have hk : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    have e : 2 ^ (k + 2) - 1 - S (k + 2) + (S (k + 2) - 1) + 1 = 2 ^ (k + 2) - 1 := by omega
    have h₂ := phase_down (shift₂ S) (k + 2) (S (k + 2) - 1) (2 ^ (k + 2) - 1 - S (k + 2))
      (by omega)
      (by rw [e]; exact isCode_shift₂ fun i hi => heven i (by omega))
      (by rw [e]; exact isPos_shift₂ fun i hi => hpos i (by omega))
      (by rw [e, show 2 ^ (k + 2 + 2) = 4 * 2 ^ (k + 2) by ring]; omega)
    rw [e] at h₂
    exact h₁.trans h₂.reach

/-- What one round of three phases does to the halves of the numbers. -/
structure Round (k : ℕ) (s t : ℕ → ℕ) : Prop where
  pos : ∀ i ≤ k + 2, 1 ≤ i → 0 < s i
  last : s (k + 3) < 2 ^ (k + 2)
  prev : s (k + 2) < 3 * 2 ^ (k + 1)
  zero : t 0 = (3 * 2 ^ (k + 1) + s (k + 2)) / 2 ^ (k + 3)
  one : t 1 = 1 + s (k + 2) / 2 ^ (k + 2)
  two : t 2 = s 0 + 1 + ups (s (k + 3)) (k + 1) + ups (s (k + 2)) k
  more : ∀ i, i + 1 ≤ k →
    t (i + 3) = s (i + 1) + 2 ^ i + ups (s (k + 3)) (k - i) + ups (s (k + 2)) (k - 1 - i)
  top : t (k + 3) + 2 ^ k = s (k + 1) + ups (s (k + 3)) 0

theorem ups_quot (k g : ℕ) : ups (2 ^ (k + 1) + g) (k + 1) = 1 + g / 2 ^ (k + 2) ∧
    ups (2 ^ (k + 1) + g) (k + 2) = (3 * 2 ^ (k + 1) + g) / 2 ^ (k + 3) := by
  constructor
  · rw [ups, show 2 ^ (k + 1) + g + 2 ^ (k + 1) = g + 2 ^ (k + 1 + 1) by ring,
      Nat.add_div_right _ (Nat.two_pow_pos _), Nat.add_comm]
  · rw [ups, show 2 ^ (k + 1) + g + 2 ^ (k + 2) = 3 * 2 ^ (k + 1) + g by ring]

theorem Round.reach {k : ℕ} {s t : ℕ → ℕ} (h : Round k s t) :
    gray.Reach₁ (conf (dn (fun i => 2 * s i) (k + 3))) (conf (dn (fun i => 2 * t i) (k + 3))) := by
  have hlast := h.last
  have hprev := h.prev
  have hB := Nat.one_le_two_pow (n := k)
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have p4 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  set S : ℕ → ℕ := fun i => 2 * s i with hSdef
  have h₁ := first_phase S (k + 1) (fun i _ => by simp [hSdef])
    (fun i hi hi1 => by have := h.pos i hi hi1; simp only [hSdef]; omega)
    (by simp only [hSdef]; rw [show k + 1 + 2 = k + 3 from rfl]; omega)
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 3 = k + 4 from rfl] at h₁
  have hS : S (k + 3) = 2 * s (k + 3) := rfl
  have hc₁ : IsCode (shift₂ S) (k + 4) (2 ^ (k + 3) - 1) :=
    isCode_shift₂ (k := k + 3) fun i _ => by simp [hSdef]
  have hp₁ : IsPos (shift₂ S) (k + 4) (2 ^ (k + 3) - 1) :=
    isPos_shift₂ (k := k + 3) fun i hi hi1 => by
      have := h.pos i (by omega) hi1
      simp only [hSdef]
      omega
  replace hc₁ := (hc₁.down (Nat.sub_le (2 ^ (k + 3) - 1) (S (k + 3)))).tail
  replace hp₁ := (hp₁.down (Nat.sub_le (2 ^ (k + 3) - 1) (S (k + 3)))).tail
  rw [show (2 ^ (k + 3) - 1 - S (k + 3)) / 2 = 2 ^ (k + 2) - 1 - s (k + 3) by omega] at hc₁ hp₁
  set Y₁ := go (shift₂ S) (k + 4) (2 ^ (k + 3) - 1 - S (k + 3)) (2 ^ (k + 3) - 1) with hY₁
  have hY₁i : ∀ i, 2 ≤ i → i ≤ k + 4 → Y₁ i = shift₂ S i + ups (S (k + 3)) (k + 4 - i) := by
    intro i hi hik
    rw [hY₁, go, ups_sub (x := S (k + 3)) (by omega) (by omega), Nat.add_sub_cancel_left]
  have hY₁0 : Y₁ 0 = 0 := by
    rw [hY₁, go, ups_eq_zero (G := 2 ^ (k + 3) - 1) (by rw [Nat.sub_zero]; omega), Nat.zero_sub]
    rfl
  have hY₁1 : Y₁ 1 = 0 := by
    rw [hY₁, go, ups_eq_zero (G := 2 ^ (k + 3) - 1)
      (by rw [show k + 4 - 1 = k + 3 by omega]; omega), Nat.zero_sub]
    rfl
  have hn₁ : Y₁ (k + 4) = 2 * s (k + 2) + s (k + 3) := by
    rw [hY₁i _ (by omega) le_rfl, Nat.sub_self, ups_zero, hS,
      show shift₂ S (k + 4) = 2 * s (k + 2) from rfl]
    omega
  have h₂ := phase_up Y₁ (k + 2) (Y₁ (k + 4)) (2 ^ (k + 2) - 1 - s (k + 3)) (by omega) hc₁ hp₁
    (by rw [show k + 2 + 2 = k + 4 from rfl]; omega)
  rw [show 2 ^ (k + 2) - 1 - s (k + 3) + Y₁ (k + 4) + 1 = 2 ^ (k + 2) + 2 * s (k + 2) by omega,
    show k + 2 + 1 = k + 3 from rfl] at h₂
  have hc₂ := hc₁.up (b := 2 ^ (k + 2) + 2 * s (k + 2)) (by omega)
  have hp₂ := hp₁.up (b := 2 ^ (k + 2) + 2 * s (k + 2))
  set Y₂ := go Y₁ (k + 3) (2 ^ (k + 2) - 1 - s (k + 3)) (2 ^ (k + 2) + 2 * s (k + 2)) with hY₂
  have hY₂i : ∀ i, 2 ≤ i → i ≤ k + 3 →
      Y₂ i = Y₁ i + (ups (2 * s (k + 2)) (k + 3 - i) + ups (s (k + 3)) (k + 3 - i)) := by
    intro i hi hik
    have e₁ := ups_sub (x := s (k + 3)) (show k + 3 - i < k + 2 by omega) (by omega)
    rw [ups_top (by omega)] at e₁
    rw [hY₂, go, ups_add (by omega)]
    omega
  have hz : ∀ i, i ≤ 1 → ups (2 ^ (k + 2) - 1 - s (k + 3)) (k + 3 - i) = 0 := by
    intro i hi
    refine ups_eq_zero (Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by omega)
      (show k + 2 ≤ k + 3 - i by omega)))
    omega
  have hY₂1 : Y₂ 1 = 1 + s (k + 2) / 2 ^ (k + 2) := by
    rw [hY₂, go, hY₁1, hz 1 le_rfl, show 2 ^ (k + 2) + 2 * s (k + 2) =
      2 * (2 ^ (k + 1) + s (k + 2)) by omega, show k + 3 - 1 = k + 1 + 1 by omega, ups_double,
      (ups_quot k _).1, Nat.zero_add, Nat.sub_zero]
  have hY₂0 : Y₂ 0 = (3 * 2 ^ (k + 1) + s (k + 2)) / 2 ^ (k + 3) := by
    rw [hY₂, go, hY₁0, hz 0 (by omega), show 2 ^ (k + 2) + 2 * s (k + 2) =
      2 * (2 ^ (k + 1) + s (k + 2)) by omega, show k + 3 - 0 = k + 2 + 1 by omega, ups_double,
      (ups_quot k _).2, Nat.zero_add, Nat.sub_zero]
  have htop : Y₂ (k + 3) = 2 * t (k + 3) + (2 ^ (k + 1) + s (k + 2)) := by
    have := h.top
    rw [hY₂i _ (by omega) le_rfl, hY₁i _ (by omega) (by omega), Nat.sub_self,
      show k + 4 - (k + 3) = 0 + 1 by omega, hS, ups_double, ups_zero (2 * s (k + 2)),
      show shift₂ S (k + 3) = 2 * s (k + 1) from rfl]
    omega
  replace hc₂ := hc₂.tail
  replace hp₂ := hp₂.tail
  rw [show (2 ^ (k + 2) + 2 * s (k + 2)) / 2 = 2 ^ (k + 1) + s (k + 2) by omega] at hc₂ hp₂
  have h₃ := ticks_down Y₂ (k + 2) (Y₂ (k + 3)) (2 ^ (k + 1) + s (k + 2)) (by omega) hc₂ hp₂
    (by rw [show k + 2 + 1 = k + 3 from rfl]; omega) (2 ^ (k + 1) + s (k + 2)) (by omega) le_rfl
  refine h₁.trans (h₂.reach.trans ?_)
  have e : dn (fun i => 2 * t i) (k + 3) = (Y₂ (k + 3) - (2 ^ (k + 1) + s (k + 2))) ::
      dn (go Y₂ (k + 2) (2 ^ (k + 1) + s (k + 2) - (2 ^ (k + 1) + s (k + 2)))
        (2 ^ (k + 1) + s (k + 2))) (k + 2) := by
    rw [dn]
    congr 1
    · change 2 * t (k + 3) = _
      omega
    · refine dn_congr fun i hi => ?_
      have hzero : ups 0 (k + 2 - i) = 0 := ups_eq_zero (Nat.two_pow_pos _)
      rw [Nat.sub_self, go, hzero, Nat.sub_zero]
      match i with
      | 0 =>
        have := h.zero
        rw [hY₂0, Nat.sub_zero, (ups_quot k _).2, ← this, Nat.two_mul]
      | 1 =>
        have := h.one
        rw [hY₂1, show k + 2 - 1 = k + 1 by omega, (ups_quot k _).1, ← this, Nat.two_mul]
      | 2 =>
        have := h.two
        rw [hY₂i _ le_rfl (by omega), hY₁i _ le_rfl (by omega), hS,
          show k + 4 - 2 = k + 1 + 1 by omega, show k + 3 - 2 = k + 1 by omega, ups_double,
          ups_double, show k + 2 - 2 = k by omega, ups_add (by omega),
          show k + 1 - 1 - k = 0 by omega, show shift₂ S 2 = 2 * s 0 + 1 from rfl]
        omega
      | i + 3 =>
        have := h.more i (by omega)
        rw [hY₂i _ (by omega) (by omega), hY₁i _ (by omega) (by omega), hS,
          show k + 4 - (i + 3) = k - i + 1 by omega,
          show k + 3 - (i + 3) = k - 1 - i + 1 by omega, ups_double, ups_double,
          show k + 2 - (i + 3) = k - 1 - i by omega, show k - 1 - i + 1 = k - i by omega,
          ups_add (by omega), show k + 1 - 1 - (k - 1 - i) = i + 1 by omega, pow_succ,
          show shift₂ S (i + 3) = 2 * s (i + 1) from rfl]
        omega
  rw [e]
  exact h₃

end gray

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
