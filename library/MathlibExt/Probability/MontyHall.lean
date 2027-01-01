/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Monty Hall with n doors: switching wins with the same probability against every host

A car is behind one of $n$ doors, each with probability $1/n$, and the player picks a door. The
host, who knows where the car is, then opens $k$ of the other doors, never the car's, with
$k + 2 \le n$; the player may keep the door or switch to one of the other closed doors, chosen
uniformly. The host may follow any rule, deterministic or random, which may depend on where the car
is. Whatever the rule, switching wins with probability $(n - 1)/(n(n - k - 1))$ and keeping the door
with probability $1/n$, so switching is better exactly when the host opens at least one door.

* `IsHostRule`, `switchWin`, `stayWin`: a rule of the host as weights on the sets of doors he may
  open given the car, and the probabilities that switching and keeping the door win.
* `exists_isHostRule`: for $k + 2 \le n$, the host has a rule that opens $k$ doors.
* `switchWin_eq`: for $k + 2 \le n$ and every rule of the host that opens $k$ doors, switching wins
  with probability $(n - 1)/(n(n - k - 1))$.
* `stayWin_eq`: for every rule of the host, keeping the door wins with probability $1/n$.
* `stayWin_lt_switchWin_iff`: for $k + 2 \le n$ and every rule of the host that opens $k$ doors,
  switching wins more often than keeping the door exactly when $k \ge 1$.

**Reading.** With $3$ doors and one door opened, switching wins with probability $2/3$; with $100$
doors and $98$ opened, with probability $99/100$; with no door opened, it wins with probability
$1/n$, as keeping the door does (tests).

## References

* S. Selvin, *A problem in probability* (letter to the editor), The American Statistician 29 (1975).
-/

@[expose] public section

namespace MathlibExt.Probability.MontyHall

open Finset

/-- **A rule of the host that opens $k$ doors.** Let the doors be numbered $0, \dots, n - 1$ and let
the player's door be $d$. A rule gives, for each door $c$ of the car and each set $S$ of doors, the
probability $h(c, S) \ge 0$ that the host opens exactly the doors of $S$; it is $0$ unless $S$ has
$k$ doors and contains neither $d$ nor $c$, and $\sum_S h(c, S) = 1$ for each $c$. Every
deterministic or random rule that may depend on the car is of this form. Such a rule exists when
$k + 2 \le n$.

Source: introduced here, as notation. -/
def IsHostRule {n : ℕ} (k : ℕ) (d : Fin n) (h : Fin n → Finset (Fin n) → ℝ) : Prop :=
  (∀ c S, 0 ≤ h c S) ∧ (∀ c S, h c S ≠ 0 → #S = k ∧ d ∉ S ∧ c ∉ S) ∧ ∀ c, ∑ S, h c S = 1

/-- **For $k + 2 \le n$ and every door $d$ of the player, the host has a rule that opens $k$
doors.** Let $k + 2 \le n$. Then there are weights $h(c, S)$ forming a rule of the host that opens
$k$ doors: for each door $c$ of the car, the host opens a fixed set of $k$ doors that contains
neither $d$ nor $c$.

Source: derived here. -/
theorem exists_isHostRule {n k : ℕ} (hk : k + 2 ≤ n) (d : Fin n) :
    ∃ h : Fin n → Finset (Fin n) → ℝ, IsHostRule k d h := by
  have hset : ∀ c : Fin n, ∃ S ⊆ univ \ {d, c}, #S = k := by
    intro c
    apply exists_subset_card_eq
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have : #({d, c} : Finset (Fin n)) ≤ 2 := card_le_two
    omega
  choose S hS hcard using hset
  refine ⟨fun c T => if T = S c then 1 else 0, fun c T => by dsimp only; split_ifs <;> norm_num,
    ?_, ?_⟩
  · intro c T hT
    have hTS : T = S c := by
      by_contra h'
      exact hT (ite_eq_right_iff.2 fun h'' => absurd h'' h')
    subst hTS
    refine ⟨hcard c, fun h' => ?_, fun h' => ?_⟩
    · have := hS c h'
      simp at this
    · have := hS c h'
      simp at this
  · intro c
    simp

/-- **The probability that switching wins.** The car is behind each of the $n$ doors with
probability $1/n$, the host opens the set $S$ with probability $h(c, S)$ given the car $c$, and the
player then makes a uniform choice among the other closed doors, the doors outside $S$ and other
than $d$. This choice depends only on what is open, independently of the rule of the host given what
is open. The probability is the sum over $c$ and $S$ of $h(c, S)/n$ times the probability that this
choice is $c$.

Source: introduced here, as notation. -/
noncomputable def switchWin {n : ℕ} (d : Fin n) (h : Fin n → Finset (Fin n) → ℝ) : ℝ :=
  ∑ c : Fin n, ∑ S : Finset (Fin n),
    1 / n * h c S * ((if c ∈ univ \ insert d S then 1 else 0) / #(univ \ insert d S))

/-- **The probability that keeping the door wins.** With the car behind each of the $n$ doors with
probability $1/n$ and the host opening $S$ with probability $h(c, S)$ given the car $c$, keeping the
door $d$ wins when the car is behind $d$.

Source: introduced here, as notation. -/
noncomputable def stayWin {n : ℕ} (d : Fin n) (h : Fin n → Finset (Fin n) → ℝ) : ℝ :=
  ∑ c : Fin n, ∑ S : Finset (Fin n), 1 / n * h c S * (if c = d then 1 else 0)

/-- **For $k + 2 \le n$ and every rule of the host that opens $k$ doors, switching wins with
probability $(n - 1)/(n(n - k - 1))$.** Let $n$ doors hide a car uniformly, let the host open $k$
doors other than the player's door and the car's by any rule, with $k + 2 \le n$, and let the player
switch by a uniform choice among the other closed doors. Then the player wins with probability
$(n - 1)/(n(n - k - 1))$.

Source: in substance, S. Selvin, *A problem in probability* (letter to the editor), The American
Statistician 29 (1975), for three doors. Derived here: the statement in this form. -/
theorem switchWin_eq {n k : ℕ} {d : Fin n} {h : Fin n → Finset (Fin n) → ℝ}
    (hh : IsHostRule k d h) (hk : k + 2 ≤ n) :
    switchWin d h = ((n : ℝ) - 1) / (n * ((n : ℝ) - k - 1)) := by
  obtain ⟨-, hs, h1⟩ := hh
  have hterm : ∀ c S, 1 / n * h c S *
      ((if c ∈ univ \ insert d S then 1 else 0) / #(univ \ insert d S)) =
      (if c = d then 0 else 1 / (n * ((n : ℝ) - k - 1))) * h c S := by
    intro c S
    by_cases hz : h c S = 0
    · simp [hz]
    obtain ⟨hkS, hd, hc⟩ := hs c S hz
    have hcard : (#(univ \ insert d S) : ℝ) = n - k - 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem hd, hkS, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hcard]
    by_cases hcd : c = d
    · subst hcd
      simp
    · have hmem : c ∈ univ \ insert d S := by simp [hcd, hc]
      simp only [hmem, hcd, ite_true, ite_false]
      field_simp
  unfold switchWin
  simp_rw [hterm, ← mul_sum, h1, mul_one]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hc : (#({c | ¬ c = d} : Finset (Fin n)) : ℝ) = n - 1 := by
    rw [filter_ne' univ d, card_erase_of_mem (mem_univ d), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega)]
    simp
  rw [hc]
  ring

/-- **For every rule of the host, keeping the door wins with probability $1/n$.** Let $n$ doors hide
a car uniformly and let the host open doors by any rule. Then keeping the door wins with probability
$1/n$.

Source: derived here. -/
theorem stayWin_eq {n k : ℕ} {d : Fin n} {h : Fin n → Finset (Fin n) → ℝ}
    (hh : IsHostRule k d h) : stayWin d h = 1 / n := by
  obtain ⟨-, -, h1⟩ := hh
  unfold stayWin
  have : ∀ c S, 1 / (n : ℝ) * h c S * (if c = d then 1 else 0) =
      (1 / n * (if c = d then 1 else 0)) * h c S := fun c S => by ring
  simp_rw [this, ← mul_sum, h1, mul_one]
  simp

/-- **For $k + 2 \le n$ and every rule of the host that opens $k$ doors, switching wins more often
than keeping the door exactly when $k \ge 1$.** Let $n$ doors hide a car uniformly and let the host
open $k$ doors other than the player's door and the car's by any rule, with $k + 2 \le n$. Then a
uniform switch to one of the other closed doors wins with a larger probability than keeping the door
if and only if the host opens at least one door; for $k = 0$ both probabilities are $1/n$.

Source: derived here. -/
theorem stayWin_lt_switchWin_iff {n k : ℕ} {d : Fin n} {h : Fin n → Finset (Fin n) → ℝ}
    (hh : IsHostRule k d h) (hk : k + 2 ≤ n) : stayWin d h < switchWin d h ↔ 1 ≤ k := by
  rw [stayWin_eq hh, switchWin_eq hh hk]
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnk : (0 : ℝ) < (n : ℝ) - k - 1 := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
    push_cast at this
    linarith
  rw [div_lt_div_iff₀ hn (mul_pos hn hnk)]
  constructor
  · intro h'
    by_contra hk0
    have : k = 0 := by omega
    subst this
    push_cast at h'
    nlinarith
  · intro hk1
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith

end MathlibExt.Probability.MontyHall
