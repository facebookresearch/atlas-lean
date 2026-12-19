/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kempner's family for sums of fourth powers

In fewer than sixteen slots a sum divisible by sixteen contains no odd fourth power.
Halving all bases gives descent for the family $31\cdot16^t$. This furnishes a lower bound
even if the representation requirement is imposed only beyond an arbitrary threshold.

## References

* J.-M. Deshouillers, F. Hennecart and B. Landreau, *Waring's problem for sixteen biquadrates.
  Numerical results*, J. Théor. Nombres Bordeaux 12 (2000), §1, p. 411,
  <https://jtnb.centre-mersenne.org/item/JTNB_2000__12_2_411_0.pdf>.
-/

namespace Nat

open Finset

private lemma fourth_mod (x : ℕ) : x ^ 4 % 16 = x % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16)]
  have H := Nat.mod_lt x (by decide : 0 < 16)
  interval_cases x % 16 <;> decide

private lemma cannot {s : ℕ} (hs : s < 16) (t : ℕ) (x : Fin s → ℕ) :
    ∑ i, (x i) ^ 4 ≠ 31 * 16 ^ t := by
  induction t generalizing x with
  | zero =>
    intro H; rw [pow_zero, mul_one] at H
    let C := ∑ i, (x i) ^ 4 / 16
    have hx (i : Fin s) : x i ≤ 2 := by
      have hi := single_le_sum (f := fun i : Fin s ↦ x i ^ 4) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i)
      by_contra! h; have hh : 81 ≤ x i ^ 4 := Nat.pow_le_pow_left (show 3 ≤ x i by omega) 4
      omega
    have hu (i : Fin s) : (x i) ^ 4 ≤ 1 + 15 * ((x i) ^ 4 / 16) := by
      have hh := hx i; interval_cases x i <;> decide
    have hlow : 16 * C ≤ 31 := by
      rw [← H]; dsimp [C]; rw [mul_sum]; apply sum_le_sum
      intro i _; exact Nat.mul_div_le ..
    have hup := sum_le_sum (s := univ) (fun i _ ↦ hu i)
    rw [H, sum_add_distrib, ← mul_sum] at hup
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hup
    dsimp [C] at hlow; omega
  | succ t ih =>
    intro H
    let E := ∑ i, x i % 2
    have hE : E ≤ s := by
      calc _ ≤ ∑ _i : Fin s, 1 := sum_le_sum (fun i _ ↦ by omega)
           _ = _ := by simp
    have hdecomp (i : Fin s) : (x i) ^ 4 = (x i) % 2 + 16 * ((x i) ^ 4 / 16) := by
      rw [← fourth_mod, Nat.mod_add_div]
    have htotal := sum_congr (s₁ := univ) rfl (fun i _ ↦ hdecomp i)
    rw [H, sum_add_distrib, ← mul_sum, pow_succ] at htotal
    have hz : E = 0 := by dsimp [E] at *; omega
    have hhalf (i : Fin s) : x i = 2 * (x i / 2) := by
      have hh := single_le_sum (s := univ) (f := fun k ↦ x k % 2) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ i)
      change x i % 2 ≤ E at hh; omega
    apply ih (fun i ↦ x i / 2)
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 16)
    rw [mul_sum]; calc _ = ∑ i, (x i) ^ 4 := by
                         apply sum_congr rfl; intro i _
                         conv_rhs => rw [hhalf i]
                         ring
                       _ = _ := by rw [H, pow_succ]; ring

/-- **Kempner's sixteen-biquadrate witnesses.** For every $t\ge0$, the least number of
nonnegative fourth powers summing to $31\cdot16^t$ is exactly sixteen.

Source: J.-M. Deshouillers, F. Hennecart and B. Landreau, *Waring's problem for sixteen
biquadrates. Numerical results*, §1, p. 411,
<https://jtnb.centre-mersenne.org/item/JTNB_2000__12_2_411_0.pdf>; the matching upper bound
comes from scaling the representation of $31$ by $16+15\cdot1$.
-/
public theorem isLeast_kempner_fourth_powers (t : ℕ) :
    IsLeast {s : ℕ | ∃ x : Fin s → ℕ, ∑ i, (x i) ^ 4 = 31 * 16 ^ t} 16 := by
  constructor
  · refine ⟨Fin.cons (2 * 2 ^ t) (fun _ : Fin 15 ↦ 2 ^ t), ?_⟩
    simp [Fin.sum_univ_succ, mul_pow, ← pow_mul, Nat.mul_comm t 4, pow_mul 2 4 t]
    ring
  · rintro s ⟨x, hx⟩; by_contra! h; exact cannot h t x hx

/-- **The eventual fourth-power Waring bound is at least sixteen.** If every natural number
from some threshold onwards is a sum of $s$ nonnegative fourth powers, then $s\ge16$.

Source: J.-M. Deshouillers, F. Hennecart and B. Landreau, *Waring's problem for sixteen
biquadrates. Numerical results*, §1, p. 411, Kempner's lower bound,
<https://jtnb.centre-mersenne.org/item/JTNB_2000__12_2_411_0.pdf>. -/
public theorem eventual_fourth_power_waring_lower {s N : ℕ}
    (hall : ∀ n ≥ N, ∃ x : Fin s → ℕ, ∑ i, (x i) ^ 4 = n) : 16 ≤ s := by
  apply (isLeast_kempner_fourth_powers N).2; apply hall
  have : N < 2 ^ N := Nat.lt_two_pow_self
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 16) N
  omega

end Nat
