/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Retrying a reservation with fresh preparation -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RepeatReservationSurvival
open Finset

/-- **Remaining prize advantage before an additional service attempt.** For $0<V<1$ a customer
values first service at $V$, stops on success and receives zero on exhaustion. On
each attempt it purchases a fresh success probability $z$ at cost $z^2/2$; failure
leaves the optimal continuation from the remaining attempts. With no attempt the
advantage over continuation is $V$. The recursion records this advantage after each
extra opportunity; costs already paid cannot be recovered.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
choices. The repeated booking and preparation cost are specified here. -/
def advantage (V : ℝ) : ℕ → ℝ
  | 0 => V
  | k + 1 => advantage V k * (1 - advantage V k / 2)

/-- **Optimal preparation leaves only an inverse-square probability of never being served.**
Let the value of service be strictly between zero and one. With $k+1$ attempts,
after accounting for the continuation value on failure there is exactly one best
first preparation level: the advantage $g_k$ defined above. The value of the whole
plan is $V-g_{k+1}$, starting from zero value with no attempts. Each additional
opportunity lowers first-date effort but not to zero. With $n$ attempts the failure
probability is the product of all $1-g_k$ for $k<n$. It lies between
$(1-V)/(1+nV/(2-V))^2$ and $1/(1+nV/2)^2$, including the empty horizon. These
bounds concern actual failure after sequential choices, not the size of the last
period's effort or a fixed probability chosen once for the entire plan.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares actions.
The continuation rule and the bounds on unserved reservations are derived here. -/
theorem service (V : ℝ) (value : V ∈ Set.Ioo 0 1) :
    let g := advantage V; let M := fun n => ∏ i ∈ range n, (1 - g i)
    (∀ k, 0<g (k + 1) ∧ g (k + 1)<g k ∧ g k≤V ∧
      ∀ z ∈ Set.Icc (0 : ℝ) 1, let u := z * V + (1 - z) * (V - g k) - z ^ 2 / 2
        u≤V - g (k + 1) ∧ (u=V - g (k + 1) ↔ z=g k)) ∧ ∀ n : ℕ,
      (1 - V) / (1 + (n : ℝ) * V / (2 - V)) ^ 2≤M n ∧ M n≤1 / (1 + (n : ℝ) * V / 2) ^ 2 := by
  intro g M; have vp := value.1; have update k : g (k + 1)=g k * (1 - g k / 2) := rfl
  have box k : 0<g k ∧ g k≤V := by
    induction k with
    | zero => exact ⟨value.1, le_rfl⟩
    | succ k ih => rw [update]; exact ⟨mul_pos ih.1 (by linarith only [ih.2, value.2]),
        le_trans (by nlinarith only [sq_nonneg (g k)] : g k * (1 - g k / 2)≤g k) ih.2⟩
  have one k : g k<1 := (box k).2.trans_lt value.2
  have inv k : 1 / g (k + 1)=1 / g k + 1 / (2 - g k) := by
    rw [update]; have h : 0<2 - g k := by linarith only [one k]
    have j : 0<1 - g k / 2 := by linarith only [one k]
    field_simp [(box k).1.ne', h.ne', j.ne']; ring
  have rates (n : ℕ) : 1 / V + (n : ℝ) / 2≤1 / g n ∧ 1 / g n≤1 / V + (n : ℝ) / (2 - V) := by
    induction n with
    | zero => simp [g, advantage]
    | succ n ih =>
      rw [inv, Nat.cast_add_one]; have hi : 0<2 - V := by linarith only [value.2]
      have h := div_le_div_of_nonneg_left zero_le_one hi
        (show 2 - V≤2 - g n by linarith only [(box n).2])
      have l := div_le_div_of_nonneg_left zero_le_one (show 0<2 - g n by linarith only [one n])
        (show 2 - g n≤2 by linarith only [(box n).1])
      rw [add_div, add_div]; constructor <;> linarith only [h, l, ih.1, ih.2]
  have tail n : (1 - V) * (g n) ^ 2≤M n * V ^ 2 * (1 - g n) ∧ M n * V ^ 2≤(g n) ^ 2 := by
    induction n with
    | zero =>
      change (1 - V) * V ^ 2≤(∏ i ∈ range 0, (1 - g i)) * V ^ 2 * (1 - V) ∧
        (∏ i ∈ range 0, (1 - g i)) * V ^ 2≤V ^ 2
      simp only [prod_range_zero, one_mul]; constructor <;> nlinarith
    | succ n ih =>
      have nn : 0≤M n := prod_nonneg fun i _ => sub_nonneg.mpr (one i).le
      have q : 0<1 - g n / 2 := by linarith only [one n]
      have l := mul_le_mul_of_nonneg_right ih.1 (sq_nonneg (1 - g n / 2))
      have x := mul_nonneg (mul_nonneg (mul_nonneg nn (sq_nonneg V)) (sub_nonneg.mpr (one n).le))
        (sq_nonneg (g n))
      have y := mul_le_mul_of_nonneg_right ih.2 (sub_nonneg.mpr (one n).le)
      have next : M (n + 1)=M n * (1 - g n) := prod_range_succ ..
      rw [next, update]
      constructor <;> nlinarith only [l, x, y, sq_nonneg ((g n) ^ 2)]
  constructor
  · intro k; refine ⟨(box _).1, ?_, (box k).2, ?_⟩
    · rw [update]; nlinarith only [sq_pos_of_pos (box k).1]
    · intro z _ u; have eq : 2 * (V - g (k + 1) - u)=(z - g k) ^ 2 := by
        rw [update]; dsimp [u]; ring
      refine ⟨by nlinarith only [eq, sq_nonneg (z - g k)], ?_, ?_⟩
      · intro h; nlinarith only [h, eq, sq_nonneg (z - g k)]
      · rintro rfl; nlinarith only [eq]
  · intro n; let L := 1 + (n : ℝ) * V / (2 - V); let U := 1 + (n : ℝ) * V / 2
    have d : 0<2 - V := by linarith only [value.2]
    have lp : 0<L := by dsimp [L]; positivity
    have up : 0<U := by dsimp [U]; positivity
    have lo : V≤g n * L := by
      have e := (rates n).2; rw [div_le_iff₀ (box n).1] at e
      dsimp [L]
      calc V ≤ ((1 / V + (n : ℝ) / (2 - V)) * g n) * V := by
             nlinarith only [mul_le_mul_of_nonneg_right e value.1.le]
           _ = _ := by field_simp [value.1.ne', d.ne']
    have hi : g n * U≤V := by
      have e := (le_div_iff₀ (box n).1).1 (rates n).1
      dsimp [U]; calc _ = ((1 / V + (n : ℝ) / 2) * g n) * V := by field_simp [value.1.ne']
                      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right e value.1.le]
    have prob : 0≤M n := prod_nonneg fun i _ => sub_nonneg.mpr (one i).le
    have a := mul_le_mul_of_nonneg_right (tail n).1 (sq_nonneg L)
    have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ value.1.le lo 2)
      (sub_nonneg.mpr value.2.le)
    have c := mul_nonneg (mul_nonneg (mul_nonneg prob (sq_nonneg V)) (box n).1.le) (sq_nonneg L)
    have v2 := sq_pos_of_pos value.1
    have e : (1 - V) * V ^ 2≤(M n * L ^ 2) * V ^ 2 := by nlinarith only [a, b, c]
    have f := mul_le_mul_of_nonneg_right (tail n).2 (sq_nonneg U)
    have z := pow_le_pow_left₀ (mul_nonneg (box n).1.le up.le) hi 2
    have e' : (M n * U ^ 2) * V ^ 2≤1 * V ^ 2 := by nlinarith only [f, z]
    exact ⟨(div_le_iff₀ (sq_pos_of_pos lp)).2 ((mul_le_mul_iff_of_pos_right v2).mp e),
      (le_div_iff₀ (sq_pos_of_pos up)).2 ((mul_le_mul_iff_of_pos_right v2).mp e')⟩

end MathlibExt.GameTheory.RepeatReservationSurvival
