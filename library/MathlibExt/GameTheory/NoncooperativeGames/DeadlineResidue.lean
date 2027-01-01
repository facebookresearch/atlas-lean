/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Completion dates when future selves also procrastinate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DeadlineResidue

/-- **Days of delay prescribed by successive time selves.** Completion is compulsory
at the last date. Normalize the strictly positive current cost to one. Each day
multiplies the undiscounted cost by $q>1$. A self values
any future completion cost at fraction $b$ of its undiscounted amount, but pays its
present cost in full. A sophisticated self forecasts the next self's actual delay;
a naive self expects completion tomorrow if it waits. Both act now at indifference.
The recursion gives the realized delay from today with $h$ days until the deadline.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, describes a finite
sequential game. The task costs, forecasts and tie convention are defined here. -/
def delay (b q : ℝ) (sophisticated : Bool) : ℕ → ℕ
  | 0 => 0
  | h + 1 => let d := delay b q sophisticated h
    if 1 ≤ b * q ^ (if sophisticated then d + 1 else 1) then 0 else d + 1

/-- **A deadline extension can bring completion forward.** Let $b>0$, $q>1$, and let
$m≥2$ be the first number of days for which the discounted later cost reaches today's
cost: $bq^{m-1}<1≤bq^m$. Here the predecessor in the exponent is truncated at zero.
The sophisticated delay at every horizon $h$ is its remainder modulo $m$, while the
naive selves delay for the whole horizon. In particular, with $m(k+1)-1$ days left the
sophisticated selves wait $m-1$ days; adding one day makes them act immediately instead.
Thus the longer deadline can lower actual completion cost by the factor $q^{m-1}>1$,
while the same extension delays a naive agent one more day.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2, p. 115, concerns extensive
form. The stopping dates under the two forecasts are proved here. -/
theorem timing (b q : ℝ) (bp : 0 < b) (growth : 1 < q) (m : ℕ) (two : 2 ≤ m)
    (early : b * q ^ (m - 1) < 1) (late : 1 ≤ b * q ^ m) :
    (∀ h, delay b q true h=h % m ∧ delay b q false h=h) ∧
      ∀ k : ℕ, let h := k * m + (m - 1)
        delay b q true h=m - 1 ∧ delay b q true (h + 1)=0 ∧
          (1 : ℝ)<q ^ (delay b q true h) ∧ delay b q false (h + 1)=delay b q false h + 1 := by
  have mp : 0<m := by omega
  have under (j : ℕ) (hj : j<m) : b * q ^ j<1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ growth.le (by omega)) bp.le) early
  have n1 := under 1 (by omega)
  have law h : delay b q true h=h % m ∧ delay b q false h=h := by
    induction h with
    | zero => simp [delay]
    | succ h ih =>
      obtain ⟨actual, naive⟩ := ih
      have rem := Nat.mod_lt h mp
      have mod : (h + 1) % m=(h % m + 1) % m := (Nat.mod_add_mod h m 1).symm
      constructor
      · rw [delay, actual]
        change (if 1 ≤ b * q ^ (h % m + 1) then 0 else h % m + 1)=(h + 1) % m
        by_cases less : h % m + 1<m
        · rw [ite_eq_right (not_le.mpr (under _ less)), mod, Nat.mod_eq_of_lt less]
        · have eq : h % m + 1=m := by omega
          rw [eq, ite_eq_left late, mod, eq, Nat.mod_self]
      · simp [delay, naive, not_le.mpr (by simpa using n1 : b * q<1)]
  refine ⟨law, ?_⟩; intro k h
  have hm : h % m=m - 1 := by
    dsimp [h]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hm' : (h + 1) % m=0 := by dsimp [h]; rw [Nat.add_assoc, show m - 1 + 1=m by omega]; simp
  rw [(law h).1, (law (h + 1)).1, (law h).2, (law (h + 1)).2, hm, hm']
  exact ⟨rfl, rfl, one_lt_pow₀ growth (by omega), rfl⟩

end MathlibExt.GameTheory.DeadlineResidue
