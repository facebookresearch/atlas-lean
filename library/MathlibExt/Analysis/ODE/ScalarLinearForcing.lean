/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Scalar linear equations with a nonnegative forcing

Let `y` satisfy `y' = g(t) y + h(t)` on an interval `[a, T]`, with two-sided derivatives. A forcing
that is nonnegative cannot make the solution cross `0` downwards:

* if, at every time where `y < 0`, `h ≥ 0` and `g ≤ K`, and `y(a) ≥ 0`, then `y(T) ≥ 0`;
* if, at every time where `y > 0`, `h ≥ 0` and `g ≥ -K`, and `y(a) > 0`, then `y(T) > 0`.

The hypotheses bear only on the times where `y < 0`, or where `y > 0`. In a population model, `y`
can be a density, `h` an inflow, such as recruitment or production, and `g` a per-capita rate that
depends on the other variables of the model and is bounded on compact time intervals.

## Main results

* `nonneg_of_hasDerivAt_eq_mul_add_of_nonneg`: the first statement above.
* `pos_of_hasDerivAt_eq_mul_add_of_nonneg`: the second.

## Implementation notes

After the last time `σ` in `[a, T]` at which `y ≥ 0`, `y < 0`, so `y' ≥ K y` and
`t ↦ y t * exp (-(K * t))` does not decrease on `[σ, T]`, against `y(σ) ≥ 0 > y(T)`. The second
statement is the same argument before the first time at which `y ≤ 0`, with
`t ↦ y t * exp (K * t)`.

`MathlibExt.Analysis.ODE.ScalarLinearNonnegativity.nonneg_of_hasDerivAt_eq_mul_add` allows a
forcing of either sign where `y > 0` but needs it to vanish where `y ≤ 0`, with `g` continuous, and
`MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_hasDerivAt_eq_mul` allows no forcing. The
results here allow a nonnegative forcing and ask only for a one-sided bound on `g` at the times
where `y` has the sign in question.
-/

@[expose] public section

open Set Real

namespace MathlibExt.Analysis.ODE.ScalarLinearForcing

-- A function with nonnegative derivative on the interior of `[a, b]`, continuous on `[a, b]`,
-- does not decrease there.
private theorem le_of_deriv_nonneg {y y' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt y (y' t) t) (h : ∀ t ∈ Ioo a b, 0 ≤ y' t) : y a ≤ y b :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht ⊢
      exact (hd t (Ioo_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact h t ht) ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Nonnegative solutions of $y' = g y + h$ with a nonnegative forcing.** Let
$y, g, h : \mathbb{R} \to \mathbb{R}$, $a \le T$ and $K \in \mathbb{R}$, with $y$ having
derivative $g(t) y(t) + h(t)$ at every $t \in [a, T]$, and with $0 \le h(t)$ and $g(t) \le K$ at
every $t \in [a, T]$ with $y(t) < 0$. If $0 \le y(a)$, then $0 \le y(T)$.

Source: derived here. -/
theorem nonneg_of_hasDerivAt_eq_mul_add_of_nonneg {y g h : ℝ → ℝ} {a T K : ℝ} (haT : a ≤ T)
    (hd : ∀ t ∈ Icc a T, HasDerivAt y (g t * y t + h t) t)
    (hh : ∀ t ∈ Icc a T, y t < 0 → 0 ≤ h t) (hg : ∀ t ∈ Icc a T, y t < 0 → g t ≤ K)
    (hy0 : 0 ≤ y a) : 0 ≤ y T := by
  -- After the last time in `[a, T]` at which `y ≥ 0`, `t ↦ y t * exp (-(K * t))` does not
  -- decrease.
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn y (Icc a T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S := {t ∈ Icc a T | 0 ≤ y t}
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨a, ⟨le_rfl, haT⟩, hy0⟩
  have hSbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  set σ := sSup S
  have hσS : σ ∈ S := hSc.csSup_mem hSne hSbdd
  have hσT : σ < T := lt_of_le_of_ne hσS.1.2 (fun h => by rw [← h] at hneg; linarith [hσS.2])
  have hneg' : ∀ t ∈ Ioc σ T, y t < 0 := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (le_csSup hSbdd ⟨⟨hσS.1.1.trans ht.1.le, ht.2⟩, h⟩) (not_le.2 ht.1)
  -- `w = y e^{-K t}` does not decrease on `[σ, T]`
  have hw := le_of_deriv_nonneg (y := fun t => y t * exp (-(K * t)))
    (y' := fun t => (g t * y t + h t) * exp (-(K * t)) + y t * (exp (-(K * t)) * (-K)))
    hσT.le (fun t ht => by
      have hd' := hd t ⟨hσS.1.1.trans ht.1, ht.2⟩
      have he : HasDerivAt (fun t => exp (-(K * t))) (exp (-(K * t)) * (-K)) t := by
        have := ((hasDerivAt_id t).const_mul K).neg.exp
        simpa using this
      exact hd'.mul he)
    (fun t ht => by
      have hy := hneg' t ⟨ht.1, ht.2.le⟩
      have ht' : t ∈ Icc a T := ⟨hσS.1.1.trans ht.1.le, ht.2.le⟩
      have h1 := hh t ht' hy
      have h2 := hg t ht' hy
      have he := exp_pos (-(K * t))
      have : 0 ≤ (g t - K) * y t + h t := by nlinarith
      nlinarith)
  have := hσS.2
  have h1 : 0 ≤ y σ * exp (-(K * σ)) := mul_nonneg this (exp_pos _).le
  have h2 : y T * exp (-(K * T)) < 0 := mul_neg_of_neg_of_pos hneg (exp_pos _)
  linarith

/-- **Positive solutions of $y' = g y + h$ with a nonnegative forcing.** Let
$y, g, h : \mathbb{R} \to \mathbb{R}$, $a \le T$ and $K \in \mathbb{R}$, with $y$ having
derivative $g(t) y(t) + h(t)$ at every $t \in [a, T]$, and with $0 \le h(t)$ and $-K \le g(t)$
at every $t \in [a, T]$ with $0 < y(t)$. If $0 < y(a)$, then $0 < y(T)$.

Source: derived here. -/
theorem pos_of_hasDerivAt_eq_mul_add_of_nonneg {y g h : ℝ → ℝ} {a T K : ℝ} (haT : a ≤ T)
    (hd : ∀ t ∈ Icc a T, HasDerivAt y (g t * y t + h t) t)
    (hh : ∀ t ∈ Icc a T, 0 < y t → 0 ≤ h t) (hg : ∀ t ∈ Icc a T, 0 < y t → -K ≤ g t)
    (hy0 : 0 < y a) : 0 < y T := by
  -- Before the first time in `[a, T]` at which `y ≤ 0`, `t ↦ y t * exp (K * t)` does not
  -- decrease.
  by_contra hneg
  push Not at hneg
  have hcont : ContinuousOn y (Icc a T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  set S := {t ∈ Icc a T | y t ≤ 0}
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨T, ⟨haT, le_rfl⟩, hneg⟩
  have hSbdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf S
  have hτS : τ ∈ S := hSc.csInf_mem hSne hSbdd
  have haτ : a < τ := lt_of_le_of_ne hτS.1.1 (fun h => by rw [← h] at hτS; linarith [hτS.2])
  have hpos : ∀ t ∈ Ico a τ, 0 < y t := fun t ht => by
    by_contra h
    push Not at h
    exact absurd (csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hτS.1.2⟩, h⟩) (not_le.2 ht.2)
  have hw := le_of_deriv_nonneg (y := fun t => y t * exp (K * t))
    (y' := fun t => (g t * y t + h t) * exp (K * t) + y t * (exp (K * t) * K))
    haτ.le (fun t ht => by
      have hd' := hd t ⟨ht.1, ht.2.trans hτS.1.2⟩
      have he : HasDerivAt (fun t => exp (K * t)) (exp (K * t) * K) t := by
        have := ((hasDerivAt_id t).const_mul K).exp
        simpa using this
      exact hd'.mul he)
    (fun t ht => by
      have hy := hpos t ⟨ht.1.le, ht.2⟩
      have ht' : t ∈ Icc a T := ⟨ht.1.le, ht.2.le.trans hτS.1.2⟩
      have h1 := hh t ht' hy
      have h2 := hg t ht' hy
      have he := exp_pos (K * t)
      have : 0 ≤ (g t + K) * y t + h t := by nlinarith
      nlinarith)
  have h1 : 0 < y a * exp (K * a) := mul_pos hy0 (exp_pos _)
  have h2 : y τ * exp (K * τ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hτS.2 (exp_pos _).le
  linarith

end MathlibExt.Analysis.ODE.ScalarLinearForcing
