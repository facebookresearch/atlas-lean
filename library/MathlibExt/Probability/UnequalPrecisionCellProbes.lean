/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Two-cell mean probes with unequal precision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle mean estimation. The
continuous cell geometry, unequal oracle errors and the optimal allocation are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnequalPrecisionCellProbes

/-- **Mean-error envelope for a left and a right Lipschitz cell probe.** With boundary
$s$, use probes $u\in[0,s]$ and $v\in[s,1]$ with respective additive error budgets
$e,f$. The area of the unit-slope distance to the probe is the sum of two triangle
areas on each cell. The probe readings are weighted by the lengths of their cells.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates estimation of an oracle average.
This continuous two-cell spacing and precision objective is defined here. -/
noncomputable def envelope (e f s u v : ℝ) :=
  e*s+f*(1-s)+(u^2+(s-u)^2+(v-s)^2+(1-v)^2)/2

/-- **The less precise probe loses all weight at a half-unit precision gap.** On a
unit interval let $0\le e\le f$ be the two error budgets and allow zero-length cells.
The optimal left weight is $\min(1,1/2+f-e)$, with probes at the midpoints of their
assigned cells. Give the full excess cost at any feasible split and any pair of
in-cell probes. The excess is zero only at the displayed split and midpoints, with
the probe assigned to an empty cell interpreted as that cell's endpoint.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks how to estimate a uniform mean. The exact
precision-dependent optimal partition and excess-cost formula for this two-probe model are
derived here. -/
theorem optimum (e f : ℝ) (budget : 0 ≤ e ∧ e ≤ f) :
    let t := 1/2+f-e; let z := min 1 t; let best := envelope e f z (z/2) ((1+z)/2)
    0≤z ∧ z≤1 ∧ (z=1 ↔ 1/2≤f-e) ∧ ∀ s u v : ℝ,0≤u → u≤s → s≤v → v≤1 →
      envelope e f s u v-best=(u-s/2)^2+(v-(1+s)/2)^2+(s-z)^2/2+(s-z)*(z-t) ∧
      best≤envelope e f s u v ∧ (envelope e f s u v=best ↔ s=z ∧ u=z/2 ∧ v=(1+z)/2) := by
  intro t z best; have eq : z=1 ∨ z=t := min_choice _ _
  have t0 : 0≤t := by dsimp [t]; linarith [budget.2]
  refine ⟨le_min (by norm_num) t0,min_le_left _ _,?_,?_⟩
  · dsimp [z,t]; constructor
    · intro h; have := min_le_right (1:ℝ) (1/2+f-e); linarith
    · intro h; exact min_eq_left (by linarith)
  · intro s u v _ _ sv v1
    have ident : envelope e f s u v-best=(u-s/2)^2+(v-(1+s)/2)^2+(s-z)^2/2+(s-z)*(z-t) := by
      dsimp only [envelope,best,t]; ring
    have term : 0≤(s-z)*(z-t) := by
      rcases eq with h|h
      · rw [h]; apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by linarith only [h,min_le_right (1:ℝ) t])
      · rw [h,sub_self,mul_zero]
    refine ⟨ident,?_,?_⟩
    · nlinarith only [ident,term,sq_nonneg (u-s/2),sq_nonneg (v-(1+s)/2),sq_nonneg (s-z)]
    constructor
    · intro h; have all : (s-z)^2=0 ∧ (u-s/2)^2=0 ∧ (v-(1+s)/2)^2=0 := by
        have p := sq_nonneg (u-s/2); have q := sq_nonneg (v-(1+s)/2); have r := sq_nonneg (s-z)
        exact ⟨by linarith,by linarith,by linarith⟩
      simp only [sq_eq_zero_iff,sub_eq_zero] at all; obtain ⟨rfl,u,v⟩ := all; exact ⟨rfl,u,v⟩
    · rintro ⟨rfl,rfl,rfl⟩; rfl

end MathlibExt.Probability.UnequalPrecisionCellProbes
