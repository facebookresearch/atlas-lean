/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.L1PhaseTransition.Phase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Independent isotropic rows and the positive-noise recovery bound -/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.L1PhaseTransition

/-- An isotropic row has second-moment matrix equal to the identity. This is not
centered covariance unless the mean is zero; no centered-row assumption is imposed.

Source: Candès and Plan, [revised June 2011, Eqs. (1.4)–(1.5)](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf). -/
def IsotropicRows {p : ℕ} (F : Measure (Fin p → ℝ)) : Prop :=
  ∀ j k, (∫ a, a j * a k ∂F) = if j = k then 1 else 0

/-- Deterministic incoherence bound interpreted almost surely under the row law.
One may use the least such bound or any valid upper bound for the theorem.

Source: Candès and Plan, [revised June 2011, Eq. (1.5)](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf). -/
def CoherenceBound {p : ℕ} (F : Measure (Fin p → ℝ)) (γ : ℝ) : Prop :=
  ∀ᵐ a ∂F, ∀ j, (a j) ^ 2 ≤ γ

/-- Independent samples of the sensing row, independent of a centered normal noise
vector with component variance `σ²` on the original measurement scale.

Source: Candès and Plan, [revised June 2011, Eqs. (1.3), (1.8), and Theorem 1.2](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf). -/
noncomputable def jointLaw (n p : ℕ) (F : Measure (Fin p → ℝ)) (σ : ℝ) :
    Measure ((Fin n → Fin p → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n => F).prod
    (Measure.pi fun _ : Fin n => gaussianReal 0 (σ ^ 2).toNNReal)

/-- Unscaled penalty for the half-squared Lasso loss in the original data units.
It is `sqrt(n)` times the penalty obtained with unit-normalized rows and original
noise standard deviation `σ` replacing the normalized one.

Source: Candès and Plan, [revised June 2011, §1.4, Eq. (1.10), and Theorem 1.2](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf).

Undo the common `1/sqrt(n)` scaling of the design, response, and noise. -/
noncomputable def tuning (n p : ℕ) (σ : ℝ) : ℝ := 10 * σ * Real.sqrt (n * Real.log p)

/-- The explicit tuned penalty, after the objective is divided by `n`, is the one
for normalized data with noise standard deviation `σ/sqrt(n)`.

Source: Candès and Plan, [revised June 2011, §1.4, Eq. (1.10), and Theorem 1.2](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf).

The formula is derived by factoring the nonnegative sample size inside the square root. -/
theorem tuning_normalized {n : ℕ} (hn : 0 < n) (p : ℕ) (σ : ℝ) :
    (Real.sqrt n)⁻¹ ^ 2 * tuning n p σ = 10 * Real.sqrt (Real.log p) * (σ / Real.sqrt n) := by
  have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos_of_pos (by exact_mod_cast hn)
  unfold tuning
  rw [Real.sqrt_mul (by positivity : 0 ≤ (n : ℝ))]
  field_simp [hp.ne']

/-- The revised June 2011 factor, with coherence and separate logs for the marker
count, sample count, and sparsity. It is not the `log(p)^5` factor in arXiv v3.

Source: Candès and Plan, [revised June 2011, Theorem 1.2](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf). -/
noncomputable def noisyFactor (n p k : ℕ) (γ β : ℝ) : ℝ :=
  Real.sqrt ((1 + β) * k * γ * Real.log p * Real.log n * (Real.log k) ^ 2 / n)

/-- The published logarithmic cap follows from the sample budget, rather than being
another distributional assumption. `sqrt(log(p)^3)` is `log(p)^(3/2)` for `p≥1`.

Source: Candès and Plan, [revised June 2011, Theorem 1.2](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf).

The remaining factors `log(n)` and `log²(k)` are bounded by `log(p)` and `log²(p)`. -/
theorem noisyFactor_le {n p k : ℕ} (hn : 0 < n) (hnp : n ≤ p) (hk : 0 < k) (hkp : k ≤ p)
    {γ β : ℝ} (h : (1 + β) * k * γ * Real.log p ≤ (n : ℝ)) :
    noisyFactor n p k γ β ≤ Real.sqrt ((Real.log p) ^ 3) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlₙ : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlₖ : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk)
  have hlₙp : Real.log n ≤ Real.log p := Real.log_le_log hn' (by exact_mod_cast hnp)
  have hlₖp : Real.log k ≤ Real.log p := Real.log_le_log hk' (by exact_mod_cast hkp)
  have hsq : Real.log k ^ 2 ≤ Real.log p ^ 2 := pow_le_pow_left₀ hlₖ hlₖp 2
  unfold noisyFactor
  apply Real.sqrt_le_sqrt
  apply (div_le_iff₀ hn').2
  calc
    _ = ((1 + β) * k * γ * Real.log p) * (Real.log n * Real.log k ^ 2) := by ring
    _ ≤ (n : ℝ) * (Real.log n * Real.log k ^ 2) :=
      mul_le_mul_of_nonneg_right h (mul_nonneg hlₙ (sq_nonneg _))
    _ ≤ (n : ℝ) * (Real.log p * Real.log p ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlₙp hsq (sq_nonneg _) (hlₙ.trans hlₙp)) hn'.le
    _ = _ := by ring

/-- Squared coefficient-error budget in the exact-sparse case. The noisy result
bounds this error, not exact support identification without additional conditions.

Source: Candès and Plan, [revised June 2011, Theorem 1.2, Eq. (1.11)](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf); Vattikuti et al., [PMC4078394, Proposition 2](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/).

Set the approximation error to zero and square the `ℓ₂` bound. -/
noncomputable def errorBudget (n p k : ℕ) (γ β σ C : ℝ) : ℝ :=
  C ^ 2 * (1 + noisyFactor n p k γ β) ^ 2 * σ ^ 2 * (k * Real.log p / n)

/-- The guarantee holds for the given fixed signal and all Lasso minimizers in the
sampled experiment. It does not ask for the same draw to work for all sparse signals.

Source: Candès and Plan, [revised June 2011, Theorem 1.2 and §4.1](https://candes.su.domains/publications/downloads/IncoherenceCS.pdf). -/
def GoodSample {n p : ℕ} (x : Fin p → ℝ) (γ β σ C : ℝ)
    (sample : Matrix (Fin n) (Fin p) ℝ × (Fin n → ℝ)) : Prop :=
  let y := sample.1 *ᵥ x + sample.2
  let lam := tuning n p σ
  (∃ z, IsLassoMinimizer sample.1 y lam z) ∧
    ∀ z, IsLassoMinimizer sample.1 y lam z →
      (∑ j, (z j - x j) ^ 2) ≤ errorBudget n p (support x).card γ β σ C

end Domains.Biology.StatisticalGenetics.L1PhaseTransition
