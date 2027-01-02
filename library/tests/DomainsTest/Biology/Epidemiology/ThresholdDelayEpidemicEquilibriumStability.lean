/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ThresholdDelayEpidemicEquilibriumStability
public import DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemic

/-!
# Tests for the stability of the equilibria of the threshold-delay COVID-19 model

Each clause of
`WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted.equilibrium_stability` is applied to
a concrete parameter set:

* the disease-free equilibrium is stable for `ex3` (delay `6 / (1 + x²)`, `R_c = 1/2`) and
  unstable for `ex1` (`R_c = 3`);
* the endemic equilibrium `(e³, 1/2, 1/2)` of `ex4`, at which `W = -10`, is unstable;
* for `quadratic` (delay `x²`, `R_c = 1` and `W > 0` on `(0, ∞)`), every transmission rate
  slightly above the threshold gives an endemic equilibrium that is locally asymptotically stable.
-/

@[expose] public section

open Real
open Domains.Biology.Epidemiology.ThresholdDelayEpidemic
open DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemic
open WantedExt.Biology.Epidemiology.ThresholdDelayEpidemicWanted

namespace DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemicEquilibriumStability

/-- Below the threshold (`R_c = 1/2`), with a state-dependent delay and deaths during latency, the
disease-free equilibrium is locally asymptotically stable. -/
example : ex3.IsLocallyAsymptoticallyStable (ex3.piS / ex3.dS) 0 0 :=
  (equilibrium_stability ex3 ex3_admissible).1 (by rw [ex3_R]; norm_num)

/-- Above the threshold (`R_c = 3`), the disease-free equilibrium `(2, 0, 0)` is unstable. -/
example : ¬ ex1.IsStable 2 0 0 := by
  have h := (equilibrium_stability ex1 ex1_admissible).2.1 (by rw [ex1_R]; norm_num)
  have e : ex1.piS / ex1.dS = 2 := by norm_num [ex1]
  rwa [e] at h

/-- The endemic equilibrium `(e³, 1/2, 1/2)` of `ex4`, at which `W = -10 < 0`, is unstable. -/
example : ¬ ex4.IsStable (exp 3) (1 / 2) (1 / 2) :=
  (equilibrium_stability ex4 ex4_admissible).2.2.1 _ _ _ ex4_endemic (by norm_num)
    (by rw [ex4_W]; norm_num)

/-! ### A state-dependent delay at the threshold -/

/-- The delay `x²`, with deaths during latency, at `R_c = 1`. -/
noncomputable def quadratic : Params := { ex2 with η := 1, τ := fun x => x ^ 2 }

theorem quadratic_admissible : quadratic.Admissible :=
  { ex2_admissible with
    η_nonneg := zero_le_one
    τ_nonneg := fun x => sq_nonneg x
    contDiff_τ := contDiff_id.pow 2 }

theorem quadratic_R : quadratic.controlReproductionNumber = 1 := by
  norm_num [Params.controlReproductionNumber, quadratic, ex2]

theorem quadratic_W {y : ℝ} (hy : 0 < y) : 0 < quadratic.W y := by
  have hk : quadratic.k = 2 := by norm_num [Params.k, quadratic, ex2]
  have hτ : HasDerivAt quadratic.τ (2 * (2 * y)) (2 * y) := by
    simpa [quadratic] using hasDerivAt_pow 2 (2 * y)
  unfold Params.W
  rw [Params.deriv_ν quadratic_admissible, hk, hτ.deriv]
  simp only [quadratic, ex2]
  positivity

/-- Slightly above the threshold there is an endemic equilibrium, and it is locally
asymptotically stable. -/
example : ∃ ε > 0, ∀ a, quadratic.α < a → a < quadratic.α + ε → ∃ S A I, 0 < A ∧
    ({ quadratic with α := a } : Params).IsEquilibrium S A I ∧
      ({ quadratic with α := a } : Params).IsLocallyAsymptoticallyStable S A I := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Params.existsUnique_endemic_near_threshold quadratic_admissible
    quadratic_R fun _ hy => quadratic_W hy
  obtain ⟨ε₂, hε₂, h₂⟩ := (equilibrium_stability quadratic quadratic_admissible).2.2.2
    quadratic_R fun _ hy => quadratic_W hy
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun a ha haε => ?_⟩
  obtain ⟨⟨S, A, I⟩, ⟨hA, hE⟩, -⟩ := h₁ a ha (by linarith [min_le_left ε₁ ε₂])
  exact ⟨S, A, I, hA, hE, h₂ a ha (by linarith [min_le_right ε₁ ε₂]) S A I hE hA⟩

end DomainsTest.Biology.Epidemiology.ThresholdDelayEpidemicEquilibriumStability
