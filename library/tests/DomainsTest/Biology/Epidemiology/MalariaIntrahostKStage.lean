/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.MalariaIntrahostKStage
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tests for the threshold dynamics of the k-stage malaria intrahost model

For one class of parasitized cells, net red-cell production $1 - x$, four merozoites per bursting
cell, no merozoite loss per invasion and unit rates otherwise, the basic reproduction number is
$4$, so the linearized infected subsystem at the disease-free equilibrium has an unstable mode,
the model has exactly one equilibrium in the positive orthant, with healthy-cell level $1/4$, the
threshold $\mathcal T_0 = x^*/\bar x$ exceeds one, and the disease-free equilibrium is not globally
asymptotically stable on the nonnegative orthant. In general, with at least one class of
parasitized cells, the disease-free state is an equilibrium, the gametocyte compartment does not
feed back, and the extended model has the same threshold.
-/

open Domains.Biology.Epidemiology.MalariaIntrahost
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0)

/-- One class of parasitized cells, net production $1 - x$, $r = 4$, $u = 0$ and unit rates. -/
private noncomputable def example₁ : Params 1 where
  φ := fun x => 1 - x
  xstar := 1
  β := 1
  r := 4
  u := 0
  μm := 1
  α := fun _ => 1
  γ := fun _ => 1
  contDiff_φ := contDiff_const.sub contDiff_id
  xstar_pos := one_pos
  φ_pos := fun x _ hx => by linarith
  φ_neg := fun x hx => by linarith
  β_pos := one_pos
  r_pos := by norm_num
  u_nonneg := le_rfl
  μm_pos := one_pos
  α_pos := fun _ => one_pos
  γ_pos := fun _ => one_pos

-- Its basic reproduction number is four.
example : example₁.reproductionNumber = 4 := by
  rw [Params.reproductionNumber_eq]
  simp [example₁]

-- The next-generation construction gives the same number.
example : R0 example₁.transmission example₁.transition = 4 := by
  rw [Params.r0_transmission_transition, Params.reproductionNumber_eq]
  simp [example₁]

-- So the linearized infected subsystem at the disease-free equilibrium has an unstable mode.
example : ∃ μ ∈ spectrum ℂ ((example₁.transmission - example₁.transition).map
    (algebraMap ℝ ℂ)), 0 < μ.re := by
  rw [Params.exists_re_pos_iff, Params.reproductionNumber_eq]
  simp [example₁]

-- The model has exactly one equilibrium in the positive orthant.
example : ∃! x : Fin (1 + 2) → ℝ, (∀ i, 0 < x i) ∧ example₁.field x = 0 :=
  example₁.existsUnique_pos_equilibrium (by
    rw [Params.reproductionNumber_eq]
    norm_num [example₁])

-- Its healthy-cell level is one quarter.
example {x : Fin (1 + 2) → ℝ} (hpos : ∀ i, 0 < x i) (hx : example₁.field x = 0) :
    x 0 = 1 / 4 := by
  rw [example₁.pos_equilibrium_zero hpos hx]
  norm_num [example₁]

-- The threshold 𝒯₀ = x*/x̄ exceeds one.
example : 1 < example₁.xstar / (example₁.μm / (example₁.β *
    (example₁.r * ((∏ j, example₁.γ j) / ∏ j, example₁.α j) - example₁.u))) :=
  example₁.one_lt_reproductionNumber_iff.1 (by
    rw [Params.reproductionNumber_eq]
    norm_num [example₁])

-- So the disease-free equilibrium is not globally asymptotically stable on the orthant.
example : ¬ IsGloballyAsymptoticallyStableOn example₁.field {x | ∀ i, 0 ≤ x i} example₁.dfe :=
  fun h => absurd (example₁.reproductionNumber_le_one_of_isGloballyAsymptoticallyStableOn h)
    (by rw [Params.reproductionNumber_eq]; norm_num [example₁])

-- The disease-free state is an equilibrium.
example {k : ℕ} [NeZero k] (p : Params k) : p.field p.dfe = 0 :=
  p.field_dfe

-- The gametocyte compartment does not feed back.
example {k : ℕ} [NeZero k] (p : Params k) (ρ αg : ℝ) (x : Fin (k + 3) → ℝ) :
    Fin.init (p.fieldGametocyte ρ αg x) = p.field (Fin.init x) :=
  p.init_fieldGametocyte ρ αg x

-- The extended model has the same threshold.
example {k : ℕ} [NeZero k] (p : Params k) (ρ : ℝ) {αg : ℝ} (hαg : 0 < αg) :
    (p.jacobianGametocyte ρ αg).IsHurwitz ↔ p.reproductionNumber < 1 :=
  p.jacobianGametocyte_isHurwitz_iff ρ hαg
