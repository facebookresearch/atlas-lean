/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIAQHRInterventions

/-!
# Tests for the SEIAQHR model with five interventions

Two admissible parameter sets, with `R_c = 5 / 8 < 1` and `R_c = 5 / 4 > 1` (non-vacuity of
`Parameters.IsAdmissible` and of both threshold cases of `control_reproduction_number`); the
disease-free levels `S* = 2`, `S_q* = 1`; the field, the new-infection and transfer rates and
the source's Lyapunov function at a state; the constant disease-free
solution; the spectral radius of the next-generation matrix; the basic reproduction number
without controls; and the baseline of the source's Table 2, with every transmission route
active, whose basic reproduction number lies in `(2.2865, 2.2866)`.
-/

open Filter Set Matrix
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.SEIAQHRInterventions

open MathlibExt.Biology.Epidemiology Domains.Biology.Epidemiology.SEIAQHRInterventions

/-- Parameters with `Λ = 3`, `μ = ω = ε = σ = 1` (so `S* = 2`, `S_q* = 1`), `θ₁ = 1/2`,
`θ₂ = 1/4`, `η = ρ = 1/2`, the other rates `0`, controls `φ₁ = 1/2`, `φ₂ = φ₃ = φ₄ = φ₅ = 0`,
and transmission rate `β`. -/
noncomputable def ex (β : ℝ) : Parameters :=
  ⟨3, β, 1 / 2, 1 / 2, 1, 1, 1, 1, 1 / 2, 1 / 4, 0, 0, 0, 0, 0, 0, 0, 1 / 2, 0, 0, 0, 0⟩

/-- `ex β` is admissible for every `β > 0`. -/
theorem ex_isAdmissible {β : ℝ} (hβ : 0 < β) : (ex β).IsAdmissible where
  Λ_pos := by norm_num [ex]
  β_pos := hβ
  σ_pos := by norm_num [ex]
  μ_pos := by norm_num [ex]
  ω_nonneg := by norm_num [ex]
  ε_nonneg := by norm_num [ex]
  αi_nonneg := by norm_num [ex]
  γi_nonneg := by norm_num [ex]
  γa_nonneg := by norm_num [ex]
  αq_nonneg := by norm_num [ex]
  γq_nonneg := by norm_num [ex]
  γh_nonneg := by norm_num [ex]
  d_nonneg := by norm_num [ex]
  θ₁_nonneg := by norm_num [ex]
  θ₂_nonneg := by norm_num [ex]
  θ_sum_le := by norm_num [ex]
  η_nonneg := by norm_num [ex]
  η_lt_one := by norm_num [ex]
  ρ_nonneg := by norm_num [ex]
  ρ_lt_one := by norm_num [ex]
  φ₁_mem := by norm_num [ex]
  φ₂_mem := by norm_num [ex]
  φ₃_mem := by norm_num [ex]
  φ₄_mem := by norm_num [ex]
  φ₅_mem := by norm_num [ex]

/-- The disease-free levels of `ex β` are `S* = 2` and `S_q* = 1`. -/
theorem ex_Sstar (β : ℝ) : (ex β).Sstar = 2 ∧ (ex β).Sqstar = 1 := by
  norm_num [ex, Parameters.Sstar, Parameters.Sqstar]

/-- `R_c = 5 β / 16` for `ex β`: with `g₁ = 2`, `g₂ = g₃ = g₄ = g₆ = 1`, `g₅ = 0`,
`R_c = (β / 2) · 2 / 2 · (1/2 + 1/8)`. -/
theorem ex_Rc (β : ℝ) : Rc (ex β) = 5 * β / 16 := by
  norm_num [Rc, ex, Parameters.b, Parameters.Sstar, Parameters.θ₃, Parameters.g₁,
    Parameters.g₂, Parameters.g₃, Parameters.g₄, Parameters.g₅, Parameters.g₆]
  ring

/-- `R_c = 5 / 8 < 1` at `β = 2`. -/
theorem ex_two_Rc_lt_one : Rc (ex 2) < 1 := by rw [ex_Rc]; norm_num

/-- `R_c = 5 / 4 > 1` at `β = 4`. -/
theorem ex_four_one_lt_Rc : 1 < Rc (ex 4) := by rw [ex_Rc]; norm_num

/-- For `β > 0`, the spectral radius of the next-generation matrix of `ex β` is `5 β / 16`. -/
theorem ex_R0 {β : ℝ} (hβ : 0 < β) :
    NextGenerationMatrix.R0 (newInfectionMatrix (ex β)) (transferMatrix (ex β)) =
      5 * β / 16 := by
  rw [(control_reproduction_number _ (ex_isAdmissible hβ)).2.2.1.1, ex_Rc]

/-- The field at the state `(E, I, A, Q, H, S, S_q, R) = (1, 1, 1, 1, 1, 1, 1, 1)` of `ex 2`. -/
theorem ex_field :
    field (ex 2) (fun _ => 1) =
      Sum.elim ![0, -1 / 2, -3 / 4, -3 / 4, -1] ![0, -1, -1] := by
  funext j
  rcases j with j | j <;> fin_cases j <;>
    norm_num [field, forceOfInfection, ex, Parameters.b, Parameters.θ₃, Parameters.g₁,
      Parameters.g₂, Parameters.g₃, Parameters.g₄, Parameters.g₅, Parameters.g₆]

/-- At the same state of `ex 2`, the new-infection rates are `ℱ = (2, 0, 0, 0, 0)`, the other
transfer rates `𝒱 = (2, 1/2, 3/4, 3/4, 1)`, and the source's Lyapunov function is `L = 5`. -/
theorem ex_newInfections_transfers_lyapunov :
    newInfections (ex 2) (fun _ => 1) = ![2, 0, 0, 0, 0] ∧
      transfers (ex 2) (fun _ => 1) = ![2, 1 / 2, 3 / 4, 3 / 4, 1] ∧
      lyapunov (ex 2) (fun _ => 1) = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> norm_num [newInfections, forceOfInfection, ex, Parameters.b]
  · funext i
    fin_cases i <;>
      norm_num [transfers, ex, Parameters.θ₃, Parameters.g₁, Parameters.g₂, Parameters.g₃,
        Parameters.g₄, Parameters.g₅, Parameters.g₆]
  · norm_num [lyapunov, ex, Parameters.a₂, Parameters.a₃, Parameters.a₄, Parameters.a₅,
      Parameters.b, Parameters.Sstar, Parameters.g₂, Parameters.g₃, Parameters.g₄,
      Parameters.g₅, Parameters.g₆]

/-- For admissible parameters, the constant disease-free state is a solution (non-vacuity of
`IsSolution`), and it lies in the feasible region. -/
theorem dfe_isSolution {p : Parameters} (hp : p.IsAdmissible) :
    IsSolution p (fun _ => dfe p) ∧ dfe p ∈ feasibleRegion p := by
  have h0 := (control_reproduction_number p hp).1
  refine ⟨fun t _ => by rw [h0]; exact hasDerivAt_const t (dfe p), fun j => ?_, ?_⟩
  · rcases j with j | j
    · simp [dfe]
    · have hSq0 : 0 ≤ p.Sqstar := div_nonneg (mul_nonneg hp.Λ_pos.le hp.ω_nonneg) hp.den_pos.le
      fin_cases j <;> simp [dfe, hp.Sstar_pos.le, hSq0]
  · have := Sstar_add_Sqstar hp.μ_pos.ne'
      (by linarith [hp.ε_nonneg, hp.ω_nonneg, hp.μ_pos] : p.ε + p.ω + p.μ ≠ 0)
    simp [dfe, Fintype.sum_sum_type, Fin.sum_univ_three, this]

/-- At `R_c = 5 / 8 < 1` the Jacobian at the disease-free equilibrium is Hurwitz and every
solution starting in the feasible region tends to the disease-free equilibrium. -/
theorem ex_two_stable :
    (jacobian (ex 2)).IsHurwitz ∧ ∀ x, IsSolution (ex 2) x → x 0 ∈ feasibleRegion (ex 2) →
      Tendsto x atTop (𝓝 (dfe (ex 2))) := by
  have h := control_reproduction_number _ (ex_isAdmissible (β := 2) (by norm_num))
  exact ⟨h.2.2.2.1.2.1.2 ex_two_Rc_lt_one,
    (h.2.2.2.2.2.2.1 ex_two_Rc_lt_one.le).2⟩

/-- At `R_c = 5 / 8 < 1`, local exponential stability reaches beyond the feasible region: for
some `h > 0`, the disease-free equilibrium with `S` raised by `h` lies outside the feasible
region and starts a solution. -/
theorem ex_two_solution_outside_feasibleRegion :
    ∃ h > 0, Function.update (dfe (ex 2)) (.inr 0) (dfe (ex 2) (.inr 0) + h) ∉
        feasibleRegion (ex 2) ∧
      ∃ x, IsSolution (ex 2) x ∧
        x 0 = Function.update (dfe (ex 2)) (.inr 0) (dfe (ex 2) (.inr 0) + h) := by
  obtain ⟨δ, K, α, hδ, hK, hα, h5⟩ :=
    (control_reproduction_number _ (ex_isAdmissible (β := 2) (by norm_num))).2.2.2.2.1
      ex_two_Rc_lt_one
  have hdiff : Function.update (dfe (ex 2)) (.inr 0) (dfe (ex 2) (.inr 0) + δ / 2) - dfe (ex 2) =
      Pi.single (.inr 0) (δ / 2) := by
    funext j
    by_cases hj : j = .inr 0
    · subst hj; simp
    · simp [hj]
  have hnorm : ‖Function.update (dfe (ex 2)) (.inr 0) (dfe (ex 2) (.inr 0) + δ / 2) -
      dfe (ex 2)‖ < δ := by
    rw [hdiff, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    linarith
  refine ⟨δ / 2, half_pos hδ, fun hmem => ?_, (h5 _ hnorm).1⟩
  have hsum := hmem.2
  obtain ⟨hS, hSq⟩ := ex_Sstar 2
  simp only [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_three, Function.update_apply,
    reduceCtorEq, ite_false, ite_true, dfe, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hsum
  rw [hS, hSq] at hsum
  norm_num [ex] at hsum
  linarith

/-- At `R_c = 5 / 4 > 1` the disease-free equilibrium is unstable in the feasible region. -/
theorem ex_four_unstable :
    ∃ ε > 0, ∀ δ > 0, ∃ x₀ ∈ feasibleRegion (ex 4), ‖x₀ - dfe (ex 4)‖ < δ ∧
      ∀ x, IsSolution (ex 4) x → x 0 = x₀ → ∃ t, 0 ≤ t ∧ ε ≤ ‖x t - dfe (ex 4)‖ :=
  (control_reproduction_number _ (ex_isAdmissible (β := 4) (by norm_num))).2.2.2.2.2.1
    ex_four_one_lt_Rc

/-- For `β > 0`, without controls `ex β` has basic reproduction number `5 β / 8`. -/
theorem ex_R0_withoutControls {β : ℝ} (hβ : 0 < β) :
    NextGenerationMatrix.R0 (newInfectionMatrix (ex β).withoutControls)
      (transferMatrix (ex β).withoutControls) = 5 * β / 8 := by
  rw [(control_reproduction_number _ (ex_isAdmissible hβ)).2.2.2.2.2.2.2.2.2]
  norm_num [ex, Parameters.θ₃]
  ring

/-- The baseline of the source's Table 2 (rates per day, `μ = 1 / (75.93 · 365)`), with no
controls; every transmission route, the hospitalized ones included, is active. -/
noncomputable def table2 : Parameters :=
  ⟨1.17561, 2.6576e-5, 0.7228, 0.6526, 0.3938, 0.1945, 1 / (75.93 * 365), 0.1282, 0.0044, 0.0579,
    0.3155, 0.0621, 0.0806, 0.0462, 0.0300, 0.0400, 0.0100, 0, 0, 0, 0, 0⟩

/-- The baseline of the source's Table 2 is admissible. -/
theorem table2_isAdmissible : table2.IsAdmissible where
  Λ_pos := by norm_num [table2]
  β_pos := by norm_num [table2]
  σ_pos := by norm_num [table2]
  μ_pos := by norm_num [table2]
  ω_nonneg := by norm_num [table2]
  ε_nonneg := by norm_num [table2]
  αi_nonneg := by norm_num [table2]
  γi_nonneg := by norm_num [table2]
  γa_nonneg := by norm_num [table2]
  αq_nonneg := by norm_num [table2]
  γq_nonneg := by norm_num [table2]
  γh_nonneg := by norm_num [table2]
  d_nonneg := by norm_num [table2]
  θ₁_nonneg := by norm_num [table2]
  θ₂_nonneg := by norm_num [table2]
  θ_sum_le := by norm_num [table2]
  η_nonneg := by norm_num [table2]
  η_lt_one := by norm_num [table2]
  ρ_nonneg := by norm_num [table2]
  ρ_lt_one := by norm_num [table2]
  φ₁_mem := by norm_num [table2]
  φ₂_mem := by norm_num [table2]
  φ₃_mem := by norm_num [table2]
  φ₄_mem := by norm_num [table2]
  φ₅_mem := by norm_num [table2]

/-- At the baseline of the source's Table 2 the spectral radius of the next-generation matrix
lies in `(2.2865, 2.2866)`; the source reports `2.287`. -/
theorem table2_R0 :
    2.2865 < NextGenerationMatrix.R0 (newInfectionMatrix table2) (transferMatrix table2) ∧
      NextGenerationMatrix.R0 (newInfectionMatrix table2) (transferMatrix table2) < 2.2866 := by
  rw [(control_reproduction_number _ table2_isAdmissible).2.2.1.1]
  constructor <;>
    norm_num [Rc, table2, Parameters.b, Parameters.Sstar, Parameters.θ₃, Parameters.g₁,
      Parameters.g₂, Parameters.g₃, Parameters.g₄, Parameters.g₅, Parameters.g₆]

end DomainsTest.Biology.Epidemiology.SEIAQHRInterventions
