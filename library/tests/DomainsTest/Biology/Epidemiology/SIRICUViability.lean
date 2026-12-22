/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIRICUViability
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Tests for the viable and no-effort sets of the SIR model under an ICU constraint: explicit
trajectories (infection-free, susceptible-free and a Carathéodory one), trajectories of the
extreme constant controls, the values of `Γ_A` (below the herd-immunity level, on the decreasing
branch and truncated at `0`), the lockdown threshold `s_M*` and `Φ_B` around it, `Γ_B` at a point
where it has a closed form, `Γ_A ≤ Φ_B` and `Γ_A < Γ_B` there, and states inside and outside each
region: `(1/2, 1/2)` is viable under lockdown but neither invariant nor viable under vaccination,
and `(e²/10, 1/10)` is viable under vaccination but not invariant. -/

@[expose] public section

open Real Set

namespace DomainsTest.Biology.Epidemiology.SIRICUViability

open Domains.Biology.Epidemiology.SIRICUViability

/-! ### Trajectories -/

/-- With no infection, constant vaccination at rate `v₀` gives `s(t) = s₀ e^{-v₀ t}`, whatever
the transmission rate. -/
example (γ s₀ v₀ : ℝ) (b : ℝ → ℝ) :
    IsTrajectory γ b (fun _ => v₀) (fun t => s₀ * exp (-v₀ * t)) (fun _ => 0) where
  continuousOn_susceptible := by fun_prop
  continuousOn_infected := continuousOn_const
  hasDerivWithinAt_susceptible t _ := by
    have := (((hasDerivAt_id' t).const_mul (-v₀)).exp.const_mul s₀).hasDerivWithinAt
      (s := Ici t)
    convert this using 1
    ring
  hasDerivWithinAt_infected t _ := by
    simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ)

/-- Without susceptibles, infected individuals recover: `i(t) = i₀ e^{-γ t}` for any controls. -/
example (γ i₀ : ℝ) (b v : ℝ → ℝ) :
    IsTrajectory γ b v (fun _ => 0) (fun t => i₀ * exp (-γ * t)) where
  continuousOn_susceptible := continuousOn_const
  continuousOn_infected := by fun_prop
  hasDerivWithinAt_susceptible t _ := by
    simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  hasDerivWithinAt_infected t _ := by
    have := (((hasDerivAt_id' t).const_mul (-γ)).exp.const_mul i₀).hasDerivWithinAt
      (s := Ici t)
    convert this using 1
    ring

/-- An infection-free constant state is a Carathéodory trajectory without vaccination. -/
example (γ s₀ : ℝ) (b : ℝ → ℝ) :
    IsCaratheodoryTrajectory γ b (fun _ => 0) (fun _ => s₀) (fun _ => 0) where
  absolutelyContinuousOnInterval_susceptible _ _ :=
    (LipschitzWith.const s₀).lipschitzOnWith.absolutelyContinuousOnInterval
  absolutelyContinuousOnInterval_infected _ _ :=
    (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  ae_hasDerivAt := Filter.Eventually.of_forall fun t =>
    ⟨by simpa using hasDerivAt_const t s₀, by simpa using hasDerivAt_const t (0 : ℝ)⟩

/-- Maximal vaccination `v ≡ v_M` has a trajectory from `(1/2, 1/4)`, and it stays in `𝕋`. -/
example : ∃ s i : ℝ → ℝ, IsTrajectory 1 (fun _ => 4) (fun _ => 1) s i ∧ s 0 = 1 / 2 ∧
    i 0 = 1 / 4 ∧ ∀ t, 0 ≤ t → (s t, i t) ∈ triangle := by
  obtain ⟨s, i, h, hs, hi⟩ := exists_isTrajectory_const (γ := 1) (b₀ := 4) (v₀ := 1)
    (s₀ := 1 / 2) (i₀ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, i, h, hs, hi, fun t ht => h.mem_triangle (B := 4) (V := 1) (by norm_num)
    (fun _ _ => ⟨⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩⟩) ?_ ht⟩
  rw [hs, hi]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- A bang-bang vaccination, `v_M` until time `1` and `0` afterwards, is admissible. -/
example : IsVaccinationControl 2 (fun t => if t < 1 then 2 else 0) := fun t _ => by
  change (if t < 1 then (2 : ℝ) else 0) ∈ Icc 0 2
  split_ifs <;> norm_num

/-! ### The boundary curves -/

private theorem exp_two : exp 2 = exp 1 * exp 1 := by
  rw [← exp_add]
  norm_num

/-- Below the herd-immunity level `γ / β = 1/4`, `Γ_A = i_M`. -/
example : noEffortBoundary 4 1 (1 / 2) (1 / 8) = 1 / 2 := by
  simp only [noEffortBoundary, show (1 : ℝ) / 8 ≤ 1 / 4 by norm_num, ↓reduceIte]

/-- On the decreasing branch, `Γ_A(e/4) = 1 - e/4` for `β = 4`, `γ = 1`, `i_M = 1/2`. -/
example : noEffortBoundary 4 1 (1 / 2) (exp 1 / 4) = 1 - exp 1 / 4 := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h1 : ¬ exp 1 / 4 ≤ 1 / 4 := fun h => by linarith
  have hp : peakOrbit 4 1 (1 / 2) (exp 1 / 4) = 1 - exp 1 / 4 := by
    rw [peakOrbit, show (4 : ℝ) * (exp 1 / 4) / 1 = exp 1 by ring, log_exp]
    ring
  simp only [noEffortBoundary, h1, ↓reduceIte, hp]
  exact max_eq_right (by linarith)

/-- Truncation at `0`: for `β = 20`, `γ = 1`, `i_M = 1/10`, the peak-orbit expression is
`1/4 - e²/20 < 0` at `s = e²/20`, and `Γ_A(e²/20) = 0`. -/
example : noEffortBoundary 20 1 (1 / 10) (exp 2 / 20) = 0 := by
  have he := exp_one_gt_d9
  have h2 := exp_two
  have h1 : ¬ exp 2 / 20 ≤ 1 / 20 := fun h => by nlinarith
  have hp : peakOrbit 20 1 (1 / 10) (exp 2 / 20) = 1 / 4 - exp 2 / 20 := by
    rw [peakOrbit, show (20 : ℝ) * (exp 2 / 20) / 1 = exp 2 by ring, log_exp]
    ring
  simp only [noEffortBoundary, h1, ↓reduceIte, hp]
  exact max_eq_left (by nlinarith)

/-- The lockdown threshold in closed form: for `β_* = 4`, `γ = 1` and `i_M = (e - 2)/4`, the
root `s_M*` of `i_M - s + 1/4 + (1/4) log (4 s)` is `e/4`. -/
theorem lockdownThreshold_example : lockdownThreshold 4 1 ((exp 1 - 2) / 4) = exp 1 / 4 := by
  have he := exp_one_gt_d9
  have hroot : peakOrbit 4 1 ((exp 1 - 2) / 4) (exp 1 / 4) = 0 := by
    rw [peakOrbit, show (4 : ℝ) * (exp 1 / 4) / 1 = exp 1 by ring, log_exp]
    ring
  exact ((lockdownThreshold_spec (by norm_num) (by norm_num) (by linarith)).2.2 _
    (by linarith) hroot).symm

/-- `Φ_B` is `i_M` below `γ / β_*` and `0` beyond the threshold `s_M* = e/4`. -/
example : lockdownBoundary 4 1 ((exp 1 - 2) / 4) (1 / 8) = (exp 1 - 2) / 4 ∧
    lockdownBoundary 4 1 ((exp 1 - 2) / 4) (exp 1 / 2) = 0 := by
  have he := exp_one_gt_d9
  refine ⟨by simp only [lockdownBoundary, show (1 : ℝ) / 8 ≤ 1 / 4 by norm_num, ↓reduceIte], ?_⟩
  have h1 : ¬ exp 1 / 2 ≤ 1 / 4 := fun h => by linarith
  have h2 : ¬ exp 1 / 2 < lockdownThreshold 4 1 ((exp 1 - 2) / 4) := by
    rw [lockdownThreshold_example]
    intro h
    linarith
  simp only [lockdownBoundary, h1, h2, ↓reduceIte]

/-- `Γ_B` in closed form: for `β = 10`, `γ = 1`, `i_M = 1/2` and `v_M = e² + 5/e - 8 > 0`, the
maximal-vaccination orbit through `(1/10, 1/2)` passes through `(e²/10, 1/(2e))`. -/
theorem vaccinationBoundary_example :
    vaccinationBoundary 10 1 (1 / 2) (exp 2 + 5 * exp (-1) - 8) (exp 2 / 10) = exp (-1) / 2 := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h2 := exp_two
  have hinv : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  have hpos := exp_pos (-1)
  have hvM : 0 < exp 2 + 5 * exp (-1) - 8 := by nlinarith
  have hs : (1 : ℝ) / 10 < exp 2 / 10 := by nlinarith
  have hF : vaccinationLevel 10 1 (1 / 2) (exp 2 + 5 * exp (-1) - 8) (exp 2 / 10)
      (exp (-1) / 2) = 0 := by
    rw [vaccinationLevel, show (10 : ℝ) * (exp 2 / 10) / 1 = exp 2 by ring,
      show exp (-1) / 2 / (1 / 2) = exp (-1) by ring, log_exp, log_exp]
    ring
  exact ((vaccinationBoundary_spec (by norm_num) (by norm_num) (by norm_num) hvM hs).2.2 _
    (by positivity) hF).symm

/-- At the same point `Γ_A(e²/10) = 4/5 - e²/10`, strictly below `Γ_B(e²/10) = 1/(2e)`. -/
theorem noEffortBoundary_example :
    noEffortBoundary 10 1 (1 / 2) (exp 2 / 10) = 4 / 5 - exp 2 / 10 := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h2 := exp_two
  have h1 : ¬ exp 2 / 10 ≤ 1 / 10 := fun h => by nlinarith
  have hp : peakOrbit 10 1 (1 / 2) (exp 2 / 10) = 4 / 5 - exp 2 / 10 := by
    rw [peakOrbit, show (10 : ℝ) * (exp 2 / 10) / 1 = exp 2 by ring, log_exp]
    ring
  simp only [noEffortBoundary, h1, ↓reduceIte, hp]
  exact max_eq_right (by nlinarith)

example : noEffortBoundary 10 1 (1 / 2) (exp 2 / 10) <
    vaccinationBoundary 10 1 (1 / 2) (exp 2 + 5 * exp (-1) - 8) (exp 2 / 10) := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h2 := exp_two
  have hinv : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  have hpos := exp_pos (-1)
  rw [noEffortBoundary_example, vaccinationBoundary_example]
  nlinarith

/-- `Γ_A ≤ Φ_B` and `Γ_A ≤ Γ_B` everywhere, for `β = 4`, `β_* = 2`, `γ = 1`, `i_M = 1/2`,
`v_M = 1`; and `Γ_B = Γ_A` without vaccination. -/
example (s : ℝ) : noEffortBoundary 4 1 (1 / 2) s ≤ lockdownBoundary 2 1 (1 / 2) s ∧
    noEffortBoundary 4 1 (1 / 2) s ≤ vaccinationBoundary 4 1 (1 / 2) 1 s ∧
    vaccinationBoundary 4 1 (1 / 2) 0 s = noEffortBoundary 4 1 (1 / 2) s :=
  ⟨noEffortBoundary_le_lockdownBoundary (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      s,
    noEffortBoundary_le_vaccinationBoundary (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) s, congrFun vaccinationBoundary_zero s⟩

/-! ### States inside and outside the regions -/

/-- Below the herd-immunity level, `(1/8, 1/4)` is safe under every vaccination policy. -/
example : ((1 : ℝ) / 8, (1 : ℝ) / 4) ∈
    invariantSet (IsVaccinationControl 1) (IsTrajectory 1 fun _ => 4) (1 / 2) := by
  rw [invariantSet_vaccination (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  change (1 : ℝ) / 4 ≤ noEffortBoundary 4 1 (1 / 2) (1 / 8)
  simp only [noEffortBoundary, show (1 : ℝ) / 8 ≤ 1 / 4 by norm_num, ↓reduceIte]
  norm_num

private theorem log_two_lt_one : log 2 < 1 := by
  have := log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  linarith

/-- At the capacity above the herd-immunity level, `(1/2, 1/2)` is not in the no-effort set:
`Γ_A(1/2) = 1/4 + (log 2)/4 < 1/2` for `β = 4`, `γ = 1`, `i_M = 1/2`. -/
example :
    ((1 : ℝ) / 2, (1 : ℝ) / 2) ∉ noEffortSet (IsTrajectory 1 fun _ => 4) (fun _ => 0) (1 / 2) := by
  rw [noEffortSet_eq (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨-, h⟩
  change (1 : ℝ) / 2 ≤ noEffortBoundary 4 1 (1 / 2) (1 / 2) at h
  have h1 : ¬ (1 : ℝ) / 2 ≤ 1 / 4 := by norm_num
  have hp : peakOrbit 4 1 (1 / 2) (1 / 2) = 1 / 4 + log 2 / 4 := by
    rw [peakOrbit, show (4 : ℝ) * (1 / 2) / 1 = 2 by norm_num]
    ring
  simp only [noEffortBoundary, h1, ↓reduceIte, hp] at h
  have := log_two_lt_one
  have := log_pos (show (1 : ℝ) < 2 by norm_num)
  rcases le_max_iff.1 h with h | h <;> linarith

/-- The strongest lockdown `b ≡ β_* = 2` keeps `(1/2, 1/2)` within the capacity: there
`s = γ / β_*`, so `Φ_B(1/2) = i_M`. -/
example : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∈
    viableSet (IsLockdownControl 2 4) (fun b => IsTrajectory 1 b fun _ => 0) (1 / 2) := by
  rw [viableSet_lockdown (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  change (1 : ℝ) / 2 ≤ lockdownBoundary 2 1 (1 / 2) (1 / 2)
  simp only [lockdownBoundary, le_refl, ↓reduceIte]

/-- No vaccination policy with `v_M = 1` keeps `(1/2, 1/2)` within the capacity `i_M = 1/2`
when `β = 4`, `γ = 1`: `Γ_B(1/2) < 1/2`. -/
example : ((1 : ℝ) / 2, (1 : ℝ) / 2) ∉
    viableSet (IsVaccinationControl 1) (IsTrajectory 1 fun _ => 4) (1 / 2) := by
  rw [viableSet_vaccination (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rintro ⟨-, h⟩
  change (1 : ℝ) / 2 ≤ vaccinationBoundary 4 1 (1 / 2) 1 (1 / 2) at h
  obtain ⟨hpos, hF, -⟩ := vaccinationBoundary_spec (β := 4) (γ := 1) (iM := 1 / 2) (vM := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (show (1 : ℝ) / 4 < 1 / 2 by norm_num)
  set φ := vaccinationBoundary 4 1 (1 / 2) 1 (1 / 2)
  rw [vaccinationLevel, show (4 : ℝ) * (1 / 2) / 1 = 2 by norm_num] at hF
  have hl : 0 ≤ log (φ / (1 / 2)) := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have := log_two_lt_one
  linarith

/-- Maximal vaccination keeps `(e²/10, 1/10)` within the capacity `i_M = 1/2` for `β = 10`,
`γ = 1`, `v_M = e² + 5/e - 8`, although the uncontrolled epidemic from there exceeds it. -/
example : ((exp 2 / 10, 1 / 10) : ℝ × ℝ) ∈
      viableSet (IsVaccinationControl (exp 2 + 5 * exp (-1) - 8))
        (IsTrajectory 1 fun _ => 10) (1 / 2) ∧
    ((exp 2 / 10, 1 / 10) : ℝ × ℝ) ∉
      invariantSet (IsVaccinationControl (exp 2 + 5 * exp (-1) - 8))
        (IsTrajectory 1 fun _ => 10) (1 / 2) := by
  have he := exp_one_gt_d9
  have he' := exp_one_lt_d9
  have h2 := exp_two
  have hinv : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  have hpos := exp_pos (-1)
  have hvM : 0 ≤ exp 2 + 5 * exp (-1) - 8 := by nlinarith
  have hT : ((exp 2 / 10, 1 / 10) : ℝ × ℝ) ∈ triangle :=
    ⟨by positivity, by norm_num, by change exp 2 / 10 + 1 / 10 ≤ 1; nlinarith⟩
  rw [viableSet_vaccination (by norm_num) (by norm_num) (by norm_num) hvM,
    invariantSet_vaccination (by norm_num) (by norm_num) (by norm_num) hvM]
  refine ⟨⟨hT, ?_⟩, fun h => ?_⟩
  · change (1 : ℝ) / 10 ≤
      vaccinationBoundary 10 1 (1 / 2) (exp 2 + 5 * exp (-1) - 8) (exp 2 / 10)
    rw [vaccinationBoundary_example]
    nlinarith
  · have h' : (1 : ℝ) / 10 ≤ noEffortBoundary 10 1 (1 / 2) (exp 2 / 10) := h.2
    rw [noEffortBoundary_example] at h'
    nlinarith

end DomainsTest.Biology.Epidemiology.SIRICUViability
