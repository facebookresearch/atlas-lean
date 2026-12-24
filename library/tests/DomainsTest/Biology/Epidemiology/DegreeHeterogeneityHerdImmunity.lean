/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity

/-!
# Tests for degree heterogeneity and disease-induced herd immunity

Two equally large classes of degrees `1` and `2`, a population of `N = 1`, per-link transmission
rate `τ = 2` and recovery rate `γ = 1` give `R₀ = 10/3`. The reproduction number of the state
`[S_k] = N_k θ^k` is `1` at `θ = 1/2`, where the fraction ever infected, `5/8`, is strictly below
`1 - 1/R₀ = 7/10`. With a single class of degree `1` and `τ = 2`, `γ = 1`, the two agree at
`θ = 1/2`. Finally, `susceptible_eq_mul_pow` applies to a lockdown-type transmission rate that
jumps from `1` to `2` at `t = 1`.
-/

namespace DomainsTest.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity

open Domains.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity Real

private def deg : Fin 2 → ℕ := ![1, 2]

private noncomputable def P (_ : Fin 2) : ℝ := 1 / 2

private lemma P_nonneg (i : Fin 2) : 0 ≤ P i := by norm_num [P]

private lemma P_sum : ∑ i, P i = 1 := by norm_num [P, Fin.sum_univ_two]

private lemma basic :
    reproductionNumber deg 2 1 (fun i => P i * 1) (fun i => P i * 1) = 10 / 3 := by
  rw [reproductionNumber_eq deg _ _ (by norm_num) (by norm_num) (fun i => by norm_num [P])
    (fun i => by norm_num [P])]
  norm_num [deg, P, Fin.sum_univ_two]

private lemma threshold :
    reproductionNumber deg 2 1 (fun i => P i * 1) (fun i => P i * 1 * (1 / 2) ^ deg i) = 1 := by
  rw [reproductionNumber_eq deg _ _ (by norm_num) (by norm_num) (fun i => by norm_num [P])
    (fun i => by norm_num [P])]
  norm_num [deg, P, Fin.sum_univ_two]

example : 1 - ∑ i, P i * (1 / 2 : ℝ) ^ deg i = 5 / 8 := by
  norm_num [deg, P, Fin.sum_univ_two]

/-- With two different degrees the herd immunity level is strictly below `1 - 1/R₀`. -/
example : 1 - ∑ i, P i * (1 / 2 : ℝ) ^ deg i <
    1 - 1 / reproductionNumber deg 2 1 (fun i => P i * 1) (fun i => P i * 1) := by
  have h := herdImmunityLevel_le deg P P_nonneg P_sum one_pos two_pos one_pos
    (by rw [basic]; norm_num) ⟨by norm_num, by norm_num⟩ threshold
  refine lt_of_le_of_ne h.1 fun heq => ?_
  have := h.2.1 heq 0 1 (by norm_num [P]) (by norm_num [P])
  simp [deg] at this

/-- With a single degree the herd immunity level equals `1 - 1/R₀`. -/
example : 1 - ∑ _i : Fin 1, (1 : ℝ) * (1 / 2 : ℝ) ^ 1 =
    1 - 1 / reproductionNumber (fun _ : Fin 1 => 1) 2 1 (fun _ => 1 * 1) (fun _ => 1 * 1) := by
  have hR₀ : reproductionNumber (fun _ : Fin 1 => 1) 2 1 (fun _ => 1 * 1) (fun _ => 1 * 1) = 2 := by
    rw [reproductionNumber_eq _ _ _ (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)]
    norm_num
  have hθ : reproductionNumber (fun _ : Fin 1 => 1) 2 1 (fun _ => 1 * 1)
      (fun _ => 1 * 1 * (1 / 2) ^ 1) = 1 := by
    rw [reproductionNumber_eq _ _ _ (by norm_num) (by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)]
    norm_num
  exact ((herdImmunityLevel_le (fun _ : Fin 1 => 1) (fun _ => 1) (fun _ => zero_le_one)
    (by simp) one_pos two_pos one_pos (by rw [hR₀]; norm_num) ⟨by norm_num, by norm_num⟩
    hθ).2.2 fun _ _ _ _ => rfl)

/-- A lockdown-type transmission rate: `1` up to `t = 1`, then `2`. -/
private noncomputable def step (t : ℝ) : ℝ := if t ≤ 1 then 1 else 2

private lemma step_mul_one_monotone : Monotone fun t => step t * 1 := by
  intro s t hst
  simp only [step, mul_one]
  split_ifs with hs ht ht
  · exact le_rfl
  · norm_num
  · exact absurd (hst.trans ht) hs
  · exact le_rfl

private lemma step_mul_one_continuousAt {t : ℝ} (ht : t ≠ 1) :
    ContinuousAt (fun s => step s * 1) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    simp [step, hs.le]
  · refine (continuousAt_const (y := (2 : ℝ))).congr ?_
    filter_upwards [Ioi_mem_nhds h] with s hs
    simp [step, not_le.2 hs]

/-- The integration lemma accepts a transmission rate with a jump: here for `k = 0`, whose
susceptibles stay constant. -/
example (c : ℝ) : c = c * exp (-∫ s in (0 : ℝ)..3, step s * 1) ^ 0 :=
  susceptible_eq_mul_pow (S := fun _ => c) (β := step) (p := fun _ => 1) (k := 0) (T := 3)
    (by norm_num) (Set.countable_singleton 1) step_mul_one_monotone.intervalIntegrable
    (fun _ ht => step_mul_one_continuousAt fun h => ht.2 (Set.mem_singleton_iff.2 h))
    continuousOn_const (fun t _ => by simpa using hasDerivAt_const t c)

end DomainsTest.Biology.Epidemiology.DegreeHeterogeneityHerdImmunity
