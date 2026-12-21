/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEAIRMobilityNetwork

/-!
# Tests for the SEAIR epidemic on a weighted mobility graph

Without mobility, two cities with $\beta = 2$, $\xi = \theta = 1/2$, $\sigma = 1$ and
$\gamma_A = \gamma_I = 1$ have $R_0 = 3/2$. For two cities with weights $\omega(1, 2) = 1/4$ and
$\omega(2, 1) = 1$, the matrix
$V_{11} = 2 I + D_\omega - M$ is invertible and travel is balanced for $N^* = (1, 4)$, so
$(N^*, 0, 0, 0, 0)$ is an equilibrium. The vector field sums to $0$ and its removed component is
$\Delta_\omega R + \gamma_A A + \gamma_I I$; data with $S(\cdot, 0) = 2 N^*$ do not converge to
$(N^*, 0, 0, 0, 0)$, and neither do data with an exposed individual at time $0$.
-/

namespace DomainsTest.Biology.Epidemiology.SEAIRMobilityNetwork

open Matrix Filter Topology
open MathlibExt.Analysis.ODE MathlibExt.Biology.Epidemiology
open Domains.Biology.Epidemiology.SEAIRMobilityNetwork

/- The mobility weights of the two-city example. -/
private noncomputable abbrev ω₂ : Fin 2 → Fin 2 → ℝ := ![![0, 1 / 4], ![1, 0]]

private theorem ω₂_nonneg : ∀ x y, 0 ≤ ω₂ x y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [ω₂]

private theorem ω₂_diag : ∀ x, ω₂ x x = 0 := by
  intro x
  fin_cases x <;> rfl

private theorem ω₂_balanced : ∀ x y, ω₂ y x * ![1, 4] x = ω₂ x y * ![1, 4] y := by
  intro x y
  fin_cases x <;> fin_cases y <;> norm_num [ω₂]

/- Without mobility, `β = 2`, `ξ = θ = 1/2`, `σ = 1` and `γA = γI = 1` give `R₀ = 3/2`. -/
example :
    let ω : Fin 2 → Fin 2 → ℝ := fun _ _ => 0
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ω
    let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal fun x => ∑ y, ω y x
    let V₁₁ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1 + D - M
    let V₂₂ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1 + D - M
    let V₃₃ : Matrix (Fin 2) (Fin 2) ℝ := (1 : ℝ) • 1 + (0 : ℝ) • (D - M)
    NextGenerationMatrix.R0
      (fromBlocks 0 (fromCols (((2 : ℝ) * (1 / 2)) • 1 + ((1 : ℝ) * 2 * (1 / 2)) • M)
        ((2 : ℝ) • 1 + ((1 : ℝ) * 2 * 0) • M)) 0 0)
      (fromBlocks V₁₁ 0 (fromRows ((-((1 - 1 / 2) * 1 : ℝ)) • 1) ((-(1 / 2 * 1 : ℝ)) • 1))
        (fromBlocks V₂₂ 0 0 V₃₃)) = 3 / 2 := by
  intro ω M D V₁₁ V₂₂ V₃₃
  have h := (r0_eq_spectralRadius_local_add_travel (ι := Fin 2) (fun _ _ => 0)
    (fun _ _ => le_rfl) (fun _ => rfl) (β := 2) (ξ := 1 / 2) (θ := 1 / 2) (k := 1) one_pos
    one_pos one_pos le_rfl).2.2.2.2 (fun _ _ => rfl) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  exact h.trans (by norm_num)

/- The exposed-class transition block is invertible. -/
example : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    diagonal (fun x => ∑ y, ω₂ y x) - Matrix.of ω₂) :=
  (r0_eq_spectralRadius_local_add_travel ω₂ ω₂_nonneg ω₂_diag (β := 1) (ξ := 1) (θ := 1 / 2)
    (ε := 1) (k := 2) two_pos one_pos one_pos zero_le_one).1.1

/- Balanced travel makes the disease-free state an equilibrium. -/
example : seairField ω₂ 1 1 2 (1 / 2) 1 1 1 2 ![![1, 4], 0, 0, 0, 0] = 0 :=
  (seairField_total_conserved ω₂ 1 1 2 (1 / 2) 1 1 1 2).1 ![1, 4] ω₂_balanced

/- The components of the vector field sum to zero. -/
example (v : Fin 5 → Fin 2 → ℝ) : ∑ c, ∑ x, seairField ω₂ 1 1 2 (1 / 2) 1 1 1 2 v c x = 0 :=
  (seairField_total_conserved ω₂ 1 1 2 (1 / 2) 1 1 1 2).2.1 v

/- The removed component of the vector field. -/
example (v : Fin 5 → Fin 2 → ℝ) (x : Fin 2) :
    seairField ω₂ 1 1 2 (1 / 2) 3 5 1 2 v 4 x =
      ∑ y, (ω₂ x y * v 4 y - ω₂ y x * v 4 x) + 3 * v 2 x + 5 * v 3 x :=
  (seairField_spec ω₂ 1 1 2 (1 / 2) 3 5 1 2 v x).2.2.2.2

/- Nonnegative data with `S(·, 0) = 2 N*` do not converge to `(N*, 0, 0, 0, 0)`. -/
example (u : ℝ → Fin 5 → Fin 2 → ℝ)
    (hu : IsForwardSolution (seairField ω₂ 1 1 2 (1 / 2) 1 1 1 2) u) (h0 : ∀ c, 0 ≤ u 0 c)
    (hS : u 0 0 = (2 : ℝ) • ![1, 4]) :
    ¬ Tendsto u atTop (𝓝 ![![1, 4], 0, 0, 0, 0]) :=
  (seairField_total_conserved ω₂ 1 1 2 (1 / 2) 1 1 1 2).2.2.2.2 ![1, 4] u hu
    (by simp [Fin.sum_univ_two]; norm_num) h0 hS

/- Data with an exposed individual at time `0`, along which `A, I ≥ 0`, do not converge to
`(N*, 0, 0, 0, 0)`, whatever the reproduction number. -/
example (u : ℝ → Fin 5 → Fin 2 → ℝ)
    (hu : IsForwardSolution (seairField ω₂ 1 1 2 (1 / 2) 1 1 1 2) u) (h0 : ∀ c, 0 ≤ u 0 c)
    (hAI : ∀ t, 0 ≤ t → 0 ≤ u t 2 ∧ 0 ≤ u t 3) (hE : u 0 1 0 = 1) :
    ¬ Tendsto u atTop (𝓝 ![![1, 4], 0, 0, 0, 0]) := by
  intro hT
  have h := ((seairField_infection_free_of_tendsto ω₂ two_pos one_pos one_pos ![1, 4] u hu h0
    hAI hT).2 0 le_rfl).1
  rw [h] at hE
  simp at hE

end DomainsTest.Biology.Epidemiology.SEAIRMobilityNetwork
