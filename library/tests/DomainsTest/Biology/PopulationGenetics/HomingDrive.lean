/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.HomingDrive
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the homing-drive model

Three alleles `W = 0`, `D = 1` and a resistant allele `R = 2` (`Fin 3`). The drive heterozygote
`WD` has viability `4/5`, every other genotype viability `1`. In the invading drive `WD` transmits
`W`, `D`, `R` with probabilities `1/20, 9/10, 1/20` and the drive heterozygote `DR` transmits `D`,
`R` with probabilities `7/10, 3/10`, so that `2 * p_{WD,D} * f_{WD} = 36/25 > 1 = f_{WW}` and
`λ = 11/25`. In the declining drive `WD` segregates in Mendelian fashion, so that
`2 * p_{WD,D} * f_{WD} = 4/5 < 1`, and `DR` transmits only `R`. Every other genotype segregates in
Mendelian fashion. The tests evaluate the definitions on a population of drive heterozygotes,
check the hypotheses of `invasion_condition` for both drives (non-vacuity), and derive from it the
eigenvalue `11/25`, the instability of the drive-free state in the ε–δ sense, and the decline of
the second drive.
-/

open Domains.Biology.PopulationGenetics.HomingDrive

namespace DomainsTest.Biology.PopulationGenetics.HomingDrive

/-! ### Mendelian segregation and allele frequencies -/

example : mendelian (s(0, 0) : Sym2 (Fin 3)) 0 = 1 := by simp

example : mendelian (s(0, 1) : Sym2 (Fin 3)) 1 = 1 / 2 := by simp

example : mendelian (s(0, 2) : Sym2 (Fin 3)) 1 = 0 := by simp

/-- In a population of drive heterozygotes the drive allele has frequency `1/2`. -/
example : alleleFreq (Pi.single (s(0, 1) : Sym2 (Fin 3)) 1) 1 = 1 / 2 := by
  simp [alleleFreq, Pi.single_apply]

/-! ### The two drives -/

/-- Viabilities: `4/5` for the drive heterozygote, `1` otherwise. -/
noncomputable def f₁ : Sym2 (Fin 3) → ℝ := fun g => if g = s(0, 1) then 4 / 5 else 1

/-- The invading drive: `WD` transmits `W, D, R` with probabilities `1/20, 9/10, 1/20`, `DR`
transmits `D, R` with probabilities `7/10, 3/10`; every other genotype segregates in Mendelian
fashion. -/
noncomputable def p₁ : Sym2 (Fin 3) → Fin 3 → ℝ := fun g c =>
  if g = s(0, 1) then ![1 / 20, 9 / 10, 1 / 20] c
  else if g = s(1, 2) then ![0, 7 / 10, 3 / 10] c else mendelian g c

theorem hf₁ (g : Sym2 (Fin 3)) : 0 < f₁ g := by
  unfold f₁; split_ifs <;> norm_num

theorem hp0₁ (g : Sym2 (Fin 3)) (c : Fin 3) : 0 ≤ p₁ g c := by
  unfold p₁
  split_ifs
  · fin_cases c <;> norm_num
  · fin_cases c <;> norm_num
  · exact mendelian_nonneg g c

theorem hp1₁ (g : Sym2 (Fin 3)) : ∑ c, p₁ g c = 1 := by
  unfold p₁
  split_ifs
  · simp [Fin.sum_univ_three]; norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · exact sum_mendelian g

/-- The genotypes that do not carry `D`, and `DD`, are neither `WD` nor `DR`. -/
theorem ne_of_drive_free {g : Sym2 (Fin 3)} (hg : 1 ∉ g ∨ g = s(1, 1)) :
    g ≠ s(0, 1) ∧ g ≠ s(1, 2) := by
  rcases hg with hg | rfl
  · exact ⟨fun h => hg (by simp [h]), fun h => hg (by simp [h])⟩
  · decide

theorem hmendel₁ (g : Sym2 (Fin 3)) (hg : 1 ∉ g ∨ g = s(1, 1)) (c : Fin 3) :
    p₁ g c = mendelian g c := by
  simp [p₁, (ne_of_drive_free hg).1, (ne_of_drive_free hg).2]

theorem hhom₁ : 1 / 2 ≤ p₁ s(0, 1) 1 := by
  simp [p₁]; norm_num

/-! ### The definitions on a population of drive heterozygotes -/

/-- Drive gametes are produced at the rate `p_{WD,D} * f_{WD} = 18/25`. -/
example : gameteRate f₁ p₁ (Pi.single s(0, 1) 1) 1 = 18 / 25 := by
  simp [gameteRate, Pi.single_apply, p₁, f₁]; norm_num

/-- Wild-type and resistant gametes are each produced at the rate `1/25`, all gametes at `4/5`. -/
example : gameteRate f₁ p₁ (Pi.single s(0, 1) 1) 0 = 1 / 25 ∧
    gameteRate f₁ p₁ (Pi.single s(0, 1) 1) 2 = 1 / 25 := by
  constructor <;> simp [gameteRate, Pi.single_apply, p₁, f₁] <;> norm_num

/-- The total gamete production rate is `f_{WD} = 4/5`. -/
example : totalRate f₁ p₁ (Pi.single s(0, 1) 1) = 4 / 5 := by
  simp [totalRate, gameteRate, Pi.single_apply, Fin.sum_univ_three, p₁, f₁]; norm_num

/-- Zygote rates: `F_a * F_a` for a homozygote and `2 * F_a * F_b` for a heterozygote. -/
example (F : Fin 3 → ℝ) : zygoteRate F s(1, 1) = F 1 * F 1 ∧
    zygoteRate F s(0, 1) = 2 * (F 0 * F 1) := by
  constructor <;> simp [zygoteRate_mk]

/-- The field at the all-`WD` state: the heterozygote frequency falls at the rate
`2 * F_W * F_D - ψ ^ 2 = 36/625 - 16/25 = -364/625`, the drive homozygote frequency rises at
the rate `F_D ^ 2 = 324/625`. -/
example : field f₁ p₁ (Pi.single s(0, 1) 1) s(0, 1) = -364 / 625 ∧
    field f₁ p₁ (Pi.single s(0, 1) 1) s(1, 1) = 324 / 625 := by
  have hF : ∀ c, gameteRate f₁ p₁ (Pi.single s(0, 1) 1) c = p₁ s(0, 1) c * f₁ s(0, 1) := by
    intro c; simp [gameteRate, Pi.single_apply]
  have hψ : totalRate f₁ p₁ (Pi.single s(0, 1) 1) = 4 / 5 := by
    simp only [totalRate, hF, Fin.sum_univ_three]; simp [p₁, f₁]; norm_num
  constructor
  · simp only [field, zygoteRate_mk, hF, hψ]; simp [p₁, f₁]; norm_num
  · simp only [field, zygoteRate_mk, hF, hψ]
    simp [p₁, f₁]; norm_num

/-- The total frequency is conserved at a state of total `1` (`sum_field`). -/
example : ∑ g, field f₁ p₁ (Pi.single s(0, 1) 1) g = 0 := by
  rw [sum_field]; simp

/-! ### The invasion condition for the invading drive -/

theorem invades₁ : f₁ s(0, 0) < 2 * p₁ s(0, 1) 1 * f₁ s(0, 1) := by
  simp [p₁, f₁]; norm_num

/-- At the drive-free state the drive gamete rate grows at the rate `λ = 11/25`. -/
example : driveGrowth f₁ p₁ 1 (driveFree 0) = 11 / 25 := by
  rw [driveGrowth_driveFree f₁ p₁ (by decide) hp1₁ (fun c => hmendel₁ _ (by decide) c)]
  simp [p₁, f₁]; norm_num

/-- The drive-free state is an equilibrium. -/
example : field f₁ p₁ (driveFree 0) = 0 :=
  (invasion_condition (by decide) hf₁ hp0₁ hp1₁ hmendel₁ hhom₁).1

/-- `11/25` is an eigenvalue of the linearization at the drive-free state. -/
example : Module.End.HasEigenvalue
    ((fderiv ℝ (field f₁ p₁) (driveFree 0) : (Sym2 (Fin 3) → ℝ) →ₗ[ℝ] Sym2 (Fin 3) → ℝ))
    (11 / 25) := by
  have h := (invasion_condition (by decide) hf₁ hp0₁ hp1₁ hmendel₁ hhom₁).2.1.1
  have hrate : (2 * p₁ s(0, 1) 1 * f₁ s(0, 1) - f₁ s(0, 0)) * f₁ s(0, 0) = 11 / 25 := by
    simp [p₁, f₁]; norm_num
  rwa [hrate] at h

/-- **Instability in the ε–δ sense.** There is `r > 0` such that arbitrarily close to the
drive-free state there are population states (nonnegative, total `1`) from which a solution
staying in the simplex leaves the closed ball of radius `r`: replace a fraction `η` of `WW` by
`WD`, which makes the drive gamete rate `18/25 * η` positive. -/
example : ∃ r > 0, ∀ δ > 0, ∃ x₀ : Sym2 (Fin 3) → ℝ, (∀ g, 0 ≤ x₀ g) ∧ ∑ g, x₀ g = 1 ∧
    ‖x₀ - driveFree 0‖ < δ ∧ ∃ T > 0, ∃ x : ℝ → Sym2 (Fin 3) → ℝ, x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f₁ p₁ (x t)) t ∧ (∀ g, 0 ≤ x t g) ∧
        ∑ g, x t g = 1) ∧ r < ‖x T - driveFree 0‖ := by
  obtain ⟨r, hr, hesc⟩ :=
    (invasion_condition (by decide) hf₁ hp0₁ hp1₁ hmendel₁ hhom₁).2.2.2.1 invades₁
  refine ⟨r, hr, fun δ hδ => ?_⟩
  set η := min (δ / 2) (min r 1) with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηr : η ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set x₀ : Sym2 (Fin 3) → ℝ := Pi.single s(0, 0) (1 - η) + Pi.single s(0, 1) η
  have hne : (s(0, 0) : Sym2 (Fin 3)) ≠ s(0, 1) := by decide
  have hx₀ : ∀ g, 0 ≤ x₀ g := by
    intro g
    simp only [x₀, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  have hsum : ∑ g, x₀ g = 1 := by
    simp only [x₀, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    ring
  have hdist : ‖x₀ - driveFree 0‖ ≤ η := by
    refine (pi_norm_le_iff_of_nonneg hη0.le).2 fun g => ?_
    rw [Real.norm_eq_abs]
    by_cases h1 : g = s(0, 0)
    · subst h1
      simp [x₀, driveFree, hne, abs_of_pos hη0]
    · by_cases h2 : g = s(0, 1)
      · subst h2
        simp [x₀, driveFree, Ne.symm hne, abs_of_pos hη0]
      · simp [x₀, driveFree, h1, h2, hη0.le]
  have hF : 0 < gameteRate f₁ p₁ x₀ 1 := by
    have : gameteRate f₁ p₁ x₀ 1 = 18 / 25 * η := by
      simp only [gameteRate, x₀, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num [p₁, f₁]
    rw [this]; positivity
  obtain ⟨T, hT, x, hx0, hsol, hfar⟩ := hesc x₀ hx₀ hsum (hdist.trans hηr) hF
  exact ⟨x₀, hx₀, hsum, hdist.trans_lt hηδ, T, hT, x, hx0, hsol, hfar⟩

/-! ### The invasion condition for the declining drive -/

/-- The declining drive: `DR` transmits only `R`; every other genotype, `WD` included, segregates
in Mendelian fashion. -/
noncomputable def p₂ : Sym2 (Fin 3) → Fin 3 → ℝ := fun g c =>
  if g = s(1, 2) then ![0, 0, 1] c else mendelian g c

theorem hp0₂ (g : Sym2 (Fin 3)) (c : Fin 3) : 0 ≤ p₂ g c := by
  unfold p₂
  split_ifs
  · fin_cases c <;> norm_num
  · exact mendelian_nonneg g c

theorem hp1₂ (g : Sym2 (Fin 3)) : ∑ c, p₂ g c = 1 := by
  unfold p₂
  split_ifs
  · simp [Fin.sum_univ_three]
  · exact sum_mendelian g

theorem hmendel₂ (g : Sym2 (Fin 3)) (hg : 1 ∉ g ∨ g = s(1, 1)) (c : Fin 3) :
    p₂ g c = mendelian g c := by
  simp [p₂, (ne_of_drive_free hg).2]

theorem hhom₂ : 1 / 2 ≤ p₂ s(0, 1) 1 := by
  simp [p₂]

theorem declines₂ : 2 * p₂ s(0, 1) 1 * f₁ s(0, 1) < f₁ s(0, 0) := by
  simp [p₂, f₁]; norm_num

/-- With Mendelian `WD` and `f_{WD} = 4/5 < f_{WW}`, the drive allele frequency decays
exponentially along solutions that start in the nonnegative orthant, as long as they stay close
to the drive-free state. -/
example : ∃ r > 0, ∃ C > 0, ∃ c > 0, ∀ (T : ℝ) (x : ℝ → Sym2 (Fin 3) → ℝ),
    (∀ t ∈ Set.Icc 0 T, HasDerivAt x (field f₁ p₂ (x t)) t) → (∀ g, 0 ≤ x 0 g) →
    (∀ t ∈ Set.Icc 0 T, ‖x t - driveFree 0‖ ≤ r) → ∀ t ∈ Set.Icc 0 T,
      alleleFreq (x t) 1 ≤ C * alleleFreq (x 0) 1 * Real.exp (-(c * t)) :=
  (invasion_condition (by decide) hf₁ hp0₂ hp1₂ hmendel₂ hhom₂).2.2.2.2 declines₂

end DomainsTest.Biology.PopulationGenetics.HomingDrive
