/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.DistortedEquilibrium
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for the distorted equilibrium

One sector produces from labor alone, `Q = L₁`, and final output is that sector's final use,
`Y = Y₁`, with labor supply one and productivity one. The data with all prices, the wage and
every quantity equal to one, and no intermediate input, are an equilibrium for every wedge
`χ ≥ -1`:

* with no wedge, of the wanted specification, whose assumptions the economy satisfies;
* with the subsidy `χ = -1/2`, of the general construction, which the wanted specification cannot
  take because it requires nonnegative wedges.

At that equilibrium, the labor elasticity of the sector is one, its intermediate elasticity is
zero, and its influence is one.
-/

namespace DomainsTest.Economics.DistortedEquilibrium

open WantedExt.Economics.DistortedEquilibriumWanted

-- Final output is the final use of the one sector.
private def oneSectorFinal : (Fin 1 → ℝ) → ℝ := fun y => y 0

-- The sector produces from labor alone.
private def oneSectorTech : Fin 1 → (Fin 2 → ℝ) → ℝ := fun _ u => u 0

-- Prices, the wage and every quantity equal one, with no intermediate input.
private def oneSectorData : EquilibriumData 1 where
  P := 1
  W := 1
  Q := 1
  Li := 1
  M := 0
  Yi := 1
  Y := 1
  C := 1

-- The input prices of the sector at the data, applied to a bundle.
private theorem shadowPrices_dotProduct (χ : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 2 → ℝ) :
    shadowPrices χ oneSectorData 0 ⬝ᵥ v = v 0 + (1 + χ 0 0) * v 1 := by
  simp [shadowPrices, oneSectorData, dotProduct, Fin.sum_univ_two]

-- The data are an equilibrium of the general construction for every wedge `χ ≥ -1`.
private theorem isEquilibrium_oneSector (χ : Matrix (Fin 1) (Fin 1) ℝ) (hχ : -1 ≤ χ 0 0) :
    (DistortedEquilibriumSpecification.ofPrimitives 1 oneSectorFinal 1 oneSectorTech
      χ).IsEquilibrium oneSectorData := by
  have hleast : IsLeast ((fun v => shadowPrices χ oneSectorData 0 ⬝ᵥ v) ''
      unitRequirement 1 oneSectorTech 0) 1 := by
    refine ⟨⟨Fin.cons 1 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun _ => ?_) k <;> simp
    · simp [oneSectorTech]
    · simp [shadowPrices_dotProduct]
    · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
      simp only [oneSectorTech, Pi.one_apply, one_mul] at hv1
      change 1 ≤ shadowPrices χ oneSectorData 0 ⬝ᵥ v
      rw [shadowPrices_dotProduct]
      have h1 : 0 ≤ v 1 := hv 1
      have h2 : 0 ≤ (1 + χ 0 0) * v 1 := mul_nonneg (by linarith) h1
      linarith
  refine ⟨one_pos, fun _ => zero_le_one, fun _ => zero_le_one, fun _ _ => le_rfl,
    fun _ => zero_le_one, zero_le_one, zero_le_one, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [oneSectorData, oneSectorTech]
  · intro i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    refine ⟨(MathlibExt.Economics.Producer.costFn_eq_of_isLeast hleast).symm,
      Fin.cons 1 0, ⟨?_, ?_⟩, hleast, ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun _ => ?_) k <;> simp
    · simp [oneSectorTech]
    · rw [shadowPrices_dotProduct]
      simp [oneSectorData]
    · ext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp [oneSectorData]
  · refine ⟨1, zero_le_one, rfl, by simp [oneSectorData, dotProduct], ?_, by simp [oneSectorData]⟩
    intro u _ hu
    simp only [oneSectorFinal] at hu
    simp [oneSectorData, dotProduct, hu]
  · intro j
    simp [oneSectorData]
  · simp [oneSectorData]
  · simp [oneSectorData]
  · simp [oneSectorData]

-- The one-sector economy satisfies the assumptions of the wanted specification, with no wedge.
private noncomputable def oneSectorSpecification :=
  distortedEquilibrium 1 1 one_pos oneSectorFinal (continuous_apply 0).continuousOn
    (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0).contDiffOn
    (fun t _ x _ => by simp [oneSectorFinal])
    (fun x _ j => by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      intro a _ b _ hab
      simpa [oneSectorFinal] using hab)
    ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).concaveOn (convex_Ici 0))
    1 (fun _ => one_pos) oneSectorTech
    (fun _ => (continuous_apply 0).continuousOn)
    (fun _ => (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).contDiffOn)
    (fun _ u _ k _ =>
      (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 2) (Function.update u k (u k))).comp (u k)
        (hasDerivAt_update u k (u k)).differentiableAt)
    (fun _ t _ u _ => by simp [oneSectorTech])
    (fun _ _ _ _ h => h 0)
    (fun _ => (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).concaveOn (convex_Ici 0))
    0 (fun _ _ => le_rfl)

/-- The wanted specification admits an equilibrium of the one-sector economy. -/
example : oneSectorSpecification.1.IsEquilibrium oneSectorData :=
  (oneSectorSpecification.2.1 oneSectorData).2 (isEquilibrium_oneSector 0 (by norm_num))

/-- The general construction admits the same data as an equilibrium under the subsidy
`χ = -1/2`, a wedge that the wanted specification cannot take. -/
example :
    (DistortedEquilibriumSpecification.ofPrimitives 1 oneSectorFinal 1 oneSectorTech
      (fun _ _ => -1 / 2)).IsEquilibrium oneSectorData :=
  isEquilibrium_oneSector _ (by norm_num)

/-- At the equilibrium, the labor elasticity of the sector is one. -/
example : (oneSectorSpecification.1.derived oneSectorData).σL 0 = 1 := by
  change (if 0 < (1 : ℝ) then deriv (fun t : ℝ => Real.log (Real.exp t)) (Real.log 1) else 0) = 1
  simp [Real.log_exp]

/-- At the equilibrium, the intermediate elasticity is zero and the influence is one. -/
example : (oneSectorSpecification.1.derived oneSectorData).sigma = 0 ∧
    (oneSectorSpecification.1.derived oneSectorData).μ = some 1 := by
  classical
  have hsigma : (oneSectorSpecification.1.derived oneSectorData).sigma = 0 := by
    ext i j
    simp [oneSectorSpecification, distortedEquilibrium,
      DistortedEquilibriumSpecification.ofPrimitives, oneSectorData]
  have hβ : (oneSectorSpecification.1.derived oneSectorData).β = 1 := by
    ext j
    change oneSectorData.P j * oneSectorData.Yi j / oneSectorData.Y = 1
    simp [oneSectorData]
  refine ⟨hsigma, ?_⟩
  change (if IsUnit (1 - (oneSectorSpecification.1.derived oneSectorData).sigma).det then
    some (Matrix.vecMul (oneSectorSpecification.1.derived oneSectorData).β
      (1 - (oneSectorSpecification.1.derived oneSectorData).sigma)⁻¹) else none) = some 1
  rw [hsigma, hβ, sub_zero, Matrix.det_one, ite_eq_left isUnit_one, inv_one,
    Matrix.vecMul_one]

end DomainsTest.Economics.DistortedEquilibrium
