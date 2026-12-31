/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.DistortedEquilibriumSales
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for sector sales from equilibrium expenditure shares

1. A two-sector economy with a positive intermediate-input wedge `χ₁₀ = 1`, where final output
   exceeds labor income (`Y = 3/2`, `W L = 1`), `Ω₁₀ = 1/2`, `r = (2/3, 2/3)`, and
   `r · ω^L = 2/3 ≠ 1`. The theorem `sales_eq_normalized_vecMul` recovers `γ = (1, 1)`.
2. The empty economy (`S = 0`), verifying the boundary case.
3. A two-sector economy with a self-loop `M₀₀ = Q₀ = 1` where `det (I - Ω) = 0`, showing that
   the invertibility hypothesis `IsUnit (1 - d.Ω).det` is sharp: `γ₀ = 1` while
   `r₀ / (r · ω^L) = 0`.
-/

namespace DomainsTest.Economics.DistortedEquilibriumSales

open WantedExt.Economics.DistortedEquilibriumWanted

private def sumFinal : (Fin 2 → ℝ) → ℝ := fun y => y 0 + y 1

private def twoSectorTech : Fin 2 → (Fin 3 → ℝ) → ℝ
  | 0, u => u 0
  | 1, u => u 0 + 2 * u 1

private def twoSectorWedge : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 1 ∧ j = 0 then 1 else 0

private noncomputable def twoSectorData : EquilibriumData 2 where
  P := 1
  W := 1
  Q := 1
  Li := fun i => if i = 0 then 1 else 0
  M := fun i j => if i = 1 ∧ j = 0 then 1 / 2 else 0
  Yi := fun i => if i = 0 then 1 / 2 else 1
  Y := 3 / 2
  C := 1

private lemma sumFinal_hom :
    ∀ t : ℝ, 0 < t → ∀ x : Fin 2 → ℝ, 0 ≤ x →
      sumFinal (t • x) = t * sumFinal x := by
  intro t _ x _
  simp only [sumFinal, Pi.smul_apply, smul_eq_mul]
  ring

private lemma sumFinal_strict :
    ∀ x : Fin 2 → ℝ, 0 ≤ x → ∀ j : Fin 2,
      StrictMonoOn (fun t : ℝ => sumFinal (Function.update x j t)) (Set.Ici 0) := by
  intro x _ j a _ b _ hab
  fin_cases j <;> dsimp only [sumFinal] <;> simp <;> linarith

private lemma sumFinal_concave : ConcaveOn ℝ (Set.Ici 0) sumFinal :=
  ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) +
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).concaveOn (convex_Ici 0)

private lemma sumFinal_cont : ContinuousOn sumFinal (Set.Ici 0) :=
  ((continuous_apply 0).add (continuous_apply 1)).continuousOn

private lemma sumFinal_diff : ContDiffOn ℝ 1 sumFinal {x | ∀ j, 0 < x j} :=
  ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).add
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1)).contDiffOn

private noncomputable def twoSectorSpec :=
  distortedEquilibrium 2 1 one_pos sumFinal sumFinal_cont sumFinal_diff sumFinal_hom
    sumFinal_strict sumFinal_concave 1 (fun _ => one_pos) twoSectorTech
    (fun i => by
      fin_cases i
      · exact (continuous_apply 0).continuousOn
      · exact ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn)
    (fun i => by
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffOn
      · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).add
          (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))).contDiffOn)
    (fun i u _ k _ => by
      fin_cases i
      · exact (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt
      · exact ((differentiableAt_apply (𝕜 := ℝ) (0 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt).add
          (((differentiableAt_apply (𝕜 := ℝ) (1 : Fin 3) (Function.update u k (u k))).comp
            (u k) (hasDerivAt_update u k (u k)).differentiableAt).const_mul 2))
    (fun i t _ u _ => by
      fin_cases i
      · simp [twoSectorTech]
      · simp only [twoSectorTech, Pi.smul_apply, smul_eq_mul]; ring)
    (fun i u v _ huv => by
      fin_cases i
      · exact huv 0
      · have h0 := huv 0
        have h1 := huv 1
        dsimp only [twoSectorTech]
        linarith)
    (fun i => by
      fin_cases i
      · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).concaveOn (convex_Ici 0)
      · exact ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
          (2 : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)).concaveOn
            (convex_Ici 0))
    twoSectorWedge
    (fun i j => by dsimp only [twoSectorWedge]; split_ifs <;> norm_num)

private lemma twoSector_isEquilibrium : twoSectorSpec.val.IsEquilibrium twoSectorData := by
  have hspec := (twoSectorSpec.property.1 twoSectorData).2
  apply hspec
  refine ⟨one_pos, fun _ => zero_le_one,
    fun i => by dsimp only [twoSectorData]; split_ifs <;> norm_num,
    fun i j => by dsimp only [twoSectorData]; split_ifs <;> norm_num,
    fun i => by dsimp only [twoSectorData]; split_ifs <;> norm_num,
    by norm_num [twoSectorData], zero_le_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [twoSectorData, sumFinal]
  · intro i
    fin_cases i
    · change (1 : ℝ) = 1 * 1; norm_num
    · change (1 : ℝ) = 1 * (0 + 2 * (1 / 2)); norm_num
  · intro i
    fin_cases i
    · have hdot0 : ∀ v : Fin 3 → ℝ,
          shadowPrices twoSectorWedge twoSectorData 0 ⬝ᵥ v = v 0 + v 1 + v 2 := by
        intro v
        simp [shadowPrices, twoSectorWedge, twoSectorData, dotProduct, Fin.sum_univ_three]
        rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ, one_mul]
      have hleast : IsLeast ((fun v => shadowPrices twoSectorWedge twoSectorData 0 ⬝ᵥ v) ''
          unitRequirement 1 twoSectorTech 0) 1 := by
        refine ⟨⟨Fin.cons 1 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro k
          refine Fin.cases ?_ (fun _ => ?_) k <;> simp
        · simp [twoSectorTech]
        · change shadowPrices twoSectorWedge twoSectorData 0 ⬝ᵥ Fin.cons 1 0 = 1
          rw [hdot0]; change (1 : ℝ) + 0 + 0 = 1; norm_num
        · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
          simp only [twoSectorTech, Pi.one_apply, one_mul] at hv1
          have h1 : 0 ≤ v 1 := hv 1
          have h2 : 0 ≤ v 2 := hv 2
          change 1 ≤ shadowPrices twoSectorWedge twoSectorData 0 ⬝ᵥ v
          rw [hdot0]
          linarith
      refine ⟨(MathlibExt.Economics.Producer.costFn_eq_of_isLeast hleast).symm,
        Fin.cons 1 0, ⟨?_, ?_⟩, hleast, ?_, ?_⟩
      · intro k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp
      · simp [twoSectorTech]
      · change shadowPrices twoSectorWedge twoSectorData 0 ⬝ᵥ Fin.cons 1 0 = 1
        rw [hdot0]; change (1 : ℝ) + 0 + 0 = 1; norm_num
      · ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [twoSectorData]
    · have hdot1 : ∀ v : Fin 3 → ℝ,
          shadowPrices twoSectorWedge twoSectorData 1 ⬝ᵥ v = v 0 + 2 * v 1 + v 2 := by
        intro v
        simp [shadowPrices, twoSectorWedge, twoSectorData, dotProduct, Fin.sum_univ_three]
        rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ]
        simp only [Fin.isValue, Fin.one_eq_zero_iff]
        norm_num
      have hleast : IsLeast ((fun v => shadowPrices twoSectorWedge twoSectorData 1 ⬝ᵥ v) ''
          unitRequirement 1 twoSectorTech 1) 1 := by
        refine ⟨⟨Fin.cons 0 (fun j => if j = 0 then 1 / 2 else 0), ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro k; refine Fin.cases ?_ (fun j => ?_) k
          · simp
          · change 0 ≤ (if j = 0 then (1 / 2 : ℝ) else 0); split_ifs <;> norm_num
        · simp [twoSectorTech]
        · change shadowPrices twoSectorWedge twoSectorData 1 ⬝ᵥ
            Fin.cons 0 (fun j => if j = 0 then 1 / 2 else 0) = 1
          rw [hdot1]; change (0 : ℝ) + 2 * (1 / 2) + 0 = 1; norm_num
        · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
          simp only [twoSectorTech, Pi.one_apply, one_mul] at hv1
          have h2 : 0 ≤ v 2 := hv 2
          change 1 ≤ shadowPrices twoSectorWedge twoSectorData 1 ⬝ᵥ v
          rw [hdot1]
          linarith
      refine ⟨(MathlibExt.Economics.Producer.costFn_eq_of_isLeast hleast).symm,
        Fin.cons 0 (fun j => if j = 0 then 1 / 2 else 0), ⟨?_, ?_⟩, hleast, ?_, ?_⟩
      · intro k; refine Fin.cases ?_ (fun j => ?_) k
        · simp
        · change 0 ≤ (if j = 0 then (1 / 2 : ℝ) else 0); split_ifs <;> norm_num
      · simp [twoSectorTech]
      · change shadowPrices twoSectorWedge twoSectorData 1 ⬝ᵥ
          Fin.cons 0 (fun j => if j = 0 then 1 / 2 else 0) = 1
        rw [hdot1]; change (0 : ℝ) + 2 * (1 / 2) + 0 = 1; norm_num
      · ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [twoSectorData]
  · refine ⟨fun i => if i = 0 then 1 / 3 else 2 / 3,
      fun i => by dsimp only; split_ifs <;> norm_num,
      by norm_num [sumFinal],
      by simp [twoSectorData, dotProduct]; norm_num,
      fun u _ hu => by
        simp only [sumFinal] at hu
        simp only [twoSectorData, dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul]
        linarith,
      by ext i; fin_cases i <;> norm_num [twoSectorData]⟩
  · intro j
    fin_cases j
    · simp [twoSectorData]; norm_num
    · simp [twoSectorData]
  · simp [twoSectorData]
  · norm_num [twoSectorData]
  · simp [twoSectorWedge, twoSectorData]
    norm_num

private lemma twoSector_det_isUnit :
    IsUnit (1 - (twoSectorSpec.val.derived twoSectorData).Ω).det := by
  have hQ : ∀ i, 0 < twoSectorData.Q i := fun _ => one_pos
  have hΩ := (twoSectorSpec.property.2 twoSectorData twoSector_isEquilibrium hQ).1
  have hdet : (1 - (twoSectorSpec.val.derived twoSectorData).Ω).det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.one_apply, hΩ]
    norm_num [twoSectorData]
  rw [hdet]
  exact isUnit_one

/-- Concrete distorted two-sector equilibrium: `r · ω^L = 2/3 ≠ 1`,
yet `γ = r / (r · ω^L) = 1`. -/
example :
    let d := twoSectorSpec.val.derived twoSectorData
    let r := Matrix.vecMul d.β (1 - d.Ω)⁻¹
    d.γ = (fun i => r i / (r ⬝ᵥ d.ωL)) ∧ r ⬝ᵥ d.ωL = 2 / 3 ∧ d.γ = 1 := by
  intro d r
  have hQ : ∀ i, 0 < twoSectorData.Q i := fun _ => one_pos
  have hthm := sales_eq_normalized_vecMul 2 1 one_pos sumFinal sumFinal_cont sumFinal_diff
    sumFinal_hom sumFinal_strict sumFinal_concave 1 (fun _ => one_pos) twoSectorTech
    (fun i => by
      fin_cases i
      · exact (continuous_apply 0).continuousOn
      · exact ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1))).continuousOn)
    (fun i => by
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffOn
      · exact ((contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).add
          (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1))).contDiffOn)
    (fun i u _ k _ => by
      fin_cases i
      · exact (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt
      · exact ((differentiableAt_apply (𝕜 := ℝ) (0 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt).add
          (((differentiableAt_apply (𝕜 := ℝ) (1 : Fin 3) (Function.update u k (u k))).comp
            (u k) (hasDerivAt_update u k (u k)).differentiableAt).const_mul 2))
    (fun i t _ u _ => by
      fin_cases i
      · simp [twoSectorTech]
      · simp only [twoSectorTech, Pi.smul_apply, smul_eq_mul]; ring)
    (fun i u v _ huv => by
      fin_cases i
      · exact huv 0
      · have h0 := huv 0; have h1 := huv 1; dsimp only [twoSectorTech]; linarith)
    (fun i => by
      fin_cases i
      · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).concaveOn (convex_Ici 0)
      · exact ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) +
          (2 : ℝ) • (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1)).concaveOn
            (convex_Ici 0))
    twoSectorWedge (fun i j => by dsimp only [twoSectorWedge]; split_ifs <;> norm_num)
    twoSectorData twoSector_isEquilibrium hQ twoSector_det_isUnit
  have hder := twoSectorSpec.property.2 twoSectorData twoSector_isEquilibrium hQ
  have hΩ := hder.1
  have hωL := hder.2.1
  have hβ := hder.2.2.1
  have hγ := hder.2.2.2.1
  have hr : r = fun _ => 2 / 3 := by
    have hmul : Matrix.vecMul (fun _ : Fin 2 => (2 / 3 : ℝ)) (1 - d.Ω) = d.β := by
      funext j
      fin_cases j
      · change ∑ i : Fin 2, (2 / 3 : ℝ) * (1 - d.Ω) i 0 = d.β 0
        rw [Fin.sum_univ_two, hβ 0]
        change (2 / 3 : ℝ) * (1 - d.Ω 0 0) + (2 / 3 : ℝ) * (0 - d.Ω 1 0) = _
        rw [hΩ 0 0, hΩ 1 0]
        norm_num [twoSectorData]
      · change ∑ i : Fin 2, (2 / 3 : ℝ) * (1 - d.Ω) i 1 = d.β 1
        rw [Fin.sum_univ_two, hβ 1]
        change (2 / 3 : ℝ) * (0 - d.Ω 0 1) + (2 / 3 : ℝ) * (1 - d.Ω 1 1) = _
        rw [hΩ 0 1, hΩ 1 1]
        norm_num [twoSectorData]
    have hinv := congrArg (fun x => Matrix.vecMul x (1 - d.Ω)⁻¹) hmul
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ twoSector_det_isUnit,
      Matrix.vecMul_one] at hinv
    exact hinv.symm
  refine ⟨hthm, ?_, ?_⟩
  · change ∑ i : Fin 2, r i * d.ωL i = 2 / 3
    rw [hr, Fin.sum_univ_two, hωL 0, hωL 1]
    norm_num [twoSectorData]
  · funext i
    rw [hγ i]
    norm_num [twoSectorData]

/-- Boundary case: for an economy with zero sectors, the conclusion holds vacuously. -/
example (e : EquilibriumData 0)
    (he : (distortedEquilibrium 0 1 one_pos (fun _ => 0)
      continuous_const.continuousOn contDiff_const.contDiffOn
      (fun _ _ _ _ => by simp)
      (fun _ _ j => Fin.elim0 j)
      (concaveOn_const 0 (convex_Ici 0))
      Fin.elim0 (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      0 (fun i => Fin.elim0 i)).val.IsEquilibrium e) :
    let spec := (distortedEquilibrium 0 1 one_pos (fun _ => 0)
      continuous_const.continuousOn contDiff_const.contDiffOn
      (fun _ _ _ _ => by simp)
      (fun _ _ j => Fin.elim0 j)
      (concaveOn_const 0 (convex_Ici 0))
      Fin.elim0 (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      0 (fun i => Fin.elim0 i)).val
    let d := spec.derived e
    let r := Matrix.vecMul d.β (1 - d.Ω)⁻¹
    d.γ = fun i => r i / (r ⬝ᵥ d.ωL) :=
  sales_eq_normalized_vecMul 0 1 one_pos (fun _ => 0)
    continuous_const.continuousOn contDiff_const.contDiffOn
    (fun _ _ _ _ => by simp)
    (fun _ _ j => Fin.elim0 j)
    (concaveOn_const 0 (convex_Ici 0))
    Fin.elim0 (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    0 (fun i => Fin.elim0 i) e he (fun i => Fin.elim0 i) (by simp)

-- Hypothesis sharpness: a singular `I - Ω` from a self-loop (`M₀₀ = Q₀ = 1`) yields an
-- equilibrium with `γ₀ = 1` while `r₀ / (r · ω^L) = 0`.
private def loopTech : Fin 2 → (Fin 3 → ℝ) → ℝ
  | 0, u => u 1
  | 1, u => u 0

private def loopData : EquilibriumData 2 where
  P := 1
  W := 1
  Q := 1
  Li := fun i => if i = 1 then 1 else 0
  M := fun i j => if i = 0 ∧ j = 0 then 1 else 0
  Yi := fun i => if i = 1 then 1 else 0
  Y := 1
  C := 1

private noncomputable def loopSpec :=
  distortedEquilibrium 2 1 one_pos sumFinal sumFinal_cont sumFinal_diff sumFinal_hom
    sumFinal_strict sumFinal_concave 1 (fun _ => one_pos) loopTech
    (fun i => by
      fin_cases i
      · exact (continuous_apply 1).continuousOn
      · exact (continuous_apply 0).continuousOn)
    (fun i => by
      fin_cases i
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 1).contDiffOn
      · exact (contDiff_apply ℝ (fun _ : Fin 3 => ℝ) 0).contDiffOn)
    (fun i u _ k _ => by
      fin_cases i
      · exact (differentiableAt_apply (𝕜 := ℝ) (1 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt
      · exact (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 3) (Function.update u k (u k))).comp
          (u k) (hasDerivAt_update u k (u k)).differentiableAt)
    (fun i t _ u _ => by fin_cases i <;> simp [loopTech])
    (fun i _ _ _ huv => by
      fin_cases i
      · exact huv 1
      · exact huv 0)
    (fun i => by
      fin_cases i
      · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).concaveOn (convex_Ici 0)
      · exact (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).concaveOn (convex_Ici 0))
    0 (fun _ _ => le_rfl)

private lemma loop_isEquilibrium : loopSpec.val.IsEquilibrium loopData := by
  have hspec := (loopSpec.property.1 loopData).2
  apply hspec
  refine ⟨one_pos, fun _ => zero_le_one,
    fun i => by dsimp only [loopData]; split_ifs <;> norm_num,
    fun i j => by dsimp only [loopData]; split_ifs <;> norm_num,
    fun i => by dsimp only [loopData]; split_ifs <;> norm_num,
    zero_le_one, zero_le_one,
    by norm_num [loopData, sumFinal],
    fun i => by
      fin_cases i
      · change (1 : ℝ) = 1 * 1; norm_num
      · change (1 : ℝ) = 1 * 1; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hdotL : ∀ (s : Fin 2) (v : Fin 3 → ℝ),
        shadowPrices 0 loopData s ⬝ᵥ v = v 0 + v 1 + v 2 := by
      intro s v
      simp [shadowPrices, loopData, dotProduct, Fin.sum_univ_three]
      rw [show (2 : Fin 3) = Fin.succ 1 from rfl, Fin.cons_succ, one_mul]
    fin_cases i
    · have hleast : IsLeast ((fun v => shadowPrices 0 loopData 0 ⬝ᵥ v) ''
          unitRequirement 1 loopTech 0) 1 := by
        refine ⟨⟨Fin.cons 0 (fun j => if j = 0 then 1 else 0), ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro k; refine Fin.cases ?_ (fun j => ?_) k
          · simp
          · change 0 ≤ (if j = 0 then (1 : ℝ) else 0); split_ifs <;> norm_num
        · simp [loopTech]
        · change shadowPrices 0 loopData 0 ⬝ᵥ Fin.cons 0 (fun j => if j = 0 then 1 else 0) = 1
          rw [hdotL]; change (0 : ℝ) + 1 + 0 = 1; norm_num
        · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
          simp only [loopTech, Pi.one_apply, one_mul] at hv1
          have h0 : 0 ≤ v 0 := hv 0
          have h2 : 0 ≤ v 2 := hv 2
          change 1 ≤ shadowPrices 0 loopData 0 ⬝ᵥ v
          rw [hdotL]
          linarith
      refine ⟨(MathlibExt.Economics.Producer.costFn_eq_of_isLeast hleast).symm,
        Fin.cons 0 (fun j => if j = 0 then 1 else 0), ⟨?_, ?_⟩, hleast, ?_, ?_⟩
      · intro k; refine Fin.cases ?_ (fun j => ?_) k
        · simp
        · change 0 ≤ (if j = 0 then (1 : ℝ) else 0); split_ifs <;> norm_num
      · simp [loopTech]
      · change shadowPrices 0 loopData 0 ⬝ᵥ Fin.cons 0 (fun j => if j = 0 then 1 else 0) = 1
        rw [hdotL]; change (0 : ℝ) + 1 + 0 = 1; norm_num
      · ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [loopData]
    · have hleast : IsLeast ((fun v => shadowPrices 0 loopData 1 ⬝ᵥ v) ''
          unitRequirement 1 loopTech 1) 1 := by
        refine ⟨⟨Fin.cons 1 0, ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp
        · simp [loopTech]
        · change shadowPrices 0 loopData 1 ⬝ᵥ Fin.cons 1 0 = 1
          rw [hdotL]; change (1 : ℝ) + 0 + 0 = 1; norm_num
        · rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
          simp only [loopTech, Pi.one_apply, one_mul] at hv1
          have h1 : 0 ≤ v 1 := hv 1
          have h2 : 0 ≤ v 2 := hv 2
          change 1 ≤ shadowPrices 0 loopData 1 ⬝ᵥ v
          rw [hdotL]
          linarith
      refine ⟨(MathlibExt.Economics.Producer.costFn_eq_of_isLeast hleast).symm,
        Fin.cons 1 0, ⟨?_, ?_⟩, hleast, ?_, ?_⟩
      · intro k; refine Fin.cases ?_ (fun _ => ?_) k <;> simp
      · simp [loopTech]
      · change shadowPrices 0 loopData 1 ⬝ᵥ Fin.cons 1 0 = 1
        rw [hdotL]; change (1 : ℝ) + 0 + 0 = 1; norm_num
      · ext k; refine Fin.cases ?_ (fun j => ?_) k <;> simp [loopData]
  · refine ⟨fun i => if i = 1 then 1 else 0,
      fun i => by dsimp only; split_ifs <;> norm_num,
      by norm_num [sumFinal],
      by simp [loopData, dotProduct],
      fun u _ hu => by
        simp only [sumFinal] at hu
        simp only [loopData, dotProduct, Fin.sum_univ_two, Pi.one_apply, one_mul]
        linarith,
      by ext i; fin_cases i <;> norm_num [loopData]⟩
  · intro j; fin_cases j <;> simp [loopData]
  · simp [loopData]
  · norm_num [loopData]
  · simp [loopData]

example :
    let d := loopSpec.val.derived loopData
    let r := Matrix.vecMul d.β (1 - d.Ω)⁻¹
    ¬ IsUnit (1 - d.Ω).det ∧ d.γ ≠ (fun i => r i / (r ⬝ᵥ d.ωL)) := by
  intro d r
  have hQ : ∀ i, 0 < loopData.Q i := fun _ => one_pos
  have hder := loopSpec.property.2 loopData loop_isEquilibrium hQ
  have hΩ := hder.1
  have hγ := hder.2.2.2.1
  have hdet0 : (1 - d.Ω).det = 0 := by
    rw [Matrix.det_fin_two]
    change (1 - d.Ω 0 0) * (1 - d.Ω 1 1) - (0 - d.Ω 0 1) * (0 - d.Ω 1 0) = 0
    rw [hΩ 0 0, hΩ 1 1, hΩ 0 1, hΩ 1 0]
    norm_num [loopData]
  refine ⟨by rw [hdet0]; exact not_isUnit_zero, fun h => ?_⟩
  have h0 := congrFun h 0
  have hinv : (1 - d.Ω)⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit _ (by
    rw [hdet0]; exact not_isUnit_zero)
  have hr0 : r = 0 := by simp [r, hinv]
  rw [hγ 0, hr0] at h0
  norm_num [loopData] at h0

end DomainsTest.Economics.DistortedEquilibriumSales
