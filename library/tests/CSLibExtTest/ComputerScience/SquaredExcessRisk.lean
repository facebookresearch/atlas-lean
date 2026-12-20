/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.SquaredExcessRisk

/-!
# Squared excess risk decomposition tests

Concrete checks on a two-point sample with distinct predictors and nonzero residuals,
plus the corollary that the excess risk dominates the multiplier process.
-/

open MeasureTheory ProbabilityTheory
open CSLibExt.MachineLearning.GeneralizationBounds

namespace CSLibExtTest.ComputerScience.SquaredExcessRisk

private def z2 : Fin 2 → Unit × ℝ := ![((), 1), ((), 3)]

private def f2 : Unit → ℝ := fun _ => 2

private def fstar2 : Unit → ℝ := fun _ => 0

example : squaredLoss f2 ((), 1) = 1 ∧ squaredLoss f2 ((), 3) = 1 := by
  constructor <;> norm_num [squaredLoss, f2]

example : squaredLoss fstar2 ((), 1) = 1 ∧ squaredLoss fstar2 ((), 3) = 9 := by
  constructor <;> norm_num [squaredLoss, fstar2]

example : empiricalRisk squaredLoss z2 f2 = 1 := by
  norm_num [empiricalRisk, squaredLoss, z2, f2, Fin.sum_univ_two]

example : empiricalRisk squaredLoss z2 fstar2 = 5 := by
  norm_num [empiricalRisk, squaredLoss, z2, fstar2, Fin.sum_univ_two]

example : quadraticProcess z2 f2 fstar2 = 4 := by
  norm_num [quadraticProcess, z2, f2, fstar2, Fin.sum_univ_two]

example : multiplierProcess z2 f2 fstar2 = -8 := by
  norm_num [multiplierProcess, z2, f2, fstar2, Fin.sum_univ_two]

example :
    empiricalRisk squaredLoss z2 f2 - empiricalRisk squaredLoss z2 fstar2 =
      quadraticProcess z2 f2 fstar2 + multiplierProcess z2 f2 fstar2 ∧
    0 < quadraticProcess z2 f2 fstar2 := by
  constructor
  · norm_num [empiricalRisk, squaredLoss, quadraticProcess, multiplierProcess, z2, f2,
      fstar2, Fin.sum_univ_two]
  · norm_num [quadraticProcess, z2, f2, fstar2, Fin.sum_univ_two]

theorem excess_ge_multiplier
    {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Measure (𝒳 × ℝ)} [IsProbabilityMeasure P]
    {F : Set (Lp ℝ 2 (P.map Prod.fst))}
    (hclosed : IsClosed F) (hconvex : Convex ℝ F)
    (hY : MemLp (fun z : 𝒳 × ℝ => z.2) 2 P)
    {fstar : Lp ℝ 2 (P.map Prod.fst)} (hstar : fstar ∈ F)
    (hmin : ∀ f ∈ F, risk squaredLoss P (fstar : 𝒳 → ℝ) ≤
      risk squaredLoss P (f : 𝒳 → ℝ))
    (hunique : ∀ f ∈ F, risk squaredLoss P (f : 𝒳 → ℝ) =
      risk squaredLoss P (fstar : 𝒳 → ℝ) → f = fstar)
    {n : ℕ} [NeZero n] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin n → Ω → 𝒳 × ℝ} (h_indep : iIndepFun Z μ)
    (hZ : ∀ i, Measurable (Z i)) (hlaw : ∀ i, μ.map (Z i) = P)
    {f : Lp ℝ 2 (P.map Prod.fst)} (hf : f ∈ F) (ω : Ω) :
    multiplierProcess (fun i => Z i ω) f fstar ≤
      empiricalRisk squaredLoss (fun i => Z i ω) (f : 𝒳 → ℝ) -
        empiricalRisk squaredLoss (fun i => Z i ω) (fstar : 𝒳 → ℝ) := by
  have h := empiricalRisk_squaredLoss_sub_eq_quadraticProcess_add_multiplierProcess
    hclosed hconvex hY hstar hmin hunique h_indep hZ hlaw f hf ω
  linarith [h.1, h.2]

end CSLibExtTest.ComputerScience.SquaredExcessRisk
