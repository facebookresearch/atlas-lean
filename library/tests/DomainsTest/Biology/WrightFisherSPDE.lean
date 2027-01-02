/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.WrightFisherSPDE

/-!
# Tests for the well-posedness of the Wright–Fisher SPDE

`WantedExt.Biology.WrightFisherSPDEWanted.weaklyWellPosed_wrightFisherSPDE` is applied, with a
non-constant `[0, 1]`-valued initial profile touching both `0` and `1`, to three illustrative
drifts exercising different regimes of the theorem:

* `b(z) = -z + 𝟙_{1}(z)`, discontinuous at `1`: the radius condition holds with equality at
  `R = 1` and fails at `R = 2`;
* `b(z) = -z - 𝟙_{1}(z)`, with a jump down, so that `b(1) = -2`;
* `b(z) = 1 - z - z ^ 2 / 4`, continuous with `b(0) > 0 > b(1)`: the radius condition holds with
  equality at `R = 2` and fails at `R = 1`.

`DomainsTest.Biology.WrightFisherSPDE.mutation_wellPosed` is a corollary for the drift
`b(z) = a (1 - z) - c z` of two-way mutation and an arbitrary continuous `[0, 1]`-valued initial
profile.
-/

@[expose] public section

namespace DomainsTest.Biology.WrightFisherSPDE

open MeasureTheory
open scoped NNReal ENNReal
open WantedExt.Biology.WrightFisherSPDEWanted

/-- The coefficients of `b(z) = -z`. -/
private def linCoeff (k : ℕ) : ℝ := if k = 1 then -1 else 0

/-- The coefficients of `b(z) = 1 - z - z ^ 2 / 4`. -/
private noncomputable def quadCoeff (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then -1 else if k = 2 then -(1 / 4) else 0

/-- An initial profile that is not constant and touches both `0` and `1`. -/
private noncomputable def wave (x : ℝ) : ℝ := (1 + Real.sin x) / 2

private lemma wave_continuous : Continuous wave := by unfold wave; fun_prop

private lemma wave_mem (x : ℝ) : wave x ∈ Set.Icc (0 : ℝ) 1 := by
  have h₁ := Real.neg_one_le_sin x
  have h₂ := Real.sin_le_one x
  constructor <;> unfold wave <;> linarith

private lemma lin_series (z : ℝ) : driftSeries linCoeff z = -z := by
  unfold driftSeries
  rw [tsum_eq_single 1 (by intro k hk; simp [linCoeff, hk])]
  simp [linCoeff]

private lemma quad_series (z : ℝ) :
    driftSeries quadCoeff z = 1 - z - 1 / 4 * z ^ 2 := by
  unfold driftSeries
  rw [tsum_eq_sum (s := Finset.range 3) (by
    intro k hk
    have : 3 ≤ k := by simpa using hk
    simp [quadCoeff, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega])]
  simp [Finset.sum_range_succ, quadCoeff]
  ring

private lemma lin_clzSum (c : ℝ) : clzSum linCoeff c 1 = ENNReal.ofReal |c| := by
  have h : ∀ k : { k : ℕ // k ≠ 1 }, linCoeff k = 0 := fun k => by simp [linCoeff, k.2]
  simp [clzSum, h]

private lemma quad_clzSum (R : ℝ) (hR : 1 ≤ R) :
    clzSum quadCoeff 0 R = ENNReal.ofReal (R⁻¹ + 1 / 4 * R) := by
  have hR0 : 0 ≤ R⁻¹ := inv_nonneg.2 (by linarith)
  unfold clzSum
  rw [tsum_eq_sum (s := {⟨0, by decide⟩, ⟨2, by decide⟩}) (by
    rintro ⟨k, hk⟩ hk'
    have h0 : k ≠ 0 := fun h => hk' (by simp [h])
    have h2 : k ≠ 2 := fun h => hk' (by simp [h])
    simp [quadCoeff, h0, hk, h2]), Finset.sum_pair (by simp)]
  have h1 : clzWeightFin R 0 = ENNReal.ofReal R⁻¹ := by simp [clzWeightFin]
  have h2 : clzWeightFin R 2 = ENNReal.ofReal R := by simp [clzWeightFin]
  have h3 : |quadCoeff 0| = 1 := by simp [quadCoeff]
  have h4 : |quadCoeff 2| = 1 / 4 := by norm_num [quadCoeff, abs_of_pos]
  rw [h1, h2, h3, h4, abs_zero, ENNReal.ofReal_zero, zero_mul, add_zero, ENNReal.ofReal_one,
    one_mul, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hR0 (by linarith)]

/-- The jump drift `b(z) = -z + 𝟙_{1}(z)` satisfies the radius condition with equality at `R = 1`,
and `b(0) = b(1) = 0`. A solution started from a non-constant profile exists. -/
example : ∃ S : WFSPDESolution.{0}, IsMildSolution linCoeff 1 wave S :=
  (weaklyWellPosed_wrightFisherSPDE.{0, 0, 0} linCoeff 1 wave wave_continuous wave_mem
    (summable_of_ne_finset_zero (s := {1}) (by
      intro k hk; simp [linCoeff, show k ≠ 1 by simpa using hk]))
    (by constructor <;> simp [drift, lin_series])
    ⟨1, le_rfl, by simp [satisfiesRadiusCondition, lin_clzSum, linCoeff]⟩).1

/-- For the same drift the jump fails the radius condition at `R = 2`. -/
example : ¬ satisfiesRadiusCondition linCoeff 1 2 := by
  simp [satisfiesRadiusCondition, clzSum]

/-- A jump down, `b(z) = -z - 𝟙_{1}(z)`: the drift at `1` is `-2`, and any two solutions have the
same law on path space. -/
example (S₁ S₂ : WFSPDESolution.{0}) (h₁ : IsMildSolution linCoeff (-1) wave S₁)
    (h₂ : IsMildSolution linCoeff (-1) wave S₂) :
    @solutionLaw S₁.Ω S₁.mΩ S₁.P S₁.u h₁.2.2.2.1 h₁.2.2.2.2.1 =
      @solutionLaw S₂.Ω S₂.mΩ S₂.P S₂.u h₂.2.2.2.1 h₂.2.2.2.2.1 :=
  (weaklyWellPosed_wrightFisherSPDE.{0, 0, 0} linCoeff (-1) wave wave_continuous wave_mem
    (summable_of_ne_finset_zero (s := {1}) (by
      intro k hk; simp [linCoeff, show k ≠ 1 by simpa using hk]))
    (by constructor <;> norm_num [drift, lin_series])
    ⟨1, le_rfl, by simp [satisfiesRadiusCondition, lin_clzSum, linCoeff]⟩).2 S₁ S₂ h₁ h₂ _ _ _ _

private lemma quad_radius : satisfiesRadiusCondition quadCoeff 0 2 := by
  refine ⟨by simp [quad_clzSum 2 one_le_two], ?_⟩
  rw [quad_clzSum 2 one_le_two, ENNReal.toReal_ofReal (by norm_num)]
  norm_num [quadCoeff]

/-- The coefficients of `b(z) = 1 - z - z ^ 2 / 4` violate the radius condition for `R = 1`. -/
example : ¬ satisfiesRadiusCondition quadCoeff 0 1 := by
  rintro ⟨-, h⟩
  rw [quad_clzSum 1 le_rfl, ENNReal.toReal_ofReal (by norm_num)] at h
  norm_num [quadCoeff] at h

/-- For `b(z) = 1 - z - z ^ 2 / 4` one has `b(0) = 1 > 0` and `b(1) = -1/4 < 0`. The radius `R = 2`
works, with equality, because the weight of `b 0` is `R⁻¹`. Unconditionally, a mild solution
exists. -/
example : ∃ S : WFSPDESolution.{0}, IsMildSolution quadCoeff 0 wave S :=
  (weaklyWellPosed_wrightFisherSPDE.{0, 0, 0} quadCoeff 0 wave wave_continuous wave_mem
    (summable_of_ne_finset_zero (s := {0, 1, 2}) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [quadCoeff, hk.1, hk.2.1, hk.2.2]))
    (by constructor <;> norm_num [drift, quad_series]) ⟨2, by norm_num, quad_radius⟩).1

/-- For the same quadratic drift `b(z) = 1 - z - z ^ 2 / 4`, any two mild solutions (even on
probability spaces in different universes) have the same law on path space. -/
example (S₁ : WFSPDESolution.{0}) (S₂ : WFSPDESolution.{1})
    (h₁ : IsMildSolution quadCoeff 0 wave S₁)
    (h₂ : IsMildSolution quadCoeff 0 wave S₂) :
    @solutionLaw S₁.Ω S₁.mΩ S₁.P S₁.u h₁.2.2.2.1 h₁.2.2.2.2.1 =
      @solutionLaw S₂.Ω S₂.mΩ S₂.P S₂.u h₂.2.2.2.1 h₂.2.2.2.2.1 :=
  (weaklyWellPosed_wrightFisherSPDE.{0, 0, 1} quadCoeff 0 wave wave_continuous wave_mem
    (summable_of_ne_finset_zero (s := {0, 1, 2}) (by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [quadCoeff, hk.1, hk.2.1, hk.2.2]))
    (by constructor <;> norm_num [drift, quad_series]) ⟨2, by norm_num, quad_radius⟩).2
    S₁ S₂ h₁ h₂ _ _ _ _

/-- **Mutation.** The linear drift `b(z) = a (1 - z) - c z` of two-way mutation with rates
`a, c ≥ 0` satisfies the radius condition with `R = 1`: solutions exist for every continuous
`[0, 1]`-valued initial profile, and any two solutions have the same law on path space. -/
theorem mutation_wellPosed (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (f : ℝ → ℝ) (hf : Continuous f)
    (hfm : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (b : ℕ → ℝ) (hb₀ : b 0 = a) (hb₁ : b 1 = -(a + c))
    (hb : ∀ k, 2 ≤ k → b k = 0) :
    (∃ S : WFSPDESolution.{0}, IsMildSolution b 0 f S) ∧
    ∀ (S₁ S₂ : WFSPDESolution.{0}) (h₁ : IsMildSolution b 0 f S₁) (h₂ : IsMildSolution b 0 f S₂),
      @solutionLaw S₁.Ω S₁.mΩ S₁.P S₁.u h₁.2.2.2.1 h₁.2.2.2.2.1 =
        @solutionLaw S₂.Ω S₂.mΩ S₂.P S₂.u h₂.2.2.2.1 h₂.2.2.2.2.1 := by
  have hs (z : ℝ) : driftSeries b z = a * (1 - z) - c * z := by
    unfold driftSeries
    rw [tsum_eq_sum (s := Finset.range 2) (by
      intro k hk
      simp [hb k (by have := Finset.mem_range.not.1 hk; omega)])]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb₀, hb₁]
    ring
  have hR : clzSum b 0 1 = ENNReal.ofReal a := by
    unfold clzSum
    rw [tsum_eq_single ⟨0, by decide⟩ (by
      rintro ⟨k, hk⟩ hk'
      have h0 : k ≠ 0 := fun h => hk' (by simp [h])
      simp [hb k (by omega)])]
    simp [clzWeightFin, hb₀, abs_of_nonneg ha]
  have h := weaklyWellPosed_wrightFisherSPDE.{0, 0, 0} b 0 f hf hfm
    (summable_of_ne_finset_zero (s := Finset.range 2) (by
      intro k hk; exact hb k (by have := Finset.mem_range.not.1 hk; omega)))
    (by constructor <;> simp [drift, hs, ha, hc])
    ⟨1, le_rfl, by
      refine ⟨by simp [hR], ?_⟩
      rw [hR, ENNReal.toReal_ofReal ha, hb₁]
      linarith⟩
  exact ⟨h.1, fun S₁ S₂ h₁ h₂ => h.2 S₁ S₂ h₁ h₂ _ _ _ _⟩

end DomainsTest.Biology.WrightFisherSPDE
