/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LatticeWalkForwardSiteProbability
import Mathlib.Probability.Kernel.Basic

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open WantedExt.Probability.LatticeWalkForwardSiteProbabilityWanted

namespace MathlibExtTest.Probability.LatticeWalkForwardSiteProbability

-- A deterministic Markov kernel shifting every integer site `i` to `i + shift`.
private noncomputable def shiftKernel (shift : ℤ) : Kernel ℤ ℤ :=
  Kernel.deterministic (fun i => i + shift) (measurable_of_countable _)

private instance instIsMarkovKernelShiftKernel (shift : ℤ) :
    IsMarkovKernel (shiftKernel shift) := by
  unfold shiftKernel
  infer_instance

private lemma shiftKernel_singleton_toReal (shift i j : ℤ) :
    (shiftKernel shift i {j}).toReal = if i + shift = j then 1 else 0 := by
  rw [shiftKernel, Kernel.deterministic_apply,
    Measure.dirac_apply' _ (measurableSet_singleton j)]
  by_cases h : i + shift = j
  · simp [h]
  · simp [h]

private lemma isMarkovChain_shift (shift : ℤ) :
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℤ) :=
      { seq := fun _ => inferInstance
        mono' := fun _ _ _ => le_rfl
        le' := fun _ => le_rfl }
    IsMarkovChain (fun (m : ℕ) (ω : ℤ) => ω + m * shift) ℱ
      (shiftKernel shift) (Measure.dirac 0) := by
  intro ℱ
  refine ⟨fun _ => measurable_of_countable _, fun k B hB => ?_⟩
  have hcomp : (B.indicator (fun _ => (1 : ℝ))) ∘ (fun ω : ℤ => ω + (k + 1 : ℕ) * shift) =
      fun ω : ℤ => (shiftKernel shift (ω + k * shift) B).toReal := by
    funext ω
    have heq : ω + (k + 1 : ℕ) * shift = ω + k * shift + shift := by
      push_cast; ring
    rw [Function.comp_apply, heq, shiftKernel, Kernel.deterministic_apply,
      Measure.dirac_apply' _ hB]
    by_cases hmem : ω + k * shift + shift ∈ B
    · simp [hmem]
    · simp [hmem]
  rw [hcomp]
  have hsm : StronglyMeasurable[ℱ k]
      (fun ω : ℤ => (shiftKernel shift (ω + k * shift) B).toReal) :=
    (measurable_of_countable _).stronglyMeasurable
  exact (condExp_of_stronglyMeasurable (ℱ.le k) hsm (by
    rw [← hcomp]
    exact (integrable_const (1 : ℝ)).indicator (measurable_of_countable _ hB))).eventuallyEq

-- Constant chain at `0` satisfies the recurrence with `qL = 0, qR = 0` (pure holding).
example (m : ℕ) (n : ℤ) :
    let Ω := ℤ
    let μ : Measure Ω := Measure.dirac 0
    let X : ℕ → Ω → ℤ := fun _ ω => ω
    let p : ℕ → ℤ → ℝ := fun k j => ((μ.map (X k)) {j}).toReal
    p (m + 1) n = 0 * p m (n - 1) + (1 - 0 - 0) * p m n + 0 * p m (n + 1) := by
  intro Ω μ X p
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun _ => inferInstance
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => le_rfl }
  have hMC : IsMarkovChain X ℱ (shiftKernel 0) μ := by
    simpa [X] using isMarkovChain_shift 0
  have hker : ∀ i j : ℤ, (shiftKernel 0 i {j}).toReal =
      if j = i - 1 then (0 : ℝ)
      else if j = i then 1 - 0 - 0
      else if j = i + 1 then 0 else 0 := by
    intro i j
    rw [shiftKernel_singleton_toReal]
    by_cases h1 : j = i - 1
    · have hne : i + 0 ≠ j := by omega
      rw [ite_eq_right hne, ite_eq_left h1]
    · by_cases h2 : j = i
      · have heq : i + 0 = j := by omega
        rw [ite_eq_left heq, ite_eq_right h1, ite_eq_left h2]
        norm_num
      · have hne : i + 0 ≠ j := by omega
        rw [ite_eq_right hne, ite_eq_right h1, ite_eq_right h2]
        split_ifs <;> rfl
  exact forward_site_probability X ℱ (shiftKernel 0) μ 1 (by norm_num) 1 (by norm_num)
    0 0 (by norm_num) (by norm_num) (by norm_num) hMC hker m n

-- Deterministic left walk `X m = -m` verifies the `qL = 1, qR = 0` case at `m = 0, n = -1`.
example :
    let Ω := ℤ
    let μ : Measure Ω := Measure.dirac 0
    let X : ℕ → Ω → ℤ := fun m ω => ω + m * (-1)
    let p : ℕ → ℤ → ℝ := fun k j => ((μ.map (X k)) {j}).toReal
    p 1 (-1) = 0 * p 0 (-2) + (1 - 1 - 0) * p 0 (-1) + 1 * p 0 0 := by
  intro Ω μ X p
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun _ => inferInstance
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => le_rfl }
  have hker : ∀ i j : ℤ, (shiftKernel (-1) i {j}).toReal =
      if j = i - 1 then (1 : ℝ)
      else if j = i then 1 - 1 - 0
      else if j = i + 1 then 0 else 0 := by
    intro i j
    rw [shiftKernel_singleton_toReal]
    by_cases h1 : j = i - 1
    · have heq : i + (-1) = j := by omega
      rw [ite_eq_left heq, ite_eq_left h1]
    · have hne : i + (-1) ≠ j := by omega
      rw [ite_eq_right hne, ite_eq_right h1]
      split_ifs <;> norm_num
  exact forward_site_probability X ℱ (shiftKernel (-1)) μ 1 (by norm_num) 1 (by norm_num)
    1 0 (by norm_num) (by norm_num) (by norm_num) (isMarkovChain_shift (-1)) hker 0 (-1)

-- Deterministic right walk `X m = m` verifies the `qL = 0, qR = 1` case at `m = 0, n = 1`.
example :
    let Ω := ℤ
    let μ : Measure Ω := Measure.dirac 0
    let X : ℕ → Ω → ℤ := fun m ω => ω + m * 1
    let p : ℕ → ℤ → ℝ := fun k j => ((μ.map (X k)) {j}).toReal
    p 1 1 = 1 * p 0 0 + (1 - 0 - 1) * p 0 1 + 0 * p 0 2 := by
  intro Ω μ X p
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun _ => inferInstance
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => le_rfl }
  have hker : ∀ i j : ℤ, (shiftKernel 1 i {j}).toReal =
      if j = i - 1 then (0 : ℝ)
      else if j = i then 1 - 0 - 1
      else if j = i + 1 then 1 else 0 := by
    intro i j
    rw [shiftKernel_singleton_toReal]
    by_cases h1 : j = i - 1
    · have hne : i + 1 ≠ j := by omega
      rw [ite_eq_right hne, ite_eq_left h1]
    · by_cases h2 : j = i
      · have hne : i + 1 ≠ j := by omega
        rw [ite_eq_right hne, ite_eq_right h1, ite_eq_left h2]
        norm_num
      · by_cases h3 : j = i + 1
        · have heq : i + 1 = j := by omega
          rw [ite_eq_left heq, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        · have hne : i + 1 ≠ j := by omega
          rw [ite_eq_right hne, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  exact forward_site_probability X ℱ (shiftKernel 1) μ 1 (by norm_num) 1 (by norm_num)
    0 1 (by norm_num) (by norm_num) (by norm_num) (isMarkovChain_shift 1) hker 0 1

-- Arithmetic check on the lazy transition weights `qL = 1/4`, `qR = 1/3`, `1 - qL - qR = 5/12`.
example :
    let qL : ℝ := 1 / 4
    let qR : ℝ := 1 / 3
    let hold : ℝ := 1 - qL - qR
    qR * (1 : ℝ) + hold * 0 + qL * 0 = 1 / 3 ∧
      qR * 0 + hold * 1 + qL * 0 = 5 / 12 ∧
      qR * 0 + hold * 0 + qL * 1 = 1 / 4 := by
  norm_num

end MathlibExtTest.Probability.LatticeWalkForwardSiteProbability
