/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import MathlibExt.LinearAlgebra.FlowsheetObservability

/-!
# Nullspace ambiguity in history matching

For three unit-volume cells with real concentrations, the two adjacent-pair sums determine the
first-minus-last contrast but not the total inventory, even on positive fields. Two fields with
different inventories induce the same observation law under any common additive Borel probability
noise on the pair of readings.

## References

* [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (edition 6, version 6.11, Appendix A.4.2)][leblDiffyQsV611] (not read; unverified).
-/

open MeasureTheory
open scoped Matrix

namespace WantedExt.Probability.HistoryMatchingNullspace

private theorem wellKernel (G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (hG : ∀ x, G x = ![x 0 + x 1, x 1 + x 2]) :
    LinearMap.ker G = Submodule.span ℝ {![1, -1, 1]} := by
  apply le_antisymm
  · intro x hx
    have hz := (hG x).symm.trans (LinearMap.mem_ker.mp hx)
    have h₀ : x 0 + x 1 = 0 := congrFun hz 0
    have h₁ : x 1 + x 2 = 0 := congrFun hz 1
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    funext i
    fin_cases i <;> simp <;> linarith
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hG]
    funext i
    fin_cases i <;> norm_num

private theorem contrastOnFibers (G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (d : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (hk : LinearMap.ker G ≤ LinearMap.ker d)
    (x y : Fin 3 → ℝ) (hxy : G x = G y) : d x = d y := by
  let well (i : Fin 2) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i).comp G
  have hpair : LinearMap.ker ((well 0).prod (well 1)) = LinearMap.ker G :=
    (LinearEquiv.finTwoArrow ℝ ℝ).ker_comp G
  apply ((MathlibExt.LinearAlgebra.flowsheet_observability (well 0) (well 1) d
    (x₀ := y) rfl).2.mpr (hpair.le.trans hk)) x
  exact congrArg (fun z : Fin 2 → ℝ => (z 0, z 1)) hxy

/-- **Nullspace ambiguity in history matching.** Three unit-volume reservoir cells with
positive concentrations `x = (x₁, x₂, x₃)`, deterministic well map `Gx = (x₁ + x₂, x₂ + x₃)`
(`hG`) and total inventory `ℓ(x) = x₁ + x₂ + x₃` (`hl`). The kernel of `G` is spanned by
`(1, -1, 1)`, on which `ℓ` is nonzero, so the inventory is not determined by the well data:
the positive fields `(1, 1, 1)` and `(3/2, 1/2, 3/2)` give the same data `(2, 2)` but totals
`3` and `7/2`. In contrast `x₁ - x₃` (`hd`), which vanishes on the kernel, is determined as
the difference of the two observations in the noiseless model. The two displayed fields
induce identical observation laws after adding any fixed, parameter-independent Borel
probability noise law, so the inventory remains statistically unidentified. The
difference-of-observations reconstruction is stated as a noiseless identity.

Noise laws are Borel probability measures on `Fin 2 → ℝ`; measurability is via the product
Borel structure, which the page leaves implicit.

Source: J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, edition 6
(version 6.11), Appendix A.4.2, the kernel of a matrix, https://www.jirka.org/diffyqs/. -/
public theorem historyMatchingNullspaceAmbiguity
    (G : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    (l d : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hG : ∀ x, G x = ![x 0 + x 1, x 1 + x 2])
    (hl : ∀ x, l x = x 0 + x 1 + x 2)
    (hd : ∀ x, d x = x 0 - x 2) :
    LinearMap.ker G = Submodule.span ℝ {![1, -1, 1]} ∧
    l ![1, -1, 1] ≠ 0 ∧
    ¬ LinearMap.ker G ≤ LinearMap.ker l ∧
    G ![1, 1, 1] = ![2, 2] ∧
    G ![3/2, 1/2, 3/2] = ![2, 2] ∧
    l ![1, 1, 1] = 3 ∧
    l ![3/2, 1/2, 3/2] = 7/2 ∧
    (∀ i, 0 < (![1, 1, 1] : Fin 3 → ℝ) i) ∧
    (∀ i, 0 < (![3/2, 1/2, 3/2] : Fin 3 → ℝ) i) ∧
    (∃ x y : Fin 3 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      G x = G y ∧ l x ≠ l y) ∧
    LinearMap.ker G ≤ LinearMap.ker d ∧
    (∀ x, d x = (G x) 0 - (G x) 1) ∧
    (∀ x y, G x = G y → d x = d y) ∧
    ∀ (μ : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure μ],
      MeasureTheory.Measure.map (fun e => G ![1, 1, 1] + e) μ =
        MeasureTheory.Measure.map (fun e => G ![3/2, 1/2, 3/2] + e) μ := by
  have hker := wellKernel G hG
  have hlv : l ![1, -1, 1] ≠ 0 := by norm_num [hl]
  have hkd : LinearMap.ker G ≤ LinearMap.ker d := by
    rw [hker, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hd]
    norm_num
  have hG₁ : G ![1, 1, 1] = ![2, 2] := by norm_num [hG]
  have hG₂ : G ![3/2, 1/2, 3/2] = ![2, 2] := by norm_num [hG]
  have hdata := hG₁.trans hG₂.symm
  have hl₁ : l ![1, 1, 1] = 3 := by norm_num [hl]
  have hl₂ : l ![3/2, 1/2, 3/2] = 7/2 := by norm_num [hl]
  have hp₁ (i : Fin 3) : 0 < (![1, 1, 1] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
  have hp₂ (i : Fin 3) : 0 < (![3/2, 1/2, 3/2] : Fin 3 → ℝ) i := by fin_cases i <;> norm_num
  refine ⟨hker, hlv, ?_, hG₁, hG₂, hl₁, hl₂, hp₁, hp₂, ⟨_, _, hp₁, hp₂, hdata, ?_⟩,
    hkd, ?_, contrastOnFibers G d hkd, ?_⟩
  · simpa only [hker, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker] using hlv
  · norm_num [hl₁, hl₂]
  · intro x
    rw [hd, hG]
    change x 0 - x 2 = (x 0 + x 1) - (x 1 + x 2)
    linarith
  · intro μ _
    exact congrArg (fun z => Measure.map (fun e => z + e) μ) hdata

end WantedExt.Probability.HistoryMatchingNullspace
