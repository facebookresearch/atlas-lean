/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Probability.MarkovChainDynkinComplete

/-!
# Tests for `MathlibExt.Probability.MarkovChainDynkinComplete`
-/

namespace MathlibExtTest.Probability.MarkovChainDynkinComplete

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open MathlibExt.Probability.MarkovChainDynkin

private def toggleX : ℕ → Unit → Bool := fun n _ ↦ decide (n % 2 = 0)

private def toggleF : Bool → ℝ := fun b ↦ if b then 1 else 0

private noncomputable abbrev toggleKernel : Kernel Bool Bool :=
  Kernel.deterministic (fun b : Bool ↦ !b) (measurable_of_countable _)

private abbrev unitFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := inferInstance
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private lemma toggleX_succ (n : ℕ) (ω : Unit) :
    toggleX (n + 1) ω = !(toggleX n ω) := by
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [toggleX, h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [toggleX, h, h1]

/-- Positive nonzero test: deterministic 2-state toggle chain with non-identity kernel
`κ(b) = δ_{!b}` and nonzero observable `f(true) = 1, f(false) = 0` (nonzero drift `±1`). -/
example :
    Martingale (fun n (ω : Unit) ↦ toggleF (toggleX n ω) - toggleF (toggleX 0 ω) -
      ∑ k ∈ Finset.range n,
        ((∫ y, toggleF y ∂(toggleKernel (toggleX k ω))) - toggleF (toggleX k ω)))
      unitFiltration (Measure.dirac ()) := by
  have hX : IsMarkovChain toggleX unitFiltration toggleKernel (Measure.dirac ()) := by
    refine ⟨fun _ ↦ measurable_of_countable _, fun n B hB ↦ ?_⟩
    have hsm : StronglyMeasurable[unitFiltration n]
        ((B.indicator (fun _ ↦ (1 : ℝ))) ∘ toggleX (n + 1)) :=
      (measurable_of_countable _).stronglyMeasurable
    have hint : Integrable ((B.indicator (fun _ ↦ (1 : ℝ))) ∘ toggleX (n + 1))
        (Measure.dirac ()) :=
      integrable_dirac (by simp)
    have : SigmaFinite ((Measure.dirac ()).trim (unitFiltration.le n)) :=
      (isFiniteMeasure_trim (unitFiltration.le n)).toSigmaFinite
    rw [condExp_of_stronglyMeasurable le_rfl hsm hint]
    refine ae_of_all _ fun ω ↦ ?_
    change (B.indicator (fun _ ↦ (1 : ℝ))) (toggleX (n + 1) ω) =
      (toggleKernel (toggleX n ω) B).toReal
    rw [toggleX_succ, toggleKernel, Kernel.deterministic_apply' _ _ hB]
    by_cases hmem : (!toggleX n ω) ∈ B <;> simp [hmem]
  have hf : StronglyMeasurable toggleF := (measurable_of_countable _).stronglyMeasurable
  have hfb : ∃ C : ℝ, ∀ y, ‖toggleF y‖ ≤ C := ⟨1, fun b ↦ by cases b <;> simp [toggleF]⟩
  exact IsMarkovChain.martingale_dynkin hX hf hfb

/-- Negative boundary test: when `IsMarkovChain` fails (using the wrong Markov kernel
`Kernel.id` for the alternating chain `toggleX`), all other hypotheses hold (`hf`, `hfb`,
adaptedness, probability measure, Markov kernel) yet the Dynkin process is NOT a martingale. -/
example :
    ¬ IsMarkovChain toggleX unitFiltration (Kernel.id : Kernel Bool Bool) (Measure.dirac ()) ∧
    ¬ Martingale (fun n (ω : Unit) ↦ toggleF (toggleX n ω) - toggleF (toggleX 0 ω) -
        ∑ k ∈ Finset.range n,
          ((∫ y, toggleF y ∂((Kernel.id : Kernel Bool Bool) (toggleX k ω))) -
            toggleF (toggleX k ω)))
        unitFiltration (Measure.dirac ()) := by
  let M : ℕ → Unit → ℝ := fun n ω ↦ toggleF (toggleX n ω) - toggleF (toggleX 0 ω) -
    ∑ k ∈ Finset.range n,
      ((∫ y, toggleF y ∂((Kernel.id : Kernel Bool Bool) (toggleX k ω))) -
        toggleF (toggleX k ω))
  have hM_eq : ∀ n ω, M n ω = toggleF (toggleX n ω) - toggleF (toggleX 0 ω) := by
    intro n ω
    simp only [M, Kernel.id_apply,
      integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
      sub_self, Finset.sum_const_zero, sub_zero]
  have hM_not : ¬ Martingale M unitFiltration (Measure.dirac ()) := by
    intro hM
    have hcond := hM.condExp_ae_eq (Nat.zero_le 1)
    have hsm : StronglyMeasurable[unitFiltration 0] (M 1) :=
      (measurable_of_countable _).stronglyMeasurable
    have hint : Integrable (M 1) (Measure.dirac ()) := integrable_dirac (by simp)
    have : SigmaFinite ((Measure.dirac ()).trim (unitFiltration.le 0)) :=
      (isFiniteMeasure_trim (unitFiltration.le 0)).toSigmaFinite
    rw [condExp_of_stronglyMeasurable le_rfl hsm hint] at hcond
    have hpt : M 1 () = M 0 () := by
      have h := integral_congr_ae hcond
      simpa only [integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable] using h
    rw [hM_eq 1 (), hM_eq 0 ()] at hpt
    simp [toggleF, toggleX] at hpt
  refine ⟨fun hX ↦ hM_not (IsMarkovChain.martingale_dynkin hX
    (measurable_of_countable _).stronglyMeasurable
    ⟨1, fun b ↦ by cases b <;> simp [toggleF]⟩), hM_not⟩

end MathlibExtTest.Probability.MarkovChainDynkinComplete
