/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Crypto.Privacy.AdaptiveDataAnalysis
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the transcript of an adaptive interaction

* Two rounds on a data set of three bits: the analyst asks for the frequency of `true`, then for
  the frequency of `true` again if the answer is at least `1 / 2` and of `false` otherwise, and
  the mechanism answers exactly. On `(true, false, false)` the transcript law is the Dirac mass
  at `((true, 1 / 3), (false, 2 / 3))`; on `(true, true, false)` it is the Dirac mass at
  `((true, 2 / 3), (true, 2 / 3))`.
* A mechanism that reads the transcript, adding the frequency of the queried value to its
  previous answer: on `(true, false, false)` the transcript law is the Dirac mass at
  `((true, 1 / 3), (false, 1))`.
* A mechanism that answers `0` or `1` with probability `1 / 2` each: whatever the analyst, the
  first answer is `1` with probability `1 / 2`.
* For Markov kernels, the joint law of the data and the transcript is a probability measure.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Cslib.Crypto.Privacy.AdaptiveDataAnalysisTests

open Cslib.Crypto.Privacy.AdaptiveDataAnalysis

section Deterministic

variable {D Q R : Type*} [MeasurableSpace D] [MeasurableSpace Q] [MeasurableSpace R]
  (A : (j : ℕ) → Kernel (Fin j → Q × R) Q) (M : (j : ℕ) → Kernel ((D × (Fin j → Q × R)) × Q) R)
  [∀ j, IsMarkovKernel (A j)] [∀ j, IsMarkovKernel (M j)]

/-- A round in which the earlier transcript, the query and the answer are all deterministic. -/
private theorem transcript_succ_eq_dirac {j : ℕ} {x : D} {h : Fin j → Q × R} {q : Q} {a : R}
    (hh : transcript A M j x = Measure.dirac h) (hq : A j h = Measure.dirac q)
    (ha : M j ((x, h), q) = Measure.dirac a) :
    transcript A M (j + 1) x = Measure.dirac (Fin.snoc h (q, a)) := by
  have hc : (transcript A M j ⊗ₖ (Kernel.prodMkLeft D (A j) ⊗ₖ M j)) x =
      Measure.dirac (h, (q, a)) := by
    ext s hs
    have hs₁ : MeasurableSet (Prod.mk h ⁻¹' s) := measurable_prodMk_left hs
    have hs₂ : MeasurableSet (Prod.mk q ⁻¹' (Prod.mk h ⁻¹' s)) := measurable_prodMk_left hs₁
    rw [Kernel.compProd_apply hs, hh,
      lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left' hs x),
      Kernel.compProd_apply hs₁, Kernel.prodMkLeft_apply, hq,
      lintegral_dirac' _ (Kernel.measurable_kernel_prodMk_left' hs₁ (x, h)), ha,
      Measure.dirac_apply' _ hs₂, Measure.dirac_apply' _ hs]
    rfl
  rw [transcript_succ_apply, hc, Measure.map_dirac' (measurable_snoc j)]

end Deterministic

/-- The frequency of the value `q` in a data set of three bits. -/
private noncomputable def freq (S : Fin 3 → Bool) (q : Bool) : ℝ :=
  ((Finset.univ.filter fun i ↦ S i = q).card : ℝ) / 3

private theorem measurable_freq (j : ℕ) :
    Measurable fun z : ((Fin 3 → Bool) × (Fin j → Bool × ℝ)) × Bool ↦ freq z.1.1 z.2 :=
  (measurable_of_countable fun w : (Fin 3 → Bool) × Bool ↦ freq w.1 w.2).comp
    (f := fun z : ((Fin 3 → Bool) × (Fin j → Bool × ℝ)) × Bool ↦ (z.1.1, z.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- The mechanism that answers the frequency of the queried value exactly. -/
private noncomputable def exactMech (j : ℕ) :
    Kernel (((Fin 3 → Bool) × (Fin j → Bool × ℝ)) × Bool) ℝ :=
  Kernel.deterministic (fun z ↦ freq z.1.1 z.2) (measurable_freq j)

/-- The transcripts whose last answer is at least `1 / 2`. -/
private theorem measurableSet_lastAnswer (j : ℕ) :
    MeasurableSet {h : Fin (j + 1) → Bool × ℝ | 1 / 2 ≤ (h (Fin.last j)).2} :=
  measurableSet_le measurable_const ((measurable_pi_apply _).snd)

/-- The analyst that asks for `true` first, and later for `true` if the last answer is at least
`1 / 2` and for `false` otherwise. -/
private noncomputable def analyst : (j : ℕ) → Kernel (Fin j → Bool × ℝ) Bool
  | 0 => Kernel.const _ (Measure.dirac true)
  | j + 1 => Kernel.piecewise (measurableSet_lastAnswer j) (Kernel.const _ (Measure.dirac true))
      (Kernel.const _ (Measure.dirac false))

private instance instIsMarkovKernelAnalyst (j : ℕ) : IsMarkovKernel (analyst j) := by
  cases j <;> rw [analyst] <;> infer_instance

private instance instIsMarkovKernelExactMech (j : ℕ) : IsMarkovKernel (exactMech j) := by
  rw [exactMech]
  infer_instance

private theorem analyst_succ_apply (j : ℕ) (h : Fin (j + 1) → Bool × ℝ) :
    analyst (j + 1) h =
      if 1 / 2 ≤ (h (Fin.last j)).2 then Measure.dirac true else Measure.dirac false := by
  rw [analyst, Kernel.piecewise_apply]
  rfl

private theorem freq_tff_true : freq ![true, false, false] true = 1 / 3 := by
  simp only [freq]
  norm_num [show (Finset.univ.filter fun i ↦ ![true, false, false] i = true).card = 1 by
    decide]

private theorem freq_tff_false : freq ![true, false, false] false = 2 / 3 := by
  simp only [freq]
  norm_num [show (Finset.univ.filter fun i ↦ ![true, false, false] i = false).card = 2 by
    decide]

/-- On `(true, false, false)` the analyst asks for `true` and gets `1 / 3`, then asks for
`false` and gets `2 / 3`. -/
example : transcript analyst exactMech 2 ![true, false, false] =
    Measure.dirac ![(true, 1 / 3), (false, 2 / 3)] := by
  have h₀ : transcript analyst exactMech 0 ![true, false, false] = Measure.dirac Fin.elim0 := rfl
  have h₁ := transcript_succ_eq_dirac analyst exactMech (q := true) (a := 1 / 3) h₀ rfl (by
    simp only [exactMech, Kernel.deterministic_apply, freq_tff_true])
  have h₂ := transcript_succ_eq_dirac analyst exactMech (q := false) (a := 2 / 3) h₁ (by
    rw [analyst_succ_apply, Fin.snoc_last]
    norm_num) (by
    simp only [exactMech, Kernel.deterministic_apply, freq_tff_false])
  rw [h₂]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- On `(true, true, false)` the answer `2 / 3` to the first query leads the analyst to ask for
`true` again. -/
example : transcript analyst exactMech 2 ![true, true, false] =
    Measure.dirac ![(true, 2 / 3), (true, 2 / 3)] := by
  have h₀ : transcript analyst exactMech 0 ![true, true, false] = Measure.dirac Fin.elim0 := rfl
  have hfreq : freq ![true, true, false] true = 2 / 3 := by
    simp only [freq]
    norm_num [show (Finset.univ.filter fun i ↦ ![true, true, false] i = true).card = 2 by
      decide]
  have h₁ := transcript_succ_eq_dirac analyst exactMech (q := true) (a := 2 / 3) h₀ rfl (by
    simp only [exactMech, Kernel.deterministic_apply, hfreq])
  have h₂ := transcript_succ_eq_dirac analyst exactMech (q := true) (a := 2 / 3) h₁ (by
    rw [analyst_succ_apply, Fin.snoc_last]
    norm_num) (by
    simp only [exactMech, Kernel.deterministic_apply, hfreq])
  rw [h₂]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem measurable_lastAnswer_add_freq (j : ℕ) :
    Measurable fun z : ((Fin 3 → Bool) × (Fin (j + 1) → Bool × ℝ)) × Bool ↦
      (z.1.2 (Fin.last j)).2 + freq z.1.1 z.2 := by
  have h : Measurable fun z : ((Fin 3 → Bool) × (Fin (j + 1) → Bool × ℝ)) × Bool ↦
      (z.1.2 (Fin.last j)).2 :=
    ((measurable_pi_apply (Fin.last j)).comp (measurable_snd.comp measurable_fst)).snd
  exact h.add (measurable_freq (j + 1))

/-- The mechanism that answers the frequency of the queried value in the first round, and later
adds that frequency to its previous answer, which it reads from the transcript. -/
private noncomputable def runningMech :
    (j : ℕ) → Kernel (((Fin 3 → Bool) × (Fin j → Bool × ℝ)) × Bool) ℝ
  | 0 => exactMech 0
  | j + 1 => Kernel.deterministic (fun z ↦ (z.1.2 (Fin.last j)).2 + freq z.1.1 z.2)
      (measurable_lastAnswer_add_freq j)

private instance instIsMarkovKernelRunningMech (j : ℕ) : IsMarkovKernel (runningMech j) := by
  cases j <;> rw [runningMech] <;> infer_instance

/-- On `(true, false, false)` the transcript-reading mechanism answers `1 / 3` to the first
query, and `1 / 3 + 2 / 3 = 1` to the analyst's second query, `false`. -/
example : transcript analyst runningMech 2 ![true, false, false] =
    Measure.dirac ![(true, 1 / 3), (false, 1)] := by
  have h₀ : transcript analyst runningMech 0 ![true, false, false] = Measure.dirac Fin.elim0 :=
    rfl
  have h₁ := transcript_succ_eq_dirac analyst runningMech (q := true) (a := 1 / 3) h₀ rfl (by
    simp only [runningMech, exactMech, Kernel.deterministic_apply, freq_tff_true])
  have h₂ := transcript_succ_eq_dirac analyst runningMech (q := false) (a := 1) h₁ (by
    rw [analyst_succ_apply, Fin.snoc_last]
    norm_num) (by
    simp only [runningMech, Kernel.deterministic_apply, Fin.snoc_last, freq_tff_false]
    norm_num)
  rw [h₂]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The law that gives `0` and `1` probability `1 / 2` each. -/
private noncomputable def coin : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance instIsProbabilityMeasureCoin : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- Whatever the analyst, the mechanism that answers `coin` gives `1` in the first round with
probability `1 / 2`. -/
example {D Q : Type} [MeasurableSpace D] [MeasurableSpace Q]
    (A : (j : ℕ) → Kernel (Fin j → Q × ℝ) Q) [∀ j, IsMarkovKernel (A j)] (x : D) :
    transcript A (fun j ↦ Kernel.const ((D × (Fin j → Q × ℝ)) × Q) coin) 1 x
      {h | (h 0).2 = 1} = 1 / 2 := by
  have hs : MeasurableSet {h : Fin 1 → Q × ℝ | (h 0).2 = 1} :=
    (measurable_pi_apply 0).snd (measurableSet_singleton 1)
  have hs₁ : MeasurableSet {c : Q × ℝ | c.2 = 1} := measurable_snd (measurableSet_singleton 1)
  have hsec (b : Fin 0 → Q × ℝ) :
      Prod.mk b ⁻¹' ((fun p : (Fin 0 → Q × ℝ) × (Q × ℝ) ↦
        (Fin.snoc p.1 p.2 : Fin 1 → Q × ℝ)) ⁻¹' {h | (h 0).2 = 1}) = {c | c.2 = 1} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
  rw [transcript_succ_apply, Measure.map_apply (measurable_snoc 0) hs,
    Kernel.compProd_apply ((measurable_snoc 0) hs)]
  simp only [hsec]
  have hm : Measurable fun b : Fin 0 → Q × ℝ ↦
      (Kernel.prodMkLeft D (A 0) ⊗ₖ Kernel.const ((D × (Fin 0 → Q × ℝ)) × Q) coin) (x, b)
        {c | c.2 = 1} :=
    (Kernel.measurable_coe _ hs₁).comp measurable_prodMk_left
  rw [transcript_zero, Kernel.const_apply, lintegral_dirac' _ hm, Kernel.compProd_apply hs₁]
  simp [coin]

/-- For Markov kernels the joint law of the data and the transcript is a probability measure. -/
example {𝒳 : Type} [MeasurableSpace 𝒳] (P : Measure 𝒳) [IsProbabilityMeasure P] (n k : ℕ) :
    IsProbabilityMeasure ((Measure.pi fun _ : Fin n ↦ P) ⊗ₘ
      transcript analyst (fun j ↦ Kernel.const ((((Fin n → 𝒳) × (Fin j → Bool × ℝ)) × Bool))
        coin) k) :=
  inferInstance

end Cslib.Crypto.Privacy.AdaptiveDataAnalysisTests
