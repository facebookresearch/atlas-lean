/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.LanguageModels.CuttingTokens

/-!
# Tests for cutting unlikely tokens

Checks of the theorems on the cut model: keeping every token changes nothing, for every model and
every number of tokens; with no token the two laws are equal; keeping one of two fair tokens after
every prefix, for texts of two tokens, gives the probability of a kept text, the probability $1/4$
of a text with no cut token, the distance $3/4$, the divergence $2 \log 2$ and an infinite
divergence in the other direction; for one token, the law $(49/50, 1/100, 1/100)$ has entropy at
least $\log_2(50/49)$ bits, and keeping its two least likely tokens raises the entropy; for whole
texts of two tokens, keeping most likely tokens after every prefix can raise the entropy.
-/

open MeasureTheory InformationTheory Finset Cslib.MachineLearning.TokenLevelKL
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal

namespace Cslib.MachineLearning.LanguageModels.CuttingTokensTests

variable {V : Type*} [Fintype V]

-- A model that keeps every token: positive kept mass after every prefix.
private theorem keptMass_univ (p : (t : ℕ) → (Fin t → V) → PMF V) (t : ℕ) (h : Fin t → V) :
    keptMass p (fun _ _ ↦ univ) t h = 1 := by
  rw [keptMass, ← tsum_fintype (L := .unconditional _), PMF.tsum_coe]

-- Every text keeps all its tokens when every token is kept.
private theorem keptTexts_univ (T : ℕ) : keptTexts (V := V) (fun _ _ ↦ univ) T = univ := by
  ext x; simp [keptTexts]

-- The probabilities of the texts sum to one.
private theorem sum_seqLaw (p : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    ∑ x, (seqLaw p T x).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ _, ← tsum_fintype
    (L := .unconditional _), PMF.tsum_coe, ENNReal.toReal_one]

variable [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Keeping every token changes nothing: the distance and the divergence are `0`, for every
model and every number of tokens. -/
example (p : (t : ℕ) → (Fin t → V) → PMF V) (T : ℕ) :
    totalVariationDist (seqLaw (cutModel p fun _ _ ↦ univ) T).toMeasure
        (seqLaw p T).toMeasure = 0 ∧
      klDiv (seqLaw (cutModel p fun _ _ ↦ univ) T).toMeasure (seqLaw p T).toMeasure = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(cut_law_and_totalVariationDist p _ fun t _ h _ ↦ by
      rw [keptMass_univ]; exact one_ne_zero).2, keptTexts_univ, sum_seqLaw, sub_self]
  · rw [(klDiv_cut p _ T).1]
    simp [keptMass_univ]

/-- With no token, the two laws of texts are equal, whatever is kept. -/
example (p : (t : ℕ) → (Fin t → V) → PMF V) (S : (t : ℕ) → (Fin t → V) → Finset V) :
    totalVariationDist (seqLaw (cutModel p S) 0).toMeasure (seqLaw p 0).toMeasure = 0 ∧
      klDiv (seqLaw (cutModel p S) 0).toMeasure (seqLaw p 0).toMeasure = 0 := by
  have hK : keptTexts S 0 = univ := by ext x; simp [keptTexts]
  refine ⟨?_, ?_⟩
  · rw [(cut_law_and_totalVariationDist p S fun t ht ↦ absurd ht (Nat.not_lt_zero t)).2, hK,
      sum_seqLaw, sub_self]
  · rw [(klDiv_cut p S 0).1, range_zero, sum_empty]

/-! ### Two tokens, half of the probability cut after every prefix -/

-- The fair model on two tokens.
private noncomputable def fair : PMF (Fin 2) :=
  PMF.ofFintype (fun _ ↦ ENNReal.ofReal (1 / 2)) (by
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private noncomputable def halfModel : (t : ℕ) → (Fin t → Fin 2) → PMF (Fin 2) := fun _ _ ↦ fair

private def keepZero : (t : ℕ) → (Fin t → Fin 2) → Finset (Fin 2) := fun _ _ ↦ {0}

private theorem keptMass_half (t : ℕ) (h : Fin t → Fin 2) :
    (keptMass halfModel keepZero t h).toReal = 1 / 2 := by
  simp [keptMass, halfModel, keepZero, fair]

-- Some kept token has positive probability after every prefix.
private theorem keptMass_half_ne_zero : ∀ t < 2, ∀ h : Fin t → Fin 2,
    seqLaw halfModel t h ≠ 0 → keptMass halfModel keepZero t h ≠ 0 := fun t _ h _ hz ↦ by
  have := keptMass_half t h
  rw [hz, ENNReal.toReal_zero] at this
  norm_num at this

/-- Keeping only token $0$ of two fair tokens after every prefix, the cut model gives the text $(0,
0)$ of two tokens the probability $1$. -/
example : (seqLaw (cutModel halfModel keepZero) 2 ![0, 0]).toReal = 1 := by
  have hx : (![0, 0] : Fin 2 → Fin 2) ∈ keptTexts keepZero 2 := by
    simp [keptTexts, keepZero, Fin.forall_fin_two]
  rw [(cut_law_and_totalVariationDist halfModel keepZero keptMass_half_ne_zero).1]
  simp only [hx, ite_true, keptMass_half, seqLaw_apply, Fin.prod_univ_two]
  simp [halfModel, fair]

/-- Keeping one of two fair tokens after every prefix, for texts of two tokens: the model writes
a text with no cut token with probability `1/4`, the distance is `3/4` and the divergence is
`2 log 2`. -/
example :
    ∑ x ∈ keptTexts keepZero 2, (seqLaw halfModel 2 x).toReal = 1 / 4 ∧
      totalVariationDist (seqLaw (cutModel halfModel keepZero) 2).toMeasure
        (seqLaw halfModel 2).toMeasure = 3 / 4 ∧
      (klDiv (seqLaw (cutModel halfModel keepZero) 2).toMeasure
        (seqLaw halfModel 2).toMeasure).toReal = 2 * Real.log 2 := by
  obtain ⟨-, h⟩ := cut_bounds halfModel keepZero (T := 2) (ν := 1 / 2) (by norm_num)
    (fun t _ h _ ↦ (keptMass_half t h).ge)
  obtain ⟨h1, h2, h3⟩ := h fun t _ h _ ↦ keptMass_half t h
  refine ⟨by rw [h1]; norm_num, by rw [h2]; norm_num, ?_⟩
  rw [h3, show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  push_cast
  ring

/-- In the same example the model's law is not absolutely continuous with respect to the cut
law: the divergence in the other direction is infinite. -/
example : klDiv (seqLaw halfModel 2).toMeasure
    (seqLaw (cutModel halfModel keepZero) 2).toMeasure = ∞ := by
  obtain ⟨-, h⟩ := cut_bounds halfModel keepZero (T := 2) (ν := 1 / 2) (by norm_num)
    (fun t _ h _ ↦ (keptMass_half t h).ge)
  obtain ⟨h1, -, -⟩ := h fun t _ h _ ↦ keptMass_half t h
  rw [(klDiv_cut halfModel keepZero 2).2 keptMass_half_ne_zero, h1]
  norm_num

/-! ### One token -/

-- The law `(49/50, 1/100, 1/100)` on three tokens.
private noncomputable def three : PMF (Fin 3) :=
  PMF.ofFintype ![ENNReal.ofReal (49 / 50), ENNReal.ofReal (1 / 100), ENNReal.ofReal (1 / 100)]
    (by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Keeping the most likely of the three tokens (kept mass `49/50`) leaves a point mass, of
entropy `0`; so the entropy of the law `(49/50, 1/100, 1/100)` is at least `log₂ (50/49)`
bits. -/
example : Real.log (50 / 49) / Real.log 2 ≤ shannonEntropy three := by
  have hS : ∃ a ∈ (({0} : Finset (Fin 3)) : Set (Fin 3)), a ∈ three.support :=
    ⟨0, by simp, by rw [PMF.mem_support_iff]; simp [three]⟩
  have hmost : ∀ v ∉ ({0} : Finset (Fin 3)), ∀ w ∈ ({0} : Finset (Fin 3)), three v ≤ three w := by
    intro v hv w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    fin_cases v
    · simp at hv
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
    · exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h := (shannonEntropy_filter_le three {0} hS hmost).1
  have hpure : three.filter ({0} : Finset (Fin 3)) hS = PMF.pure 0 := by
    ext v
    rw [PMF.filter_apply, PMF.pure_apply]
    fin_cases v
    · simp [three, ENNReal.mul_inv_cancel]
    · simp
    · simp
  have hm : ∑ v ∈ ({0} : Finset (Fin 3)), (three v).toReal = 49 / 50 := by
    rw [Finset.sum_singleton]
    exact ENNReal.toReal_ofReal (by norm_num)
  rw [hpure, shannonEntropy_pure, hm, show (1 : ℝ) / (49 / 50) = 50 / 49 by norm_num] at h
  linarith

/-- Keeping the two least likely of the three tokens raises the entropy from less than one bit
to one bit. -/
example : ∃ h₃ : ∃ a ∈ (({1, 2} : Finset (Fin 3)) : Set (Fin 3)), a ∈ three.support,
    shannonEntropy three < shannonEntropy (three.filter ({1, 2} : Finset (Fin 3)) h₃) := by
  obtain ⟨h₃, h1, h2⟩ := (shannonEntropy_filter_le three {0}
    ⟨0, by simp, by rw [PMF.mem_support_iff]; simp [three]⟩ (by
      intro v hv w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      fin_cases v
      · simp at hv
      · exact ENNReal.ofReal_le_ofReal (by norm_num)
      · exact ENNReal.ofReal_le_ofReal (by norm_num))).2
  exact ⟨h₃, h2.trans_eq h1.symm⟩

/-! ### Whole texts -/

/-- Cutting to the most likely tokens after every prefix can raise the entropy of the law of
texts. -/
example : ∃ (p : (t : ℕ) → (Fin t → Fin 5) → PMF (Fin 5))
    (S : (t : ℕ) → (Fin t → Fin 5) → Finset (Fin 5)),
    (∀ t (h : Fin t → Fin 5), ∀ v ∉ S t h, ∀ w ∈ S t h, p t h v ≤ p t h w) ∧
      shannonEntropy (seqLaw p 2) < shannonEntropy (seqLaw (cutModel p S) 2) := by
  obtain ⟨h1, -, -, -, h5⟩ := shannonEntropy_cut_example
  exact ⟨_, _, h1, h5⟩

end Cslib.MachineLearning.LanguageModels.CuttingTokensTests
