/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.ExpectedLogStopping

/-!
# Tests for expected stopping times from summable tails

A fair coin on `Bool` and the random time equal to $1$ on `true` and $3$ on `false`, for every
$\delta$. Both values have probability $1/2$, and the tail bound $b_t = 1$ for $t < 3$, $b_t = 0$
for $t \ge 3$ holds at every time $t$ and every $\delta$. The five statements apply with
$C = I = 1$.
-/

@[expose] public section

open MeasureTheory Filter Topology MathlibExt.Probability.Statistics
open scoped ENNReal

/-- The fair coin on `Bool`. -/
private noncomputable def elsTestLaw : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure elsTestLaw := ⟨by
  simp [elsTestLaw, ENNReal.inv_two_add_inv_two]⟩

/-- The random time equal to $1$ on `true` and $3$ on `false`, for every $\delta$. -/
private def elsTestTime (_ : ℝ) : Bool → WithTop ℕ
  | true => ((1 : ℕ) : WithTop ℕ)
  | false => ((3 : ℕ) : WithTop ℕ)

/-- Both outcomes of the fair coin have probability $1/2$. -/
example : elsTestLaw {true} = 2⁻¹ ∧ elsTestLaw {false} = 2⁻¹ := by
  simp [elsTestLaw]

/-- The random time is not constant. -/
example (δ : ℝ) : elsTestTime δ true ≠ elsTestTime δ false := by
  simp [elsTestTime]

private lemma elsTest_measurable : ∀ δ : ℝ, 0 < δ → δ < 1 → Measurable (elsTestTime δ) :=
  fun _ _ _ => measurable_of_finite _

/-- The tail hypothesis, with $b_t = 1$ for $t < 3$ and $b_t = 0$ for $t \ge 3$, at every time. -/
private lemma elsTest_tail (C I : ℝ) :
    ∀ r, 0 < r → r < I → ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ᶠ t : ℕ in atTop, ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 → Real.log (C * t / δ) < (t : ℝ) * r →
        elsTestLaw.real {ω | (t : WithTop ℕ) < elsTestTime δ ω} ≤ b t := by
  intro _ _ _
  refine ⟨fun t => if t < 3 then 1 else 0, fun n => ?_, ?_,
    Eventually.of_forall fun t δ _ _ => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · refine summable_of_ne_finset_zero (s := Finset.range 3) fun t ht => ?_
    rw [Finset.mem_range] at ht
    exact ite_eq_right ht
  · dsimp only
    by_cases ht : t < 3
    · simp only [ht, ↓reduceIte]
      exact measureReal_le_one
    · simp only [ht, ↓reduceIte]
      have hS : {ω | (t : WithTop ℕ) < elsTestTime δ ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        have h3 : 3 ≤ t := Nat.not_lt.1 ht
        have h1 : 1 ≤ t := le_trans (by norm_num) h3
        cases ω
        · change ((3 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ)
          exact WithTop.coe_le_coe.2 h3
        · change ((1 : ℕ) : WithTop ℕ) ≤ (t : WithTop ℕ)
          exact WithTop.coe_le_coe.2 h1
      rw [hS, measureReal_empty]

/-- Almost-sure finiteness at $\delta = 1/2$. -/
example : ∀ᵐ ω ∂elsTestLaw, elsTestTime (1 / 2) ω < ⊤ :=
  ae_lt_top_of_summable_tail elsTestTime one_pos one_pos (elsTest_tail 1 1)
    ⟨by norm_num, by norm_num⟩

/-- Finite expectation at $\delta = 1/2$. -/
example : ∫⁻ ω, ENat.toENNReal (elsTestTime (1 / 2) ω) ∂elsTestLaw < ⊤ :=
  lintegral_lt_top_of_summable_tail elsTestTime one_pos one_pos (elsTest_tail 1 1)
    elsTest_measurable ⟨by norm_num, by norm_num⟩

/-- On a sufficiently small right neighbourhood of zero the ratio is at most $3/2$. -/
example : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    (∫⁻ ω, ENat.toENNReal (elsTestTime δ ω) ∂elsTestLaw).toReal / Real.log (1 / δ) ≤ 3 / 2 :=
  eventually_lintegral_div_log_le_of_summable_tail elsTestTime one_pos one_pos (elsTest_tail 1 1)
    elsTest_measurable (by norm_num)

/-- The normalized expectation of the same fair-coin time has a finite eventual upper bound. -/
example : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun δ : ℝ =>
    (∫⁻ ω, ENat.toENNReal (elsTestTime δ ω) ∂elsTestLaw).toReal / Real.log (1 / δ)) :=
  isBoundedUnder_lintegral_div_log_of_summable_tail elsTestTime one_pos one_pos (elsTest_tail 1 1)
    elsTest_measurable

/-- The limit superior bound with $C = I = 1$. -/
example :
    Filter.limsup (fun δ : ℝ =>
      (∫⁻ ω, ENat.toENNReal (elsTestTime δ ω) ∂elsTestLaw).toReal / Real.log (1 / δ))
      (𝓝[>] 0) ≤ (1 : ℝ)⁻¹ :=
  limsup_lintegral_div_log_le_of_summable_tail elsTestTime one_pos one_pos (elsTest_tail 1 1)
    elsTest_measurable

#print axioms MathlibExt.Probability.Statistics.ae_lt_top_of_summable_tail
#print axioms MathlibExt.Probability.Statistics.lintegral_lt_top_of_summable_tail
#print axioms MathlibExt.Probability.Statistics.eventually_lintegral_div_log_le_of_summable_tail
#print axioms MathlibExt.Probability.Statistics.isBoundedUnder_lintegral_div_log_of_summable_tail
#print axioms MathlibExt.Probability.Statistics.limsup_lintegral_div_log_le_of_summable_tail
