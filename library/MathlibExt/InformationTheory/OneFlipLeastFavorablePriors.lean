/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private abbrev Bias := unitInterval
private abbrev Index := Set.Icc (1 / 4 : ℝ) (1 / 2)

private def loss (p : Bias) (a b : ℝ) :=
  (1 - (p : ℝ)) * (a - p) ^ 2 + (p : ℝ) * (b - p) ^ 2

private def avg (μ : Measure Bias) (a b : ℝ) := ∫ p, loss p a b ∂μ

private def value (μ : Measure Bias) :=
  sInf (Set.range fun z : ℝ × ℝ => avg μ z.1 z.2)

private lemma equalizes (p : Bias) : loss p (1/4) (3/4) = 1/16 := by
  unfold loss
  ring

private lemma polynomial_risk (μ : Measure Bias) [IsProbabilityMeasure μ] (a b : ℝ) :
    avg μ a b = a ^ 2 + (b ^ 2 - a ^ 2 - 2 * a) * (∫ p : Bias, (p : ℝ) ∂μ) +
      (1 + 2 * a - 2 * b) * (∫ p : Bias, (p : ℝ) ^ 2 ∂μ) := by
  have h₁ : Integrable (fun p : Bias => (p : ℝ)) μ :=
    continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun p : Bias => (p : ℝ) ^ 2) μ :=
    (continuous_subtype_val.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun p => loss p a b) = fun p : Bias =>
      (a ^ 2 + (b ^ 2 - a ^ 2 - 2 * a) * (p : ℝ)) +
        (1 + 2 * a - 2 * b) * (p : ℝ) ^ 2 := by
    funext p
    unfold loss
    ring
  have hlin : Integrable (fun p : Bias => a ^ 2 + (b ^ 2 - a ^ 2 - 2*a)*(p : ℝ)) μ :=
    (integrable_const _).add (h₁.const_mul _)
  rw [avg, he, integral_add hlin (h₂.const_mul _),
    integral_add (integrable_const _) (h₁.const_mul _), integral_const_mul,
    integral_const_mul]
  simp

private lemma prior_stats (μ : Measure Bias) [IsProbabilityMeasure μ] :
    value μ ≤ 1/16 ∧
    (value μ = 1/16 ↔ (∫ p : Bias, (p : ℝ) ∂μ) = 1/2 ∧
      (∫ p : Bias, (p : ℝ) ^ 2 ∂μ) = 3/8) ∧
    (value μ = 1/16 → ∀ a b : ℝ, avg μ a b =
      1/16 + ((a - 1/4) ^ 2 + (b - 3/4) ^ 2) / 2) := by
  let m := ∫ p : Bias, (p : ℝ) ∂μ
  let v := ∫ p : Bias, (p : ℝ) ^ 2 ∂μ
  have hm₀ : 0 ≤ m := integral_nonneg fun p => p.property.1
  have hm₁ : m ≤ 1 := by
    have hi : Integrable (fun p : Bias => (p : ℝ)) μ :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      m ≤ ∫ _ : Bias, (1 : ℝ) ∂μ :=
        integral_mono hi (integrable_const _) fun p => p.property.2
      _ = 1 := by simp
  have nonneg (a b : ℝ) : 0 ≤ avg μ a b :=
    integral_nonneg fun p => add_nonneg
      (mul_nonneg (sub_nonneg.mpr p.property.2) (sq_nonneg _))
      (mul_nonneg p.property.1 (sq_nonneg _))
  have below : BddBelow (Set.range fun z : ℝ × ℝ => avg μ z.1 z.2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact nonneg _ _
  have le_each (a b : ℝ) : value μ ≤ avg μ a b :=
    csInf_le below ⟨(a, b), rfl⟩
  have equalAvg : avg μ (1/4) (3/4) = 1/16 := by
    simp only [avg, equalizes, integral_const, probReal_univ, one_smul]
  have upper := (le_each (1/4) (3/4)).trans_eq equalAvg
  have exactForm (hm : m = 1/2) (hv : v = 3/8) (a b : ℝ) :
      avg μ a b = 1/16 + ((a - 1/4) ^ 2 + (b - 3/4) ^ 2) / 2 := by
    rw [polynomial_risk]
    change a ^ 2 + _ * m + _ * v = _
    rw [hm, hv]
    ring
  have necessary (hh : value μ = 1/16) : m = 1/2 ∧ v = 3/8 := by
    let A := (1 - m) / 4 - (m - v)
    let B := 3 * m / 4 - v
    have dev (x y : ℝ) : avg μ (1/4 + x) (3/4 + y) =
        1/16 + (1 - m) * x ^ 2 + m * y ^ 2 + 2 * A * x + 2 * B * y := by
      rw [polynomial_risk]
      dsimp only [A, B, m, v]
      ring
    have aTest := le_each (1/4 + (-A)) (3/4 + 0)
    have bTest := le_each (1/4 + 0) (3/4 + (-B))
    rw [hh, dev] at aTest bTest
    have hA : A = 0 := by
      by_contra h
      nlinarith only [aTest, sq_pos_of_ne_zero h, mul_nonneg hm₀ (sq_nonneg A)]
    have hB : B = 0 := by
      by_contra h
      nlinarith only [bTest, sq_pos_of_ne_zero h,
        mul_nonneg (sub_nonneg.mpr hm₁) (sq_nonneg B)]
    dsimp only [A, B] at hA hB
    constructor <;> linarith only [hA, hB]
  refine ⟨upper, ⟨necessary, ?_⟩, ?_⟩
  · rintro ⟨hm, hv⟩
    apply le_antisymm upper
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    change 1/16 ≤ avg μ a b
    rw [exactForm hm hv]
    exact le_add_of_nonneg_right (by positivity)
  · intro hh
    exact exactForm (necessary hh).1 (necessary hh).2

-- Write the support as {1/2 - t, 1/2 + d}. Enforcing t*d = 1/8
-- gives the required variance, and the mixing weight fixes the mean.
private def offset (t : Index) : ℝ := 1 / (8 * (t : ℝ))

private lemma index_pos (t : Index) : 0 < (t : ℝ) := by linarith [t.property.1]

private lemma offset_pos (t : Index) : 0 < offset t := by
  have := index_pos t
  dsimp [offset]
  positivity

private lemma offset_le (t : Index) : offset t ≤ 1/2 := by
  have ht := index_pos t
  apply (div_le_iff₀ (by positivity : 0 < 8 * (t : ℝ))).2
  linarith [t.property.1]

private def lo (t : Index) : Bias :=
  ⟨1/2 - (t : ℝ), ⟨by linarith [t.property.2], by linarith [index_pos t]⟩⟩

private def hi (t : Index) : Bias :=
  ⟨1/2 + offset t, ⟨by linarith [offset_pos t], by linarith [offset_le t]⟩⟩

private def wt (t : Index) : Bias :=
  ⟨offset t / ((t : ℝ) + offset t), by
    have hp := index_pos t
    have hd := offset_pos t
    exact ⟨(div_pos hd (add_pos hp hd)).le, (div_le_one (add_pos hp hd)).2 (by linarith)⟩⟩

private def family (t : Index) : Measure Bias := bernoulliMeasure (lo t) (hi t) (wt t)

private lemma family_moments (t : Index) :
    (∫ p : Bias, (p : ℝ) ∂family t) = 1/2 ∧
    (∫ p : Bias, (p : ℝ) ^ 2 ∂family t) = 3/8 := by
  have den := (add_pos (index_pos t) (offset_pos t)).ne'
  have prod : (t : ℝ) * offset t = 1/8 := by
    dsimp [offset]
    field_simp [(index_pos t).ne']
  constructor
  · rw [family, integral_bernoulliMeasure]
    change offset t / ((t : ℝ) + offset t) * (1/2 - (t : ℝ)) +
      (1 - offset t / ((t : ℝ) + offset t)) * (1/2 + offset t) = 1/2
    field_simp [den]; ring
  · rw [family, integral_bernoulliMeasure]
    change offset t / ((t : ℝ) + offset t) * (1/2 - (t : ℝ)) ^ 2 +
      (1 - offset t / ((t : ℝ) + offset t)) * (1/2 + offset t) ^ 2 = 3/8
    calc
      _ = 1/4 + (t : ℝ) * offset t := by field_simp [den]; ring
      _ = _ := by rw [prod]; norm_num

private lemma family_injective : Function.Injective family := by
  classical
  have sep (t s : Index) : hi t ≠ lo s := by
    intro e
    have h := congrArg (fun x : Bias => (x : ℝ)) e
    change 1/2 + offset t = 1/2 - (s : ℝ) at h
    linarith [offset_pos t, index_pos s]
  have distinguish (s t : Index) :
      (∫ x : Bias, if x = lo s then (1 : ℝ) else 0 ∂family t) =
        if lo t = lo s then (wt t : ℝ) else 0 := by
    rw [family, integral_bernoulliMeasure]
    by_cases h : lo t = lo s <;> simp [h, sep t s, smul_eq_mul]
  intro s t eqFam
  by_contra h
  have hne : lo t ≠ lo s := by
    intro e
    apply h
    apply Subtype.ext
    have hf := congrArg (fun x : Bias => (x : ℝ)) e
    change 1/2 - (t : ℝ) = 1/2 - (s : ℝ) at hf
    linarith
  have he := congrArg
    (fun μ : Measure Bias => ∫ x : Bias, if x = lo s then (1 : ℝ) else 0 ∂μ) eqFam
  change (∫ x : Bias, if x = lo s then (1 : ℝ) else 0 ∂family s) =
    (∫ x : Bias, if x = lo s then (1 : ℝ) else 0 ∂family t) at he
  simp only [distinguish, ite_true, ite_eq_right hne] at he
  exact (div_pos (offset_pos s) (add_pos (index_pos s) (offset_pos s))).ne' he

/-- **One-flip least-favorable priors are characterized by two moments.**

For one observation from a Bernoulli law of unknown bias, report $a$ on failure
and $b$ on success. The rule $(1/4,3/4)$ has constant squared risk $1/16$.
A prior has Bayes risk $1/16$ exactly when its first two moments are $1/2,3/8$.
For each such prior, the excess risk is half the sum of squared deviations of
the two reports from $1/4,3/4$. An interval of distinct two-point priors attains
this Bayes risk.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024, Exercise VI.7(e–g), p. 663,
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. Parts (e)–(g) give,
for n draws, the constant-risk estimator, its minimaxity and the nonuniqueness of the
least-favorable prior, with the hint that the Bayes estimator depends only on the first n+1
moments of the prior. For one draw, the converse (Bayes risk 1/16 forces moments 1/2 and
3/8), the exact excess-risk formula and the explicit two-point family are derived here. -/
theorem one_flip_least_favorable_priors :
    let L := fun (p : unitInterval) (a b : ℝ) =>
      (1 - (p : ℝ)) * (a - p) ^ 2 + (p : ℝ) * (b - p) ^ 2
    let R := fun (μ : Measure unitInterval) (a b : ℝ) => ∫ p, L p a b ∂μ
    let B := fun μ => sInf (Set.range fun z : ℝ × ℝ => R μ z.1 z.2)
    (∀ p, L p (1/4) (3/4) = 1/16) ∧
    (∀ a b : ℝ, ∃ p, 1/16 ≤ L p a b) ∧
    (∀ μ : Measure unitInterval, IsProbabilityMeasure μ →
      B μ ≤ 1/16 ∧
      (B μ = 1/16 ↔ (∫ p : unitInterval, (p : ℝ) ∂μ) = 1/2 ∧
        (∫ p : unitInterval, (p : ℝ) ^ 2 ∂μ) = 3/8) ∧
      (B μ = 1/16 → ∀ a b : ℝ,
        R μ a b = 1/16 + ((a - 1/4) ^ 2 + (b - 3/4) ^ 2) / 2)) ∧
    (∃ F : Set.Icc (1/4 : ℝ) (1/2) → Measure unitInterval, Function.Injective F ∧
      ∀ t : Set.Icc (1/4 : ℝ) (1/2), ∃ l h w : unitInterval,
        (l : ℝ) = 1/2 - (t : ℝ) ∧ (h : ℝ) = 1/2 + 1/(8 * (t : ℝ)) ∧
        (w : ℝ) = (1/(8 * (t : ℝ))) / ((t : ℝ) + 1/(8 * (t : ℝ))) ∧
        F t = bernoulliMeasure l h w ∧ B (F t) = 1/16) := by
  intro L R B
  refine ⟨equalizes, ?_, ?_, ?_⟩
  · intro a b
    let u : unitInterval := ⟨1/4, by constructor <;> norm_num⟩
    have av : 1/16 ≤ (2/3) * L u a b + (1/3) * L 1 a b := by
      calc
        (1/16 : ℝ) ≤ 1/16 + ((a - 1/4) ^ 2 + (b - 3/4) ^ 2) / 2 :=
          le_add_of_nonneg_right (by positivity)
        _ = _ := by dsimp [L, u]; ring
    by_cases hu : 1/16 ≤ L u a b
    · exact ⟨u, hu⟩
    · exact ⟨1, by linarith only [av, lt_of_not_ge hu]⟩
  · intro μ hμ
    let _ := hμ
    exact prior_stats μ
  · refine ⟨family, family_injective, fun t => ?_⟩
    let _ : IsProbabilityMeasure (family t) := by unfold family; infer_instance
    exact ⟨lo t, hi t, wt t, rfl, rfl, rfl, rfl, (prior_stats _).2.1.2 (family_moments t)⟩

end InformationTheory
