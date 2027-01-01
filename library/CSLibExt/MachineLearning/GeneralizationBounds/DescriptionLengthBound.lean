/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import MathlibExt.InformationTheory.PrefixFree
import MathlibExt.InformationTheory.KraftMcMillan
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The minimum description length bound with lengths in nats

Let $C$ be a class of classifiers $X \to Y$ with measurable misclassification sets and
$d : C \to \{0, 1\}^*$ a prefix-free description, $|d(h)|$ its length in bits. For every
probability law $D$ on $X \times Y$, $m \ge 1$ and $\delta > 0$, outside an event of outer
probability at most $\delta$ under $m$ independent draws $S$ from $D$, every $h \in C$ satisfies
(`abs_empiricalRisk_sub_risk_le_mdl`)

$$
|L_S(h) - L_D(h)| \le \sqrt{\frac{|d(h)| \log 2 + \log(2/\delta)}{2m}},
$$

where $L$ is the 0-1 error; on the same event
$L_D(h) \le L_S(h) + \sqrt{(|d(h)| \log 2 + \log(2/\delta))/(2m)}$, which is at most
$L_S(h) + \sqrt{(|d(h)| + \log(2/\delta))/(2m)}$ (`risk_le_empiricalRisk_add_mdl`).

Kraft's inequality (`KraftMcMillan.kraft_mcmillan_lengths`) makes the weights $2^{-|d(h)|}$ sum
to at most $1$. Hoeffding's inequality (`HoeffdingBounded.measureReal_abs_avg_sub_ge_le`) bounds
the probability that $h$ violates its bound by $\delta 2^{-|d(h)|}$, and the class is countable,
since $d$ is injective.

## References

* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to
  Algorithms*, Cambridge University Press (2014), Theorem 7.7.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.InformationTheory
open scoped ENNReal

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {X Y C : Type*} [MeasurableSpace X] [MeasurableSpace Y]

-- The weights `2^{-|d(h)|}` of a prefix-free binary description sum to at most `1`.
private theorem tsum_ofReal_inv_two_pow_le_one {d : C → List Bool} (hd : IsPrefixFree d) :
    ∑' h, ENNReal.ofReal ((1 / 2 : ℝ) ^ (d h).length) ≤ 1 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hpf : IsPrefixFree fun a : s ↦ d a := fun a₁ a₂ hne ↦ hd (fun h ↦ hne (Subtype.ext h))
  have hk := (KraftMcMillan.kraft_mcmillan_lengths (α := s) (β := Bool)
    (fun a ↦ (d a).length) (by simp)).1 ⟨fun a ↦ d a, hpf, fun _ ↦ rfl⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ h ∈ s, (1 / 2 : ℝ) ^ (d h).length = ∑ a : s, (1 : ℝ) / 2 ^ (d a).length := by
        rw [← Finset.sum_coe_sort s]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [div_pow, one_pow]
    _ ≤ 1 := by simpa using hk

-- Hoeffding's inequality for one classifier, at its own deviation.
private theorem measure_lt_abs_le (f : C → X → Y)
    (hf : ∀ h, MeasurableSet {p : X × Y | f h p.1 ≠ p.2}) (D : Measure (X × Y))
    [IsProbabilityMeasure D] (m : ℕ) [NeZero m] {δ : ℝ} (hδ : 0 < δ) (h : C) (k : ℕ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | √((k * log 2 + log (2 / δ)) / (2 * m)) <
        |empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h -
          risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h|} ≤
      ENNReal.ofReal (δ * (1 / 2 : ℝ) ^ k) := by
  set ℓ : C → X × Y → ℝ := fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1 with hℓ
  set P := Measure.pi fun _ : Fin m ↦ D with hP
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hmeas : Measurable (ℓ h) := measurable_const.indicator (hf h)
  have h01 : ∀ p, ℓ h p ∈ Icc (0 : ℝ) 1 := fun p ↦ by
    simp only [hℓ, indicator, Pi.one_apply]
    split_ifs <;> norm_num
  set ε := √((k * log 2 + log (2 / δ)) / (2 * m)) with hε
  have hind : iIndepFun (fun (j : Fin m) (S : Fin m → X × Y) ↦ ℓ h (S j)) P :=
    iIndepFun_pi (fun _ ↦ hmeas.aemeasurable)
  have hmean : ∀ j : Fin m, P[fun S ↦ ℓ h (S j)] = risk ℓ D h := fun j ↦
    integral_comp_eval hmeas.aestronglyMeasurable
  have hH := MathlibExt.Probability.HoeffdingBounded.measureReal_abs_avg_sub_ge_le hind
    (fun j ↦ (hmeas.comp (measurable_pi_apply j)).aemeasurable) (a := 0) (b := 1)
    (fun j ↦ ae_of_all _ fun S ↦ h01 (S j)) (sqrt_nonneg _ : 0 ≤ ε)
  have hsum : (1 / m : ℝ) * ∑ j : Fin m, P[fun S ↦ ℓ h (S j)] = risk ℓ D h := by
    simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hsum, sub_zero, one_pow, div_one] at hH
  have hsub : {S : Fin m → X × Y | ε < |empiricalRisk ℓ S h - risk ℓ D h|} ⊆
      {S | ε ≤ |(1 / m : ℝ) * ∑ j, ℓ h (S j) - risk ℓ D h|} := fun S hS ↦ by
    simp only [mem_ofPred_eq, empiricalRisk] at hS ⊢
    exact hS.le
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (hH.trans ?_)
  by_cases hin : 0 ≤ (k * log 2 + log (2 / δ)) / (2 * m)
  · rw [sq_sqrt hin]
    have h2 : -2 * m * ((k * log 2 + log (2 / δ)) / (2 * m)) = -(k * log 2) + -log (2 / δ) := by
      field_simp
      ring
    rw [h2, exp_add, exp_neg, exp_neg, exp_log (by positivity), ← log_pow, exp_log (by positivity)]
    rw [div_pow, one_pow]
    field_simp
    rfl
  · -- The deviation is zero and the weight exceeds the bound `2` of the right-hand side.
    rw [not_le] at hin
    have hneg : k * log 2 + log (2 / δ) < 0 := by
      have := mul_neg_of_neg_of_pos hin (by positivity : (0 : ℝ) < 2 * m)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have hk2 : log (2 ^ k * (2 / δ)) < 0 := by
      rw [log_mul (by positivity) (by positivity), log_pow]
      exact hneg
    have hlt : 2 ^ k * (2 / δ) < 1 := by
      rw [← exp_lt_exp, exp_log (by positivity), exp_zero] at hk2
      exact hk2
    have h2 : 2 < δ * (1 / 2 : ℝ) ^ k := by
      rw [div_pow, one_pow, mul_one_div, lt_div_iff₀ (by positivity)]
      rw [mul_div_assoc', div_lt_one hδ] at hlt
      linarith
    calc 2 * exp (-2 * m * ε ^ 2) ≤ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [exp_le_one_iff]
          have := sq_nonneg ε
          nlinarith
      _ ≤ δ * (1 / 2 : ℝ) ^ k := by linarith

/-- **Minimum description length bound with lengths in nats: for a class $C$ of classifiers
$f(h, \cdot) : X \to Y$ with measurable misclassification sets, a prefix-free binary description
$d$ of $C$, a probability law $D$ on $X \times Y$, $m \ge 1$ and $\delta > 0$, outside an event of
outer probability at most $\delta$ under $m$ independent draws $S$ from $D$, every $h \in C$
satisfies $|L_S(h) - L_D(h)| \le \sqrt{(|d(h)| \log 2 + \log(2/\delta))/(2m)}$, where $L$ is the
0-1 error, $L_D(h) = D(\{(x, y) : f(h, x) \ne y\})$ and $L_S(h)$ the fraction of the sample that
$h$ misclassifies, $|d(h)|$ is the length of $d(h)$ in bits and the logarithm is the natural one.**

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 7.7. -/
theorem abs_empiricalRisk_sub_risk_le_mdl (f : C → X → Y)
    (hf : ∀ h, MeasurableSet {p : X × Y | f h p.1 ≠ p.2}) {d : C → List Bool}
    (hd : IsPrefixFree d) (D : Measure (X × Y)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m]
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ h,
      |empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h -
        risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h| ≤
        √(((d h).length * log 2 + log (2 / δ)) / (2 * m))} ≤ ENNReal.ofReal δ := by
  have : Countable C := hd.injective.countable
  have hsub : {S : Fin m → X × Y | ¬ ∀ h,
      |empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h -
        risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h| ≤
        √(((d h).length * log 2 + log (2 / δ)) / (2 * m))} ⊆
      ⋃ h, {S | √(((d h).length * log 2 + log (2 / δ)) / (2 * m)) <
        |empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h -
          risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h|} := fun S hS ↦ by
    simp only [mem_ofPred_eq, not_forall, not_le] at hS
    obtain ⟨h, hh⟩ := hS
    exact mem_iUnion.2 ⟨h, hh⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ ∑' h, (Measure.pi fun _ : Fin m ↦ D)
          {S | √(((d h).length * log 2 + log (2 / δ)) / (2 * m)) <
            |empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h -
              risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h|} :=
        measure_iUnion_le _
    _ ≤ ∑' h, ENNReal.ofReal δ * ENNReal.ofReal ((1 / 2 : ℝ) ^ (d h).length) :=
        tsum_le_tsum fun h ↦ by
          rw [← ENNReal.ofReal_mul hδ.le]
          exact measure_lt_abs_le f hf D m hδ h _
    _ ≤ ENNReal.ofReal δ * 1 := by
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact tsum_ofReal_inv_two_pow_le_one hd
    _ = ENNReal.ofReal δ := mul_one _

/-- **One-sided minimum description length bound: under the hypotheses of the two-sided bound
(classifiers with measurable misclassification sets, a prefix-free binary description $d$,
$m \ge 1$ and $\delta > 0$), outside an event of outer probability at most $\delta$, every
$h \in C$ satisfies $L_D(h) \le L_S(h) + \sqrt{(|d(h)| \log 2 + \log(2/\delta))/(2m)}$ and
$L_D(h) \le L_S(h) + \sqrt{(|d(h)| + \log(2/\delta))/(2m)}$, with $L_D(h)$ the 0-1 error under $D$,
$L_S(h)$ its empirical value on $S$ and $|d(h)|$ the length of $d(h)$ in bits.** The second bound,
with the length
in bits, is weaker since $\log 2 < 1$.

Source: in substance, S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From
Theory to Algorithms*, Cambridge University Press (2014), Theorem 7.7. -/
theorem risk_le_empiricalRisk_add_mdl (f : C → X → Y)
    (hf : ∀ h, MeasurableSet {p : X × Y | f h p.1 ≠ p.2}) {d : C → List Bool}
    (hd : IsPrefixFree d) (D : Measure (X × Y)) [IsProbabilityMeasure D] (m : ℕ) [NeZero m]
    {δ : ℝ} (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin m ↦ D) {S | ¬ ∀ h,
      risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h ≤
        empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h +
          √(((d h).length * log 2 + log (2 / δ)) / (2 * m)) ∧
      risk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) D h ≤
        empiricalRisk (fun h ↦ {p : X × Y | f h p.1 ≠ p.2}.indicator 1) S h +
          √(((d h).length + log (2 / δ)) / (2 * m))} ≤ ENNReal.ofReal δ := by
  refine le_trans (measure_mono fun S hS ↦ ?_) (abs_empiricalRisk_sub_risk_le_mdl f hf hd D m hδ)
  simp only [mem_ofPred_eq] at hS ⊢
  intro hgood
  apply hS
  intro h
  have h1 := (abs_le.1 (hgood h)).1
  have hm : (0 : ℝ) < 2 * m := by
    have : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
    positivity
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmono : √(((d h).length * log 2 + log (2 / δ)) / (2 * m)) ≤
      √(((d h).length + log (2 / δ)) / (2 * m)) := by
    refine sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hm.le)
    have : ((d h).length : ℝ) * log 2 ≤ (d h).length := by
      have := Nat.cast_nonneg (α := ℝ) (d h).length
      nlinarith
    linarith
  exact ⟨by linarith, by linarith⟩

end CSLibExt.MachineLearning.GeneralizationBounds
