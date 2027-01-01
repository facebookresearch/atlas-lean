/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.AllPairsComparison

/-!
# Tests: comparing all pairs of answers of two models

* `one_answer_each`: with one answer of each model, the variance is $\sigma^2$.
* `first_answer_only`: a score of the first answer only gives the variance
  $\operatorname{Var} f(X)/m$, whatever $n$.
* `win_or_tie`: win, tie or loss between answers right with probability $1/2$; two answers of
  each model give the variance $1/16$ over all pairs and one to one.
* `disagreement`: the score $1$ when exactly one answer is right; the projections are constant
  and the variance is $1/(4mn)$ over all pairs, against $1/(4n)$ one to one.
* `zero_deviation`: at $t = 0$ the tail bound is $1$.
* `first_answer_tail`: a score of the first answer only gives the bound
  $e^{-2mt^2/(b - a)^2}$ for the mean of $m$ independent bounded variables with one law.
-/

open MeasureTheory ProbabilityTheory Finset MathlibExt.Probability.Statistics.AllPairsComparison
open scoped ENNReal

namespace MathlibExtTest.Probability.Statistics.AllPairsComparison

-- A fair coin on `Bool`: a right (`true`) or wrong (`false`) answer with probability `1/2` each.
noncomputable def fair : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

-- The fair coin is a probability measure.
instance fair_isProbabilityMeasure : IsProbabilityMeasure fair := by
  constructor
  simp [fair, ENNReal.inv_two_add_inv_two]

-- Means under the fair coin.
theorem integral_fair (f : Bool → ℝ) : ∫ x, f x ∂fair = (f true + f false) / 2 := by
  rw [fair, integral_smul_measure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

-- Means under two independent fair coins.
theorem integral_fair_prod (F : Bool × Bool → ℝ) :
    ∫ z, F z ∂(fair.prod fair) =
      (F (true, true) + F (true, false) + F (false, true) + F (false, false)) / 4 := by
  rw [integral_prod F Integrable.of_finite]
  simp only [integral_fair]
  ring

-- Every real function on a finite discrete space is square-integrable for a finite measure.
theorem memLp_finite {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ z, |f z|)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact single_le_sum (f := fun z => |f z|) (fun _ _ => abs_nonneg _) (mem_univ z))

-- Variances under the fair coin.
theorem variance_fair (f : Bool → ℝ) :
    Var[f; fair] = (f true ^ 2 + f false ^ 2) / 2 - ((f true + f false) / 2) ^ 2 := by
  rw [variance_eq_sub (memLp_finite _ f)]
  simp only [Pi.pow_apply, integral_fair]

-- Variances under two independent fair coins.
theorem variance_fair_prod (F : Bool × Bool → ℝ) :
    Var[F; fair.prod fair] = (F (true, true) ^ 2 + F (true, false) ^ 2 + F (false, true) ^ 2 +
      F (false, false) ^ 2) / 4 -
        ((F (true, true) + F (true, false) + F (false, true) + F (false, false)) / 4) ^ 2 := by
  rw [variance_eq_sub (memLp_finite _ F)]
  simp only [Pi.pow_apply, integral_fair_prod]


variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **With one answer of each model, the win rate has the variance of one score.** For
probability measures $P$, $Q$ and a real score $h$ with $\mathbb E\, h(X, Y)^2 < \infty$ for
independent $X \sim P$ and $Y \sim Q$, one answer of each model gives a win rate with the
variance $\operatorname{Var} h(X, Y)$. -/
theorem one_answer_each (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : MemLp (fun z : α × β => h z.1 z.2) 2 (P.prod Q)) :
    Var[fun z => allPairsMean h z.1 z.2; (Measure.pi fun _ : Fin 1 => P).prod
      (Measure.pi fun _ : Fin 1 => Q)] = Var[fun z : α × β => h z.1 z.2; P.prod Q] := by
  rw [(all_pairs_variance le_rfl le_rfl P Q hh).2]
  norm_num

/-- **A score of the first answer only gains nothing from more answers of the second model.**
For probability measures $P$, $Q$, a real function $f$ with $\mathbb E\, f(X)^2 < \infty$ for
$X \sim P$, the score $h(x, y) = f(x)$ and $m, n \ge 1$, the win rate over all pairs of $m$
independent answers with the law $P$ and $n$ independent answers with the law $Q$ has the
variance $\operatorname{Var} f(X)/m$, whatever $n$. -/
theorem first_answer_only {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : α → ℝ} (hf : MemLp f 2 P) :
    Var[fun z => allPairsMean (fun x (_ : β) => f x) z.1 z.2;
      (Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)] = Var[f; P] / m := by
  have hh : MemLp (fun z : α × β => f z.1) 2 (P.prod Q) :=
    hf.comp_measurePreserving measurePreserving_fst
  rw [(all_pairs_variance hm hn P Q hh).2]
  have h1 : Var[fun z : α × β => f z.1; P.prod Q] = Var[f; P] := by
    have := variance_map (X := f) (μ := P.prod Q) (Y := Prod.fst)
      (by rw [(measurePreserving_fst (μ := P) (ν := Q)).map_eq]
          exact hf.aestronglyMeasurable.aemeasurable) measurable_fst.aemeasurable
    rw [(measurePreserving_fst (μ := P) (ν := Q)).map_eq] at this
    exact this.symm
  have h2 : Var[fun x => ∫ _y, f x ∂Q; P] = Var[f; P] := by
    simp only [integral_const, probReal_univ, one_smul]
  have h3 : Var[fun _y : β => ∫ x, f x ∂P; Q] = 0 := by
    rw [variance_eq_sub (memLp_const _)]
    simp
  rw [h1, h2, h3]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  field_simp
  ring

/-- **For a score of win, tie or loss between two answers that are each right with probability
$1/2$, two answers of each model compared in all pairs have the variance $1/16$, the same as
compared one to one.** Let the answers be right or wrong with probability $1/2$ each,
independently, and let the score be $1$ when the first answer is right and the second wrong,
$0$ in the opposite case and $1/2$ when both are right or both wrong. With two answers of each
model, the win rate over all pairs and the win rate of the comparisons one to one both have the
variance $1/16$: here $\sigma^2 = 1/8$ and $\sigma_x^2 = \sigma_y^2 = 1/16$. -/
theorem win_or_tie :
    Var[fun z => allPairsMean (fun x y : Bool => if x = y then 1 / 2 else if x then 1 else 0)
        z.1 z.2; (Measure.pi fun _ : Fin 2 => fair).prod (Measure.pi fun _ : Fin 2 => fair)] =
      1 / 16 ∧
    Var[fun z => oneToOneMean (fun x y : Bool => if x = y then 1 / 2 else if x then 1 else 0)
        z.1 z.2; (Measure.pi fun _ : Fin 2 => fair).prod (Measure.pi fun _ : Fin 2 => fair)] =
      1 / 16 := by
  have hh := memLp_finite (fair.prod fair)
    (fun z : Bool × Bool => if z.1 = z.2 then (1 / 2 : ℝ) else if z.1 then 1 else 0)
  have hA : Var[fun z : Bool × Bool => if z.1 = z.2 then (1 / 2 : ℝ) else if z.1 then 1 else 0;
      fair.prod fair] = 1 / 8 := by
    rw [variance_fair_prod]
    norm_num
  have hB : Var[fun x : Bool => ∫ y, (if x = y then (1 / 2 : ℝ) else if x then 1 else 0) ∂fair;
      fair] = 1 / 16 := by
    simp only [integral_fair]
    rw [variance_fair]
    norm_num
  have hC : Var[fun y : Bool => ∫ x, (if x = y then (1 / 2 : ℝ) else if x then 1 else 0) ∂fair;
      fair] = 1 / 16 := by
    simp only [integral_fair]
    rw [variance_fair]
    norm_num
  have v := all_pairs_variance (m := 2) (n := 2)
    (h := fun x y : Bool => if x = y then (1 / 2 : ℝ) else if x then 1 else 0)
    (by norm_num) (by norm_num) fair fair hh
  have o := ((all_pairs_against_one_to_one
    (h := fun x y : Bool => if x = y then (1 / 2 : ℝ) else if x then 1 else 0)
    fair fair hh).2.1 (n := 2) (by norm_num)).1
  rw [hA, hB, hC] at v
  rw [hA] at o
  constructor
  · rw [v.2]
    norm_num
  · rw [o]
    norm_num

/-- **When the projections are constant, the variance of the win rate over all pairs is
$\sigma^2/(mn)$ and goes to $0$ with the number of comparisons.** Let the answers be right or
wrong with probability $1/2$ each, independently, and let the score be $1$ when exactly one of
the two answers is right and $0$ otherwise. Then $\sigma_x^2 = \sigma_y^2 = 0$, and for
$m, n \ge 1$ the win rate over all pairs of $m$ answers of the first model and $n$ of the second
has the variance $1/(4mn)$, while the comparisons one to one of $n$ answers of each have the
variance $1/(4n)$. -/
theorem disagreement {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Var[fun z => allPairsMean (fun x y : Bool => if x = y then 0 else 1) z.1 z.2;
        (Measure.pi fun _ : Fin m => fair).prod (Measure.pi fun _ : Fin n => fair)] =
      1 / (4 * m * n) ∧
    Var[fun z => oneToOneMean (fun x y : Bool => if x = y then 0 else 1) z.1 z.2;
        (Measure.pi fun _ : Fin n => fair).prod (Measure.pi fun _ : Fin n => fair)] =
      1 / (4 * n) := by
  have hh := memLp_finite (fair.prod fair)
    (fun z : Bool × Bool => if z.1 = z.2 then (0 : ℝ) else 1)
  have hA : Var[fun z : Bool × Bool => if z.1 = z.2 then (0 : ℝ) else 1; fair.prod fair] =
      1 / 4 := by
    rw [variance_fair_prod]
    norm_num
  have hB : Var[fun x : Bool => ∫ y, (if x = y then (0 : ℝ) else 1) ∂fair; fair] = 0 := by
    simp only [integral_fair]
    rw [variance_fair]
    norm_num
  have hC : Var[fun y : Bool => ∫ x, (if x = y then (0 : ℝ) else 1) ∂fair; fair] = 0 := by
    simp only [integral_fair]
    rw [variance_fair]
    norm_num
  have v := all_pairs_variance (h := fun x y : Bool => if x = y then (0 : ℝ) else 1)
    hm hn fair fair hh
  have o := ((all_pairs_against_one_to_one (h := fun x y : Bool => if x = y then (0 : ℝ) else 1)
    fair fair hh).2.1 hn).1
  rw [hA, hB, hC] at v
  rw [hA] at o
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  constructor
  · rw [v.2]
    field_simp
    ring
  · rw [o]
    field_simp

/-- **At $t = 0$ the tail bound is $1$.** For probability measures $P$, $Q$, a measurable score
$h$ with values in $[a, b]$ and any $m$ and $n$, the bound for $\mathbb P(U - \theta \ge 0)$ is
$e^0 = 1$. -/
theorem zero_deviation {m n : ℕ} (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {h : α → β → ℝ} (hmeas : Measurable (fun z : α × β => h z.1 z.2))
    {a b : ℝ} (hab : ∀ x y, h x y ∈ Set.Icc a b) :
    ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)).real
        {z | 0 ≤ allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)} ≤
      Real.exp (-2 * min m n * (0 : ℝ) ^ 2 / (b - a) ^ 2) ∧
    Real.exp (-2 * min m n * (0 : ℝ) ^ 2 / (b - a) ^ 2) = 1 :=
  ⟨(all_pairs_tail (m := m) (n := n) P Q hmeas hab le_rfl).1, by simp⟩

/-- **A score of the first answer only gives Hoeffding's inequality for a mean of independent
bounded variables with one law.** For a probability measure $P$, a measurable function $f$
with values in $[a, b]$, $m \ge 1$ and $t \ge 0$, the mean of $f$ over $m$ independent answers
with the law $P$ is at least $t$ above $\mathbb E\, f(X)$ with probability at most
$e^{-2mt^2/(b - a)^2}$. -/
theorem first_answer_tail {m : ℕ} (hm : 1 ≤ m) (P : Measure α) [IsProbabilityMeasure P]
    {f : α → ℝ} (hf : Measurable f) {a b : ℝ} (hab : ∀ x, f x ∈ Set.Icc a b) {t : ℝ}
    (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => P).real {x | t ≤ (∑ i, f (x i)) / m - ∫ x, f x ∂P} ≤
      Real.exp (-2 * m * t ^ 2 / (b - a) ^ 2) := by
  have hmeas : Measurable (fun z : α × α => f z.1) := hf.comp measurable_fst
  have := (all_pairs_tail (m := m) (n := m) (h := fun x (_ : α) => f x) P P hmeas
    (fun x _ => hab x) ht).1
  rw [min_self] at this
  have hθ : ∫ w, f w.1 ∂(P.prod P) = ∫ x, f x ∂P := by
    rw [integral_prod _ (Integrable.of_bound hmeas.aestronglyMeasurable (|a| + |b|)
      (ae_of_all _ fun w => by
        have h1 := hab w.1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [h1.1, h1.2]))]
    simp only [integral_const, probReal_univ, one_smul]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hU : ∀ z : (Fin m → α) × (Fin m → α),
      allPairsMean (fun x (_ : α) => f x) z.1 z.2 = (∑ i, f (z.1 i)) / m := by
    intro z
    simp only [allPairsMean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]
    field_simp
  have hset : {z : (Fin m → α) × (Fin m → α) |
      t ≤ allPairsMean (fun x (_ : α) => f x) z.1 z.2 - ∫ w, f w.1 ∂(P.prod P)} =
      Prod.fst ⁻¹' {x | t ≤ (∑ i, f (x i)) / m - ∫ x, f x ∂P} := by
    ext z
    simp [hU z, hθ]
  have hs : MeasurableSet {x : Fin m → α | t ≤ (∑ i, f (x i)) / m - ∫ x, f x ∂P} :=
    measurableSet_le measurable_const
      (((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub
        measurable_const)
  rw [hset, (measurePreserving_fst (μ := Measure.pi fun _ : Fin m => P)
    (ν := Measure.pi fun _ : Fin m => P)).measureReal_preimage hs.nullMeasurableSet] at this
  exact this

end MathlibExtTest.Probability.Statistics.AllPairsComparison
