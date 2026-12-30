/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.UnbiasedMMD
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Comparing all pairs of answers of two models

Two models give $m$ and $n$ independent answers to the same prompt, and a judge compares every
answer of the first model with every answer of the second, $mn$ comparisons in all. How precise
is the resulting win rate, and is it better than comparing the answers one to one?

The answers $X_1, \dots, X_m$ of the first model have the law $P$, the answers
$Y_1, \dots, Y_n$ of the second model have the law $Q$, and all of them are independent. A
comparison of $x$ with $y$ gives the score $h(x, y)$, for instance $1$ for a win, $1/2$ for a
tie and $0$ for a loss. The win rate over all pairs is
$U = \frac{1}{mn} \sum_{i=1}^{m} \sum_{j=1}^{n} h(X_i, Y_j)$. For independent $X \sim P$ and
$Y \sim Q$ let $\theta = \mathbb E\, h(X, Y)$ and $\sigma^2 = \operatorname{Var} h(X, Y)$, and
let $\sigma_x^2$ and $\sigma_y^2$ be the variances of the projections
$x \mapsto \mathbb E\, h(x, Y)$ and $y \mapsto \mathbb E\, h(X, y)$.

* `allPairsMean`: the win rate $U$ over all pairs.
* `oneToOneMean`: the win rate $\frac1n \sum_{i=1}^{n} h(X_i, Y_i)$ of $n$ comparisons one
  to one.
* `all_pairs_variance`: $\mathbb E\, U = \theta$ and
  $\operatorname{Var} U = (\sigma^2 + (n - 1)\sigma_x^2 + (m - 1)\sigma_y^2)/(mn)$.
* `all_pairs_against_one_to_one`: $\sigma_x^2 + \sigma_y^2 \le \sigma^2$; for $m = n$ the
  variance of $U$ is at most the variance $\sigma^2/n$ of the comparisons one to one, and for
  all $m$ and $n$ it is at least $\sigma_x^2/m + \sigma_y^2/n$.
* `all_pairs_tail`: for scores in $[a, b]$, $U$ is at least $t \ge 0$ above or below $\theta$
  with probability at most $e^{-2 \min(m, n) t^2/(b - a)^2}$ each.

**Reading.** With as many answers of each model ($m = n$), comparing all pairs never gives a
larger variance than comparing the answers one to one. But however many comparisons are made,
the variance is at least $\sigma_x^2/m + \sigma_y^2/n$: when the projections are not
constant, the precision is limited by the number of answers, not by the number of comparisons.
For instance, if the score depends only on the answer of the first model, then
$\operatorname{Var} U = \sigma^2/m$, and more answers of the second model bring nothing.
Nothing is claimed for dependent answers, for several prompts, or for confidence intervals
with an estimated variance.

## References

* F. Bach, *Learning Theory from First Principles*, MIT Press (2024), Section 1.2.1, Proposition 1.2
  (stated for `Zᵢ ∈ [0, 1]`), the first bullet after Corollary 1.1 (the range `[a, b]`) and the
  proof of Corollary 1.1 (not read; unverified).
* W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963), Theorem 2 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.AllPairsComparison

open MeasureTheory ProbabilityTheory Finset

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **The win rate over all pairs of answers.** For answers $x_1, \dots, x_m$ of a first
model, answers $y_1, \dots, y_n$ of a second model and a real score $h(x, y)$ of the comparison
of $x$ with $y$, the win rate over all pairs is
$\frac{1}{mn} \sum_{i=1}^{m} \sum_{j=1}^{n} h(x_i, y_j)$; it is $0$ when $m = 0$ or $n = 0$.

Source: introduced here. -/
noncomputable def allPairsMean {m n : ℕ} (h : α → β → ℝ) (x : Fin m → α) (y : Fin n → β) : ℝ :=
  (∑ i, ∑ j, h (x i) (y j)) / (m * n)

/-- **The win rate of comparisons one to one.** For answers $x_1, \dots, x_n$ of a first
model, answers $y_1, \dots, y_n$ of a second model and a real score $h(x, y)$ of the comparison
of $x$ with $y$, the win rate of the $n$ comparisons of $x_i$ with $y_i$ is
$\frac1n \sum_{i=1}^{n} h(x_i, y_i)$; it is $0$ when $n = 0$.

Source: introduced here. -/
noncomputable def oneToOneMean {n : ℕ} (h : α → β → ℝ) (x : Fin n → α) (y : Fin n → β) : ℝ :=
  (∑ i, h (x i) (y i)) / n

-- Restricting an i.i.d. sample to the coordinates of an embedding gives an i.i.d. sample.
private theorem mp_coordinates {I J : Type*} [Fintype I] [Fintype J] (Q : Measure β)
    [IsProbabilityMeasure Q] (f : I ↪ J) :
    MeasurePreserving (fun y : J → β => y ∘ f)
      (Measure.pi fun _ => Q) (Measure.pi fun _ => Q) := by
  classical
  refine ⟨Measurable.of_eval (fun j => measurable_pi_apply (f j)), ?_⟩
  have hind : iIndepFun (fun j (y : J → β) => y j) (Measure.pi fun _ => Q) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hmap := (hind.precomp f.injective).map_fun_eq_pi_map
    (fun j => (measurable_pi_apply (f j)).aemeasurable)
  simpa only [Function.comp_def, (measurePreserving_eval (fun _ : J => Q) _).map_eq]
    using hmap

-- The integral of a square-integrable function of two variables in the second one is
-- square-integrable in the first one.
private theorem memLp_projection {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H : A × B → ℝ} (hH : MemLp H 2 (μ.prod ν)) :
    MemLp (fun a => ∫ b, H (a, b) ∂ν) 2 μ := by
  have h1 : MemLp (fun w : A × (B × B) => H (w.1, w.2.1)) 2 (μ.prod (ν.prod ν)) :=
    hH.comp_measurePreserving ((MeasurePreserving.id μ).prod measurePreserving_fst)
  have h2 : MemLp (fun w : A × (B × B) => H (w.1, w.2.2)) 2 (μ.prod (ν.prod ν)) :=
    hH.comp_measurePreserving ((MeasurePreserving.id μ).prod measurePreserving_snd)
  have hF : Integrable (fun w : A × (B × B) => H (w.1, w.2.1) * H (w.1, w.2.2))
      (μ.prod (ν.prod ν)) := h1.integrable_mul h2
  have hsq := hF.integral_prod_left
  have e : ∀ a, ∫ y : B × B, H (a, y.1) * H (a, y.2) ∂ν.prod ν =
      (∫ b, H (a, b) ∂ν) * ∫ b, H (a, b) ∂ν :=
    fun a => integral_prod_mul (fun b => H (a, b)) (fun b => H (a, b))
  simp only [e] at hsq
  rw [memLp_two_iff_integrable_sq hH.aestronglyMeasurable.integral_prod_right']
  simpa only [sq] using hsq

-- Two square-integrable variables `H(a, b)` and `H(a, b')` with `a`, `b`, `b'` independent
-- have the covariance of the variance in `a` of `∫ H(a, b) ∂ν`.
private theorem cov_shared {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] (μΩ : Measure Ω) (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Z : Ω → A × (B × B)}
    (hZ : MeasurePreserving Z μΩ (μ.prod (ν.prod ν))) {H : A × B → ℝ}
    (hH : MemLp H 2 (μ.prod ν)) :
    cov[fun ω => H ((Z ω).1, (Z ω).2.1), fun ω => H ((Z ω).1, (Z ω).2.2); μΩ] =
      Var[fun a => ∫ b, H (a, b) ∂ν; μ] := by
  have hf : MeasurePreserving (fun w : A × (B × B) => (w.1, w.2.1))
      (μ.prod (ν.prod ν)) (μ.prod ν) := (MeasurePreserving.id μ).prod measurePreserving_fst
  have hg : MeasurePreserving (fun w : A × (B × B) => (w.1, w.2.2))
      (μ.prod (ν.prod ν)) (μ.prod ν) := (MeasurePreserving.id μ).prod measurePreserving_snd
  have h1 : MemLp (fun w : A × (B × B) => H (w.1, w.2.1)) 2 (μ.prod (ν.prod ν)) :=
    hH.comp_measurePreserving hf
  have h2 : MemLp (fun w : A × (B × B) => H (w.1, w.2.2)) 2 (μ.prod (ν.prod ν)) :=
    hH.comp_measurePreserving hg
  have he := covariance_map_fun (hZ.map_eq.symm ▸ h1.aestronglyMeasurable)
    (hZ.map_eq.symm ▸ h2.aestronglyMeasurable) hZ.aemeasurable
  rw [hZ.map_eq] at he
  rw [← he, covariance_eq_sub h1 h2, variance_eq_sub (memLp_projection μ ν hH)]
  have hθ : ∫ w, H w ∂(μ.prod ν) = ∫ a, ∫ b, H (a, b) ∂ν ∂μ :=
    integral_prod H (hH.integrable (by norm_num))
  have hX : ∫ w, H (w.1, w.2.1) ∂(μ.prod (ν.prod ν)) = ∫ a, ∫ b, H (a, b) ∂ν ∂μ := by
    have := integral_map hf.aemeasurable (f := H) (hf.map_eq.symm ▸ hH.aestronglyMeasurable)
    rw [hf.map_eq] at this
    rw [← this, hθ]
  have hY : ∫ w, H (w.1, w.2.2) ∂(μ.prod (ν.prod ν)) = ∫ a, ∫ b, H (a, b) ∂ν ∂μ := by
    have := integral_map hg.aemeasurable (f := H) (hg.map_eq.symm ▸ hH.aestronglyMeasurable)
    rw [hg.map_eq] at this
    rw [← this, hθ]
  have hXY : ∫ w, ((fun w : A × (B × B) => H (w.1, w.2.1)) *
      fun w : A × (B × B) => H (w.1, w.2.2)) w ∂(μ.prod (ν.prod ν)) =
      ∫ a, (∫ b, H (a, b) ∂ν) * ∫ b, H (a, b) ∂ν ∂μ := by
    rw [integral_prod _ (h1.integrable_mul h2)]
    exact integral_congr_ae (ae_of_all _ fun a =>
      integral_prod_mul (fun b => H (a, b)) (fun b => H (a, b)))
  rw [hXY, hX, hY]
  simp only [Pi.pow_apply, pow_two]

-- The answers `x i` and `y j` of the two samples form a pair with law `P ⊗ Q`.
private theorem mp_one {m n : ℕ} (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (i : Fin m) (j : Fin n) :
    MeasurePreserving (fun z : (Fin m → α) × (Fin n → β) => (z.1 i, z.2 j))
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) (P.prod Q) :=
  (measurePreserving_eval (fun _ => P) i).prod (measurePreserving_eval (fun _ => Q) j)

-- Two pairs that share the answer of the first sample.
private theorem mp_shared_first {m n : ℕ} (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (i : Fin m) {j l : Fin n} (hjl : j ≠ l) :
    MeasurePreserving (fun z : (Fin m → α) × (Fin n → β) => (z.1 i, (z.2 j, z.2 l)))
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q))
      (P.prod (Q.prod Q)) :=
  (measurePreserving_eval (fun _ => P) i).prod (UnbiasedMMD.measurePreserving_pair_pi Q hjl)

-- Two pairs that share the answer of the second sample.
private theorem mp_shared_second {m n : ℕ} (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {i k : Fin m} (hik : i ≠ k) (j : Fin n) :
    MeasurePreserving (fun z : (Fin m → α) × (Fin n → β) => (z.2 j, (z.1 i, z.1 k)))
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q))
      (Q.prod (P.prod P)) :=
  Measure.measurePreserving_swap.comp
    ((UnbiasedMMD.measurePreserving_pair_pi P hik).prod (measurePreserving_eval (fun _ => Q) j))

-- Two pairs with no common answer.
private theorem mp_disjoint {m n : ℕ} (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {i k : Fin m} (hik : i ≠ k)
    {j l : Fin n} (hjl : j ≠ l) :
    MeasurePreserving (fun z : (Fin m → α) × (Fin n → β) => ((z.1 i, z.1 k), (z.2 j, z.2 l)))
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q))
      ((P.prod P).prod (Q.prod Q)) :=
  (UnbiasedMMD.measurePreserving_pair_pi P hik).prod
    (UnbiasedMMD.measurePreserving_pair_pi Q hjl)

-- The score of one pair has the mean of the score.
private theorem integral_one {m n : ℕ} (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : AEStronglyMeasurable (fun z : α × β => h z.1 z.2) (P.prod Q)) (i : Fin m) (j : Fin n) :
    ∫ z, h (z.1 i) (z.2 j) ∂((Measure.pi fun _ : Fin m => P).prod
      (Measure.pi fun _ : Fin n => Q)) = ∫ w, h w.1 w.2 ∂(P.prod Q) := by
  have hp := mp_one P Q i j
  rw [← hp.map_eq, integral_map hp.aemeasurable (hp.map_eq.symm ▸ hh)]

-- The covariances of the scores of two pairs.
private theorem cov_table {m n : ℕ} (P : Measure α) (Q : Measure β) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : MemLp (fun z : α × β => h z.1 z.2) 2 (P.prod Q)) (i k : Fin m) (j l : Fin n) :
    cov[fun z : (Fin m → α) × (Fin n → β) => h (z.1 i) (z.2 j), fun z => h (z.1 k) (z.2 l);
      (Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)] =
      if i = k then (if j = l then Var[fun z : α × β => h z.1 z.2; P.prod Q]
        else Var[fun x => ∫ y, h x y ∂Q; P])
      else (if j = l then Var[fun y => ∫ x, h x y ∂P; Q] else 0) := by
  have hX : ∀ i j, MemLp (fun z : (Fin m → α) × (Fin n → β) => h (z.1 i) (z.2 j)) 2
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) :=
    fun i j => hh.comp_measurePreserving (mp_one P Q i j)
  by_cases hik : i = k <;> by_cases hjl : j = l
  · subst hik hjl
    simp only [ite_true]
    rw [covariance_self (hX i j).aestronglyMeasurable.aemeasurable]
    have hp := mp_one P Q i j
    have := variance_map (X := fun z : α × β => h z.1 z.2)
      (by rw [hp.map_eq]; exact hh.aestronglyMeasurable.aemeasurable) hp.aemeasurable
    rw [hp.map_eq] at this
    exact this.symm
  · subst hik
    simp only [ite_true, hjl, ite_false]
    have := cov_shared _ P Q (mp_shared_first P Q i hjl) hh
    simpa only using this
  · subst hjl
    simp only [hik, ite_false, ite_true]
    have hh' : MemLp (fun w : β × α => h w.2 w.1) 2 (Q.prod P) :=
      hh.comp_measurePreserving Measure.measurePreserving_swap
    have := cov_shared _ Q P (mp_shared_second P Q hik j) hh'
    simpa only using this
  · simp only [hik, hjl, ite_false]
    rw [covariance_eq_sub (hX i j) (hX k l), integral_one P Q hh.aestronglyMeasurable,
      integral_one P Q hh.aestronglyMeasurable]
    have hp := mp_disjoint P Q hik hjl
    have h1 : MemLp (fun w : (α × α) × (β × β) => h w.1.1 w.2.1) 2
        ((P.prod P).prod (Q.prod Q)) :=
      hh.comp_measurePreserving (measurePreserving_fst.prod measurePreserving_fst)
    have h2 : MemLp (fun w : (α × α) × (β × β) => h w.1.2 w.2.2) 2
        ((P.prod P).prod (Q.prod Q)) :=
      hh.comp_measurePreserving (measurePreserving_snd.prod measurePreserving_snd)
    have hF : Integrable (fun w : (α × α) × (β × β) => h w.1.1 w.2.1 * h w.1.2 w.2.2)
        ((P.prod P).prod (Q.prod Q)) := h1.integrable_mul h2
    have hmul : ∫ z, ((fun z : (Fin m → α) × (Fin n → β) => h (z.1 i) (z.2 j)) *
        fun z : (Fin m → α) × (Fin n → β) => h (z.1 k) (z.2 l)) z
          ∂((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) =
        ∫ w, h w.1.1 w.2.1 * h w.1.2 w.2.2 ∂((P.prod P).prod (Q.prod Q)) := by
      rw [← hp.map_eq, integral_map hp.aemeasurable (hp.map_eq.symm ▸ hF.aestronglyMeasurable)]
      rfl
    have hθ : ∫ w, h w.1 w.2 ∂(P.prod Q) = ∫ a, ∫ b, h a b ∂Q ∂P :=
      integral_prod (fun w : α × β => h w.1 w.2) (hh.integrable (by norm_num))
    rw [hmul, integral_prod _ hF]
    have hin : ∀ x : α × α, ∫ y : β × β, h x.1 y.1 * h x.2 y.2 ∂(Q.prod Q) =
        (∫ b, h x.1 b ∂Q) * ∫ b, h x.2 b ∂Q :=
      fun x => integral_prod_mul (fun b => h x.1 b) (fun b => h x.2 b)
    simp only [hin]
    rw [integral_prod_mul (fun a => ∫ b, h a b ∂Q) (fun a => ∫ b, h a b ∂Q), hθ]
    ring

-- A double sum over two copies of the pairs of indices, sorted by the shared indices.
private theorem sum_table (m n : ℕ) (A B C : ℝ) :
    ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m, ∑ l : Fin n,
      (if i = k then (if j = l then A else B) else (if j = l then C else 0)) =
      m * n * (A + (n - 1) * B + (m - 1) * C) := by
  have e : ∀ (i k : Fin m) (j l : Fin n),
      (if i = k then (if j = l then A else B) else (if j = l then C else 0)) =
        B * (if i = k then 1 else 0) + C * (if j = l then 1 else 0) +
          (A - B - C) * ((if i = k then 1 else 0) * (if j = l then 1 else 0)) := by
    intro i k j l
    split_ifs <;> ring
  simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, sum_ite_eq, mem_univ, ite_true,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

-- The variance of a weighted sum of the scores of all pairs.
private theorem variance_weighted {m n : ℕ} (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : MemLp (fun z : α × β => h z.1 z.2) 2 (P.prod Q)) (c : Fin m → Fin n → ℝ) :
    Var[fun z : (Fin m → α) × (Fin n → β) => ∑ i, ∑ j, c i j * h (z.1 i) (z.2 j);
      (Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)] =
      ∑ i, ∑ j, ∑ k, ∑ l, c i j * c k l *
        (if i = k then (if j = l then Var[fun z : α × β => h z.1 z.2; P.prod Q]
          else Var[fun x => ∫ y, h x y ∂Q; P])
        else (if j = l then Var[fun y => ∫ x, h x y ∂P; Q] else 0)) := by
  have hX : ∀ p : Fin m × Fin n, MemLp (fun z : (Fin m → α) × (Fin n → β) =>
      c p.1 p.2 * h (z.1 p.1) (z.2 p.2)) 2
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) :=
    fun p => (hh.comp_measurePreserving (mp_one P Q p.1 p.2)).const_mul _
  have hfun : (fun z : (Fin m → α) × (Fin n → β) => ∑ i, ∑ j, c i j * h (z.1 i) (z.2 j)) =
      fun z => ∑ p : Fin m × Fin n, c p.1 p.2 * h (z.1 p.1) (z.2 p.2) := by
    funext z
    exact (Fintype.sum_prod_type (fun p : Fin m × Fin n =>
      c p.1 p.2 * h (z.1 p.1) (z.2 p.2))).symm
  rw [hfun, variance_fun_sum hX, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, cov_table P Q hh]
  ring

/-- **For independent samples of sizes $m, n \ge 1$ and a square-integrable score, the win rate
over all pairs has the mean $\theta$ and the variance
$(\sigma^2 + (n - 1)\sigma_x^2 + (m - 1)\sigma_y^2)/(mn)$.** Let $P$ and $Q$ be probability
measures, let $X_1, \dots, X_m$ have the law $P$ and $Y_1, \dots, Y_n$ the law $Q$, all of
them independent, and let $h$ be a real score with $\mathbb E\, h(X, Y)^2 < \infty$ for
independent $X \sim P$ and $Y \sim Q$. Let
$U = \frac{1}{mn} \sum_{i=1}^{m} \sum_{j=1}^{n} h(X_i, Y_j)$, $\theta = \mathbb E\, h(X, Y)$,
$\sigma^2 = \operatorname{Var} h(X, Y)$, $\sigma_x^2 = \operatorname{Var} g(X)$ with
$g(x) = \mathbb E\, h(x, Y)$, and $\sigma_y^2 = \operatorname{Var} k(Y)$ with
$k(y) = \mathbb E\, h(X, y)$. Then:
1. $\mathbb E\, U = \theta$;
2. $\operatorname{Var} U = (\sigma^2 + (n - 1)\sigma_x^2 + (m - 1)\sigma_y^2)/(mn)$.

Source: derived here. -/
theorem all_pairs_variance {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : MemLp (fun z : α × β => h z.1 z.2) 2 (P.prod Q)) :
    ∫ z, allPairsMean h z.1 z.2 ∂((Measure.pi fun _ : Fin m => P).prod
        (Measure.pi fun _ : Fin n => Q)) = ∫ z, h z.1 z.2 ∂(P.prod Q) ∧
    Var[fun z => allPairsMean h z.1 z.2; (Measure.pi fun _ : Fin m => P).prod
        (Measure.pi fun _ : Fin n => Q)] =
      (Var[fun z : α × β => h z.1 z.2; P.prod Q] +
        (n - 1) * Var[fun x => ∫ y, h x y ∂Q; P] +
        (m - 1) * Var[fun y => ∫ x, h x y ∂P; Q]) / (m * n) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hint : ∀ i j, Integrable (fun z : (Fin m → α) × (Fin n → β) => h (z.1 i) (z.2 j))
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) :=
    fun i j => (hh.comp_measurePreserving (mp_one P Q i j)).integrable (by norm_num)
  constructor
  · simp only [allPairsMean]
    rw [integral_div, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    simp only [integral_finsetSum _ fun j _ => hint _ j,
      integral_one P Q hh.aestronglyMeasurable, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · have hfun : (fun z : (Fin m → α) × (Fin n → β) => allPairsMean h z.1 z.2) =
        fun z => ∑ i, ∑ j, (1 / ((m : ℝ) * n)) * h (z.1 i) (z.2 j) := by
      funext z
      simp only [allPairsMean, ← mul_sum]
      ring
    rw [hfun, variance_weighted P Q hh]
    simp only [← mul_sum]
    rw [sum_table]
    field_simp

/-- **For independent samples and a square-integrable score, $\sigma_x^2 + \sigma_y^2 \le
\sigma^2$, so for equal sizes the win rate over all pairs has at most the variance $\sigma^2/n$
of comparisons one to one, and for all sizes at least the variance
$\sigma_x^2/m + \sigma_y^2/n$.** Let $P$ and $Q$ be probability measures and $h$ a real score
with $\mathbb E\, h(X, Y)^2 < \infty$ for independent $X \sim P$ and $Y \sim Q$. Let
$\sigma^2 = \operatorname{Var} h(X, Y)$, $\sigma_x^2 = \operatorname{Var} g(X)$ with
$g(x) = \mathbb E\, h(x, Y)$, and $\sigma_y^2 = \operatorname{Var} k(Y)$ with
$k(y) = \mathbb E\, h(X, y)$. For independent $X_1, \dots, X_m$ with the law $P$ and
$Y_1, \dots, Y_n$ with the law $Q$, let $U = \frac{1}{mn} \sum_{i=1}^{m} \sum_{j=1}^{n}
h(X_i, Y_j)$ be the win rate over all pairs. Then:
1. $\sigma_x^2 + \sigma_y^2 \le \sigma^2$;
2. for $m = n \ge 1$, the win rate $\frac1n \sum_{i=1}^{n} h(X_i, Y_i)$ of the comparisons one
   to one has the variance $\sigma^2/n$, and
   $\operatorname{Var} U = \sigma^2/n - (n - 1)(\sigma^2 - \sigma_x^2 - \sigma_y^2)/n^2$, which
   by item 1 is at most $\sigma^2/n$;
3. for $m, n \ge 1$,
   $\operatorname{Var} U = \sigma_x^2/m + \sigma_y^2/n + (\sigma^2 - \sigma_x^2 -
   \sigma_y^2)/(mn)$, which by item 1 is at least $\sigma_x^2/m + \sigma_y^2/n$.

Source: derived here. -/
theorem all_pairs_against_one_to_one (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hh : MemLp (fun z : α × β => h z.1 z.2) 2 (P.prod Q)) :
    Var[fun x => ∫ y, h x y ∂Q; P] + Var[fun y => ∫ x, h x y ∂P; Q] ≤
      Var[fun z : α × β => h z.1 z.2; P.prod Q] ∧
    (∀ {n : ℕ}, 1 ≤ n →
      Var[fun z => oneToOneMean h z.1 z.2; (Measure.pi fun _ : Fin n => P).prod
        (Measure.pi fun _ : Fin n => Q)] = Var[fun z : α × β => h z.1 z.2; P.prod Q] / n ∧
      Var[fun z => allPairsMean h z.1 z.2; (Measure.pi fun _ : Fin n => P).prod
        (Measure.pi fun _ : Fin n => Q)] =
        Var[fun z : α × β => h z.1 z.2; P.prod Q] / n -
          (n - 1) * (Var[fun z : α × β => h z.1 z.2; P.prod Q] -
            Var[fun x => ∫ y, h x y ∂Q; P] - Var[fun y => ∫ x, h x y ∂P; Q]) / n ^ 2) ∧
    ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
      Var[fun z => allPairsMean h z.1 z.2; (Measure.pi fun _ : Fin m => P).prod
        (Measure.pi fun _ : Fin n => Q)] =
        Var[fun x => ∫ y, h x y ∂Q; P] / m + Var[fun y => ∫ x, h x y ∂P; Q] / n +
          (Var[fun z : α × β => h z.1 z.2; P.prod Q] - Var[fun x => ∫ y, h x y ∂Q; P] -
            Var[fun y => ∫ x, h x y ∂P; Q]) / (m * n) := by
  set A := Var[fun z : α × β => h z.1 z.2; P.prod Q]
  set B := Var[fun x => ∫ y, h x y ∂Q; P]
  set C := Var[fun y => ∫ x, h x y ∂P; Q]
  refine ⟨?_, fun {n} hn => ⟨?_, ?_⟩, fun {m n} hm hn => ?_⟩
  · -- two answers of each sample and the signs of h11 - h12 - h21 + h22
    let s : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1
    have hv := variance_weighted (m := 2) (n := 2) P Q hh (fun i j => s i * s j)
    have hnn := variance_nonneg (fun z : (Fin 2 → α) × (Fin 2 → β) =>
      ∑ i, ∑ j, s i * s j * h (z.1 i) (z.2 j))
      ((Measure.pi fun _ : Fin 2 => P).prod (Measure.pi fun _ : Fin 2 => Q))
    rw [hv] at hnn
    simp only [Fin.sum_univ_two, s] at hnn
    norm_num at hnn
    linarith
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hX : ∀ i : Fin n, MemLp (fun z : (Fin n → α) × (Fin n → β) =>
        1 / (n : ℝ) * h (z.1 i) (z.2 i)) 2
        ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => Q)) :=
      fun i => (hh.comp_measurePreserving (mp_one P Q i i)).const_mul _
    have hfun : (fun z : (Fin n → α) × (Fin n → β) => oneToOneMean h z.1 z.2) =
        fun z => ∑ i, 1 / (n : ℝ) * h (z.1 i) (z.2 i) := by
      funext z
      simp only [oneToOneMean, ← mul_sum]
      ring
    have e : ∀ (X Y Z : ℝ) (i k : Fin n),
        (if i = k then (if i = k then X else Y) else (if i = k then Z else 0)) =
          if i = k then X else 0 := by
      intro X Y Z i k
      split_ifs <;> rfl
    rw [hfun, variance_fun_sum hX]
    simp only [covariance_const_mul_left, covariance_const_mul_right, cov_table P Q hh, e,
      mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    rfl
  · have := (all_pairs_variance (m := n) (n := n) hn hn P Q hh).2
    rw [this]
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring
  · have := (all_pairs_variance hm hn P Q hh).2
    rw [this]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring

-- The score of one pair is a measurable function of the two samples.
private theorem measurable_score {m n : ℕ} {h : α → β → ℝ}
    (hmeas : Measurable (fun z : α × β => h z.1 z.2)) (i : Fin m) (j : Fin n) :
    Measurable (fun z : (Fin m → α) × (Fin n → β) => h (z.1 i) (z.2 j)) :=
  show Measurable ((fun w : α × β => h w.1 w.2) ∘ fun z : (Fin m → α) × (Fin n → β) =>
      (z.1 i, z.2 j)) from
    hmeas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))

-- The exponential of a bounded measurable function is integrable.
private theorem integrable_exp_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {a b : ℝ}
    (hab : ∀ ω, f ω ∈ Set.Icc a b) (t θ : ℝ) :
    Integrable (fun ω => Real.exp (t * (f ω - θ))) μ := by
  refine Integrable.of_bound ((hf.sub measurable_const).const_mul t).exp.aestronglyMeasurable
    (Real.exp (|t| * (|a| + |b| + |θ|))) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have h1 := hab ω
  have h2 : |f ω| ≤ |a| + |b| := by
    rw [abs_le]
    constructor <;> cases abs_cases a <;> cases abs_cases b <;> linarith [h1.1, h1.2]
  have h3 : |f ω - θ| ≤ |f ω| + |θ| := abs_sub _ _
  calc t * (f ω - θ) ≤ |t * (f ω - θ)| := le_abs_self _
    _ = |t| * |f ω - θ| := abs_mul _ _
    _ ≤ |t| * (|a| + |b| + |θ|) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg t)

-- A mean of numbers in `[a, b]` is in `[a, b]`.
private theorem mean_mem_Icc {ι : Type*} [Fintype ι] (g : ι → ℝ) {a b : ℝ}
    (hg : ∀ i, g i ∈ Set.Icc a b) (hc : 0 < (Fintype.card ι : ℝ)) :
    (∑ i, g i) / Fintype.card ι ∈ Set.Icc a b := by
  have h1 : ∑ _i : ι, a ≤ ∑ i, g i := sum_le_sum fun i _ => (hg i).1
  have h2 : ∑ i, g i ≤ ∑ _i : ι, b := sum_le_sum fun i _ => (hg i).2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h1 h2
  constructor
  · rw [le_div_iff₀ hc]
    linarith
  · rw [div_le_iff₀ hc]
    linarith

-- The bound on the moment generating function, for `1 ≤ m ≤ n`.
private theorem mgf_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hmeas : Measurable (fun z : α × β => h z.1 z.2)) {a b : ℝ}
    (hab : ∀ x y, h x y ∈ Set.Icc a b) (t : ℝ) :
    ∫ z, Real.exp (t * (allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)))
        ∂((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) ≤
      Real.exp ((‖b - a‖₊ / 2) ^ 2 / m * t ^ 2 / 2) := by
  classical
  have : NeZero n := ⟨by omega⟩
  set S := (Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q) with hS
  set θ := ∫ w, h w.1 w.2 ∂(P.prod Q) with hθ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the shifts of the second sample
  let σ : Fin n → Fin m ↪ Fin n := fun s =>
    ⟨fun i => Fin.castLE hmn i + s, fun i i' hii' => Fin.castLE_injective hmn
      (add_right_cancel hii')⟩
  let V : Fin n → (Fin m → α) × (Fin n → β) → ℝ := fun s z =>
    (∑ i, h (z.1 i) (z.2 (σ s i))) / m
  have hU : ∀ z : (Fin m → α) × (Fin n → β), allPairsMean h z.1 z.2 = (∑ s, V s z) / n := by
    intro z
    have hsum : ∑ s, ∑ i, h (z.1 i) (z.2 (σ s i)) = ∑ i, ∑ j, h (z.1 i) (z.2 j) := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      exact Equiv.sum_comp (Equiv.addLeft (Fin.castLE hmn i)) (fun j => h (z.1 i) (z.2 j))
    simp only [V, allPairsMean, ← sum_div, hsum]
    field_simp
  -- the scores and their means are bounded and measurable
  have hVm : ∀ s, Measurable (V s) := fun s =>
    (Finset.measurable_sum _ fun i _ => measurable_score hmeas i (σ s i)).div_const _
  have hVb : ∀ s z, V s z ∈ Set.Icc a b := by
    intro s z
    have := mean_mem_Icc (fun i : Fin m => h (z.1 i) (z.2 (σ s i))) (fun i => hab _ _)
      (by simpa using hm')
    simpa [V] using this
  have hUm : Measurable (fun z : (Fin m → α) × (Fin n → β) => allPairsMean h z.1 z.2) :=
    ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      measurable_score hmeas i j).div_const _)
  have hUb : ∀ z : (Fin m → α) × (Fin n → β), allPairsMean h z.1 z.2 ∈ Set.Icc a b := by
    intro z
    rw [hU z]
    have := mean_mem_Icc (fun s : Fin n => V s z) (fun s => hVb s z) (by simpa using hn')
    simpa using this
  -- convexity of the exponential
  have hconv : ∀ z, Real.exp (t * (allPairsMean h z.1 z.2 - θ)) ≤
      ∑ s, (1 / (n : ℝ)) * Real.exp (t * (V s z - θ)) := by
    intro z
    have hw : ∑ _s : Fin n, (1 / (n : ℝ)) = 1 := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have := convexOn_exp.map_sum_le (t := univ) (w := fun _ => 1 / (n : ℝ))
      (p := fun s => t * (V s z - θ)) (fun s _ => by positivity) hw (fun s _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    convert this using 2
    rw [hU z, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  -- one shift: a mean of `m` independent pairs
  have hHoeff := hasSubgaussianMGF_of_mem_Icc (μ := P.prod Q) hmeas.aemeasurable
    (ae_of_all _ fun w => hab w.1 w.2)
  have hone : ∀ s, ∫ z, Real.exp (t * (V s z - θ)) ∂S ≤
      Real.exp ((‖b - a‖₊ / 2) ^ 2 / m * t ^ 2 / 2) := by
    intro s
    have hΦ : MeasurePreserving
        (fun z : (Fin m → α) × (Fin n → β) => fun i => (z.1 i, z.2 (σ s i))) S
        (Measure.pi fun _ : Fin m => P.prod Q) :=
      (MeasurePreserving.symm _ (measurePreserving_arrowProdEquivProdArrow α β (Fin m)
        (fun _ => P) (fun _ => Q))).comp
        ((MeasurePreserving.id _).prod (mp_coordinates Q (σ s)))
    let f : α × β → ℝ := fun w => Real.exp (t / m * (h w.1 w.2 - θ))
    have hprod : ∀ z, Real.exp (t * (V s z - θ)) =
        ∏ i, f ((fun i => (z.1 i, z.2 (σ s i))) i) := by
      intro z
      rw [← Real.exp_sum]
      congr 1
      simp only [V, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have hfm : Measurable f :=
      ((hmeas.sub measurable_const).const_mul _).exp
    have hgm : AEStronglyMeasurable (fun w : Fin m → α × β => ∏ i, f (w i))
        (Measure.pi fun _ : Fin m => P.prod Q) :=
      (Finset.measurable_prod _ fun i _ => hfm.comp (measurable_pi_apply i)).aestronglyMeasurable
    simp only [hprod]
    rw [← hΦ.map_eq] at hgm
    rw [← integral_map hΦ.aemeasurable hgm, hΦ.map_eq,
      integral_fintype_prod_eq_prod (fun _ => f), prod_const, card_univ, Fintype.card_fin]
    have hmgf : ∫ w, f w ∂(P.prod Q) ≤ Real.exp ((‖b - a‖₊ / 2) ^ 2 * (t / m) ^ 2 / 2) := by
      have := hHoeff.mgf_le (t / m)
      simpa [mgf, f, θ] using this
    calc (∫ w, f w ∂(P.prod Q)) ^ m
        ≤ Real.exp ((‖b - a‖₊ / 2) ^ 2 * (t / m) ^ 2 / 2) ^ m :=
          pow_le_pow_left₀ (integral_nonneg fun w => (Real.exp_pos _).le) hmgf m
      _ = Real.exp ((‖b - a‖₊ / 2) ^ 2 / m * t ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  -- average over the shifts
  have hint : ∀ s, Integrable (fun z => Real.exp (t * (V s z - θ))) S :=
    fun s => integrable_exp_bounded (hVm s) (hVb s) t θ
  calc ∫ z, Real.exp (t * (allPairsMean h z.1 z.2 - θ)) ∂S
      ≤ ∫ z, ∑ s, (1 / (n : ℝ)) * Real.exp (t * (V s z - θ)) ∂S :=
        integral_mono (integrable_exp_bounded hUm hUb t θ)
          (integrable_finsetSum _ fun s _ => (hint s).const_mul _) hconv
    _ = ∑ s, (1 / (n : ℝ)) * ∫ z, Real.exp (t * (V s z - θ)) ∂S := by
        rw [integral_finsetSum _ fun s _ => (hint s).const_mul _]
        simp only [integral_const_mul]
    _ ≤ ∑ _s : Fin n, (1 / (n : ℝ)) * Real.exp ((‖b - a‖₊ / 2) ^ 2 / m * t ^ 2 / 2) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hone s) (by positivity)
    _ = Real.exp ((‖b - a‖₊ / 2) ^ 2 / m * t ^ 2 / 2) := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

-- The mean over all pairs is measurable.
private theorem measurable_allPairsMean {m n : ℕ} {h : α → β → ℝ}
    (hmeas : Measurable (fun z : α × β => h z.1 z.2)) :
    Measurable (fun z : (Fin m → α) × (Fin n → β) => allPairsMean h z.1 z.2) :=
  (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    measurable_score hmeas i j).div_const _

-- The mean over all pairs of scores in `[a, b]` is in `[a, b]`.
omit [MeasurableSpace α] [MeasurableSpace β] in
private theorem allPairsMean_mem_Icc {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {h : α → β → ℝ}
    {a b : ℝ} (hab : ∀ x y, h x y ∈ Set.Icc a b) (x : Fin m → α) (y : Fin n → β) :
    allPairsMean h x y ∈ Set.Icc a b := by
  have hc : (0 : ℝ) < Fintype.card (Fin m × Fin n) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_pos (by exact_mod_cast hm) (by exact_mod_cast hn)
  have := mean_mem_Icc (fun p : Fin m × Fin n => h (x p.1) (y p.2)) (fun p => hab _ _) hc
  rw [Fintype.sum_prod_type] at this
  simpa [allPairsMean] using this

-- The two tails for `1 ≤ m ≤ n`.
private theorem tail_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hmeas : Measurable (fun z : α × β => h z.1 z.2)) {a b : ℝ}
    (hab : ∀ x y, h x y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)).real
        {z | t ≤ allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)} ≤
      Real.exp (-2 * m * t ^ 2 / (b - a) ^ 2) ∧
    ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)).real
        {z | allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q) ≤ -t} ≤
      Real.exp (-2 * m * t ^ 2 / (b - a) ^ 2) := by
  have hsub : HasSubgaussianMGF (fun z : (Fin m → α) × (Fin n → β) =>
      allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)) ((‖b - a‖₊ / 2) ^ 2 / m)
      ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)) := by
    refine ⟨fun s => ?_, fun s => ?_⟩
    · have := integrable_exp_bounded
        (μ := (Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q))
        (measurable_allPairsMean hmeas) (fun z => allPairsMean_mem_Icc hm (by omega) hab z.1 z.2)
        s (∫ w, h w.1 w.2 ∂(P.prod Q))
      exact this
    · have := mgf_le hm hmn P Q hmeas hab s
      simp only [mgf]
      convert this using 2
      push_cast
      ring
  have hexp : -t ^ 2 / (2 * (((‖b - a‖₊ / 2) ^ 2 / m : NNReal) : ℝ)) =
      -2 * m * t ^ 2 / (b - a) ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, div_pow, sq_abs,
      show (2 : ℝ) * ((b - a) ^ 2 / 2 ^ 2 / m) = (b - a) ^ 2 / (2 * m) by ring,
      div_div_eq_mul_div]
    ring
  constructor
  · have := hsub.measure_ge_le ht
    rwa [hexp] at this
  · have := hsub.neg.measure_ge_le ht
    rw [hexp] at this
    convert this using 2
    ext z
    simp only [Set.mem_ofPred_eq, Pi.neg_apply]
    constructor <;> intro hz <;> linarith

/-- **For independent samples and a measurable score with values in $[a, b]$, the win rate over
all pairs is at least $t \ge 0$ above or below its mean with probability at most
$e^{-2 \min(m, n) t^2/(b - a)^2}$ each.** Let $P$ and $Q$ be probability measures, let
$X_1, \dots, X_m$ have the law $P$ and $Y_1, \dots, Y_n$ the law $Q$, all of them independent,
and let $h$ be a real score that is measurable and takes its values in $[a, b]$. Let
$U = \frac{1}{mn} \sum_{i=1}^{m} \sum_{j=1}^{n} h(X_i, Y_j)$ and $\theta = \mathbb E\, h(X, Y)$
for independent $X \sim P$ and $Y \sim Q$, and let $t \ge 0$. Then:
1. $\mathbb P(U - \theta \ge t) \le e^{-2 \min(m, n) t^2/(b - a)^2}$;
2. $\mathbb P(U - \theta \le -t) \le e^{-2 \min(m, n) t^2/(b - a)^2}$.

For $a = b$ the exponent is read as $0$, and for $\min(m, n) = 0$ the bound is $1$.

Source: derived here, except that for a score that depends only on the answer of the first model and
$m \le n$, items 1 and 2 are Hoeffding's inequalities for the average of $m$ independent variables
$Z_i$ in $[a, b]$: for item 1, F. Bach, *Learning Theory from First Principles*, MIT Press (2024),
Section 1.2.1, Proposition 1.2 (stated for `Zᵢ ∈ [0, 1]`) and the first bullet after Corollary 1.1
(the range `[a, b]`) (not read; unverified); W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963),
Theorem 2 (not read; unverified); for item 2, W. Hoeffding, J. Amer. Statist. Assoc. 58 (1963),
Theorem 2, applied to `-Zᵢ` (not read; unverified); F. Bach, *Learning Theory from First
Principles*, MIT Press (2024), Section 1.2.1, proof of Corollary 1.1 (not read; unverified). -/
theorem all_pairs_tail {m n : ℕ} (P : Measure α) (Q : Measure β)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {h : α → β → ℝ}
    (hmeas : Measurable (fun z : α × β => h z.1 z.2)) {a b : ℝ}
    (hab : ∀ x y, h x y ∈ Set.Icc a b) {t : ℝ} (ht : 0 ≤ t) :
    ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)).real
        {z | t ≤ allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)} ≤
      Real.exp (-2 * min m n * t ^ 2 / (b - a) ^ 2) ∧
    ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q)).real
        {z | allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q) ≤ -t} ≤
      Real.exp (-2 * min m n * t ^ 2 / (b - a) ^ 2) := by
  rcases Nat.eq_zero_or_pos (min m n) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.exp_zero]
    exact ⟨measureReal_le_one, measureReal_le_one⟩
  have hm : 1 ≤ m := le_trans hpos (min_le_left m n)
  have hn : 1 ≤ n := le_trans hpos (min_le_right m n)
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn]
    exact tail_le hm hmn P Q hmeas hab ht
  · rw [min_eq_right hnm]
    have hmeas' : Measurable (fun w : β × α => h w.2 w.1) := hmeas.comp measurable_swap
    have hsw := tail_le (h := fun y x => h x y) hn hnm Q P hmeas' (fun y x => hab x y) ht
    have hθ : ∫ w, h w.2 w.1 ∂(Q.prod P) = ∫ w, h w.1 w.2 ∂(P.prod Q) :=
      integral_prod_swap (fun w : α × β => h w.1 w.2)
    have hU : ∀ z : (Fin m → α) × (Fin n → β),
        allPairsMean h z.1 z.2 = allPairsMean (fun y x => h x y) z.2 z.1 := by
      intro z
      simp only [allPairsMean]
      rw [sum_comm, mul_comm]
    have hmp : MeasurePreserving (Prod.swap : (Fin m → α) × (Fin n → β) → _)
        ((Measure.pi fun _ : Fin m => P).prod (Measure.pi fun _ : Fin n => Q))
        ((Measure.pi fun _ : Fin n => Q).prod (Measure.pi fun _ : Fin m => P)) :=
      Measure.measurePreserving_swap
    have hU' := measurable_allPairsMean (m := n) (n := m) (h := fun y x => h x y) hmeas'
    rw [hθ] at hsw
    constructor
    · have e : {z : (Fin m → α) × (Fin n → β) |
          t ≤ allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)} =
          Prod.swap ⁻¹' {w | t ≤ allPairsMean (fun y x => h x y) w.1 w.2 -
            ∫ w, h w.1 w.2 ∂(P.prod Q)} := by
        ext z
        simp [hU z]
      have hs : MeasurableSet {w : (Fin n → β) × (Fin m → α) |
          t ≤ allPairsMean (fun y x => h x y) w.1 w.2 - ∫ w, h w.1 w.2 ∂(P.prod Q)} :=
        measurableSet_le measurable_const (hU'.sub measurable_const)
      rw [e, hmp.measureReal_preimage hs.nullMeasurableSet]
      exact hsw.1
    · have e : {z : (Fin m → α) × (Fin n → β) |
          allPairsMean h z.1 z.2 - ∫ w, h w.1 w.2 ∂(P.prod Q) ≤ -t} =
          Prod.swap ⁻¹' {w | allPairsMean (fun y x => h x y) w.1 w.2 -
            ∫ w, h w.1 w.2 ∂(P.prod Q) ≤ -t} := by
        ext z
        simp [hU z]
      have hs : MeasurableSet {w : (Fin n → β) × (Fin m → α) |
          allPairsMean (fun y x => h x y) w.1 w.2 - ∫ w, h w.1 w.2 ∂(P.prod Q) ≤ -t} :=
        measurableSet_le (hU'.sub measurable_const) measurable_const
      rw [e, hmp.measureReal_preimage hs.nullMeasurableSet]
      exact hsw.2

end MathlibExt.Probability.Statistics.AllPairsComparison
