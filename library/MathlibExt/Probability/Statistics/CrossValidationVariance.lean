/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.EstimationRisk
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Independence.Basic

/-!
# No unbiased estimate of the variance of K-fold cross-validation

**Question.** Can one run of K-fold cross-validation tell how uncertain its own average is?

K-fold cross-validation splits $n \ge 1$ examples into $K$ folds, tests on each fold a model trained
on the other folds, and averages the $n$ test errors $e_1, \dots, e_n$ into their mean
$\bar e = (e_1 + \dots + e_n)/n$. The errors of one fold share a trained model and different folds
share most of their training data, so the errors are correlated. The mean of no errors is $0$
(the convention $x/0 = 0$).

* `variance_sampleMean_of_folds`: for real errors with finite second moments, the variance
  $\sigma^2$, the covariance $\omega$ between two errors of one fold and the covariance $\gamma$
  between errors of different folds, and $m$ errors in each of the $K$ folds, the mean has the
  variance $(\sigma^2 + (m - 1)\omega + (n - m)\gamma)/n$.
* `not_isUnbiased_variance`: for $n \ge 1$ and a nonempty family of laws of $(e_1, \dots, e_n)$
  with finite second moments, closed under a common shift $e \mapsto e + c\mathbf{1}$ and under
  adding an independent common noise $Z\mathbf{1}$ with positive variance, no function of the test
  errors, measurable and integrable under every law of the family, has the variance of their mean
  as its mean under every law.
* `randomEffectsLaw`, `memLp_randomEffectsLaw`, `covariance_randomEffectsLaw`,
  `not_isUnbiased_variance_randomEffects`: the Gaussian laws of $e_i = c + A + B_{k(i)} + C_i$,
  where $k(i)$ is the fold of the error $i$ and $A \sim N(0, v)$, $B_k \sim N(0, w)$ for each fold
  $k$ and $C_i \sim N(0, u)$ for each error $i$ are independent, have errors with finite second
  moments and the covariances of the first item with $\sigma^2 = v + w + u$, $\omega = v + w$ and
  $\gamma = v$; for $n \ge 1$, no function of the test errors, measurable and integrable under each
  of these laws, has the variance of their mean as its mean under all of them.

**Reading.** One run of cross-validation sees one draw of the test errors. Over the Gaussian
random-effects laws, with at least one error and any map of the errors to folds, no estimate
computed from that draw is right on average for the variance of the mean.

## References

* Y. Bengio and Y. Grandvalet, *No Unbiased Estimator of the Variance of K-Fold
  Cross-Validation*, Journal of Machine Learning Research 5 (2004).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.FiniteProbability
open MathlibExt.Probability.Statistics.EstimationRisk
open scoped ENNReal NNReal MeasureTheory

namespace MathlibExt.Probability.CrossValidationVariance

/-! ### The variance of the mean of the test errors -/

-- One row of the covariance matrix of the errors sums to `σ² + (m - 1) ω + (n - m) γ`.
private theorem row_sum {n K m : ℕ} (fold : Fin n → Fin K) (hfold : ∀ k, #{i | fold i = k} = m)
    (σ2 ω γ : ℝ) (i : Fin n) :
    ∑ j, (if i = j then σ2 else if fold i = fold j then ω else γ) =
      σ2 + (m - 1) * ω + (n - m) * γ := by
  have key : ∀ j, (if i = j then σ2 else if fold i = fold j then ω else γ) =
      (σ2 - ω) * (if i = j then 1 else 0) + (ω - γ) * (if fold i = fold j then 1 else 0) + γ := by
    intro j
    by_cases h : i = j
    · subst h
      simp
    · by_cases h' : fold i = fold j <;> simp [h, h']
  have hm : #{j | fold i = fold j} = m := by
    rw [← hfold (fold i)]
    congr 1
    ext j
    simp [eq_comm]
  simp_rw [key, sum_add_distrib, ← mul_sum, sum_ite_eq, sum_boole, hm]
  simp only [mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **For real test errors with finite second moments in K folds of m errors each, with the
variance σ² of an error, the covariance ω of two errors of one fold and the covariance γ of two
errors of different folds, the mean of the n errors has the variance (σ² + (m − 1)ω + (n − m)γ)/n,
and 0 when n = 0.** Let $\mu$ be a probability measure, $n, K, m$
natural numbers, $k$ a map from the $n$ errors to $K$ folds with $m$ errors in each fold, and
$e_1, \dots, e_n$ real random variables with finite second moments, with
$\operatorname{Cov}(e_i, e_i) = \sigma^2$, $\operatorname{Cov}(e_i, e_j) = \omega$ for $i \ne j$
in one fold and $\operatorname{Cov}(e_i, e_j) = \gamma$ for errors of different folds. Then the
mean $\bar e$ of the errors has the variance

$$\operatorname{Var}(\bar e) = \frac{\sigma^2 + (m - 1)\,\omega + (n - m)\,\gamma}{n},$$

both sides being $0$ when $n = 0$.

Source: Y. Bengio and Y. Grandvalet, *No Unbiased Estimator of the Variance of K-Fold
Cross-Validation*, Journal of Machine Learning Research 5 (2004), in substance. -/
theorem variance_sampleMean_of_folds {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n K m : ℕ} (e : Fin n → Ω → ℝ) (fold : Fin n → Fin K)
    (hfold : ∀ k, #{a | fold a = k} = m) (he : ∀ a, MemLp (e a) 2 μ) (σ2 ω γ : ℝ)
    (hcov : ∀ a b, cov[e a, e b; μ] = if a = b then σ2 else if fold a = fold b then ω else γ) :
    Var[fun x => sampleMean fun a => e a x; μ] =
      σ2 / n + (m - 1) * ω / n + (n - m) * γ / n := by
  have hmean : (fun x => sampleMean fun a => e a x) = fun x => (n : ℝ)⁻¹ * ∑ a, e a x := by
    funext x
    simp [sampleMean, MathlibExt.Probability.Causality.popMean, div_eq_inv_mul]
  rw [hmean, variance_const_mul, variance_fun_sum he]
  simp_rw [hcov, row_sum fold hfold σ2 ω γ]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp

/-! ### No unbiased estimate of the variance -/

-- The mean of the errors is measurable.
private theorem measurable_sampleMean (n : ℕ) :
    Measurable fun x : Fin n → ℝ => sampleMean x := by
  simp only [sampleMean, MathlibExt.Probability.Causality.popMean]
  fun_prop

-- Adding `c` to every error adds `c` to their mean.
private theorem sampleMean_add_const {n : ℕ} (hn : n ≠ 0) (x : Fin n → ℝ) (c : ℝ) :
    sampleMean (x + fun _ => c) = sampleMean x + c := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  simp only [sampleMean, MathlibExt.Probability.Causality.popMean, Pi.add_apply, sum_add_distrib,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

-- The mean of errors with finite second moments has a finite second moment.
private theorem memLp_sampleMean {n : ℕ} {P : Measure (Fin n → ℝ)}
    (hmom : ∀ i, MemLp (fun x => x i) 2 P) : MemLp (fun x : Fin n → ℝ => sampleMean x) 2 P := by
  have h : (fun x : Fin n → ℝ => sampleMean x) = fun x => (n : ℝ)⁻¹ * ∑ i, x i := by
    funext x
    simp [sampleMean, MathlibExt.Probability.Causality.popMean, div_eq_inv_mul]
  rw [h]
  exact (memLp_finsetSum _ fun i _ => hmom i).const_mul _

/-- **For n ≥ 1 and a nonempty family of laws of n test errors with finite second moments, closed
under a common shift and under adding an independent common noise with positive variance, no
function of the test errors, measurable and integrable under every law of the family, has the
variance of their mean as its mean under every law.** Let $n \ge 1$, let $(P_\theta)_\theta$ be a
nonempty family of probability measures on $\mathbb{R}^n$ under which every coordinate has a finite
second moment, and let $\nu$ be a probability measure on $\mathbb{R}$ with a finite second moment
and a positive variance. Assume that for every $\theta$ and every real $c$ some law of the family is
the law of $e + c\mathbf{1}$ for $e \sim P_\theta$, and that for every $\theta$ some law of the
family is the law of $e + Z\mathbf{1}$ for independent $e \sim P_\theta$ and $Z \sim \nu$. Then no
measurable $f : \mathbb{R}^n \to \mathbb{R}$ is an unbiased estimator of
$\theta \mapsto \operatorname{Var}_{P_\theta}(\bar e)$, where $\bar e$ is the mean of the
coordinates: integrable under every $P_\theta$ with
$\int f \, dP_\theta = \operatorname{Var}_{P_\theta}(\bar e)$ for every $\theta$.

The nonemptiness of the family is used to take one law of it: for the empty family every $f$ is
unbiased. The noise $Z$ need not be centred. For $n = 0$ the mean is $0$ and $f = 0$ is
unbiased.

Source: Y. Bengio and Y. Grandvalet, *No Unbiased Estimator of the Variance of K-Fold
Cross-Validation*, Journal of Machine Learning Research 5 (2004), in substance; the statement for
families closed under a common shift and a common noise is derived here. -/
theorem not_isUnbiased_variance {n : ℕ} (hn : n ≠ 0) {Θ : Type*} [Nonempty Θ]
    (P : Θ → ProbabilityMeasure (Fin n → ℝ))
    (hmom : ∀ θ a, MemLp (fun x => x a) 2 (P θ : Measure (Fin n → ℝ)))
    (hshift : ∀ θ (c : ℝ), ∃ θ', (P θ' : Measure (Fin n → ℝ)) =
      (P θ : Measure (Fin n → ℝ)).map (fun x => x + fun _ => c))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (hνpos : 0 < Var[id; ν])
    (hadd : ∀ θ, ∃ θ', (P θ' : Measure (Fin n → ℝ)) =
      ((P θ : Measure (Fin n → ℝ)).prod ν).map (fun p => p.1 + fun _ => p.2)) :
    ¬ ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧
      IsUnbiased f P fun θ => Var[fun x => sampleMean x; (P θ : Measure (Fin n → ℝ))] := by
  rintro ⟨f, hfm, hf⟩
  obtain ⟨θ₀⟩ := ‹Nonempty Θ›
  obtain ⟨θQ, hθQ⟩ := hadd θ₀
  set S : (Fin n → ℝ) → ℝ := fun x => sampleMean x with hS
  have hSm : Measurable S := measurable_sampleMean n
  have hSP : MemLp S 2 (P θ₀ : Measure (Fin n → ℝ)) := memLp_sampleMean (hmom θ₀)
  -- The variance of the mean does not change under a common shift.
  have hvar_shift : ∀ c : ℝ, Var[S; (P θ₀ : Measure (Fin n → ℝ)).map (fun x => x + fun _ => c)] =
      Var[S; (P θ₀ : Measure (Fin n → ℝ))] := by
    intro c
    rw [variance_map hSm.aemeasurable (by fun_prop)]
    have : S ∘ (fun x => x + fun _ => c) = fun x => S x + c :=
      funext fun x => sampleMean_add_const hn x c
    rw [this, variance_add_const hSm.aestronglyMeasurable]
  have hgm : Measurable fun p : (Fin n → ℝ) × ℝ => p.1 + fun _ => p.2 := by fun_prop
  -- Under the law with the common noise added, the mean of `f` is the variance under `P θ₀`.
  have h1 : ∫ x, f x ∂(P θQ : Measure (Fin n → ℝ)) = Var[S; (P θ₀ : Measure (Fin n → ℝ))] := by
    have hint : Integrable (fun p : (Fin n → ℝ) × ℝ => f (p.1 + fun _ => p.2))
        ((P θ₀ : Measure (Fin n → ℝ)).prod ν) := by
      have := (hf θQ).1
      rw [hθQ] at this
      exact (integrable_map_measure hfm.aestronglyMeasurable hgm.aemeasurable).1 this
    rw [hθQ, integral_map hgm.aemeasurable hfm.aestronglyMeasurable, integral_prod_symm _ hint]
    have hz : ∀ z : ℝ, ∫ x, f (x + fun _ => z) ∂(P θ₀ : Measure (Fin n → ℝ)) =
        Var[S; (P θ₀ : Measure (Fin n → ℝ))] := by
      intro z
      obtain ⟨θz, hθz⟩ := hshift θ₀ z
      have hfz : ∫ x, f x ∂(P θz : Measure (Fin n → ℝ)) = Var[S; (P θz : Measure (Fin n → ℝ))] :=
        (hf θz).2
      rw [hθz, integral_map (by fun_prop) hfm.aestronglyMeasurable, hvar_shift z] at hfz
      exact hfz
    simp_rw [hz]
    simp
  -- Under that law, the variance of the mean is that under `P θ₀` plus the variance of the noise.
  have h2 : Var[S; (P θQ : Measure (Fin n → ℝ))] =
      Var[S; (P θ₀ : Measure (Fin n → ℝ))] + Var[id; ν] := by
    rw [hθQ, variance_map hSm.aemeasurable hgm.aemeasurable, ← variance_add_prod hSP hν]
    congr 1
    funext p
    exact sampleMean_add_const hn p.1 p.2
  have h3 : ∫ x, f x ∂(P θQ : Measure (Fin n → ℝ)) = Var[S; (P θQ : Measure (Fin n → ℝ))] :=
    (hf θQ).2
  rw [h1, h2] at h3
  linarith

/-! ### The Gaussian random-effects laws -/

/-- **Gaussian random-effects law of the test errors.** For $n$ test errors in $K$ folds, with the
fold $k(i)$ of the error $i$, a real $c$ and variances $v, w, u \ge 0$: the law on
$\mathbb{R}^n$ of $e_i = c + A + B_{k(i)} + C_i$, where $A \sim N(0, v)$, $B_k \sim N(0, w)$ for
each fold $k$ and $C_i \sim N(0, u)$ for each error $i$ are independent. It is written as the
convolution of the laws of $(c + A)\mathbf{1}$, of $(B_{k(i)})_i$ and of $(C_i)_i$; a zero
variance gives a point mass.

Source: introduced here. -/
noncomputable def randomEffectsLaw {n K : ℕ} (fold : Fin n → Fin K) (c : ℝ) (v w u : ℝ≥0) :
    ProbabilityMeasure (Fin n → ℝ) :=
  ⟨(gaussianReal c v).map (Pi.constAddMonoidHom (Fin n) ℝ) ∗
    ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
      Measure.pi fun _ : Fin n => gaussianReal 0 u), by
    infer_instance⟩


-- The coordinates are measurable.
private theorem measurable_coord {n : ℕ} (i : Fin n) : Measurable fun x : Fin n → ℝ => x i :=
  measurable_pi_apply i

-- The constant vectors depend measurably on their value.
private theorem measurable_const_vec (n : ℕ) : Measurable (Pi.constAddMonoidHom (Fin n) ℝ) :=
  measurable_pi_iff.2 fun _ => measurable_id

-- The fold effects depend measurably on the effects of the folds.
private theorem measurable_fold {n K : ℕ} (fold : Fin n → Fin K) :
    Measurable fun (b : Fin K → ℝ) (i : Fin n) => b (fold i) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (fold i)

-- Convolution of laws can move its last factor to the second place.
private theorem conv_right_comm {n : ℕ} (X R W : Measure (Fin n → ℝ)) [SFinite R]
    [SFinite W] : (X ∗ R) ∗ W = (X ∗ W) ∗ R := by
  rw [Measure.conv_assoc, Measure.conv_comm R W, ← Measure.conv_assoc]

-- A coordinate with finite second moments under two laws has one under their convolution.
private theorem memLp_conv {n : ℕ} {P Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {i : Fin n} (hP : MemLp (fun x => x i) 2 P)
    (hQ : MemLp (fun x => x i) 2 Q) : MemLp (fun x => x i) 2 (P ∗ Q) := by
  rw [Measure.conv, memLp_map_measure_iff (measurable_coord i).aestronglyMeasurable
    (by fun_prop)]
  convert (hP.comp_fst Q).add (hQ.comp_snd P) using 1
  funext p
  simp

-- Under one factor of a product of laws, covariances are those of the factor.
private theorem covariance_comp_fst {n : ℕ} {P Q : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure Q] (i j : Fin n) :
    cov[fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i, fun p => p.1 j; P.prod Q] =
      cov[fun x => x i, fun x => x j; P] := by
  have h := covariance_map_fun (μ := P.prod Q) (Z := Prod.fst) (X := fun x : Fin n → ℝ => x i)
    (Y := fun x => x j) (measurable_coord i).aestronglyMeasurable
    (measurable_coord j).aestronglyMeasurable (by fun_prop)
  rw [(measurePreserving_fst (μ := P) (ν := Q)).map_eq] at h
  exact h.symm

-- Under the other factor of a product of laws, covariances are those of that factor.
private theorem covariance_comp_snd {n : ℕ} {P Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (i j : Fin n) :
    cov[fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i, fun p => p.2 j; P.prod Q] =
      cov[fun x => x i, fun x => x j; Q] := by
  have h := covariance_map_fun (μ := P.prod Q) (Z := Prod.snd) (X := fun x : Fin n → ℝ => x i)
    (Y := fun x => x j) (measurable_coord i).aestronglyMeasurable
    (measurable_coord j).aestronglyMeasurable (by fun_prop)
  rw [(measurePreserving_snd (μ := P) (ν := Q)).map_eq] at h
  exact h.symm

-- Covariances of coordinates add up under the convolution of two laws.
private theorem covariance_conv {n : ℕ} {P Q : Measure (Fin n → ℝ)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {i j : Fin n} (hPi : MemLp (fun x => x i) 2 P)
    (hPj : MemLp (fun x => x j) 2 P) (hQi : MemLp (fun x => x i) 2 Q)
    (hQj : MemLp (fun x => x j) 2 Q) :
    cov[fun x => x i, fun x => x j; P ∗ Q] =
      cov[fun x => x i, fun x => x j; P] + cov[fun x => x i, fun x => x j; Q] := by
  rw [Measure.conv, covariance_map_fun (measurable_coord i).aestronglyMeasurable
    (measurable_coord j).aestronglyMeasurable (by fun_prop)]
  have hi : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 + p.2) i) =
      (fun p => p.1 i) + (fun p => p.2 i) := by
    funext p
    simp
  have hj : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (p.1 + p.2) j) =
      (fun p => p.1 j) + (fun p => p.2 j) := by
    funext p
    simp
  rw [hi, hj, covariance_add_left (hPi.comp_fst Q) (hQi.comp_snd P)
      ((hPj.comp_fst Q).add (hQj.comp_snd P)),
    covariance_add_right (hPi.comp_fst Q) (hPj.comp_fst Q) (hQj.comp_snd P),
    covariance_add_right (hQi.comp_snd P) (hPj.comp_fst Q) (hQj.comp_snd P),
    covariance_fst_snd_prod hPi hQj,
    ProbabilityTheory.covariance_comm (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i),
    covariance_fst_snd_prod hPj hQi, covariance_comp_fst, covariance_comp_snd]
  ring

-- The common effect: under the law of `a 𝟙` with `a ∼ N(c, v)`, coordinates have covariance `v`.
private theorem covariance_common {n : ℕ} (c : ℝ) (v : ℝ≥0) (i j : Fin n) :
    cov[fun x => x i, fun x => x j;
      (gaussianReal c v).map (Pi.constAddMonoidHom (Fin n) ℝ)] = v := by
  rw [covariance_map_fun (measurable_coord i).aestronglyMeasurable
    (measurable_coord j).aestronglyMeasurable (measurable_const_vec n).aemeasurable]
  change cov[id, id; gaussianReal c v] = v
  rw [ProbabilityTheory.covariance_self aemeasurable_id, variance_id_gaussianReal]

-- Independent `N(0, w)` coordinates have covariance `w` with themselves and `0` with the others.
private theorem covariance_pi_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ℝ≥0)
    (k l : ι) :
    cov[fun b => b k, fun b => b l; Measure.pi fun _ : ι => gaussianReal 0 w] =
      if k = l then (w : ℝ) else 0 := by
  have hmem : ∀ k : ι, MemLp (fun b : ι → ℝ => b k) 2 (Measure.pi fun _ : ι => gaussianReal 0 w) :=
    fun k => (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ k)
  by_cases h : k = l
  · subst h
    simp only [↓reduceIte]
    rw [ProbabilityTheory.covariance_self (measurable_pi_apply k).aemeasurable]
    have h := (measurePreserving_eval (fun _ : ι => gaussianReal 0 w) k).variance_fun_comp
      (f := id) aemeasurable_id
    rw [variance_id_gaussianReal] at h
    exact h
  · simp only [h, ↓reduceIte]
    exact ((iIndepFun_pi (fun _ => aemeasurable_id)).indepFun h).covariance_eq_zero
      (hmem k) (hmem l)

-- The fold effects: coordinates in one fold have covariance `w`, in different folds `0`.
private theorem covariance_fold {n K : ℕ} (fold : Fin n → Fin K) (w : ℝ≥0) (i j : Fin n) :
    cov[fun x => x i, fun x => x j;
      (Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i))] =
      if fold i = fold j then (w : ℝ) else 0 := by
  rw [covariance_map_fun (measurable_coord i).aestronglyMeasurable
    (measurable_coord j).aestronglyMeasurable (measurable_fold fold).aemeasurable]
  exact covariance_pi_gaussian w (fold i) (fold j)

-- The three parts of a random-effects law give coordinates with finite second moments.
private theorem memLp_parts {n K : ℕ} (fold : Fin n → Fin K) (c : ℝ) (v w u : ℝ≥0) (i : Fin n) :
    MemLp (fun x => x i) 2 ((gaussianReal c v).map (Pi.constAddMonoidHom (Fin n) ℝ)) ∧
    MemLp (fun x => x i) 2
      ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i))) ∧
    MemLp (fun x => x i) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 u) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [memLp_map_measure_iff (measurable_coord i).aestronglyMeasurable
      (measurable_const_vec n).aemeasurable]
    exact memLp_id_gaussianReal 2
  · rw [memLp_map_measure_iff (measurable_coord i).aestronglyMeasurable
      (measurable_fold fold).aemeasurable]
    exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ (fold i))
  · exact (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ i)

/-- **For every map of the test errors to folds, every real c and all variances v, w, u ≥ 0, every
test error has a finite second moment under the Gaussian random-effects law.** Let
$n, K$ be natural numbers, $k$ a map from the $n$ errors to $K$ folds, $c$ a real and
$v, w, u \ge 0$. Under the law of $e_i = c + A + B_{k(i)} + C_i$ with independent $A \sim N(0, v)$,
$B_k \sim N(0, w)$ and $C_i \sim N(0, u)$, every error $e_i$ has a finite second moment.

Source: derived here. -/
theorem memLp_randomEffectsLaw {n K : ℕ} (fold : Fin n → Fin K) (c : ℝ) (v w u : ℝ≥0)
    (a : Fin n) : MemLp (fun x => x a) 2 (randomEffectsLaw fold c v w u : Measure (Fin n → ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := memLp_parts fold c v w u a
  exact memLp_conv h1 (memLp_conv h2 h3)

/-- **For every map of the test errors to folds, every real c and all variances v, w, u ≥ 0, the
errors of the Gaussian random-effects law have the variance v + w + u, the covariance v + w
within a fold and the covariance v across folds.** Let $n, K$ be natural numbers, $k$ a map
from the $n$ errors to $K$ folds, $c$ a real and $v, w, u \ge 0$. Under the law of
$e_i = c + A + B_{k(i)} + C_i$ with independent $A \sim N(0, v)$, $B_k \sim N(0, w)$ and
$C_i \sim N(0, u)$, the covariance of $e_i$ and $e_j$ is $v + w + u$ if $i = j$, $v + w$ if
$i \ne j$ are in one fold, and $v$ if they are in different folds.

Source: derived here. -/
theorem covariance_randomEffectsLaw {n K : ℕ} (fold : Fin n → Fin K) (c : ℝ) (v w u : ℝ≥0)
    (a b : Fin n) :
    cov[fun x => x a, fun x => x b; (randomEffectsLaw fold c v w u : Measure (Fin n → ℝ))] =
      if a = b then (v + w + u : ℝ) else if fold a = fold b then (v + w : ℝ) else v := by
  obtain ⟨hi1, hi2, hi3⟩ := memLp_parts fold c v w u a
  obtain ⟨hj1, hj2, hj3⟩ := memLp_parts fold c v w u b
  change cov[_, _; (gaussianReal c v).map (Pi.constAddMonoidHom (Fin n) ℝ) ∗
    ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
      Measure.pi fun _ : Fin n => gaussianReal 0 u)] = _
  rw [covariance_conv hi1 hj1 (memLp_conv hi2 hi3) (memLp_conv hj2 hj3),
    covariance_conv hi2 hj2 hi3 hj3, covariance_common, covariance_fold,
    covariance_pi_gaussian]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    ring
  · by_cases h' : fold a = fold b <;> simp [h, h']

-- Adding `a` to every error shifts the mean of a random-effects law by `a`.
private theorem map_add_const_randomEffectsLaw {n K : ℕ} (fold : Fin n → Fin K) (c a : ℝ)
    (v w u : ℝ≥0) :
    (randomEffectsLaw fold c v w u : Measure (Fin n → ℝ)).map (fun x => x + fun _ => a) =
      randomEffectsLaw fold (c + a) v w u := by
  change ((gaussianReal c v).map (Pi.constAddMonoidHom (Fin n) ℝ) ∗
    ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
      Measure.pi fun _ : Fin n => gaussianReal 0 u)).map (fun x => x + fun _ => a) =
    (gaussianReal (c + a) v).map (Pi.constAddMonoidHom (Fin n) ℝ) ∗
    ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
      Measure.pi fun _ : Fin n => gaussianReal 0 u)
  rw [← Measure.conv_dirac, conv_right_comm, Measure.conv_dirac,
    Measure.map_map (by fun_prop) (measurable_const_vec n), ← gaussianReal_map_add_const,
    Measure.map_map (measurable_const_vec n) (by fun_prop)]
  congr 2

-- Adding an independent common `N(0, 1)` noise raises the common variance by `1`.
private theorem prod_map_randomEffectsLaw {n K : ℕ} (fold : Fin n → Fin K) (c : ℝ)
    (v w u : ℝ≥0) :
    ((randomEffectsLaw fold c v w u : Measure (Fin n → ℝ)).prod (gaussianReal 0 1)).map
      (fun p => p.1 + fun _ => p.2) = randomEffectsLaw fold c (v + 1) w u := by
  set L := Pi.constAddMonoidHom (Fin n) ℝ with hL
  have hLm : Measurable L := measurable_const_vec n
  have hprod : ∀ (P : Measure (Fin n → ℝ)) [SFinite P],
      (P.prod (gaussianReal 0 1)).map (fun p => p.1 + fun _ => p.2) =
        P ∗ (gaussianReal 0 1).map L := by
    intro P _
    have h := Measure.map_prod_map P (gaussianReal 0 1) measurable_id hLm
    rw [Measure.map_id] at h
    rw [Measure.conv, h, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  change Measure.map (fun p : (Fin n → ℝ) × ℝ => p.1 + fun _ => p.2)
      (((gaussianReal c v).map L ∗
        ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
          Measure.pi fun _ : Fin n => gaussianReal 0 u)).prod (gaussianReal 0 1)) =
    (gaussianReal c (v + 1)).map L ∗
    ((Measure.pi fun _ : Fin K => gaussianReal 0 w).map (fun b i => b (fold i)) ∗
      Measure.pi fun _ : Fin n => gaussianReal 0 u)
  rw [hprod, conv_right_comm, ← Measure.map_conv_addMonoidHom L hLm,
    gaussianReal_conv_gaussianReal, add_zero]

/-- **For n ≥ 1 and every map of the n test errors to K folds, no function of the test errors,
measurable and integrable under every Gaussian random-effects law, has the variance of their mean
as its mean under every such law.** Let $n \ge 1$, $K$ a natural number and $k$ a map from the
errors to $K$ folds. For $c$ real and $v, w, u \ge 0$, let $P_{c,v,w,u}$ be the law of
$e_i = c + A + B_{k(i)} + C_i$ with independent $A \sim N(0, v)$, $B_k \sim N(0, w)$ and
$C_i \sim N(0, u)$. Then no measurable $f : \mathbb{R}^n \to \mathbb{R}$ is integrable under every
$P_{c,v,w,u}$ with $\int f \, dP_{c,v,w,u} = \operatorname{Var}_{P_{c,v,w,u}}(\bar e)$ for all
$c, v, w, u$, where $\bar e$ is the mean of the errors.

Source: Y. Bengio and Y. Grandvalet, *No Unbiased Estimator of the Variance of K-Fold
Cross-Validation*, Journal of Machine Learning Research 5 (2004), in substance; the proof by a
common Gaussian noise is derived here. -/
theorem not_isUnbiased_variance_randomEffects {n K : ℕ} (hn : n ≠ 0) (fold : Fin n → Fin K) :
    ¬ ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧
      IsUnbiased f (fun θ : ℝ × ℝ≥0 × ℝ≥0 × ℝ≥0 => randomEffectsLaw fold θ.1 θ.2.1 θ.2.2.1 θ.2.2.2)
        fun θ => Var[fun x => sampleMean x;
          (randomEffectsLaw fold θ.1 θ.2.1 θ.2.2.1 θ.2.2.2 : Measure (Fin n → ℝ))] :=
  not_isUnbiased_variance hn _ (fun θ a => memLp_randomEffectsLaw fold _ _ _ _ a)
    (fun θ c => ⟨(θ.1 + c, θ.2), (map_add_const_randomEffectsLaw fold _ c _ _ _).symm⟩)
    (gaussianReal 0 1) (memLp_id_gaussianReal 2)
    (by rw [variance_id_gaussianReal]; norm_num)
    (fun θ => ⟨(θ.1, θ.2.1 + 1, θ.2.2), (prod_map_randomEffectsLaw fold _ _ _ _).symm⟩)

end MathlibExt.Probability.CrossValidationVariance
