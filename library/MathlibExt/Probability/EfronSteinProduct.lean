/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Efron–Stein inequality on product probability spaces

Let `μ i` be probability measures on measurable spaces `Ω i`, `i : Fin n`, and let
`f : (∀ i, Ω i) → ℝ` be measurable and square-integrable for the product measure `Measure.pi μ`.
The Efron–Stein inequality bounds the variance of `f` by the sum over the coordinates of the
average variance of `f` in that coordinate, the other coordinates being fixed:
`Var f ≤ ∑ i, ∫ x, Var (fun y => f (Function.update x i y)) (μ i) ∂(Measure.pi μ)`
(`ProbabilityTheory.variance_le_sum_integral_variance_update`). The spaces and the measures may
differ from one coordinate to the next.

`MathlibExt.Probability.EfronStein` proves the case of a finite set of values with identically
distributed coordinates, in the equivalent form with resampled coordinates.

## Proof outline

For two factors, with `m` the mean of `F` on `α × β` and `m₁ a`, `m₂ b` its partial means,
`(F - m)² ≤ (F - m₁)² + (F - m₂)² + 2 (m₁ - m)(m₂ - m)` pointwise, the difference being the square
`(F - m₁ - m₂ + m)²`, and the cross term integrates to `0`. This gives
`Var F ≤ ∫ a, Var (F (a, ·)) + ∫ b, Var (F (·, b))`. The general case is by induction on the
number of coordinates, splitting off the first one with `MeasurableEquiv.piFinSuccAbove` and
applying the induction hypothesis to `F (a, ·)` for almost every `a`.

## References

* J. M. Steele, *An Efron–Stein Inequality for Nonsymmetric Statistics*, The Annals of
  Statistics, 1986 (not read; unverified), as background.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

-- Jensen's inequality for the square: `(∫ X)² ≤ ∫ X²` for a square-integrable `X`.
private theorem sq_integral_le {γ : Type*} [MeasurableSpace γ] {ρ : Measure γ}
    [IsProbabilityMeasure ρ] {X : γ → ℝ} (hX : MemLp X 2 ρ) :
    (∫ x, X x ∂ρ) ^ 2 ≤ ∫ x, X x ^ 2 ∂ρ := by
  have h := variance_nonneg X ρ
  rw [variance_eq_sub hX] at h
  simpa only [Pi.pow_apply] using sub_nonneg.1 h

section TwoFactors

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

-- The partial integral of a square-integrable function on a product is square-integrable.
private theorem memLp_integral_prod_right {F : α × β → ℝ} (hF : Measurable F)
    (hF2 : MemLp F 2 (μ.prod ν)) : MemLp (fun a => ∫ b, F (a, b) ∂ν) 2 μ := by
  have hsq := hF2.integrable_sq
  have hm := hF.stronglyMeasurable.integral_prod_right' (ν := ν)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
    (hsq.integral_prod_left.mono' (hm.measurable.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [hsq.prod_right_ae] with a ha
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_integral_le
    ((memLp_two_iff_integrable_sq (hF.comp measurable_prodMk_left).aestronglyMeasurable).2 ha)

-- Efron–Stein for two factors.
private theorem variance_le_integral_add_integral {F : α × β → ℝ} (hF : Measurable F)
    (hF2 : MemLp F 2 (μ.prod ν)) :
    variance F (μ.prod ν) ≤
      ∫ a, variance (fun b => F (a, b)) ν ∂μ + ∫ b, variance (fun a => F (a, b)) μ ∂ν := by
  set m := ∫ p, F p ∂(μ.prod ν) with hm
  set m₁ : α → ℝ := fun a => ∫ b, F (a, b) ∂ν with hm₁
  set m₂ : β → ℝ := fun b => ∫ a, F (a, b) ∂μ with hm₂
  have hF1 : Integrable F (μ.prod ν) := hF2.integrable one_le_two
  have hm₁2 : MemLp m₁ 2 μ := memLp_integral_prod_right hF hF2
  have hm₂2 : MemLp m₂ 2 ν :=
    memLp_integral_prod_right (hF.comp measurable_swap)
      (hF2.comp_measurePreserving Measure.measurePreserving_swap)
  have hP1 : MemLp (fun p : α × β => m₁ p.1) 2 (μ.prod ν) :=
    hm₁2.comp_measurePreserving measurePreserving_fst
  have hQ1 : MemLp (fun p : α × β => m₂ p.2) 2 (μ.prod ν) :=
    hm₂2.comp_measurePreserving measurePreserving_snd
  have h0 : Integrable (fun p => (F p - m) ^ 2) (μ.prod ν) :=
    (hF2.sub (memLp_const m)).integrable_sq
  have h1 : Integrable (fun p => (F p - m₁ p.1) ^ 2) (μ.prod ν) := (hF2.sub hP1).integrable_sq
  have h2 : Integrable (fun p => (F p - m₂ p.2) ^ 2) (μ.prod ν) := (hF2.sub hQ1).integrable_sq
  have h3 : Integrable (fun p : α × β => (m₁ p.1 - m) * (m₂ p.2 - m)) (μ.prod ν) :=
    (hP1.sub (memLp_const m)).integrable_mul (hQ1.sub (memLp_const m))
  -- the three variances as integrals over the product
  have hvar : variance F (μ.prod ν) = ∫ p, (F p - m) ^ 2 ∂(μ.prod ν) :=
    variance_eq_integral hF.aemeasurable
  have hfirst : ∫ p, (F p - m₁ p.1) ^ 2 ∂(μ.prod ν) = ∫ a, variance (fun b => F (a, b)) ν ∂μ := by
    rw [integral_prod _ h1]
    exact integral_congr_ae (ae_of_all _ fun a =>
      (variance_eq_integral (hF.comp measurable_prodMk_left).aemeasurable).symm)
  have hsecond : ∫ p, (F p - m₂ p.2) ^ 2 ∂(μ.prod ν) = ∫ b, variance (fun a => F (a, b)) μ ∂ν := by
    rw [integral_prod_symm _ h2]
    exact integral_congr_ae (ae_of_all _ fun b =>
      (variance_eq_integral (hF.comp measurable_prodMk_right).aemeasurable).symm)
  -- the cross term integrates to `0`
  have hcross : ∫ p : α × β, (m₁ p.1 - m) * (m₂ p.2 - m) ∂(μ.prod ν) = 0 := by
    have hmean : ∫ b, (m₂ b - m) ∂ν = 0 := by
      rw [integral_sub (hm₂2.integrable one_le_two) (integrable_const m), integral_const,
        probReal_univ, one_smul, hm₂, ← integral_prod_symm F hF1, sub_self]
    rw [integral_prod_mul (fun a => m₁ a - m) (fun b => m₂ b - m), hmean, mul_zero]
  have hpt : ∀ p : α × β, (F p - m) ^ 2 ≤
      (F p - m₁ p.1) ^ 2 + (F p - m₂ p.2) ^ 2 + 2 * ((m₁ p.1 - m) * (m₂ p.2 - m)) :=
    fun p => by nlinarith [sq_nonneg (F p - m₁ p.1 - m₂ p.2 + m)]
  rw [hvar, ← hfirst, ← hsecond]
  calc ∫ p, (F p - m) ^ 2 ∂(μ.prod ν)
      ≤ ∫ p, ((F p - m₁ p.1) ^ 2 + (F p - m₂ p.2) ^ 2 +
          2 * ((m₁ p.1 - m) * (m₂ p.2 - m))) ∂(μ.prod ν) :=
        integral_mono h0 ((h1.add h2).add (h3.const_mul 2)) hpt
    _ = _ := by
        rw [integral_add (f := fun p => (F p - m₁ p.1) ^ 2 + (F p - m₂ p.2) ^ 2)
          (g := fun p => 2 * ((m₁ p.1 - m) * (m₂ p.2 - m))) (h1.add h2) (h3.const_mul 2),
          integral_add h1 h2, integral_const_mul, hcross, mul_zero, add_zero]

end TwoFactors

section Pi

variable {n : ℕ} {Ω : Fin (n + 1) → Type*} [∀ i, MeasurableSpace (Ω i)]
  (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]

-- Resampling one coordinate of a product of probability measures keeps the product law.
private theorem measurePreserving_update (i : Fin (n + 1)) :
    MeasurePreserving (fun p : (∀ j, Ω j) × Ω i => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  set e := MeasurableEquiv.piFinSuccAbove Ω i
  have he := measurePreserving_piFinSuccAbove μ i
  have h1 := he.prod (MeasurePreserving.id (μ i))
  have h2 := (measurePreserving_snd (μ := μ i)
    (ν := Measure.pi fun j => μ (i.succAbove j))).prod (MeasurePreserving.id (μ i))
  have h3 := Measure.measurePreserving_swap (μ := Measure.pi fun j => μ (i.succAbove j)) (ν := μ i)
  convert he.symm.comp (h3.comp (h2.comp h1)) using 1
  funext p
  change _ = Fin.insertNth i p.2 (Fin.removeNth i p.1)
  rw [Fin.insertNth_removeNth]

-- The variance in one coordinate is integrable in the other coordinates.
private theorem integrable_variance_update {f : (∀ i, Ω i) → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 (Measure.pi μ)) (i : Fin (n + 1)) :
    Integrable (fun x => variance (fun y => f (Function.update x i y)) (μ i)) (Measure.pi μ) := by
  set G : (∀ j, Ω j) × Ω i → ℝ := fun p => f (Function.update p.1 i p.2) with hG
  have hGm : Measurable G := hf.comp measurable_update'
  have hG2 : Integrable (fun p => G p ^ 2) ((Measure.pi μ).prod (μ i)) :=
    ((measurePreserving_update μ i).integrable_comp
      (hf.pow_const 2).aestronglyMeasurable).2 hf2.integrable_sq
  have hV : (fun x => variance (fun y => f (Function.update x i y)) (μ i)) =
      fun x => ∫ y, (G (x, y) - ∫ z, G (x, z) ∂μ i) ^ 2 ∂μ i :=
    funext fun x => variance_eq_integral (hGm.comp measurable_prodMk_left).aemeasurable
  have hmeas : Measurable fun x => variance (fun y => f (Function.update x i y)) (μ i) := by
    rw [hV]
    exact ((hGm.sub (hGm.stronglyMeasurable.integral_prod_right'.measurable.comp
      measurable_fst)).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  refine hG2.integral_prod_left.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
  exact variance_le_expectation_sq (hGm.comp measurable_prodMk_left).aestronglyMeasurable

end Pi

-- The inequality, by induction on the number of coordinates.
private theorem variance_le_sum_aux : ∀ (n : ℕ) {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, Ω i) → ℝ),
    Measurable f → MemLp f 2 (Measure.pi μ) →
    variance f (Measure.pi μ) ≤
      ∑ i, ∫ x, variance (fun y => f (Function.update x i y)) (μ i) ∂(Measure.pi μ)
  | 0, Ω, _, μ, _, f, hf, _ => by
    have hconst : ∀ x, f x = f default := fun x => congrArg f (Subsingleton.elim x default)
    simp [variance_eq_integral hf.aemeasurable, hconst]
  | n + 1, Ω, _, μ, _, f, hf, hf2 => by
    have he := measurePreserving_piFinSuccAbove μ 0
    set e := MeasurableEquiv.piFinSuccAbove Ω 0 with he_def
    set ν := Measure.pi fun j => μ (Fin.succAbove 0 j)
    set F : Ω 0 × (∀ j, Ω (Fin.succAbove 0 j)) → ℝ := fun p => f (e.symm p) with hF
    have hsymm : ∀ a r, e.symm (a, r) = Fin.insertNth 0 a r := fun _ _ => rfl
    have hFm : Measurable F := hf.comp e.symm.measurable
    have hF2 : MemLp F 2 ((μ 0).prod ν) := hf2.comp_measurePreserving he.symm
    have hvar : variance f (Measure.pi μ) = variance F ((μ 0).prod ν) := by
      rw [← he.map_eq, variance_map hFm.aemeasurable e.measurable.aemeasurable]
      congr 1
      funext x
      exact congrArg f (e.symm_apply_apply x).symm
    -- the first coordinate
    have hfirst : ∫ r, variance (fun a => F (a, r)) (μ 0) ∂ν =
        ∫ x, variance (fun y => f (Function.update x 0 y)) (μ 0) ∂(Measure.pi μ) := by
      have hx : ∀ x, variance (fun y => f (Function.update x 0 y)) (μ 0) =
          (fun p : Ω 0 × (∀ j, Ω (Fin.succAbove 0 j)) => variance (fun a => F (a, p.2)) (μ 0))
            (e x) := by
        intro x
        change _ = variance (fun a => f (Fin.insertNth 0 a (Fin.removeNth 0 x))) (μ 0)
        simp_rw [Fin.insertNth_removeNth]
      calc ∫ r, variance (fun a => F (a, r)) (μ 0) ∂ν
          = ∫ p : Ω 0 × (∀ j, Ω (Fin.succAbove 0 j)), variance (fun a => F (a, p.2)) (μ 0)
              ∂((μ 0).prod ν) := by
            rw [integral_fun_snd (fun r => variance (fun a => F (a, r)) (μ 0)), probReal_univ,
              one_smul]
        _ = _ := (he.integral_comp' (fun p : Ω 0 × (∀ j, Ω (Fin.succAbove 0 j)) =>
              variance (fun a => F (a, p.2)) (μ 0))).symm
        _ = _ := integral_congr_ae (ae_of_all _ fun x => (hx x).symm)
    -- the other coordinates, by induction for almost every value of the first one
    set V : Fin n → Ω 0 × (∀ j, Ω (Fin.succAbove 0 j)) → ℝ := fun j p =>
      variance (fun y => F (p.1, Function.update p.2 j y)) (μ (Fin.succAbove 0 j)) with hV
    have hVe : ∀ j x, V j (e x) =
        variance (fun y => f (Function.update x (Fin.succAbove 0 j) y))
          (μ (Fin.succAbove 0 j)) := by
      intro j x
      change variance (fun y => f (Fin.insertNth 0 (x 0) (Function.update (Fin.removeNth 0 x) j y)))
        _ = _
      simp_rw [Fin.insertNth_update, Fin.insertNth_removeNth, Function.update_eq_self]
    have hVint : ∀ j, Integrable (V j) ((μ 0).prod ν) := fun j =>
      (he.integrable_comp_emb e.measurableEmbedding).1 (by
        convert integrable_variance_update μ hf hf2 (Fin.succAbove 0 j) using 1
        exact funext (hVe j))
    have hVpi : ∀ j, ∫ p, V j p ∂((μ 0).prod ν) =
        ∫ x, variance (fun y => f (Function.update x (Fin.succAbove 0 j) y))
          (μ (Fin.succAbove 0 j)) ∂(Measure.pi μ) := fun j => by
      rw [← he.integral_comp' (V j)]
      exact integral_congr_ae (ae_of_all _ (hVe j))
    have hslice : ∀ᵐ a ∂(μ 0), MemLp (fun r => F (a, r)) 2 ν := by
      filter_upwards [hF2.integrable_sq.prod_right_ae] with a ha
      exact (memLp_two_iff_integrable_sq
        (hFm.comp measurable_prodMk_left).aestronglyMeasurable).2 ha
    have hrest : ∫ a, variance (fun r => F (a, r)) ν ∂(μ 0) ≤ ∑ j, ∫ p, V j p ∂((μ 0).prod ν) := by
      rw [Finset.sum_congr rfl fun j _ => integral_prod _ (hVint j),
        ← integral_finsetSum _ fun j _ => (hVint j).integral_prod_left]
      refine integral_mono_of_nonneg (ae_of_all _ fun a => variance_nonneg _ _)
        (integrable_finsetSum _ fun j _ => (hVint j).integral_prod_left) ?_
      filter_upwards [hslice] with a ha
      exact variance_le_sum_aux n (fun j => μ (Fin.succAbove 0 j)) (fun r => F (a, r))
        (hFm.comp measurable_prodMk_left) ha
    have htwo := variance_le_integral_add_integral hFm hF2
    rw [hvar, Fin.sum_univ_succAbove
      (fun i => ∫ x, variance (fun y => f (Function.update x i y)) (μ i) ∂(Measure.pi μ)) 0,
      ← hfirst, ← Finset.sum_congr rfl fun j _ => hVpi j]
    linarith

/-- **Efron–Stein inequality.** Let $\mu_0, \dots, \mu_{n-1}$ be probability measures on measurable
spaces $\Omega_0, \dots, \Omega_{n-1}$ and $\mu$ their product measure on $\prod_{i<n} \Omega_i$,
and let $f : \prod_{i<n} \Omega_i \to \mathbb{R}$ be measurable with $\int f^2 \, d\mu < \infty$.
For a point $x$ and a coordinate $i$, let $x^{(i \to y)}$ be $x$ with its $i$-th coordinate replaced
by $y \in \Omega_i$, and let $\operatorname{Var}_i f(x)$ be the variance of
$y \mapsto f(x^{(i \to y)})$ under $\mu_i$. Then
$$\operatorname{Var}_\mu f \le \sum_{i<n} \int \operatorname{Var}_i f \, d\mu.$$

Source: derived here, except that for a finite set of values and identically distributed
coordinates the inequality is equivalent to that of B. Efron and C. Stein, "The Jackknife Estimate
of Variance", Annals of Statistics 9 (1981), DOI 10.1214/aos/1176345462 (not read; unverified).
Background for the general case: J. M. Steele, *An Efron–Stein Inequality for Nonsymmetric
Statistics*, The Annals of Statistics, 1986 (not read; unverified). -/
theorem variance_le_sum_integral_variance_update {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, Ω i) → ℝ} (hf : Measurable f) (hf2 : MemLp f 2 (Measure.pi μ)) :
    variance f (Measure.pi μ) ≤
      ∑ i, ∫ x, variance (fun y => f (Function.update x i y)) (μ i) ∂(Measure.pi μ) :=
  variance_le_sum_aux n μ f hf hf2

end ProbabilityTheory
