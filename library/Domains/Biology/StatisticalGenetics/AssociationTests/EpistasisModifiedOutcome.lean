/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Causality.Standardization
public import MathlibExt.Analysis.SpecialFunctions.Softplus

/-!
# Modified outcomes and outcome-weighted learning for epistasis

A genotype `X` with values in a finite set `𝒳` (the genotypes `{0, 1, 2}ᵖ` of `p` SNPs in the
source), a target SNP `A` binarized to the values `±1` and a real phenotype `Y` are functions on a
measure space `(Ω, P)`, a probability space in the main theorem. Conditional means are integrals
against the conditional measure `P[|S]` (`ProbabilityTheory.cond`), which is zero on a null event
`S`; the propensity score is `MathlibExt.Probability.Causality.propensity`.

## Main definitions

* `baselineMean`, `targetEffect`: `μ(x)` and `δ(x)`, half the sum and half the difference of the
  conditional means `E(Y | A = +1, X = x)` and `E(Y | A = -1, X = x)`.
* `modifiedOutcome`: `Ỹ = Y (Ã / e(X) - (1 - Ã) / (1 - e(X)))`, with `Ã = (A + 1) / 2` and
  `e(x) = P(A = 1 | X = x)` the propensity score.
* `outcomeWeightedRisk`: the outcome-weighted learning objective
  `R(d) = E[Y / P(A | X) φ(A d(X))]` of a function `d : 𝒳 → ℝ`, for the logistic loss
  `φ(u) = log (1 + e^{-u}) = softplus (-u)`.

## Main results

* `modifiedOutcome_and_outcomeWeightedLearning`: for a probability measure `P`, a measurable `A`
  with values `±1`, a measurable `X` with values in a finite set with measurable singletons and an
  integrable `Y`, `E(Y | A = a, X = x) = μ(x) + a δ(x)`; the constant `δ₀` of a decomposition
  `δ(X) = δ₀ + δ₁(X)` with `E δ₁(X) = 0` is `E δ(X)`; the modified outcome identity
  `δ(x) = E(Ỹ | X = x) / 2` at every genotype; and every minimizer `d*` of `R` satisfies
  `d*(x) = log (E(Y | A = +1, X = x) / E(Y | A = -1, X = x))`, with the sign of `δ(x)`, at every
  genotype where both conditional means are positive.
* `outcomeWeightedRisk_eq_sum`: for a finite measure `P`, a measurable `A` with values `±1`, a
  measurable `X` with values in a finite set with measurable singletons and an integrable `Y`,
  `R(d)` splits over the genotypes as
  `∑ x, P(X = x) (E(Y | A = +1, X = x) φ(d x) + E(Y | A = -1, X = x) φ(-d x))`.
* `outcomeWeightedRisk_log_div_le`: under the hypotheses of `outcomeWeightedRisk_eq_sum`, if both
  conditional means are positive at every genotype of positive probability, the log ratio `d*`
  minimizes `R`.

## Implementation notes

The modified outcome identity holds at every genotype, with no overlap condition `0 < e < 1`: at a
genotype where `e(x) = 0` or `e(x) = 1` one of the two conditional means is taken on a null event
and is zero, and so is the corresponding inverse-probability-weighted term (with `t / 0 = 0`).
The minimizer statement needs both conditional means positive at the genotype: where both vanish,
the objective does not depend on `d(x)`. The source assumes `Y ≥ 0`, which the statements here do
not need. The minimization of `a φ(u) + b φ(-u)` is
`Real.mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div`.

## References

* [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis detection
  in genome-wide association studies* (Eqs. (1)–(6), Lemma 1 and the paragraph after
  it)][slim2020epistasis]
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.EpistasisModifiedOutcome

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Causality Real

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω]

/-- **Baseline phenotype mean at a genotype.** For a measure $P$ on $\Omega$, real functions $A$
and $Y$ on $\Omega$, a function $X$ from $\Omega$ to a set $\mathcal X$, and $x \in \mathcal X$,

$$\mu(x) = \tfrac12\big[\mathbb E(Y \mid A = +1, X = x) + \mathbb E(Y \mid A = -1, X = x)\big],$$

where $\mathbb E(Y \mid A = a, X = x) = \int Y \, dP(\cdot \mid S)$ for the event
$S = \{A = a\} \cap \{X = x\}$ is the integral of $Y$ against the conditional measure
$P(\cdot \mid S) = P(S)^{-1} P(\cdot \cap S)$: a probability measure when $0 < P(S) < \infty$,
and the zero measure otherwise. The integral is $0$ when $Y$ is not integrable for that measure.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Eq. (2))][slim2020epistasis], where it is defined
for a probability law $P$, a target SNP $A$ with values $\pm 1$ and genotypes in
$\{0, 1, 2\}^p$. -/
noncomputable def baselineMean (P : Measure Ω) (A : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (x : 𝒳) :
    ℝ :=
  ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) + ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) / 2

/-- **Effect of the target SNP at a genotype.** For a measure $P$ on $\Omega$, real functions $A$
and $Y$ on $\Omega$, a function $X$ from $\Omega$ to a set $\mathcal X$, and $x \in \mathcal X$,

$$\delta(x) = \tfrac12\big[\mathbb E(Y \mid A = +1, X = x) - \mathbb E(Y \mid A = -1, X = x)\big],$$

where $\mathbb E(Y \mid A = a, X = x) = \int Y \, dP(\cdot \mid S)$ for the event
$S = \{A = a\} \cap \{X = x\}$ is the integral of $Y$ against the conditional measure
$P(\cdot \mid S) = P(S)^{-1} P(\cdot \cap S)$: a probability measure when $0 < P(S) < \infty$,
and the zero measure otherwise. The integral is $0$ when $Y$ is not integrable for that measure.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Eq. (2))][slim2020epistasis], where it is defined
for a probability law $P$, a target SNP $A$ with values $\pm 1$ and genotypes in
$\{0, 1, 2\}^p$. -/
noncomputable def targetEffect (P : Measure Ω) (A : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ) (x : 𝒳) :
    ℝ :=
  ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) - ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) / 2

/-- **Modified outcome.** For a measure $P$ on $\Omega$, real functions $A$ and $Y$ on $\Omega$, a
function $X$ from $\Omega$ to a set $\mathcal X$, and $\omega \in \Omega$,

$$\tilde Y(\omega) = Y(\omega)\Big(\frac{\tilde A(\omega)}{e(X(\omega))} -
  \frac{1 - \tilde A(\omega)}{1 - e(X(\omega))}\Big), \qquad \tilde A = \frac{A + 1}{2},$$

where $e(x) = P(\{A = 1\} \cap \{X = x\}) / P(\{X = x\})$ is the propensity score of the event
$\{A = 1\}$ given $X = x$, with masses read as real numbers (an infinite mass reads as $0$), and
$t / 0 = 0$ throughout.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Eq. (4))][slim2020epistasis], where it is defined
for a probability law $P$, a target SNP $A$ with values $\pm 1$ and genotypes in
$\{0, 1, 2\}^p$. -/
noncomputable def modifiedOutcome (P : Measure Ω) (A : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (ω : Ω) : ℝ :=
  Y ω * ((A ω + 1) / 2 / propensity P (A ⁻¹' {1}) X (X ω) -
    (1 - (A ω + 1) / 2) / (1 - propensity P (A ⁻¹' {1}) X (X ω)))

/-- **Outcome-weighted learning objective.** For a measure $P$ on $\Omega$, real functions $A$ and
$Y$ on $\Omega$, a function $X$ from $\Omega$ to a set $\mathcal X$, and a function
$d : \mathcal X \to \mathbb R$,

$$R(d) = \int \frac{Y}{P(A \mid X)}\, \varphi\big(A\, d(X)\big)\, dP,
  \qquad \varphi(u) = \log(1 + e^{-u}),$$

the integral of the logistic loss $\varphi(A\,d(X))$ of the score $d(X)$ for the label $A$,
weighted by $W = Y / P(A \mid X)$. Here $P(A \mid X)$ at $\omega$ is
$P(\{A = a\} \cap \{X = x\}) / P(\{X = x\})$ for the values $a = A(\omega)$ and $x = X(\omega)$,
with masses read as real numbers (an infinite mass reads as $0$), $t / 0 = 0$, and the integral is
$0$ when the integrand is not integrable.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Eqs. (5) and (6))][slim2020epistasis], where it is
defined for a probability law $P$, a target SNP $A$ with values $\pm 1$, a phenotype $Y \ge 0$ and
genotypes in $\{0, 1, 2\}^p$. -/
noncomputable def outcomeWeightedRisk (P : Measure Ω) (A : Ω → ℝ) (X : Ω → 𝒳) (Y : Ω → ℝ)
    (d : 𝒳 → ℝ) : ℝ :=
  ∫ ω, Y ω / propensity P (A ⁻¹' {A ω}) X (X ω) * softplus (-(A ω * d (X ω))) ∂P

variable {P : Measure Ω}

/-- On a cell `S ∩ {X = x}`, the set integral of `Y / e_S(x) * c`, where `e_S` is the propensity
of `S`, is `c P(X = x) E(Y | S ∩ {X = x})`; both sides vanish when `e_S(x) = 0`. -/
private lemma setIntegral_div_propensity_mul [IsFiniteMeasure P] (S : Set Ω) (X : Ω → 𝒳)
    (Y : Ω → ℝ) (x : 𝒳) (c : ℝ) :
    ∫ ω in S ∩ X ⁻¹' {x}, Y ω / propensity P S X x * c ∂P =
      c * P.real (X ⁻¹' {x}) * ∫ ω, Y ω ∂P[|S ∩ X ⁻¹' {x}] := by
  have hY : ∫ ω in S ∩ X ⁻¹' {x}, Y ω / propensity P S X x * c ∂P =
      c / propensity P S X x * ∫ ω in S ∩ X ⁻¹' {x}, Y ω ∂P := by
    rw [← integral_const_mul]
    congr 1
    ext ω
    ring
  rw [hY, integral_cond_eq_inv_mul, measureReal_inter_preimage_eq_propensity_mul x]
  by_cases he : propensity P S X x = 0
  · have h0 : P (S ∩ X ⁻¹' {x}) = 0 := by
      have h : P.real (S ∩ X ⁻¹' {x}) = 0 := by
        rw [measureReal_inter_preimage_eq_propensity_mul x, he, zero_mul]
      exact (measureReal_eq_zero_iff).1 h
    rw [Measure.restrict_eq_zero.2 h0]
    simp
  · have hx : P.real (X ⁻¹' {x}) ≠ 0 := fun hx => he (by simp [propensity, hx])
    field_simp

variable {A : Ω → ℝ} {X : Ω → 𝒳}

omit [MeasurableSpace Ω] in
/-- For `A` with values `±1`, the event `{X = x}` is the union of the cells `{A = 1, X = x}` and
`{A = -1, X = x}`. -/
private lemma preimage_eq_union (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1) (x : 𝒳) :
    X ⁻¹' {x} = (A ⁻¹' {1} ∩ X ⁻¹' {x}) ∪ (A ⁻¹' {-1} ∩ X ⁻¹' {x}) := by
  ext ω
  rcases hA₁ ω with h | h <;> simp [h]

omit [MeasurableSpace Ω] in
/-- The cells `{A = 1, X = x}` and `{A = -1, X = x}` are disjoint. -/
private lemma disjoint_cells (x : 𝒳) :
    Disjoint (A ⁻¹' {1} ∩ X ⁻¹' {x}) (A ⁻¹' {-1} ∩ X ⁻¹' {x}) := by
  refine Set.disjoint_left.2 fun ω h1 h2 => ?_
  have h : (1 : ℝ) = -1 := (h1.1 : A ω = 1).symm.trans h2.1
  norm_num at h

/-- A set integral over `{X = x}` splits over the cells `{A = 1, X = x}` and `{A = -1, X = x}`. -/
private lemma setIntegral_preimage_eq_add [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    (hA : Measurable A) (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1) (hX : Measurable X) {f : Ω → ℝ}
    (x : 𝒳) (h₁ : IntegrableOn f (A ⁻¹' {1} ∩ X ⁻¹' {x}) P)
    (h₂ : IntegrableOn f (A ⁻¹' {-1} ∩ X ⁻¹' {x}) P) :
    ∫ ω in X ⁻¹' {x}, f ω ∂P =
      (∫ ω in A ⁻¹' {1} ∩ X ⁻¹' {x}, f ω ∂P) + ∫ ω in A ⁻¹' {-1} ∩ X ⁻¹' {x}, f ω ∂P := by
  have h := setIntegral_union (disjoint_cells x)
    ((hA (measurableSet_singleton _)).inter (hX (measurableSet_singleton x))) h₁ h₂
  rwa [← preimage_eq_union hA₁ x] at h

/-- The modified outcome identity `δ(x) = E(Ỹ | X = x) / 2`, at every genotype `x`. -/
private lemma targetEffect_eq_half_integral_cond_modifiedOutcome [IsFiniteMeasure P]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (hA : Measurable A)
    (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1) (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P)
    (x : 𝒳) :
    targetEffect P A X Y x = 1 / 2 * ∫ ω, modifiedOutcome P A X Y ω ∂P[|X ⁻¹' {x}] := by
  have hc₁ : MeasurableSet (A ⁻¹' {1} ∩ X ⁻¹' {x}) :=
    (hA (measurableSet_singleton _)).inter (hX (measurableSet_singleton x))
  have hc₂ : MeasurableSet (A ⁻¹' {-1} ∩ X ⁻¹' {x}) :=
    (hA (measurableSet_singleton _)).inter (hX (measurableSet_singleton x))
  by_cases hx : P.real (X ⁻¹' {x}) = 0
  · have h0 : P (X ⁻¹' {x}) = 0 := (measureReal_eq_zero_iff).1 hx
    have h1 : P (A ⁻¹' {1} ∩ X ⁻¹' {x}) = 0 := measure_mono_null Set.inter_subset_right h0
    have h2 : P (A ⁻¹' {-1} ∩ X ⁻¹' {x}) = 0 := measure_mono_null Set.inter_subset_right h0
    rw [targetEffect, cond_eq_zero_of_meas_eq_zero h0, cond_eq_zero_of_meas_eq_zero h1,
      cond_eq_zero_of_meas_eq_zero h2]
    simp
  · have hsplit : P.real (A ⁻¹' {1} ∩ X ⁻¹' {x}) + P.real (A ⁻¹' {-1} ∩ X ⁻¹' {x}) =
        P.real (X ⁻¹' {x}) := by
      rw [← measureReal_union (disjoint_cells x) hc₂, ← preimage_eq_union hA₁ x]
    have hcompl : propensity P (A ⁻¹' {-1}) X x = 1 - propensity P (A ⁻¹' {1}) X x := by
      simp only [propensity]
      field_simp
      linarith
    have heq₁ : Set.EqOn (modifiedOutcome P A X Y)
        (fun ω => Y ω / propensity P (A ⁻¹' {1}) X x * 1) (A ⁻¹' {1} ∩ X ⁻¹' {x}) := by
      intro ω hω
      have hA' : A ω = 1 := hω.1
      have hX' : X ω = x := hω.2
      simp only [modifiedOutcome, hA', hX']
      ring
    have heq₂ : Set.EqOn (modifiedOutcome P A X Y)
        (fun ω => Y ω / propensity P (A ⁻¹' {-1}) X x * (-1)) (A ⁻¹' {-1} ∩ X ⁻¹' {x}) := by
      intro ω hω
      have hA' : A ω = -1 := hω.1
      have hX' : X ω = x := hω.2
      simp only [modifiedOutcome, hA', hX', hcompl]
      ring
    have hi₁ : IntegrableOn (modifiedOutcome P A X Y) (A ⁻¹' {1} ∩ X ⁻¹' {x}) P :=
      ((hY.div_const _).mul_const _).integrableOn.congr_fun heq₁.symm hc₁
    have hi₂ : IntegrableOn (modifiedOutcome P A X Y) (A ⁻¹' {-1} ∩ X ⁻¹' {x}) P :=
      ((hY.div_const _).mul_const _).integrableOn.congr_fun heq₂.symm hc₂
    rw [integral_cond_eq_inv_mul, setIntegral_preimage_eq_add hA hA₁ hX x hi₁ hi₂,
      setIntegral_congr_fun hc₁ heq₁, setIntegral_congr_fun hc₂ heq₂,
      setIntegral_div_propensity_mul, setIntegral_div_propensity_mul, targetEffect]
    field_simp
    ring

/-- **The outcome-weighted objective splits over genotypes.** Let $P$ be a finite measure on
$\Omega$, $A$ a measurable real function on $\Omega$ taking only the values $-1$ and $+1$, $X$ a
measurable function from $\Omega$ to a finite set $\mathcal X$ with measurable singletons, and $Y$
a real function integrable for $P$. For every function $d : \mathcal X \to \mathbb R$, the
outcome-weighted objective $R(d) = \int \frac{Y}{P(A \mid X)} \varphi(A\,d(X))\,dP$, with
$\varphi(u) = \log(1 + e^{-u})$, is

$$R(d) = \sum_{x \in \mathcal X} P(\{X = x\}) \big[\mathbb E(Y \mid A = +1, X = x)\, \varphi(d(x)) +
  \mathbb E(Y \mid A = -1, X = x)\, \varphi(-d(x))\big].$$

Here $P(A \mid X)$ at $\omega$ is $P(\{A = a\} \cap \{X = x\}) / P(\{X = x\})$ for the values
$a = A(\omega)$ and $x = X(\omega)$, with $t / 0 = 0$, and
$\mathbb E(Y \mid A = a, X = x) = \int Y \, dP(\cdot \mid S)$ for $S = \{A = a\} \cap \{X = x\}$ is
the integral of $Y$ against the conditional measure $P(\cdot \mid S) = P(S)^{-1} P(\cdot \cap S)$,
the zero measure when $P(S) = 0$.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (proof of Lemma 1)][slim2020epistasis], which
writes the conditional objective given $X = x$ in this form, for a phenotype $Y \ge 0$ and
genotypes in $\{0, 1, 2\}^p$; the sum over genotypes is derived here. -/
theorem outcomeWeightedRisk_eq_sum [IsFiniteMeasure P] [Fintype 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (hA : Measurable A) (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1)
    (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P) (d : 𝒳 → ℝ) :
    outcomeWeightedRisk P A X Y d = ∑ x, P.real (X ⁻¹' {x}) *
      ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) * softplus (-d x) +
        (∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) * softplus (d x)) := by
  set g : Ω → ℝ := fun ω =>
    Y ω / propensity P (A ⁻¹' {A ω}) X (X ω) * softplus (-(A ω * d (X ω))) with hg
  have hc₁ (x : 𝒳) : MeasurableSet (A ⁻¹' {1} ∩ X ⁻¹' {x}) :=
    (hA (measurableSet_singleton _)).inter (hX (measurableSet_singleton x))
  have hc₂ (x : 𝒳) : MeasurableSet (A ⁻¹' {-1} ∩ X ⁻¹' {x}) :=
    (hA (measurableSet_singleton _)).inter (hX (measurableSet_singleton x))
  have heq₁ (x : 𝒳) : Set.EqOn g
      (fun ω => Y ω / propensity P (A ⁻¹' {1}) X x * softplus (-d x))
      (A ⁻¹' {1} ∩ X ⁻¹' {x}) := by
    intro ω hω
    have hA' : A ω = 1 := hω.1
    have hX' : X ω = x := hω.2
    simp only [hg, hA', hX', one_mul]
  have heq₂ (x : 𝒳) : Set.EqOn g
      (fun ω => Y ω / propensity P (A ⁻¹' {-1}) X x * softplus (d x))
      (A ⁻¹' {-1} ∩ X ⁻¹' {x}) := by
    intro ω hω
    have hA' : A ω = -1 := hω.1
    have hX' : X ω = x := hω.2
    simp only [hg, hA', hX', neg_mul, one_mul, neg_neg]
  have hi₁ (x : 𝒳) : IntegrableOn g (A ⁻¹' {1} ∩ X ⁻¹' {x}) P :=
    ((hY.div_const _).mul_const _).integrableOn.congr_fun (heq₁ x).symm (hc₁ x)
  have hi₂ (x : 𝒳) : IntegrableOn g (A ⁻¹' {-1} ∩ X ⁻¹' {x}) P :=
    ((hY.div_const _).mul_const _).integrableOn.congr_fun (heq₂ x).symm (hc₂ x)
  have hint : Integrable g P := by
    have hU : (⋃ x, X ⁻¹' {x}) = Set.univ := by
      ext ω
      simp
    rw [← integrableOn_univ, ← hU]
    refine integrableOn_finite_iUnion.2 fun x => ?_
    rw [preimage_eq_union hA₁ x]
    exact (hi₁ x).union (hi₂ x)
  change ∫ ω, g ω ∂P = _
  rw [integral_eq_sum_preimage hX hint]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [setIntegral_preimage_eq_add hA hA₁ hX x (hi₁ x) (hi₂ x),
    setIntegral_congr_fun (hc₁ x) (heq₁ x), setIntegral_congr_fun (hc₂ x) (heq₂ x),
    setIntegral_div_propensity_mul, setIntegral_div_propensity_mul]
  ring

/-- Every minimizer `d` of the outcome-weighted objective equals the log ratio of the two
conditional means at each genotype where both are positive. -/
private lemma eq_log_div_of_forall_outcomeWeightedRisk_le [IsFiniteMeasure P] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (hA : Measurable A)
    (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1) (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P)
    {d : 𝒳 → ℝ} (hd : ∀ d' : 𝒳 → ℝ, outcomeWeightedRisk P A X Y d ≤ outcomeWeightedRisk P A X Y d')
    {x : 𝒳} (hm₁ : 0 < ∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}])
    (hm₂ : 0 < ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) :
    d x = log ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) /
      ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) := by
  classical
  have := Fintype.ofFinite 𝒳
  by_contra hne
  have hPx : 0 < P.real (X ⁻¹' {x}) := by
    refine measureReal_nonneg.lt_of_ne fun h => ?_
    have h0 : P (X ⁻¹' {x}) = 0 := (measureReal_eq_zero_iff).1 h.symm
    have h1 : P (A ⁻¹' {1} ∩ X ⁻¹' {x}) = 0 := measure_mono_null Set.inter_subset_right h0
    rw [cond_eq_zero_of_meas_eq_zero h1, integral_zero_measure] at hm₁
    exact lt_irrefl 0 hm₁
  have key := hd (Function.update d x (log ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) /
      ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}])))
  rw [outcomeWeightedRisk_eq_sum hA hA₁ hX hY, outcomeWeightedRisk_eq_sum hA hA₁ hX hY] at key
  have hlt := mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div hm₁ hm₂ hne
  refine absurd key (not_le.2 (Finset.sum_lt_sum (fun y _ => ?_) ⟨x, Finset.mem_univ x, ?_⟩))
  · by_cases hy : y = x
    · subst hy
      simp only [Function.update_self]
      exact mul_le_mul_of_nonneg_left hlt.le measureReal_nonneg
    · simp only [Function.update_of_ne hy, le_refl]
  · simp only [Function.update_self]
    exact mul_lt_mul_of_pos_left hlt hPx

/-- The logarithm of a ratio of two positive numbers has the sign of their difference. -/
private lemma sign_log_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    SignType.sign (log (a / b)) = SignType.sign ((a - b) / 2) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [sign_neg (log_neg (div_pos ha hb) ((div_lt_one hb).2 h)), sign_neg (by linarith)]
  · subst h
    simp [div_self hb.ne']
  · rw [sign_pos (log_pos ((one_lt_div hb).2 h)), sign_pos (by linarith)]

/-- **The log ratio of conditional means minimizes the outcome-weighted objective.** Let $P$ be a
finite measure on $\Omega$, $A$ a measurable real function on $\Omega$ taking only the values $-1$
and $+1$, $X$ a measurable function from $\Omega$ to a finite set $\mathcal X$ with measurable
singletons, and $Y$ a real function integrable for $P$. Suppose that
$\mathbb E(Y \mid A = +1, X = x) > 0$ and $\mathbb E(Y \mid A = -1, X = x) > 0$ at every
$x \in \mathcal X$ with $P(\{X = x\}) \ne 0$. Then the function

$$d^*(x) = \log \frac{\mathbb E(Y \mid A = +1, X = x)}{\mathbb E(Y \mid A = -1, X = x)}$$

satisfies $R(d^*) \le R(d)$ for every function $d : \mathcal X \to \mathbb R$, where
$R(d) = \int \frac{Y}{P(A \mid X)} \varphi(A\,d(X))\,dP$ is the outcome-weighted objective with
$\varphi(u) = \log(1 + e^{-u})$. Here $P(A \mid X)$ at $\omega$ is
$P(\{A = a\} \cap \{X = x\}) / P(\{X = x\})$ for the values $a = A(\omega)$ and $x = X(\omega)$,
and $\mathbb E(Y \mid A = a, X = x) = \int Y \, dP(\cdot \mid S)$ for $S = \{A = a\} \cap \{X = x\}$
is the integral of $Y$ against the conditional measure
$P(\cdot \mid S) = P(S)^{-1} P(\cdot \cap S)$, the zero measure when $P(S) = 0$; with $t / 0 = 0$
and $\log 0 = 0$, $d^*(x) = 0$ at a genotype with $P(\{X = x\}) = 0$.

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Lemma 1)][slim2020epistasis], which gives this
$d^*$ as the solution of the minimization, for a phenotype $Y \ge 0$ and genotypes in
$\{0, 1, 2\}^p$. -/
theorem outcomeWeightedRisk_log_div_le [IsFiniteMeasure P] [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] (hA : Measurable A) (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1)
    (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P)
    (hpos : ∀ x, P (X ⁻¹' {x}) ≠ 0 →
      0 < ∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}] ∧ 0 < ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}])
    (d : 𝒳 → ℝ) :
    outcomeWeightedRisk P A X Y (fun x => log ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) /
      ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}])) ≤ outcomeWeightedRisk P A X Y d := by
  have := Fintype.ofFinite 𝒳
  rw [outcomeWeightedRisk_eq_sum hA hA₁ hX hY, outcomeWeightedRisk_eq_sum hA hA₁ hX hY]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : P (X ⁻¹' {x}) = 0
  · simp [measureReal_def, hx]
  · obtain ⟨hm₁, hm₂⟩ := hpos x hx
    refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
    by_cases hdx : d x = log ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) /
        ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}])
    · rw [hdx]
    · exact (mul_softplus_neg_add_mul_softplus_lt_of_ne_log_div hm₁ hm₂ hdx).le

/-- **Modified outcome identity and outcome-weighted learning.** Let $P$ be a probability measure on
$\Omega$, $A$ a measurable real function on $\Omega$ taking only the values $-1$ and $+1$ (a
binarized target SNP), $X$ a measurable function from $\Omega$ to a finite set $\mathcal X$ with
measurable singletons (the genotype), and $Y$ a real function integrable for $P$ (the phenotype).
Write $\mathbb E(Y \mid S) = \int Y \, dP(\cdot \mid S)$ for the mean of $Y$ under the conditional
law $P(\cdot \mid S) = P(\cdot \cap S) / P(S)$, read as $0$ when $P(S) = 0$, with
$\mathbb E(Y \mid A = a, X = x)$ conditioning on $\{A = a\} \cap \{X = x\}$, and let
$\mu(x) = \tfrac12[\mathbb E(Y \mid A = +1, X = x) + \mathbb E(Y \mid A = -1, X = x)]$ and
$\delta(x) = \tfrac12[\mathbb E(Y \mid A = +1, X = x) - \mathbb E(Y \mid A = -1, X = x)]$. Let
$e(x) = P(\{A = 1\} \cap \{X = x\}) / P(\{X = x\})$ be the propensity score,
$\tilde A = (A + 1)/2$, $\tilde Y = Y\,(\tilde A / e(X) - (1 - \tilde A) / (1 - e(X)))$ the
modified outcome, and $R(d) = \mathbb E[\frac{Y}{P(A \mid X)}\,\varphi(A\,d(X))]$, with
$\varphi(u) = \log(1 + e^{-u})$, the outcome-weighted objective of a function
$d : \mathcal X \to \mathbb R$, where $P(A \mid X)$ at $\omega$ is
$P(\{A = a\} \cap \{X = x\}) / P(\{X = x\})$ for $a = A(\omega)$ and $x = X(\omega)$; here
$t / 0 = 0$. Then:

1. $\mathbb E(Y \mid A = a, X = x) = \mu(x) + a\,\delta(x)$ for $a = \pm 1$ and every
   $x \in \mathcal X$;
2. for every real $\delta_0$, $\mathbb E[\delta(X) - \delta_0] = 0$ if and only if
   $\delta_0 = \mathbb E\,\delta(X)$: the constant of a decomposition
   $\delta(X) = \delta_0 + \delta_1(X)$ with $\mathbb E\,\delta_1(X) = 0$ is $\mathbb E\,\delta(X)$;
3. $\delta(x) = \tfrac12\,\mathbb E(\tilde Y \mid X = x)$ for every $x \in \mathcal X$;
4. if $d^* : \mathcal X \to \mathbb R$ satisfies $R(d^*) \le R(d)$ for every
   $d : \mathcal X \to \mathbb R$, then at every $x$ with $\mathbb E(Y \mid A = +1, X = x) > 0$ and
   $\mathbb E(Y \mid A = -1, X = x) > 0$, $d^*(x)$ is the logarithm of
   $\mathbb E(Y \mid A = +1, X = x) / \mathbb E(Y \mid A = -1, X = x)$, and $d^*(x)$ and
   $\delta(x)$ have the same sign ($-1$, $0$ or $+1$).

Source: [L. Slim, C. Chatelain, C.-A. Azencott and J.-P. Vert, *Novel methods for epistasis
detection in genome-wide association studies* (Eqs. (1)–(6), Lemma 1 and the paragraph after
it)][slim2020epistasis], which are stated there for genotypes in $\{0, 1, 2\}^p$; Lemma 1 there
assumes $Y \ge 0$ and gives the formula for $d^*$ at every genotype. -/
theorem modifiedOutcome_and_outcomeWeightedLearning [IsProbabilityMeasure P] [Finite 𝒳]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] (hA : Measurable A)
    (hA₁ : ∀ ω, A ω = 1 ∨ A ω = -1) (hX : Measurable X) {Y : Ω → ℝ} (hY : Integrable Y P) :
    (∀ x, ∀ a : ℝ, (a = 1 ∨ a = -1) →
      ∫ ω, Y ω ∂P[|A ⁻¹' {a} ∩ X ⁻¹' {x}] =
        baselineMean P A X Y x + a * targetEffect P A X Y x) ∧
    (∀ δ₀ : ℝ, ∫ ω, (targetEffect P A X Y (X ω) - δ₀) ∂P = 0 ↔
      δ₀ = ∫ ω, targetEffect P A X Y (X ω) ∂P) ∧
    (∀ x, targetEffect P A X Y x = 1 / 2 * ∫ ω, modifiedOutcome P A X Y ω ∂P[|X ⁻¹' {x}]) ∧
    (∀ d : 𝒳 → ℝ, (∀ d' : 𝒳 → ℝ, outcomeWeightedRisk P A X Y d ≤ outcomeWeightedRisk P A X Y d') →
      ∀ x, 0 < ∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}] →
        0 < ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}] →
        d x = log ((∫ ω, Y ω ∂P[|A ⁻¹' {1} ∩ X ⁻¹' {x}]) /
          ∫ ω, Y ω ∂P[|A ⁻¹' {-1} ∩ X ⁻¹' {x}]) ∧
        SignType.sign (d x) = SignType.sign (targetEffect P A X Y x)) := by
  refine ⟨fun x a ha => ?_, fun δ₀ => ?_,
    targetEffect_eq_half_integral_cond_modifiedOutcome hA hA₁ hX hY, fun d hd x hm₁ hm₂ => ?_⟩
  · rcases ha with rfl | rfl <;> simp only [baselineMean, targetEffect] <;> ring
  · have hint : Integrable (fun ω => targetEffect P A X Y (X ω)) P :=
      (Integrable.of_finite (μ := P.map X) (f := targetEffect P A X Y)).comp_measurable hX
    rw [integral_sub hint (integrable_const δ₀), integral_const, sub_eq_zero, eq_comm]
    simp
  · have hdx := eq_log_div_of_forall_outcomeWeightedRisk_le hA hA₁ hX hY hd hm₁ hm₂
    refine ⟨hdx, ?_⟩
    rw [hdx, sign_log_div hm₁ hm₂, targetEffect]

end Domains.Biology.StatisticalGenetics.EpistasisModifiedOutcome
