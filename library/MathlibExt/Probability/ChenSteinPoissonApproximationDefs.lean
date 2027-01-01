/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChenSteinConditionalMeans
public import Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.Topology.Instances.ENNReal.ENatENNReal

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Chen–Stein Poisson approximation: the count, its mean and two coefficients

For variables `X_α`, `α ∈ I`, with chosen neighbourhoods `B_α`, as in the dependent Bernoulli
setting (`ProbabilityTheory.ChenStein.BernoulliSetting`): the sum of the means `λ = ∑_α p_α`
(`lam`), the count `W = ∑_α X_α` (`W`), the law of `W.toNat` (`lawWToNat`), and the coefficients
`b₁` and `b₂` of the Chen–Stein bounds; `b₃` and its variant `b₃'` are in
`MathlibExt.Probability.ChenSteinConditionalMeans`. They keep the namespace of
`WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted`, whose statements use
them, and sit in a proved library so that proofs of those statements can use them too.

The module also proves, in the namespace `ProbabilityTheory.ChenStein`, the facts about the setting
that those proofs share: a mean `p_α` of a variable with values in `{0, 1}` is at most `1` under a
measure of total mass `0` or `1` (`pr_le_one`, and `toReal_pr_le_one` for its real value) and
finite under a finite measure (`pr_ne_top`), the index set of the setting is countable
(`BernoulliSetting.countable`), and six facts about sums taken in `ℕ∞`: the cast to `ℝ≥0∞` of a
sum of elements of `ℕ∞` (`toENNReal_tsum`), the value through `ENat.toNat`, as a real number, of a
sum of natural numbers (`toNat_tsum_natCast`) and its bound by the sum taken in `ℝ≥0∞`
(`natCast_toNat_tsum_le`), the measurability, as a function of the sample point, of a countable
sum of measurable functions with values in `ℕ` (`measurable_tsum_natCast`), and, when these
functions have finite total mean, the almost sure finiteness of their sum
(`ae_tsum_natCast_ne_top`) and the integrability of its value through `ENat.toNat`
(`integrable_toNat_tsum_natCast`). On a probability space, for integrable `ψ` and a bounded
factor `φ` measurable for a sub-σ-algebra `m`, `|E(φ ψ)| ≤ sup |φ| · E|E(ψ | m)|`
(`eNorm_integral_mul_le_lintegral_condExp`), the step that brings the conditional means `b₃` and
`b₃'` into the proofs. A partial integral, against probability measures, of a function with values
in `[0, 1]` is at most `1` (`lmarginal_le_one`). Finally, `indexCost P X B α` is the contribution of
the index `α` to `2 b₁ + 2 b₂ + b₃`, and these contributions add up to `2 b₁ + 2 b₂ + b₃`
(`tsum_indexCost`); the proofs bound the error made at each index by its contribution.

## References

* [R. Arratia, L. Goldstein and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen-Stein Method* (§2, p. 10)][arratia1989two]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

open MeasureTheory ProbabilityTheory.ChenStein
open scoped ENNReal

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Sum of the means.** `λ = ∑_α p_α` as a real number: the `ENNReal.toReal` of the sum, so `0`
when the sum is infinite. In the dependent Bernoulli setting the sum is finite. -/
noncomputable def lam (P : Measure Ω) (X : I → Ω → ℕ) : ℝ :=
  (∑' a, pr P X a).toReal

/-- `W = ∑_α X_α`, pointwise, as a function `Ω → ℕ∞`. It is a random element of `ℕ∞` when it is
measurable, for example when every `X_α` is, as in the dependent Bernoulli setting. -/
noncomputable def W (X : I → Ω → ℕ) (ω : Ω) : ℕ∞ :=
  ∑' a, (X a ω : ℕ∞)

/-- The pushforward `P.map fun ω => (W X ω).toNat`, where `ENat.toNat` sends `⊤` to `0`. When
`W.toNat` is almost everywhere measurable it is the law on `ℕ` of `W.toNat`. In the dependent
Bernoulli setting every `X_α` is measurable and `λ = E W < ∞`, so `W < ⊤` almost surely and
this is the law of `W`. Without that measurability it is not a pushforward law: Mathlib's
`Measure.map` of a map that is not almost everywhere measurable is a Dirac mass at an arbitrary
point. -/
noncomputable def lawWToNat (P : Measure Ω) (X : I → Ω → ℕ) : Measure ℕ :=
  P.map fun ω => (W X ω).toNat

/-- `b₁ = ∑_α ∑_{β ∈ B_α} p_α p_β`. -/
noncomputable def b₁ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : B a, pr P X a * pr P X b

/-- `b₂ = ∑_α ∑_{β ∈ B_α, β ≠ α} E(X_α X_β)`, each term the lower Lebesgue integral of
`X_α X_β`, which is its expectation when the `X_α` are measurable, as in the dependent Bernoulli
setting. -/
noncomputable def b₂ (P : Measure Ω) (X : I → Ω → ℕ) (B : I → Set I) : ℝ≥0∞ :=
  ∑' a, ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P

end WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted

namespace ProbabilityTheory.ChenStein

open MeasureTheory
open scoped ENNReal

section Setting

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Means of variables with values in $\{0, 1\}$ are at most one.** Let $P$ be a measure on a
measurable space $\Omega$ with total mass $0$ or $1$, let $I$ be a set, and let $X_\alpha$,
$\alpha \in I$, be functions on $\Omega$ with values in the natural numbers such that
$X_\alpha(\omega) \le 1$ for every $\alpha$ and every $\omega$. Then
every mean $p_\alpha = \int X_\alpha \, dP$, a lower Lebesgue integral with values in
$[0, \infty]$, satisfies $p_\alpha \le 1$. No measurability of the $X_\alpha$ is assumed. -/
theorem pr_le_one {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {X : I → Ω → ℕ}
    (hle : ∀ a ω, X a ω ≤ 1) (a : I) : pr P X a ≤ 1 :=
  calc pr P X a = ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := rfl
    _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by exact_mod_cast hle a ω
    _ = P Set.univ := by simp
    _ ≤ 1 := prob_le_one

/-- **Means of variables with values in $\{0, 1\}$ are at most one, as real numbers.** Let $P$ be
a measure on a measurable space $\Omega$ with total mass $0$ or $1$, let $I$ be a set, and let
$X_\alpha$, $\alpha \in I$, be functions on $\Omega$ with values in the natural numbers such that
$X_\alpha(\omega) \le 1$ for every $\alpha$ and every $\omega$. Then the real value of every mean
$p_\alpha = \int X_\alpha \, dP$, a lower Lebesgue integral with values in $[0, \infty]$, is at
most $1$, where a mean equal to $\infty$ has real value $0$. -/
theorem toReal_pr_le_one {P : Measure Ω} [IsZeroOrProbabilityMeasure P] {X : I → Ω → ℕ}
    (hle : ∀ a ω, X a ω ≤ 1) (a : I) : (pr P X a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using pr_le_one hle a)

/-- **Means of variables with values in $\{0, 1\}$ are finite.** Let $P$ be a finite measure on a
measurable space $\Omega$, let $I$ be a set, and let $X_\alpha$, $\alpha \in I$, be functions on
$\Omega$ with values in the natural numbers such that $X_\alpha(\omega) \le 1$ for every $\alpha$
and every $\omega$. Then every mean
$p_\alpha = \int X_\alpha \, dP$, a lower Lebesgue integral with values in $[0, \infty]$, is finite:
$p_\alpha \ne \infty$. No measurability of the $X_\alpha$ is assumed. -/
theorem pr_ne_top {P : Measure Ω} [IsFiniteMeasure P] {X : I → Ω → ℕ}
    (hle : ∀ a ω, X a ω ≤ 1) (a : I) : pr P X a ≠ ∞ :=
  ne_top_of_le_ne_top (measure_ne_top P Set.univ) <|
    calc pr P X a = ∫⁻ ω, (X a ω : ℝ≥0∞) ∂P := rfl
      _ ≤ ∫⁻ _, 1 ∂P := lintegral_mono fun ω => by exact_mod_cast hle a ω
      _ = P Set.univ := by simp

/-- **The index set of the dependent Bernoulli setting is countable.** Let $P$ be a measure on a
measurable space $\Omega$, let $I$ be a set, let $X_\alpha$, $\alpha \in I$, be functions on
$\Omega$ with values in the natural numbers, and let $B_\alpha \subseteq I$ for every
$\alpha \in I$. Suppose that they form the
dependent Bernoulli setting: $I$ is nonempty, every $X_\alpha$ is measurable with values in
$\{0, 1\}$, every mean $p_\alpha = \int X_\alpha \, dP$ (a lower Lebesgue integral) is positive,
$\sum_{\alpha \in I} p_\alpha < \infty$, and $\alpha \in B_\alpha$ for every $\alpha$. Then $I$ is
countable. -/
theorem BernoulliSetting.countable {P : Measure Ω} {X : I → Ω → ℕ} {B : I → Set I}
    (hX : BernoulliSetting P X B) : Countable I :=
  Set.countable_univ_iff.mp
    ((Summable.countable_support_ennreal hX.sum_ne_top).mono fun a _ => (hX.pos a).ne')

end Setting

section ENatSums

/-- **Sums of extended natural numbers keep their value in $[0, \infty]$.** For any family
$(n_i)_{i \in \iota}$ of elements of $\mathbb{N} \cup \{\infty\}$, the sum $\sum_i n_i$ taken in
$\mathbb{N} \cup \{\infty\}$ and then read in $[0, \infty]$ equals the sum, taken in
$[0, \infty]$, of the numbers $n_i$ read in $[0, \infty]$. -/
theorem toENNReal_tsum {ι : Type*} (f : ι → ℕ∞) :
    ((∑' i, f i : ℕ∞) : ℝ≥0∞) = ∑' i, (f i : ℝ≥0∞) :=
  CompleteLattice.summable.map_tsum ENat.toENNRealRingHom ENat.continuous_toENNReal

/-- **The finite part of a sum of natural numbers, as a real number.** For a family
$(n_i)_{i \in \iota}$ of natural numbers, let $N = \sum_i n_i$, taken in
$\mathbb{N} \cup \{\infty\}$, and let $N'$ be $N$ when $N$ is finite and $0$ when $N = \infty$. Then
$N'$, as a real number, equals $\sum_i n_i$ taken in $\mathbb{R}$, where a family that is not
summable in $\mathbb{R}$ has sum $0$. In particular both sides are $0$ when infinitely many $n_i$
are nonzero. -/
theorem toNat_tsum_natCast {ι : Type*} (n : ι → ℕ) :
    (((∑' i, (n i : ℕ∞)).toNat : ℕ) : ℝ) = ∑' i, (n i : ℝ) := by
  have h1 : ∑' i, (n i : ℝ) = (∑' i, (n i : ℝ≥0∞)).toReal := by
    rw [ENNReal.tsum_toReal_eq fun i => ENNReal.natCast_ne_top _]
    simp
  have h2 : ∑' i, (n i : ℝ≥0∞) = ((∑' i, (n i : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
    rw [toENNReal_tsum]; simp
  rw [h1, h2]
  cases (∑' i, (n i : ℕ∞)) using ENat.recTopCoe <;> simp

/-- **The finite part of a sum of natural numbers is at most the sum.** For a family
$(n_i)_{i \in \iota}$ of natural numbers, let $N = \sum_i n_i$, taken in
$\mathbb{N} \cup \{\infty\}$, and let $N'$ be $N$ when $N$ is finite and $0$ when $N = \infty$.
Then $N' \le \sum_i n_i$, the sum taken in $[0, \infty]$. -/
theorem natCast_toNat_tsum_le {ι : Type*} (n : ι → ℕ) :
    (((∑' i, (n i : ℕ∞)).toNat : ℕ) : ℝ≥0∞) ≤ ∑' i, (n i : ℝ≥0∞) :=
  calc (((∑' i, (n i : ℕ∞)).toNat : ℕ) : ℝ≥0∞) ≤ ((∑' i, (n i : ℕ∞) : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_le.2 (ENat.natCast_toNat_le_self _)
    _ = ∑' i, (n i : ℝ≥0∞) := by rw [toENNReal_tsum]; simp

/-- **A countable sum of measurable functions with values in the natural numbers is
measurable.** Let $\iota$ be a countable set, let $\Omega$ be a measurable space, and let $f_i$,
$i \in \iota$, be measurable functions on $\Omega$ with values in the natural numbers (every
subset of which is measurable). Then the
function $\omega \mapsto \sum_i f_i(\omega)$, with values in $\mathbb{N} \cup \{\infty\}$ (every
subset of which is measurable), is measurable. -/
theorem measurable_tsum_natCast {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {f : ι → Ω → ℕ} (hf : ∀ i, Measurable (f i)) :
    Measurable fun ω => ∑' i, (f i ω : ℕ∞) := by
  have : PolishSpace ℕ∞ := ENat.isClosedEmbedding_toENNReal.polishSpace
  have : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  exact Measurable.tsum fun i => (measurable_of_countable (fun n : ℕ => (n : ℕ∞))).comp (hf i)

/-- **A countable sum of natural-number-valued random variables with finite total mean is almost
surely finite.** Let $\iota$ be a countable set, let $P$ be a measure on a measurable space
$\Omega$, and let $f_i$, $i \in \iota$, be measurable functions on $\Omega$ with values in the
natural numbers (every subset of which is measurable) such that $\sum_i \int f_i \, dP < \infty$,
where each integral is a lower Lebesgue integral with values in $[0, \infty]$. Then for $P$-almost
every $\omega$ the sum $\sum_i f_i(\omega)$, taken in $[0, \infty]$, is finite. -/
theorem ae_tsum_natCast_ne_top {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {P : Measure Ω}
    {f : ι → Ω → ℕ} (hf : ∀ i, Measurable (f i))
    (hsum : ∑' i, ∫⁻ ω, (f i ω : ℝ≥0∞) ∂P ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' i, (f i ω : ℝ≥0∞) ≠ ∞ := by
  have hm : ∀ i, Measurable fun ω => (f i ω : ℝ≥0∞) := fun i =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hf i)
  refine (ae_lt_top (Measurable.tsum hm) ?_).mono fun ω h => h.ne
  rwa [lintegral_tsum fun i => (hm i).aemeasurable]

/-- **The finite part of a countable sum of natural-number-valued random variables with finite
total mean is integrable.** Let $\iota$ be a countable set, let $P$ be a measure on a measurable
space $\Omega$, and let $f_i$, $i \in \iota$, be measurable functions on $\Omega$ with values in the
natural numbers (every subset of which is measurable) such that $\sum_i \int f_i \, dP < \infty$,
where each integral is a lower Lebesgue integral with values in $[0, \infty]$. For
$\omega \in \Omega$ let $N(\omega)$ be the sum $\sum_i f_i(\omega)$ when it is finite and $0$ when
it is infinite. Then $N$, as a real-valued function, is integrable with respect to $P$. -/
theorem integrable_toNat_tsum_natCast {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} {f : ι → Ω → ℕ} (hf : ∀ i, Measurable (f i))
    (hsum : ∑' i, ∫⁻ ω, (f i ω : ℝ≥0∞) ∂P ≠ ∞) :
    Integrable (fun ω => ((∑' i, (f i ω : ℕ∞)).toNat : ℝ)) P := by
  have hm : ∀ i, Measurable fun ω => (f i ω : ℝ≥0∞) := fun i =>
    (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (hf i)
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    ((measurable_of_countable ENat.toNat).comp (measurable_tsum_natCast hf))).aestronglyMeasurable,
    ?_⟩
  have h : ∫⁻ ω, ‖((∑' i, (f i ω : ℕ∞)).toNat : ℝ)‖ₑ ∂P ≤ ∫⁻ ω, ∑' i, (f i ω : ℝ≥0∞) ∂P := by
    refine lintegral_mono fun ω => ?_
    rw [Real.eNorm_natCast]
    exact natCast_toNat_tsum_le fun i => f i ω
  exact h.trans_lt (by rw [lintegral_tsum fun i => (hm i).aemeasurable]; exact hsum.lt_top)

end ENatSums

section ConditionalMeans

/-- **The mean of a product with a bounded factor that is measurable for a sub-σ-algebra.** Let
$(\Omega, \mathcal F)$ be a measurable space, let $\mathcal G \subseteq \mathcal F$ be a
sub-σ-algebra, let $P$ be a measure on $\mathcal F$ whose restriction to $\mathcal G$ is σ-finite
(for example a finite measure), let $\varphi$ be a real function on $\Omega$ that is measurable
for $\mathcal G$ with $|\varphi(\omega)| \le C$ for every $\omega$, and let $\psi$ be a real
function on $\Omega$ that is integrable with respect to $P$. Then

$$\Bigl\lvert \int \varphi \, \psi \, dP \Bigr\rvert \le
C \int \bigl\lvert E(\psi \mid \mathcal G) \bigr\rvert \, dP,$$

where $E(\psi \mid \mathcal G)$ is the conditional expectation of $\psi$ given $\mathcal G$ under
$P$, and the right side is a lower Lebesgue integral with values in $[0, \infty]$. -/
theorem eNorm_integral_mul_le_lintegral_condExp {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) [SigmaFinite (P.trim hm)] {φ ψ : Ω → ℝ}
    (hφ : StronglyMeasurable[m] φ) {C : ℝ} (hφC : ∀ ω, |φ ω| ≤ C) (hψ : Integrable ψ P) :
    ‖∫ ω, φ ω * ψ ω ∂P‖ₑ ≤ ENNReal.ofReal C * ∫⁻ ω, ‖P[ψ | m] ω‖ₑ ∂P := by
  have hφψ : Integrable (φ * ψ) P :=
    hψ.bdd_mul (c := C) (hφ.mono hm).aestronglyMeasurable
      (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (hφC ω))
  have h1 : ∫ ω, φ ω * ψ ω ∂P = ∫ ω, φ ω * P[ψ | m] ω ∂P :=
    calc ∫ ω, φ ω * ψ ω ∂P = ∫ ω, P[φ * ψ | m] ω ∂P := (integral_condExp hm).symm
      _ = ∫ ω, φ ω * P[ψ | m] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hφ hφψ hψ)
  rw [h1]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs (φ ω)]
  gcongr
  exact hφC ω

end ConditionalMeans

section Marginals

/-- **A partial integral of a function with values in $[0, 1]$ stays at most one.** Let $\iota$ be
a set, for each $i \in \iota$ let $\mu_i$ be a probability measure on a measurable space $A_i$,
let $s$ be a finite subset of $\iota$, and let $g$ be a function on the product
$\prod_{i \in \iota} A_i$ with values in $[0, \infty]$ and $g \le 1$. For a point $w$ of the
product,

$$\int g\bigl(w_{s \leftarrow y}\bigr) \, d\Bigl(\bigotimes_{i \in s} \mu_i\Bigr)(y) \le 1,$$

where $w_{s \leftarrow y}$ is the point $w$ with its coordinates in $s$ replaced by those of
$y \in \prod_{i \in s} A_i$, and the integral is a lower Lebesgue integral. -/
theorem lmarginal_le_one {ι : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, MeasurableSpace (A i)]
    (μ : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (μ i)] (s : Finset ι)
    {g : (∀ i, A i) → ℝ≥0∞} (hg : ∀ w, g w ≤ 1) (w : ∀ i, A i) :
    (∫⋯∫⁻_s, g ∂μ) w ≤ 1 :=
  calc (∫⋯∫⁻_s, g ∂μ) w ≤ (∫⋯∫⁻_s, (fun _ => (1 : ℝ≥0∞)) ∂μ) w := lmarginal_mono (fun w => hg w) w
    _ = 1 := by simp [lmarginal]

end Marginals

section Coefficients

open WantedExt.Biology.ComputationalBiology.ChenSteinPoissonApproximationWanted (b₁ b₂)

/-- **The Chen–Stein cost of one index.** Let $P$ be a measure on a measurable space $\Omega$,
let $I$ be a set, let $X_\beta$, $\beta \in I$, be functions on $\Omega$ with values in the
natural numbers, with means $p_\beta = \int X_\beta \, dP$, and let $B_\beta \subseteq I$ for
every $\beta \in I$. For $\alpha \in I$ this is

$$c_\alpha = 2 \sum_{\beta \in B_\alpha} p_\alpha p_\beta +
2 \sum_{\beta \in B_\alpha \setminus \{\alpha\}} E(X_\alpha X_\beta) +
E \bigl\lvert E(X_\alpha - p_\alpha \mid \sigma(X_\beta : \beta \notin B_\alpha)) \bigr\rvert,$$

a number in $[0, \infty]$. Here every mean and every expectation is a lower Lebesgue integral with
values in $[0, \infty]$. The conditional expectation is taken under $P$, with $p_\alpha$ read as a
real number ($0$ when $p_\alpha = \infty$); it is taken to be $0$ in three degenerate cases: when
$X_\alpha - p_\alpha$ is not integrable, when some $X_\beta$ with $\beta \notin B_\alpha$ is not
measurable, and when $P$ is not σ-finite on $\sigma(X_\beta : \beta \notin B_\alpha)$. -/
noncomputable def indexCost {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : I → Ω → ℕ)
    (B : I → Set I) (a : I) : ℝ≥0∞ :=
  2 * ∑' b : B a, pr P X a * pr P X b +
    2 * ∑' b : (B a \ {a} : Set I), ∫⁻ ω, (X a ω * X b ω : ℝ≥0∞) ∂P +
    ∫⁻ ω, ‖P[fun ω => (X a ω : ℝ) - (pr P X a).toReal | outsideSigma X B a] ω‖ₑ ∂P

/-- **The Chen–Stein costs of the indices add up to the Chen–Stein coefficients.** Let $P$ be a
measure on a measurable space $\Omega$, let $I$ be a set, let $X_\alpha$, $\alpha \in I$, be
functions on $\Omega$ with values in the natural numbers, with means
$p_\alpha = \int X_\alpha \, dP$, and let $B_\alpha \subseteq I$ for every $\alpha \in I$. Let

$$b_1 = \sum_\alpha \sum_{\beta \in B_\alpha} p_\alpha p_\beta, \qquad
b_2 = \sum_\alpha \sum_{\beta \in B_\alpha \setminus \{\alpha\}} E(X_\alpha X_\beta),$$

$$b_3 = \sum_\alpha
E \bigl\lvert E(X_\alpha - p_\alpha \mid \sigma(X_\beta : \beta \notin B_\alpha)) \bigr\rvert,$$

and for each $\alpha$ let

$$c_\alpha = 2 \sum_{\beta \in B_\alpha} p_\alpha p_\beta +
2 \sum_{\beta \in B_\alpha \setminus \{\alpha\}} E(X_\alpha X_\beta) +
E \bigl\lvert E(X_\alpha - p_\alpha \mid \sigma(X_\beta : \beta \notin B_\alpha)) \bigr\rvert.$$

Here every mean and every expectation is a lower Lebesgue integral with values in $[0, \infty]$.
The conditional expectation is taken under $P$, with $p_\alpha$ read as a real number ($0$ when
$p_\alpha = \infty$); it is taken to be $0$ in three degenerate cases: when $X_\alpha - p_\alpha$
is not integrable, when some $X_\beta$ with $\beta \notin B_\alpha$ is not measurable, and when
$P$ is not σ-finite on $\sigma(X_\beta : \beta \notin B_\alpha)$. Then
$\sum_{\alpha \in I} c_\alpha = 2 b_1 + 2 b_2 + b_3$. -/
theorem tsum_indexCost {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : I → Ω → ℕ)
    (B : I → Set I) : ∑' a, indexCost P X B a = 2 * b₁ P X B + 2 * b₂ P X B + b₃ P X B := by
  simp only [indexCost, b₁, b₂, b₃, tsum_add, ENNReal.tsum_mul_left]

end Coefficients

end ProbabilityTheory.ChenStein
