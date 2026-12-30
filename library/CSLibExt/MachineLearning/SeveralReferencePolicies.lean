/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.InformationTheory.FiniteEntropy
import MathlibExt.InformationTheory.ReverseKLChannelCenter
import MathlibExt.Probability.ProbabilityMassFunction.RadonNikodym

/-!
# Two ways to stay close to several models: the normalized geometric mean and the mixture

A policy is trained to maximize a reward while staying close to several models at once, for instance
a supervised model, an older version and a safe model, with one KL penalty for each. The policies
$p_1, \dots, p_m$ give laws on a finite set of answers for each prompt, and the weights $w_i \ge 0$
add up to $1$; some of them may be $0$. The direction of the divergence decides which single model
the several models amount to.

## Results

* `geomMean_spec`: with the trained law first, $\mathrm{KL}(\pi \| p_i)$, as in the penalties of
  training, and policies that give a positive probability to every answer,
  $\sum_i w_i \mathrm{KL}(\pi \| p_i) = \mathrm{KL}(\pi \| \bar p) - \log Z$ for every law $\pi$,
  where $\bar p \propto \prod_i p_i^{w_i}$ is the normalized weighted geometric mean and $Z \le 1$
  its normalizing constant, with $Z = 1$ exactly when the policies of positive weight agree. So
  $\bar p$ is the only law closest to all of them, and with penalties $\beta_i = \beta w_i$,
  $\beta = \sum_i \beta_i > 0$, the penalized objective has the same unique maximizer as one
  penalty $\beta \mathrm{KL}(\pi \| \bar p)$: the law $\bar p\, e^{r/\beta}$, normalized. One
  reference is enough. The identity and the closest law are the library's
  `reverse_kl_channel_center`, here for the divergences of probability mass functions; the case
  $Z = 1$ and the maximizer are added.
* `mixture_spec`: with the models first, $\mathrm{KL}(p_i \| \pi)$, $\sum_i w_i \mathrm{KL}(p_i \|
  \pi)$ equals $\mathrm{KL}(a \| \pi) + \sum_i w_i \mathrm{KL}(p_i \| a)$ for the mixture $a =
  \sum_i w_i p_i$ and every law $\pi$ that charges every answer of $a$; so the mixture is the only
  minimizer of the weighted mean of the divergences, for every law $\pi$. No positivity is needed.
* `geomMean_veto_mixture_keep`: for policies that give a positive probability to every answer, an
  answer to which a policy of weight $w$ gives probability $p$ has probability at most $p^w / Z$
  under the geometric mean and at least $w p$ under the mixture.

The geometric mean vetoes: an answer that one model finds very unlikely stays unlikely. The mixture
keeps every answer that some model likes. For instance, with weights $1/2$ and $1/2$ and the laws
$(2/5, 27/50, 3/50)$ and $(2/5, 3/50, 27/50)$ on three answers, the geometric mean has $Z = 19/25$
and the masses $(10/19, 9/38, 9/38)$, more than half on the answer that both models accept, while
the mixture has the masses $(2/5, 3/10, 3/10)$, more than half on the answers that one of them
likes.

## Implementation notes

The policies are `p : ι → X → PMF Y` and the weights a law `w : PMF ι`, so the statements hold
prompt by prompt. `geomWeight p w x y` is $\exp(\sum_i w_i \log p_i(y \mid x))$, the product
$\prod_i p_i(y \mid x)^{w_i}$ for positive masses, `geomNormalizer p w x` is $Z$, `geomMean p w x`
is $\bar p$, and `mixture p w x` is the mixture. The divergences are the library's `klDiv` of the
laws, as in `KLRegularizedReward`, and the maximizer of the penalized objective is the library's
`optimalPolicy` for the reference policy `geomMean p w`.

## References

* T. Heskes, *Selecting Weighting Factors in Logarithmic Opinion Pools*, NIPS 1997, pp. 268–269,
  equations (1)–(3) (not read; unverified).
* Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
  Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), author edition of
  August 16, 2024: Theorem 4.1, (4.2), p. 67; Corollary 4.2, (4.5), p. 68; Part I, Exercise I.45(c),
  (I.14), p. 184 (not read; unverified).
* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 4, equation
  (4), with its derivation in Appendix A.1 of the supplementary material (not read; unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
  Appendix A.1 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.SeveralReferencePolicies

open Finset MeasureTheory InformationTheory Real
open Cslib.MachineLearning.KLRegularizedReward
open scoped ENNReal

variable {X Y ι : Type*} [Fintype ι]

/-! ### Definitions -/

/-- **Unnormalized weighted geometric mean of several policies.** Let $\iota$ be a finite set of
policies and $Y$ a finite set of answers; for a prompt $x$, policy $i$ gives a probability law
$p_i(\cdot \mid x)$ on $Y$, and $w$ is a probability law on $\iota$, with masses $w_i$. For an
answer $y$, $g(y) = \exp\bigl(\sum_i w_i \log p_i(y \mid x)\bigr)$, with $\log 0$ read as $0$; when
every $p_i(y \mid x)$ is positive, $g(y) = \prod_i p_i(y \mid x)^{w_i}$.

Source: introduced here as notation. -/
noncomputable def geomWeight (p : ι → X → PMF Y) (w : PMF ι) (x : X) (y : Y) : ℝ :=
  exp (∑ i, (w i).toReal * log (p i x y).toReal)

/-- **Mixture of several policies.** Let $\iota$ be a finite set of policies and $Y$ a finite set of
answers; for a prompt $x$, policy $i$ gives a probability law $p_i(\cdot \mid x)$ on $Y$, and $w$ is
a probability law on $\iota$, with masses $w_i$. The mixture is the law $\sum_i w_i\, p_i(\cdot \mid
x)$ on $Y$.

Source: introduced here as notation. -/
noncomputable def mixture (p : ι → X → PMF Y) (w : PMF ι) (x : X) : PMF Y :=
  w.bind fun i => p i x

private lemma geomWeight_pos (p : ι → X → PMF Y) (w : PMF ι) (x : X) (y : Y) :
    0 < geomWeight p w x y :=
  exp_pos _

section Fin

variable [Fintype Y]

/-- **Normalizer of the weighted geometric mean of several policies.** Let $\iota$ be a finite set
of policies and $Y$ a finite set of answers; for a prompt $x$, policy $i$ gives a probability law
$p_i(\cdot \mid x)$ on $Y$, and $w$ is a probability law on $\iota$, with masses $w_i$. With $g(y) =
\exp\bigl(\sum_i w_i \log p_i(y \mid x)\bigr)$, $\log 0$ being read as $0$, the normalizer is $Z =
\sum_{y \in Y} g(y)$.

Source: introduced here as notation. -/
noncomputable def geomNormalizer (p : ι → X → PMF Y) (w : PMF ι) (x : X) : ℝ :=
  ∑ y, geomWeight p w x y

private lemma geomNormalizer_pos [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X) :
    0 < geomNormalizer p w x :=
  sum_pos (fun y _ => geomWeight_pos p w x y) univ_nonempty

/-- **Normalized weighted geometric mean of several policies.** Let $\iota$ be a finite set of
policies and $Y$ a finite set of answers; for a prompt $x$, policy $i$ gives a probability law
$p_i(\cdot \mid x)$ on $Y$, and $w$ is a probability law on $\iota$, with masses $w_i$. Let $Y$ be
nonempty, $g(y) = \exp\bigl(\sum_i w_i \log p_i(y \mid x)\bigr)$, with $\log 0$ read as $0$, and
$Z = \sum_y g(y)$, which is positive. The normalized weighted geometric mean is the law $g/Z$ on
$Y$.

Source: the logarithmic opinion pool of T. Heskes, *Selecting Weighting Factors in Logarithmic
Opinion Pools*, NIPS 1997, pp. 268–269, equations (1)–(3) (not read; unverified). -/
noncomputable def geomMean [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X) : PMF Y :=
  PMF.ofFintype (fun y => ENNReal.ofReal (geomWeight p w x y / geomNormalizer p w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun y => geomWeight p w x y / geomNormalizer p w x)
      fun y _ => div_nonneg (geomWeight_pos p w x y).le (geomNormalizer_pos p w x).le, ← sum_div]
    change ENNReal.ofReal (geomNormalizer p w x / geomNormalizer p w x) = 1
    rw [div_self (geomNormalizer_pos p w x).ne', ENNReal.ofReal_one])

-- The masses of a law on a finite set add up to `1`.
private lemma sum_mass (q : PMF Y) : ∑ y, (q y).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun y _ => q.apply_ne_top y, h, ENNReal.toReal_one]

private lemma geomMean_toReal [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X) (y : Y) :
    (geomMean p w x y).toReal = geomWeight p w x y / geomNormalizer p w x := by
  rw [geomMean, PMF.ofFintype_apply, ENNReal.toReal_ofReal
    (div_nonneg (geomWeight_pos p w x y).le (geomNormalizer_pos p w x).le)]

private lemma geomMean_pos [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X) (y : Y) :
    0 < (geomMean p w x y).toReal := by
  rw [geomMean_toReal]
  exact div_pos (geomWeight_pos p w x y) (geomNormalizer_pos p w x)

end Fin

/-! ### Helpers -/

-- The weights add up to `1`.
private lemma sum_weight (w : PMF ι) : ∑ i, (w i).toReal = 1 := by
  have h := w.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum fun i _ => w.apply_ne_top i, h, ENNReal.toReal_one]

private lemma mixture_toReal (p : ι → X → PMF Y) (w : PMF ι) (x : X) (y : Y) :
    (mixture p w x y).toReal = ∑ i, (w i).toReal * (p i x y).toReal := by
  rw [mixture, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun i _ =>
    ENNReal.mul_ne_top (w.apply_ne_top i) ((p i x).apply_ne_top y)]
  simp only [ENNReal.toReal_mul]

section KL

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

-- A divergence to a law that charges every answer charged by the first law is finite.
private lemma klDiv_ne_top_of_imp [Finite Y] {q q' : PMF Y} (h : ∀ y, q' y = 0 → q y = 0) :
    klDiv q.toMeasure q'.toMeasure ≠ ⊤ :=
  klDiv_ne_top (PMF.toMeasure_absolutelyContinuous_iff.2 fun y hy hy' => hy (h y hy'))
    Integrable.of_finite

-- A finite divergence is zero, as a real number, exactly when the laws are equal.
private lemma toReal_klDiv_eq_zero_iff [Finite Y] {q q' : PMF Y}
    (h : ∀ y, q' y = 0 → q y = 0) :
    (klDiv q.toMeasure q'.toMeasure).toReal = 0 ↔ q = q' := by
  rw [ENNReal.toReal_eq_zero_iff, or_iff_left (klDiv_ne_top_of_imp h), klDiv_eq_zero_iff,
    PMF.toMeasure_inj]

end KL

/-! ### The theorems -/

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- **For policies that give a positive probability to every answer of a finite set, a weighted sum
of KL penalties to them is one KL penalty to their normalized weighted geometric mean, up to a
constant.** Several policies $p_1, \dots, p_m$ give laws $p_i(\cdot \mid x)$ on a finite set of
answers $y$ for a prompt $x$, and $w_1, \dots, w_m \ge 0$ are weights with $\sum_i w_i = 1$, some of
which may be $0$. The divergence $\mathrm{KL}(\mu \| \nu) = \sum_y \mu(y) \log(\mu(y)/\nu(y))$ is
the Kullback–Leibler divergence, a number in $[0, \infty]$. Write $p_i$ for $p_i(\cdot \mid x)$.
Here the trained law $\delta$ comes first, as in the penalties of training with reference policies.
Suppose that every policy gives a positive probability to every answer at $x$; otherwise a
divergence to it may be infinite. The normalized weighted geometric mean is $\bar p(y) = g(y)/Z$,
with $g(y) = \prod_i p_i(y \mid x)^{w_i}$ and $Z = \sum_y g(y)$. Then:

1. for every law $\delta$, $\sum_i w_i \mathrm{KL}(\delta \| p_i)$ equals
   $\mathrm{KL}(\delta \| \bar p) - \log Z$, all the divergences being finite;
2. for every law $\delta$, $\sum_i w_i \mathrm{KL}(\delta \| p_i) \ge -\log Z$, with equality
   exactly when $\delta = \bar p$;
3. $0 < Z \le 1$;
4. $Z = 1$ exactly when all the policies of positive weight give the same law at $x$;
5. for every reward $r$ and every $\beta > 0$, with the penalties $\beta_i = \beta w_i$, so that
   $\beta = \sum_i \beta_i$ and $w_i = \beta_i / \beta$, and for every law $\delta$, the penalized
   objective $J(\delta) = \sum_y \delta(y) r(x, y) - \sum_i \beta_i \mathrm{KL}(\delta \| p_i)$
   satisfies $J(\delta) \le \beta \log Z_r + \beta \log Z$, where
   $Z_r = \sum_y \bar p(y) e^{r(x, y)/\beta}$, with equality exactly when
   $\delta(y) = \bar p(y) e^{r(x, y)/\beta} / Z_r$ for every $y$.

Source: items 1 to 3, except the uniqueness in item 2, are in T. Heskes, *Selecting Weighting
Factors in Logarithmic Opinion Pools*, NIPS 1997, pp. 268–269, equations (1)–(3) (not read;
unverified), which derives the logarithmic opinion pool as the minimizer and the identity with the
ambiguity $-\log Z \ge 0$; items 1 to 3, with the uniqueness, are Exercise I.45(c), (I.14), p. 184,
of Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
16, 2024 (not read; unverified). For a single policy, item 5 is the maximization of the objective
with one reference policy: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn,
*Direct Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023,
Section 4, equation (4), with its derivation in Appendix A.1 of the supplementary material (not
read; unverified); M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R.
Munos, *A General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024,
Appendix A.1 (not read; unverified). Derived here: item 4 and item 5 for several policies, with
their proofs. -/
theorem geomMean_spec [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X)
    (hp : ∀ i y, p i x y ≠ 0) :
    (∀ δ : PMF Y, ∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal =
      (klDiv δ.toMeasure (geomMean p w x).toMeasure).toReal - log (geomNormalizer p w x)) ∧
    (∀ δ : PMF Y, -log (geomNormalizer p w x) ≤
        ∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal ∧
      (∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal =
        -log (geomNormalizer p w x) ↔ δ = geomMean p w x)) ∧
    (0 < geomNormalizer p w x ∧ geomNormalizer p w x ≤ 1) ∧
    (geomNormalizer p w x = 1 ↔ ∀ i j, w i ≠ 0 → w j ≠ 0 → p i x = p j x) ∧
    ∀ (r : X × Y → ℝ) {β : ℝ}, 0 < β → ∀ δ : PMF Y,
      (∑ y, (δ y).toReal * r (x, y) -
          ∑ i, β * (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal ≤
        β * log (partitionFunction r (geomMean p w) β x) + β * log (geomNormalizer p w x)) ∧
      (∑ y, (δ y).toReal * r (x, y) -
          ∑ i, β * (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal =
        β * log (partitionFunction r (geomMean p w) β x) + β * log (geomNormalizer p w x) ↔
          δ = optimalPolicy r (geomMean p w) β x) := by
  set Z := geomNormalizer p w x with hZdef
  have hZ : 0 < Z := geomNormalizer_pos p w x
  have hP : ∀ i y, 0 < (p i x y).toReal := fun i y =>
    ENNReal.toReal_pos (hp i y) ((p i x).apply_ne_top y)
  have hbar : ∀ y, geomMean p w x y ≠ 0 := fun y h => by
    have := geomMean_pos p w x y
    rw [h, ENNReal.toReal_zero] at this
    exact lt_irrefl 0 this
  have hlogbar : ∀ y, log (geomMean p w x y).toReal =
      ∑ i, (w i).toReal * log (p i x y).toReal - log Z := fun y => by
    rw [geomMean_toReal, log_div (geomWeight_pos p w x y).ne' hZ.ne', geomWeight, log_exp]
  have hw := sum_weight w
  have hnn : ∀ (δ : PMF Y) i, 0 ≤ (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal :=
    fun δ i => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- the identity and the bound on `Z`, from the theorem for real sums
  have hKi : ∀ (δ : PMF Y) i, (klDiv δ.toMeasure (p i x).toMeasure).toReal =
      ∑ y, (δ y).toReal * log ((δ y).toReal / (p i x y).toReal) := fun δ i =>
    toReal_klDiv_toMeasure fun y h => absurd h (hp i y)
  obtain ⟨-, hZ1, -, hcenter⟩ := InformationTheory.reverse_kl_channel_center
    (fun i => (w i).toReal) (fun i y => (p i x y).toReal) (fun i => ENNReal.toReal_nonneg) hw hP
    (fun i => sum_mass (p i x))
  have hid : ∀ δ : PMF Y, ∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal =
      (klDiv δ.toMeasure (geomMean p w x).toMeasure).toReal - log Z := by
    intro δ
    rw [toReal_klDiv_toMeasure fun y h => absurd h (hbar y)]
    simp_rw [hKi δ, geomMean_toReal]
    exact (hcenter (fun y => (δ y).toReal) (fun y => ENNReal.toReal_nonneg) (sum_mass δ)).1
  -- the closest law
  have hclose : ∀ δ : PMF Y, -log Z ≤
      ∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal ∧
      (∑ i, (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal = -log Z ↔
        δ = geomMean p w x) := by
    intro δ
    rw [hid δ]
    have h0 : 0 ≤ (klDiv δ.toMeasure (geomMean p w x).toMeasure).toReal := ENNReal.toReal_nonneg
    refine ⟨by linarith, ?_⟩
    rw [← toReal_klDiv_eq_zero_iff fun y h => absurd h (hbar y)]
    constructor <;> intro h <;> linarith
  have hself : -log Z = ∑ i, (w i).toReal *
      (klDiv (geomMean p w x).toMeasure (p i x).toMeasure).toReal := by
    rw [hid, klDiv_self, ENNReal.toReal_zero, zero_sub]
  -- `Z = 1` exactly when the models of positive weight agree
  have hagree : Z = 1 ↔ ∀ i j, w i ≠ 0 → w j ≠ 0 → p i x = p j x := by
    constructor
    · intro h1
      rw [h1, log_one, neg_zero] at hself
      have hall := (sum_eq_zero_iff_of_nonneg fun i _ => hnn (geomMean p w x) i).1 hself.symm
      have heq : ∀ i, w i ≠ 0 → geomMean p w x = p i x := fun i hi => by
        have hwi : (w i).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hi, w.apply_ne_top i⟩
        have := (mul_eq_zero.1 (hall i (mem_univ i))).resolve_left hwi
        exact (toReal_klDiv_eq_zero_iff fun y h => absurd h (hp i y)).1 this
      intro i j hi hj
      rw [← heq i hi, heq j hj]
    · intro h
      obtain ⟨i₀, -, hi₀⟩ := exists_ne_zero_of_sum_ne_zero (s := univ)
        (f := fun i => (w i).toReal) (by rw [hw]; exact one_ne_zero)
      have hi₀' : w i₀ ≠ 0 := fun h' => hi₀ (by simp [h'])
      have hg : ∀ y, geomWeight p w x y = (p i₀ x y).toReal := fun y => by
        have e : ∑ i, (w i).toReal * log (p i x y).toReal =
            ∑ i, (w i).toReal * log (p i₀ x y).toReal := sum_congr rfl fun i _ => by
          by_cases hwi : w i = 0
          · simp [hwi]
          · rw [h i i₀ hwi hi₀']
        rw [geomWeight, e, ← sum_mul, hw, one_mul, exp_log (hP i₀ y)]
      rw [hZdef, geomNormalizer, sum_congr rfl fun y _ => hg y, sum_mass]
  refine ⟨hid, hclose, ⟨hZ, hZ1⟩, hagree, fun r β hβ δ => ?_⟩
  -- the penalized objective
  have hmain := sub_eq_log_partitionFunction_sub_klDiv r (geomMean p w) hβ.ne' x
    (δ := δ) fun y h => absurd h (hbar y)
  rw [← toReal_klDiv_toMeasure fun y h => absurd h (hbar y)] at hmain
  have hsum : ∑ i, β * (w i).toReal * (klDiv δ.toMeasure (p i x).toMeasure).toReal =
      β * ((klDiv δ.toMeasure (geomMean p w x).toMeasure).toReal - log Z) := by
    rw [← hid δ, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hstar : ∀ y, optimalPolicy r (geomMean p w) β x y = 0 → δ y = 0 := fun y h =>
    absurd ((optimalPolicy_eq_zero_iff r (geomMean p w) β x y).1 h) (hbar y)
  have hK0 : 0 ≤ (klDiv δ.toMeasure (optimalPolicy r (geomMean p w) β x).toMeasure).toReal :=
    ENNReal.toReal_nonneg
  rw [hsum]
  refine ⟨by nlinarith, ?_⟩
  rw [← toReal_klDiv_eq_zero_iff hstar]
  constructor
  · intro h
    have : β * (klDiv δ.toMeasure (optimalPolicy r (geomMean p w) β x).toMeasure).toReal = 0 := by
      linarith
    exact (mul_eq_zero.1 this).resolve_left hβ.ne'
  · intro h
    rw [h] at hmain
    linarith

omit [Fintype Y] in
/-- **The mixture of the policies is the only law that minimizes the weighted mean of the KL
divergences from the policies to it.** Several policies $p_1, \dots, p_m$ give laws $p_i(\cdot \mid
x)$ on a finite set of answers $y$ for a prompt $x$, and $w_1, \dots, w_m \ge 0$ are weights with
$\sum_i w_i = 1$, some of which may be $0$. The divergence $\mathrm{KL}(\mu \| \nu) = \sum_y \mu(y)
\log(\mu(y)/\nu(y))$ is the Kullback–Leibler divergence, a number in $[0, \infty]$. Write $p_i$ for
$p_i(\cdot \mid x)$. Here the policies come first. The mixture is $a = \sum_i w_i p_i$. Then:

1. for every law $\delta$ that charges every answer charged by $a$,
   $\sum_i w_i \mathrm{KL}(p_i \| \delta)$ equals
   $\mathrm{KL}(a \| \delta) + \sum_i w_i \mathrm{KL}(p_i \| a)$, as real numbers, where a
   divergence weighted by $w_i = 0$ counts as $0$;
2. $\sum_i w_i \mathrm{KL}(p_i \| a)$ is finite;
3. for every law $\delta$,
   $\sum_i w_i \mathrm{KL}(p_i \| a) \le \sum_i w_i \mathrm{KL}(p_i \| \delta)$ in $[0, \infty]$,
   with equality exactly when $\delta = a$.

No positivity of the policies is needed.

Source: item 1 is the golden formula, Theorem 4.1, (4.2), p. 67, of Y. Polyanskiy and Y. Wu,
*Information Theory: From Coding to Learning*, author edition of August 16, 2024, with the index of
the law $w$ as input, the laws $p_i$ as channel and $\delta$ as output law (not read; unverified),
and item 3, with its unique minimizer, is their Corollary 4.2, (4.5), p. 68 (not read; unverified).
Derived here: item 2, and the form for probability mass functions with weights that may be zero,
with their proofs. -/
theorem mixture_spec [Finite Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X) :
    (∀ δ : PMF Y, (∀ y, δ y = 0 → mixture p w x y = 0) →
      ∑ i, (w i).toReal * (klDiv (p i x).toMeasure δ.toMeasure).toReal =
        (klDiv (mixture p w x).toMeasure δ.toMeasure).toReal +
          ∑ i, (w i).toReal * (klDiv (p i x).toMeasure (mixture p w x).toMeasure).toReal) ∧
    (∑ i, w i * klDiv (p i x).toMeasure (mixture p w x).toMeasure < ⊤) ∧
    ∀ δ : PMF Y,
      ∑ i, w i * klDiv (p i x).toMeasure (mixture p w x).toMeasure ≤
        ∑ i, w i * klDiv (p i x).toMeasure δ.toMeasure ∧
      (∑ i, w i * klDiv (p i x).toMeasure (mixture p w x).toMeasure =
        ∑ i, w i * klDiv (p i x).toMeasure δ.toMeasure ↔ δ = mixture p w x) := by
  have := Fintype.ofFinite Y
  set a := mixture p w x with ha
  have hA : ∀ y, (a y).toReal = ∑ i, (w i).toReal * (p i x y).toReal := mixture_toReal p w x
  -- a model of positive weight charges only answers that the mixture charges
  have hcharge : ∀ i, w i ≠ 0 → ∀ y, a y = 0 → p i x y = 0 := fun i hi y hy => by
    have h := hA y
    rw [hy, ENNReal.toReal_zero] at h
    have hall := (sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (ENNReal.toReal_nonneg (a := w j)) (ENNReal.toReal_nonneg (a := p j x y))).1
        h.symm i (mem_univ i)
    have hwi : (w i).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hi, w.apply_ne_top i⟩
    exact (ENNReal.toReal_eq_zero_iff _).1 ((mul_eq_zero.1 hall).resolve_left hwi) |>.resolve_right
      ((p i x).apply_ne_top y)
  -- the real identity
  have hid : ∀ δ : PMF Y, (∀ y, δ y = 0 → a y = 0) →
      ∑ i, (w i).toReal * (klDiv (p i x).toMeasure δ.toMeasure).toReal =
        (klDiv a.toMeasure δ.toMeasure).toReal +
          ∑ i, (w i).toReal * (klDiv (p i x).toMeasure a.toMeasure).toReal := by
    intro δ hδ
    have hK : ∀ i, (w i).toReal * (klDiv (p i x).toMeasure δ.toMeasure).toReal =
        (w i).toReal * ∑ y, (p i x y).toReal * log ((p i x y).toReal / (δ y).toReal) := fun i => by
      by_cases hi : w i = 0
      · simp [hi]
      · rw [toReal_klDiv_toMeasure fun y hy => hcharge i hi y (hδ y hy)]
    have hK' : ∀ i, (w i).toReal * (klDiv (p i x).toMeasure a.toMeasure).toReal =
        (w i).toReal * ∑ y, (p i x y).toReal * log ((p i x y).toReal / (a y).toReal) := fun i => by
      by_cases hi : w i = 0
      · simp [hi]
      · rw [toReal_klDiv_toMeasure fun y hy => hcharge i hi y hy]
    rw [sum_congr rfl fun i _ => hK i, sum_congr rfl fun i _ => hK' i,
      toReal_klDiv_toMeasure hδ]
    simp_rw [mul_sum]
    rw [sum_comm, sum_comm (f := fun i y => (w i).toReal * ((p i x y).toReal *
      log ((p i x y).toReal / (a y).toReal))), ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rcases eq_or_ne (a y).toReal 0 with h0 | h0
    · have hterm : ∀ i, (w i).toReal * (p i x y).toReal = 0 := fun i =>
        (sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (ENNReal.toReal_nonneg (a := w j))
          (ENNReal.toReal_nonneg (a := p j x y))).1 ((hA y).symm.trans h0) i (mem_univ i)
      rw [h0, zero_mul, zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← mul_assoc, hterm i, zero_mul, zero_mul]
    · have hd : (δ y).toReal ≠ 0 := by
        intro hd
        have := hδ y ((ENNReal.toReal_eq_zero_iff _).1 hd |>.resolve_right (δ.apply_ne_top y))
        rw [this, ENNReal.toReal_zero] at h0
        exact h0 rfl
      have e : ∀ i, (w i).toReal * ((p i x y).toReal * log ((p i x y).toReal / (δ y).toReal)) =
          (w i).toReal * (p i x y).toReal * log ((a y).toReal / (δ y).toReal) +
            (w i).toReal * ((p i x y).toReal * log ((p i x y).toReal / (a y).toReal)) := by
        intro i
        rcases eq_or_ne (p i x y).toReal 0 with hp0 | hp0
        · simp [hp0]
        · rw [log_div hp0 hd, log_div hp0 h0, log_div h0 hd]
          ring
      rw [sum_congr rfl fun i _ => e i, sum_add_distrib, ← sum_mul, ← hA y]
  -- finiteness at the mixture
  have hfin : ∀ i, w i * klDiv (p i x).toMeasure a.toMeasure ≠ ⊤ := fun i => by
    by_cases hi : w i = 0
    · simp [hi]
    · exact ENNReal.mul_ne_top (w.apply_ne_top i) (klDiv_ne_top_of_imp (hcharge i hi))
  have hlt : ∑ i, w i * klDiv (p i x).toMeasure a.toMeasure < ⊤ :=
    ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 (hfin i)
  refine ⟨hid, hlt, fun δ => ?_⟩
  by_cases hδ : ∀ y, δ y = 0 → a y = 0
  · have hfinδ : ∀ i, w i * klDiv (p i x).toMeasure δ.toMeasure ≠ ⊤ := fun i => by
      by_cases hi : w i = 0
      · simp [hi]
      · exact ENNReal.mul_ne_top (w.apply_ne_top i)
          (klDiv_ne_top_of_imp fun y hy => hcharge i hi y (hδ y hy))
    have hconv : ∀ q : PMF Y, (∀ i, w i * klDiv (p i x).toMeasure q.toMeasure ≠ ⊤) →
        (∑ i, w i * klDiv (p i x).toMeasure q.toMeasure).toReal =
          ∑ i, (w i).toReal * (klDiv (p i x).toMeasure q.toMeasure).toReal := fun q hq => by
      rw [ENNReal.toReal_sum fun i _ => hq i]
      simp only [ENNReal.toReal_mul]
    have hne1 : ∑ i, w i * klDiv (p i x).toMeasure a.toMeasure ≠ ⊤ := hlt.ne
    have hne2 : ∑ i, w i * klDiv (p i x).toMeasure δ.toMeasure ≠ ⊤ :=
      (ENNReal.sum_lt_top.2 fun i _ => lt_top_iff_ne_top.2 (hfinδ i)).ne
    have hreal := hid δ hδ
    have hK0 : 0 ≤ (klDiv a.toMeasure δ.toMeasure).toReal := ENNReal.toReal_nonneg
    refine ⟨(ENNReal.toReal_le_toReal hne1 hne2).1 ?_, ?_⟩
    · rw [hconv a hfin, hconv δ hfinδ]
      linarith
    · rw [← ENNReal.toReal_eq_toReal_iff' hne1 hne2, hconv a hfin, hconv δ hfinδ, hreal,
        eq_comm, ← (toReal_klDiv_eq_zero_iff hδ).trans eq_comm]
      constructor <;> intro h <;> linarith
  · push Not at hδ
    obtain ⟨y, hy0, hya⟩ := hδ
    have hpos : (a y).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hya, a.apply_ne_top y⟩
    rw [hA y] at hpos
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hpos
    have hwi : w i ≠ 0 := fun h => hi (by simp [h])
    have hpi : p i x y ≠ 0 := fun h => hi (by simp [h])
    have htop : klDiv (p i x).toMeasure δ.toMeasure = ⊤ :=
      klDiv_of_not_ac fun hac => hpi (by
        have := PMF.toMeasure_absolutelyContinuous_iff.1 hac
        by_contra h
        exact this h hy0)
    have hsum : ∑ j, w j * klDiv (p j x).toMeasure δ.toMeasure = ⊤ := by
      refine eq_top_mono (single_le_sum (f := fun j => w j * klDiv (p j x).toMeasure δ.toMeasure)
        (fun j _ => bot_le) (mem_univ i)) ?_
      simp [htop, hwi]
    rw [hsum]
    refine ⟨le_top, ?_⟩
    constructor
    · intro h
      exact absurd h hlt.ne
    · intro h
      rw [h] at hy0
      exact absurd hy0 hya

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
/-- **For policies that give a positive probability to every answer, an answer to which a policy of
weight $w$ gives probability $p$ has probability at most $p^w/Z$ under the normalized geometric mean
and at least $w \cdot p$ under the mixture.** Several policies $p_1, \dots, p_m$ give laws
$p_i(\cdot \mid x)$ on a finite set of answers $y$ for a prompt $x$, and $w_1, \dots, w_m \ge 0$ are
weights with $\sum_i w_i = 1$, some of which may be $0$. Suppose that every policy gives a positive
probability to every answer at $x$. The normalized weighted geometric mean is $\bar p(y) = g(y)/Z$,
with $g(y) = \prod_i p_i(y \mid x)^{w_i}$ and $Z = \sum_y g(y)$. The mixture is $a = \sum_i w_i
p_i(\cdot \mid x)$. Then for every policy $p_i$ and every answer $y$:

1. $\bar p(y) \le p_i(y \mid x)^{w_i} / Z$;
2. $a(y) \ge w_i\, p_i(y \mid x)$.

Source: derived here. The normalized weighted geometric mean is the logarithmic opinion pool of T.
Heskes, *Selecting Weighting Factors in Logarithmic Opinion Pools*, NIPS 1997 (not read;
unverified). -/
theorem geomMean_veto_mixture_keep [Nonempty Y] (p : ι → X → PMF Y) (w : PMF ι) (x : X)
    (hp : ∀ i y, p i x y ≠ 0) (i : ι) (y : Y) :
    (geomMean p w x y).toReal * geomNormalizer p w x ≤ (p i x y).toReal ^ (w i).toReal ∧
    (w i).toReal * (p i x y).toReal ≤ (mixture p w x y).toReal := by
  classical
  have hP : ∀ j, 0 < (p j x y).toReal := fun j =>
    ENNReal.toReal_pos (hp j y) ((p j x).apply_ne_top y)
  have hP1 : ∀ j, (p j x y).toReal ≤ 1 := fun j =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (p j x).coe_le_one y)
  refine ⟨?_, ?_⟩
  · rw [geomMean_toReal, div_mul_cancel₀ _ (geomNormalizer_pos p w x).ne', geomWeight,
      rpow_def_of_pos (hP i), mul_comm (log _)]
    refine exp_le_exp.2 ?_
    rw [← add_sum_erase _ _ (mem_univ i)]
    have : ∑ j ∈ univ.erase i, (w j).toReal * log (p j x y).toReal ≤ 0 :=
      sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (log_nonpos (hP j).le (hP1 j))
    linarith
  · rw [mixture_toReal]
    exact single_le_sum (f := fun j => (w j).toReal * (p j x y).toReal)
      (fun j _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (mem_univ i)

end Cslib.MachineLearning.SeveralReferencePolicies
