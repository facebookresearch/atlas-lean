/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GumbelLogitChoice
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Adding the values to the noise that samples the action never picks a worse action

An action can be sampled from a policy with logits $\ell$ by taking a largest
$\ell(a) + G(a)$ with independent noises $G(a)$; with Gumbel noises the action has the softmax
law of $\ell$. If values $q(a)$ of the actions are known, one may choose instead a largest
$\ell(a) + G(a) + \sigma(q(a))$ with the same noises, for an increasing $\sigma$, among a set of
candidates. Write $z(a)$ for the score $\ell(a) + G(a)$ (any real numbers).

* `same_noise_improvement`: if $\sigma$ is strictly increasing, $a_0$ is a candidate of largest
  score and $a_1$ a candidate of largest $z + \sigma \circ q$, then $q(a_1) \ge q(a_0)$, for
  every outcome of the noise.
* `same_noise_improvement_of_estimate`: if $a_1$ is chosen with estimates $q'$ instead of $q$,
  and $|q' - q| \le \varepsilon$ at $a_0$ and at $a_1$, then $q(a_1) \ge q(a_0) - 2 \varepsilon$.
* `more_weight_improvement`: if $c < c'$, a candidate of largest $z + c' q$ has a value at least
  that of a candidate of largest $z + c q$.
* `more_candidates_improvement`: if $\sigma$ is strictly increasing, $C \subseteq C'$, every score
  of $C' \setminus C$ is at most every score of $C$ (for instance the $k$ and the $k'$ largest
  scores, $k \le k'$), the choice in $C$ is unique, then a choice in $C'$ has a value at least that
  of the choice in $C$. Without the condition on the scores the conclusion can fail (see the tests).
* `mean_improvement`: for random scores and measurable random choices as in the first item, on a
  probability space with finitely many actions, $\mathbb{E}\, q(a_1) \ge \mathbb{E}\, q(a_0)$.
* `gumbel_coupling`: with independent Gumbel noises of scale $1$, logits $\ell$, values $q$ and
  $c \ge 0$, the action of largest $\ell + G$ has the softmax law $\pi$ of $\ell$, the action of
  largest $\ell + c q + G$ has the law proportional to $\pi(a) e^{c q(a)}$ and is almost surely
  unique, and whenever it is unique it has a value at least that of any action of largest
  $\ell + G$. So the two laws are coupled, with the second choice almost surely never worse.

## Implementation notes

A choice is described by its defining property, not by a function: $a$ is a choice of $f$ in
$C$ when $a \in C$ and $f(b) \le f(a)$ for every $b \in C$. In the first item,
$z(a_1) + \sigma(q(a_1)) \ge z(a_0) + \sigma(q(a_0))$ and $z(a_0) \ge z(a_1)$ give
$\sigma(q(a_1)) \ge \sigma(q(a_0))$. For more weight, adding the two optimality inequalities gives
$(c' - c)(q(a') - q(a)) \ge 0$. For more candidates, a choice in $C'$ that lies in $C$ is the
unique choice in $C$, and a choice outside $C$ has a score at most that of the choice in $C$. The
laws of the Gumbel choices are the logit choice probabilities of Gumbel shocks.

## References

* [D. Acemoglu and P. D. Azar, *Endogenous production networks* (Appendix A, the proof of Lemma 4,
  which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973), p.
  79)][acemoglu2020endogenous] (not read; unverified).
* I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with
  Gumbel*, ICLR 2022, Section 3.3, Eq. (7), and Appendix B, Eqs. (16)–(18) (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.SameNoiseImprovement

open Real Finset MeasureTheory ProbabilityTheory

variable {A : Type*}

/-! ### Every outcome -/

/-- **Adding a strictly increasing function of the values to the scores never picks an action of
lower value.** Let $z$ and $q$ be real functions on a set of actions,
$\sigma : \mathbb{R} \to \mathbb{R}$ strictly increasing, and $C$ a set of candidate actions. Let
$a_0 \in C$ with $z(b) \le z(a_0)$ for every $b \in C$, and $a_1 \in C$ with
$z(b) + \sigma(q(b)) \le z(a_1) + \sigma(q(a_1))$ for every $b \in C$. Then $q(a_0) \le q(a_1)$.

Source: for Gumbel scores, a monotonically increasing transform of the action values and the actions
of largest scores as candidates, this comparison for every outcome of the noise is Eq. (7) of I.
Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with Gumbel*,
ICLR 2022, Section 3.3, proved in Appendix B, Eqs. (16)–(18) (not read; unverified). Derived here:
the form for any real scores and any set of candidates. -/
theorem same_noise_improvement {z q : A → ℝ} {σ : ℝ → ℝ} (hσ : StrictMono σ) {C : Set A}
    {a₀ a₁ : A} (ha₀ : a₀ ∈ C) (h₀ : ∀ b ∈ C, z b ≤ z a₀) (ha₁ : a₁ ∈ C)
    (h₁ : ∀ b ∈ C, z b + σ (q b) ≤ z a₁ + σ (q a₁)) : q a₀ ≤ q a₁ := by
  have e1 := h₁ a₀ ha₀
  have e2 := h₀ a₁ ha₁
  exact hσ.le_iff_le.1 (by linarith)

/-- **With estimated values, the loss is at most twice the error.** Let $z$, $q$ and $q'$ be real
functions on a set of actions, $\sigma : \mathbb{R} \to \mathbb{R}$ strictly increasing, and $C$
a set of candidate actions. Let $a_0 \in C$ with $z(b) \le z(a_0)$ for every $b \in C$, and
$a_1 \in C$ with $z(b) + \sigma(q'(b)) \le z(a_1) + \sigma(q'(a_1))$ for every $b \in C$. If
$|q'(a_0) - q(a_0)| \le \varepsilon$ and $|q'(a_1) - q(a_1)| \le \varepsilon$, then
$q(a_0) - 2 \varepsilon \le q(a_1)$.

Source: derived here. The setting, the same noises with estimated action values, is that of I.
Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with Gumbel*,
ICLR 2022 (not read; unverified). -/
theorem same_noise_improvement_of_estimate {z q q' : A → ℝ} {σ : ℝ → ℝ} (hσ : StrictMono σ)
    {C : Set A} {a₀ a₁ : A} (ha₀ : a₀ ∈ C) (h₀ : ∀ b ∈ C, z b ≤ z a₀) (ha₁ : a₁ ∈ C)
    (h₁ : ∀ b ∈ C, z b + σ (q' b) ≤ z a₁ + σ (q' a₁)) {ε : ℝ}
    (hε₀ : |q' a₀ - q a₀| ≤ ε) (hε₁ : |q' a₁ - q a₁| ≤ ε) : q a₀ - 2 * ε ≤ q a₁ := by
  have h := same_noise_improvement hσ ha₀ h₀ ha₁ h₁
  have h2 := abs_le.1 hε₀
  have h3 := abs_le.1 hε₁
  linarith

/-! ### More weight on the values, more candidates -/

/-- **More weight on the values never picks an action of lower value.** Let $z$ and $q$ be real
functions on a set of actions, $C$ a set of candidate actions and $c < c'$ real numbers. Let
$a \in C$ with $z(b) + c\, q(b) \le z(a) + c\, q(a)$ for every $b \in C$, and $a' \in C$ with
$z(b) + c'\, q(b) \le z(a') + c'\, q(a')$ for every $b \in C$. Then $q(a) \le q(a')$.

Source: derived here. -/
theorem more_weight_improvement {z q : A → ℝ} {c c' : ℝ} (hcc' : c < c') {C : Set A} {a a' : A}
    (ha : a ∈ C) (h : ∀ b ∈ C, z b + c * q b ≤ z a + c * q a) (ha' : a' ∈ C)
    (h' : ∀ b ∈ C, z b + c' * q b ≤ z a' + c' * q a') : q a ≤ q a' := by
  have e1 := h a' ha'
  have e2 := h' a ha
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- **More candidates of lower scores never pick an action of lower value.** Let $z$ and $q$ be
real functions on a set of actions, $\sigma : \mathbb{R} \to \mathbb{R}$ strictly increasing, and
$C \subseteq C'$ sets of candidate actions such that $z(b) \le z(x)$ for every $b \in C'
\setminus C$ and every $x \in C$. Let $a \in C$ with $z(b) + \sigma(q(b)) < z(a) + \sigma(q(a))$
for every $b \in C$ other than $a$, and $a' \in C'$ with
$z(b) + \sigma(q(b)) \le z(a') + \sigma(q(a'))$ for every $b \in C'$. Then $q(a) \le q(a')$.

Source: derived here. Candidates given by the $k$ largest scores are those of the sampling without
replacement with Gumbel noises in I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy
Improvement by Planning with Gumbel*, ICLR 2022 (not read; unverified). -/
theorem more_candidates_improvement {z q : A → ℝ} {σ : ℝ → ℝ} (hσ : StrictMono σ)
    {C C' : Set A} (hCC' : C ⊆ C') (hz : ∀ b ∈ C' \ C, ∀ x ∈ C, z b ≤ z x) {a a' : A}
    (ha : a ∈ C) (h : ∀ b ∈ C, b ≠ a → z b + σ (q b) < z a + σ (q a)) (ha' : a' ∈ C')
    (h' : ∀ b ∈ C', z b + σ (q b) ≤ z a' + σ (q a')) : q a ≤ q a' := by
  by_cases hC : a' ∈ C
  · -- The choice in the larger set lies in the smaller one: it is the unique choice there.
    by_contra hlt
    have hne : a' ≠ a := by
      rintro rfl
      exact hlt le_rfl
    have e1 := h a' hC hne
    have e2 := h' a (hCC' ha)
    linarith
  · have e1 := hz a' ⟨ha', hC⟩ a ha
    have e2 := h' a (hCC' ha)
    exact hσ.le_iff_le.1 (by linarith)

/-! ### In mean, and with Gumbel noises -/

section Mean

variable [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Adding a strictly increasing function of the values to random scores never lowers the mean
value of the choice.** Let the actions form a finite set with measurable singletons, let
$(\Omega, P)$ be a probability space, $q$ a real function on the actions,
$\sigma : \mathbb{R} \to \mathbb{R}$ strictly increasing, and, for every $\omega \in \Omega$,
$z_\omega$ a real function on the actions and $C_\omega$ a set of candidate actions. Let $a_0, a_1$
be measurable maps from $\Omega$ to the actions such that, for every $\omega$,
$a_0(\omega) \in C_\omega$ with $z_\omega(b) \le z_\omega(a_0(\omega))$ for every $b \in C_\omega$,
and $a_1(\omega) \in C_\omega$ with
$z_\omega(b) + \sigma(q(b)) \le z_\omega(a_1(\omega)) + \sigma(q(a_1(\omega)))$ for every
$b \in C_\omega$. Then $\mathbb{E}\, q(a_0) \le \mathbb{E}\, q(a_1)$.

Source: for Gumbel noises, the actions of largest scores as candidates and a monotonically
increasing transform of correct values, this is the policy improvement guarantee of planning with
Gumbel noises of I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by
Planning with Gumbel*, ICLR 2022, Section 3.3, Eq. (7), stated there also for expectations and
proved in Appendix B, Eqs. (16)–(18) (not read; unverified). Derived here: any measurable random
scores and sets of candidates. -/
theorem mean_improvement {z : Ω → A → ℝ} {q : A → ℝ} {σ : ℝ → ℝ} (hσ : StrictMono σ)
    {C : Ω → Set A} {a₀ a₁ : Ω → A} (hm₀ : Measurable a₀) (hm₁ : Measurable a₁)
    (ha₀ : ∀ ω, a₀ ω ∈ C ω) (h₀ : ∀ ω, ∀ b ∈ C ω, z ω b ≤ z ω (a₀ ω)) (ha₁ : ∀ ω, a₁ ω ∈ C ω)
    (h₁ : ∀ ω, ∀ b ∈ C ω, z ω b + σ (q b) ≤ z ω (a₁ ω) + σ (q (a₁ ω))) :
    ∫ ω, q (a₀ ω) ∂P ≤ ∫ ω, q (a₁ ω) ∂P := by
  have := Fintype.ofFinite A
  have hq : Measurable q := measurable_of_countable q
  have hint : ∀ a : Ω → A, Measurable a → Integrable (fun ω => q (a ω)) P := fun a ha =>
    Integrable.of_bound (hq.comp ha).aestronglyMeasurable (∑ b, |q b|)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]
        exact single_le_sum (f := fun b => |q b|) (fun b _ => abs_nonneg _) (mem_univ _))
  exact integral_mono (hint a₀ hm₀) (hint a₁ hm₁) fun ω =>
    same_noise_improvement hσ (ha₀ ω) (h₀ ω) (ha₁ ω) (h₁ ω)

end Mean

section Gumbel

variable [Fintype A] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Gumbel noises: the laws of the two choices, and the choice with values is never worse.**
Let the actions form a finite nonempty set, let $\ell$ and $q$ be real
functions on it, $c \ge 0$, and let $G(a)$, for the actions $a$, be independent random variables
on a probability space, each with the distribution function $x \mapsto \exp(-e^{-x})$. Let
$\pi(a) = e^{\ell(a)} / \sum_b e^{\ell(b)}$. Then:

1. for every action $a$, the probability that $\ell(b) + G(b) < \ell(a) + G(a)$ for every
   $b \ne a$ is $\pi(a)$;
2. for every action $a$, the probability that $\ell(b) + c\, q(b) + G(b) < \ell(a) + c\, q(a) +
   G(a)$ for every $b \ne a$ is $\pi(a) e^{c q(a)} / \sum_b \pi(b) e^{c q(b)}$;
3. almost surely, $\ell + c\, q + G$ has a unique maximizer;
4. for every outcome $\omega$ and all actions $a_0, a_1$, if $a_0$ maximizes $\ell + G(\omega)$
   and $a_1$ is the unique maximizer of $\ell + c\, q + G(\omega)$, then $q(a_0) \le q(a_1)$.

Source: items 1–3 are the case of scale $1$ of a known result, applied to $\ell$ and to $\ell + c\,
q$: [D. Acemoglu and P. D. Azar, *Endogenous production networks* (Appendix A, the proof of Lemma 4,
which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973), p.
79)][acemoglu2020endogenous] (not read; unverified). For $c > 0$, item 4 is the comparison of Eq.
(7) of I. Danihelka, A. Guez, J. Schrittwieser and D. Silver, *Policy Improvement by Planning with
Gumbel*, ICLR 2022, Section 3.3, proved in Appendix B, Eqs. (16)–(18) (not read; unverified), with
all the actions as candidates and the transform $x \mapsto c x$. Derived here: the case $c = 0$ of
item 4, with its proof. -/
theorem gumbel_coupling [Nonempty A] (ℓ q : A → ℝ) {c : ℝ} (hc : 0 ≤ c) (G : A → Ω → ℝ)
    (hmeas : ∀ a, Measurable (G a)) (hind : iIndepFun G P)
    (hcdf : ∀ a x, cdf (P.map (G a)) x = gumbelCDF 0 1 x) :
    (∀ a, P.real {ω | ∀ b, b ≠ a → ℓ b + G b ω < ℓ a + G a ω} = softmax ℓ a) ∧
    (∀ a, P.real {ω | ∀ b, b ≠ a → ℓ b + c * q b + G b ω < ℓ a + c * q a + G a ω} =
      softmax ℓ a * exp (c * q a) / ∑ b, softmax ℓ b * exp (c * q b)) ∧
    (∀ᵐ ω ∂P, ∃! a₁, ∀ b, ℓ b + c * q b + G b ω ≤ ℓ a₁ + c * q a₁ + G a₁ ω) ∧
    ∀ ω a₀ a₁, (∀ b, ℓ b + G b ω ≤ ℓ a₀ + G a₀ ω) →
      (∀ b, b ≠ a₁ → ℓ b + c * q b + G b ω < ℓ a₁ + c * q a₁ + G a₁ ω) → q a₀ ≤ q a₁ := by
  refine ⟨fun a => ?_, fun a => ?_, (logit_choice_probabilities_of_gumbel
    (fun b => ℓ b + c * q b) one_pos G hmeas hind hcdf).1, fun ω a₀ a₁ h₀ h₁ => ?_⟩
  · have h := (logit_choice_probabilities_of_gumbel ℓ one_pos G hmeas hind hcdf).2 a
    simp only [div_one] at h
    rw [h, softmax]
  · have h := (logit_choice_probabilities_of_gumbel (fun b => ℓ b + c * q b) one_pos G hmeas
      hind hcdf).2 a
    simp only [div_one] at h
    rw [h]
    have hS := sum_exp_pos ℓ
    have hsum : ∑ b, softmax ℓ b * exp (c * q b) = (∑ b, exp (ℓ b + c * q b)) / ∑ b, exp (ℓ b) := by
      rw [sum_div]
      refine sum_congr rfl fun b _ => ?_
      rw [softmax, exp_add]
      ring
    rw [hsum, softmax, exp_add]
    field_simp
  · rcases hc.lt_or_eq with hc | hc
    · refine same_noise_improvement (z := fun b => ℓ b + G b ω) (σ := fun x => c * x)
        (strictMono_mul_left_of_pos hc) (C := Set.univ) (Set.mem_univ _) (fun b _ => h₀ b)
        (Set.mem_univ _) fun b _ => ?_
      by_cases hb : b = a₁
      · rw [hb]
      · have := h₁ b hb
        linarith
    · -- Without weight on the values the two choices coincide.
      subst hc
      by_contra hlt
      have hne : a₀ ≠ a₁ := by
        rintro rfl
        exact hlt le_rfl
      have e1 := h₁ a₀ hne
      have e2 := h₀ a₁
      simp only [zero_mul, add_zero] at e1
      linarith

end Gumbel

end Cslib.MachineLearning.SameNoiseImprovement
