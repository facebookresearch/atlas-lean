/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.LanguageModels.RoundedLogits
import CSLibExt.Crypto.Privacy.Exponential
import MathlibExt.InformationTheory.HybridPathVariation
import MathlibExt.Probability.BoundedTiltVariationEnvelope

/-!
# A language model with rounded logits: examples

Exact cases of the bounds for a language model with rounded logits, each theorem of the module
called at least once:

* `constant_errors_change_nothing`: the same error for every token, with the bounds at $D = 0$;
* `one_token_vocabulary`: a single token, where errors of any size change nothing;
* `exact_logits_drawn_at_random`: random logits equal to the exact ones with probability one,
  $\varepsilon = 0$;
* `fair_coins_one_token`: the coins of the lower bound with one toss, between the lower and the
  upper bound;
* `one_twentieth_any_errors` and `one_twentieth_fresh_errors`: $\varepsilon = 1/20$, with $16$ and
  $4096$ tokens;
* `independent_rounding_of_two_logits`: the grid of step $1/10$ with independent rounding at random,
  $1/800$ against $1/12800$;
* `tanh_bound_is_reached`: two tokens at which the bound $\tanh(D/4)$ is reached, through the
  equality case of the bound for reweighted laws;
* `ratio_bound_as_exponential_mechanism`: the bound on the ratios from the differential privacy of
  the exponential mechanism;
* `one_step_hybrid_path`: one token, through the bound of the total variation along a path.
-/

namespace CSLibExtTest.MachineLearning.LanguageModels.RoundedLogits

open MeasureTheory ProbabilityTheory InformationTheory Finset Real
open Cslib.MachineLearning.LanguageModels.RoundedLogits
open MathlibExt.Probability.MarkovMixing (tvDist)
open Cslib.MachineLearning.TokenLevelKL (seqLaw)

/-- **Adding the same error $c$ to every logit leaves the softmax law unchanged: the divergence and
the total variation are $0$.** Let $V$ be a finite nonempty set of tokens, $z \in \mathbb{R}^V$ and
$c$ a real number, and let $p$ and $q$ be the softmax laws of $z$ and of $z + c$. Then $q = p$, the
Kullback–Leibler divergence of $p$ from $q$ is $0$ and $\frac12 \sum_a |p(a) - q(a)| = 0$. -/
theorem constant_errors_change_nothing {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (z : V → ℝ) (c : ℝ) :
    softmax (z + fun _ => c) = softmax z ∧
    klDiv (softmaxPMF z).toMeasure (softmaxPMF (z + fun _ => c)).toMeasure = 0 ∧
    tvDist (softmax z) (softmax (z + fun _ => c)) = 0 := by
  have h := logit_errors_one_token z (fun _ => c) (D := 0) fun a b => by simp
  refine ⟨funext fun a => softmax_add_const z c a, ?_, ?_⟩
  · simpa using h.2.1
  · refine le_antisymm ?_ ?_
    · simpa using h.2.2.2
    · rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
      positivity

/-- **With a single token, errors of any size change nothing: both divergences and the total
variation are $0$.** Let the set of tokens have one element, and let $z$ and $e$ be any logits and
errors. With $p$ and $q$ the softmax laws of $z$ and of $z + e$, both Kullback–Leibler divergences
between $p$ and $q$ are $0$ and $\frac12 \sum_a |p(a) - q(a)| = 0$. -/
theorem one_token_vocabulary (z e : Unit → ℝ) :
    klDiv (softmaxPMF z).toMeasure (softmaxPMF (z + e)).toMeasure = 0 ∧
    klDiv (softmaxPMF (z + e)).toMeasure (softmaxPMF z).toMeasure = 0 ∧
    tvDist (softmax z) (softmax (z + e)) = 0 := by
  have h := logit_errors_one_token z e (D := 0) fun a b => by simp [Subsingleton.elim a b]
  refine ⟨by simpa using h.2.1, by simpa using h.2.2.1, le_antisymm ?_ ?_⟩
  · simpa using h.2.2.2
  · rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
    positivity

/-- **If the random logits are the exact logits $z$ with probability one, the mean of their softmax
law is the softmax law of $z$.** Let $V$ be a finite nonempty set of tokens and
$z \in \mathbb{R}^V$, and let the random logits be $z$ with probability one, so that their errors
are at most $0$. Then for every token $a$ the mean of the softmax probability of $a$ is
$e^{z(a)}/\sum_b e^{z(b)}$. -/
theorem exact_logits_drawn_at_random {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (z : V → ℝ) (a : V) :
    (averagedPMF ⟨Measure.dirac z, inferInstance⟩ a).toReal = softmax z a := by
  have h := mean_zero_errors_one_token z ⟨Measure.dirac z, inferInstance⟩ (ε := 0)
    (fun b => by simp [integral_dirac]) (by simp [ae_dirac_eq])
  have h1 := (h.1 a).1
  have h2 := (h.1 a).2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    exp_zero, one_mul, mul_zero] at h1 h2
  linarith

/-- **For one toss and $\varepsilon \ge 0$, a fair coin and the coin with the logits $\varepsilon$
and $-\varepsilon$ are at total variation between $1 - e^{-q^2/2}$ and $\varepsilon/2$, with
$q = \tanh(\varepsilon)/2$.** Let $P$ be the law of one toss of a fair coin, the softmax law of the
logits $0$ and $0$, and $Q$ the law of one toss of the coin with the logits $\varepsilon$ for heads
and $-\varepsilon$ for tails, $\varepsilon \ge 0$. With $q = \tanh(\varepsilon)/2$,
$1 - e^{-q^2/2} \le \frac12 \sum_o |P(o) - Q(o)| \le \varepsilon/2$. -/
theorem fair_coins_one_token (ε : ℝ) (hε : 0 ≤ ε) :
    1 - exp (-((tanh ε / 2) ^ 2 / 2)) ≤
      tvDist (fun o => (seqLaw (fun _ _ => softmaxPMF fun _ : Bool => (0 : ℝ)) 1 o).toReal)
        (fun o => (seqLaw (fun _ _ => softmaxPMF fun b : Bool => if b then ε else -ε) 1
          o).toReal) ∧
    tvDist (fun o => (seqLaw (fun _ _ => softmaxPMF fun _ : Bool => (0 : ℝ)) 1 o).toReal)
        (fun o => (seqLaw (fun _ _ => softmaxPMF fun b : Bool => if b then ε else -ε) 1
          o).toReal) ≤ ε / 2 := by
  have h3 := (fair_coins_against_shifted_logits ε 1).2
  have h2 := (logit_errors_many_tokens (fun _ _ => fun _ : Bool => (0 : ℝ))
    (fun _ _ => fun b : Bool => if b then ε else -ε) (ε := ε)
    (fun t h b => by cases b <;> simp [abs_of_nonneg hε]) 1).2.2
  have hfun : (fun _ : Bool => (0 : ℝ)) + (fun b : Bool => if b then ε else -ε) =
      fun b => if b then ε else -ε := by
    funext b
    simp
  simp only [hfun, Nat.cast_one, Real.sqrt_one, mul_one] at h2
  simp only [Nat.cast_one, one_mul] at h3
  exact ⟨h3, h2⟩

/-- **For errors at most $1/20$ after every beginning, the law of the first $16$ tokens is within
$1/10$ of the exact law in total variation.** Let $V$ be a finite nonempty set of tokens and, for
every beginning $h$, $z_h, e_h \in \mathbb{R}^V$ with $|e_h(a)| \le 1/20$ for every token $a$. Let
$P$ and $Q$ be the laws of the first $16$ tokens drawn one at a time from the softmax laws of $z_h$
and of $z_h + e_h$. Then $\frac12 \sum_o |P(o) - Q(o)| \le 1/10$. -/
theorem one_twentieth_any_errors {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (z e : (t : ℕ) → (Fin t → V) → V → ℝ)
    (he : ∀ t h a, |e t h a| ≤ 1 / 20) :
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) 16 o).toReal)
        (fun o => (seqLaw (fun t h => softmaxPMF (z t h + e t h)) 16 o).toReal) ≤ 1 / 10 := by
  have h := (logit_errors_many_tokens z e he 16).2.2
  have h16 : √((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h16] at h
  linarith

/-- **For random logits with mean the exact logits and errors at most $1/20$ almost surely after
every beginning, the law of the first $4096$ tokens drawn from the mean softmax laws is within
$1/10$ of the exact law in total variation.** Let $V$ be a finite nonempty set of tokens and, for
every beginning $h$, $z_h \in \mathbb{R}^V$ and a probability law $\rho_h$ of random logits $r$ with
$\mathbb{E}[r(a)] = z_h(a)$ and, almost surely, $|r(a) - z_h(a)| \le 1/20$ for every token $a$. Let
$P$ be the law of the first $4096$ tokens drawn one at a time from the softmax laws of $z_h$, and
$R$ the law of the first $4096$ tokens drawn from the laws
$\bar p_h(a) = \mathbb{E}[e^{r(a)}/\sum_b e^{r(b)}]$, $r$ drawn from $\rho_h$. Then
$\frac12 \sum_o |P(o) - R(o)| \le 1/10$. -/
theorem one_twentieth_fresh_errors {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (z : (t : ℕ) → (Fin t → V) → V → ℝ)
    (ρ : (t : ℕ) → (Fin t → V) → ProbabilityMeasure (V → ℝ))
    (hmean : ∀ t h a, ∫ r, r a ∂(ρ t h : Measure (V → ℝ)) = z t h a)
    (hbound : ∀ t h, ∀ᵐ r ∂(ρ t h : Measure (V → ℝ)), ∀ a, |r a - z t h a| ≤ 1 / 20) :
    tvDist (fun o => (seqLaw (fun t h => softmaxPMF (z t h)) 4096 o).toReal)
        (fun o => (seqLaw (fun t h => averagedPMF (ρ t h)) 4096 o).toReal) ≤ 1 / 10 := by
  have h := (fresh_mean_zero_errors_many_tokens z ρ hmean hbound 4096).2.2
  have h64 : √((4096 : ℕ) : ℝ) = 64 := by
    rw [show ((4096 : ℕ) : ℝ) = 64 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h64] at h
  linarith

open Cslib.Algorithms.Lean.FloatingPoint.StochasticRounding (law) in
/-- **For two tokens with fixed logits, the grid of step $1/10$ and the two logits rounded at random
independently of each other, the bound on the divergence of the law of the first $T$ tokens is
$T/800$ for rounding to a nearest point and $T/12800$ for rounding at random.** Let the two tokens
have the logits $z_0$ after every beginning, let $g = 1/10$, and let the random logits $r$ be drawn
with independent coordinates, $r(a)$ taking the value $u = g\lceil z_0(a)/g \rceil$ with probability
$(z_0(a) - \ell)/(u - \ell)$, where $\ell = g\lfloor z_0(a)/g \rfloor$, and $\ell$ otherwise, or
$z_0(a)$ when it is on the grid. Let $P$, $N$ and $R$ be the laws of the first $T$ tokens drawn one
at a time from the softmax law of $z_0$, from the softmax law of the logits
$g\,\mathrm{round}(z_0(a)/g)$, and from the mean of the softmax law of $r$. Then the
Kullback–Leibler divergences satisfy $\mathrm{KL}(P \,\|\, N) \le T/800$ and
$\mathrm{KL}(P \,\|\, R) \le T/12800$, and $1/12800 < 1/800$. -/
theorem independent_rounding_of_two_logits (z0 : Bool → ℝ) (T : ℕ) :
    let g : ℝ := 1 / 10
    let ρ : ProbabilityMeasure (Bool → ℝ) := ⟨Measure.pi fun a : Bool =>
      (law (z0 a) (g * ⌊z0 a / g⌋) (g * ⌈z0 a / g⌉) : Measure ℝ), by
        have : ∀ a, IsProbabilityMeasure (law (z0 a) (g * ⌊z0 a / g⌋) (g * ⌈z0 a / g⌉)) :=
          fun a => by unfold law; infer_instance
        infer_instance⟩
    klDiv (seqLaw (fun _ _ => softmaxPMF z0) T).toMeasure
        (seqLaw (fun _ _ => softmaxPMF fun a => g * round (z0 a / g)) T).toMeasure ≤
      ENNReal.ofReal (T * (1 / 800)) ∧
    klDiv (seqLaw (fun _ _ => softmaxPMF z0) T).toMeasure
        (seqLaw (fun _ _ => averagedPMF ρ) T).toMeasure ≤ ENNReal.ofReal (T * (1 / 12800)) ∧
    (1 : ℝ) / 12800 < 1 / 800 := by
  intro g ρ
  have hprob : ∀ a, IsProbabilityMeasure (law (z0 a) (g * ⌊z0 a / g⌋) (g * ⌈z0 a / g⌉)) :=
    fun a => by unfold law; infer_instance
  have hρ : ∀ (t : ℕ) (h : Fin t → Bool) a, (ρ : Measure (Bool → ℝ)).map (fun r => r a) =
      law (z0 a) (g * ⌊z0 a / g⌋) (g * ⌈z0 a / g⌉) := fun t h a => by
    change (Measure.pi fun a : Bool =>
      (law (z0 a) (g * ⌊z0 a / g⌋) (g * ⌈z0 a / g⌉) : Measure ℝ)).map (Function.eval a) = _
    rw [Measure.pi_map_eval]
    simp [measure_univ]
  have h := rounding_to_a_grid (fun _ _ => z0) (g := g) (by norm_num) (fun _ _ => ρ) hρ T
  have hg1 : g ^ 2 / 8 = 1 / 800 := by norm_num
  have hg2 : 25 * g ^ 4 / 32 = 1 / 12800 := by norm_num
  rw [hg1] at h
  rw [hg2] at h
  exact ⟨h.1, h.2.2.1, by norm_num⟩

-- The softmax of `z + e` is the softmax of `z` reweighted by `exp e` and normalized.
private theorem softmax_add_eq' {V : Type*} [Fintype V] [Nonempty V] (z e : V → ℝ) (a : V) :
    softmax (z + e) a = softmax z a * exp (e a) / ∑ b, softmax z b * exp (e b) := by
  have hS := (sum_exp_pos z).ne'
  simp only [softmax, Pi.add_apply, exp_add, div_mul_eq_mul_div, ← sum_div]
  rw [div_div_div_cancel_right₀ hS]

/-- **For $D > 0$, the logits $D/2$ and $0$ of two tokens with the errors $0$ and $D$ have softmax
laws at total variation exactly $\tanh(D/4)$, so the bound on the total variation for errors with
$e(a) - e(b) \le D$ is reached.** Let the two tokens have the logits $z = (D/2, 0)$ and the errors
$e = (0, D)$, with $D > 0$, and let $p$ and $q$ be the softmax laws of $z$ and of
$z + e = (D/2, D)$. Then $\frac12 \sum_a |p(a) - q(a)| = \tanh(D/4)$. -/
theorem tanh_bound_is_reached {D : ℝ} (hD : 0 < D) :
    tvDist (softmax fun b : Bool => if b then D / 2 else 0)
        (softmax ((fun b : Bool => if b then D / 2 else 0) + fun b => if b then 0 else D)) =
      tanh (D / 4) := by
  set z : Bool → ℝ := fun b => if b then D / 2 else 0 with hz
  set e : Bool → ℝ := fun b => if b then 0 else D with he
  set E := exp (D / 2) with hE
  have hE1 : 1 < E := one_lt_exp_iff.2 (by linarith)
  have hED : exp D = E ^ 2 := by rw [hE, ← exp_nat_mul]; push_cast; ring_nf
  have hpt : softmax z true = E / (E + 1) := by
    simp [softmax, hz, hE]
  have hpf : softmax z false = 1 / (E + 1) := by
    simp [softmax, hz, hE]
  have hmean : ∑ b, softmax z b * exp (e b) = 1 * E := by
    rw [Fintype.sum_bool, hpt, hpf]
    simp only [he, ite_true, Bool.false_eq_true, ite_false, exp_zero, hED]
    field_simp
    ring
  have htv : tvDist (softmax z) (softmax (z + e)) =
      MathlibExt.Probability.BoundedTiltVariationEnvelope.variation (softmax z)
        (fun b => exp (e b)) := by
    rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
      MathlibExt.Probability.BoundedTiltVariationEnvelope.variation]
    refine congrArg (· / 2) (sum_congr rfl fun b _ => ?_)
    rw [abs_sub_comm, softmax_add_eq']
  have hcap : ∀ b, (1 : ℝ) ^ 2 ≤ exp (e b) ∧ exp (e b) ≤ E ^ 2 := fun b => by
    cases b <;> simp only [he, ite_true, Bool.false_eq_true, ite_false, exp_zero, one_pow,
      ← hED] <;> constructor <;> nlinarith [one_le_exp hD.le]
  have henv := (MathlibExt.Probability.BoundedTiltVariationEnvelope.envelope (softmax z)
    (fun b => exp (e b)) 1 E one_pos hE1 (fun b => (softmax_pos z b).le) (sum_softmax z)
    hcap).2.2
  have hends : ∀ b, 0 < softmax z b → exp (e b) = 1 ^ 2 ∨ exp (e b) = E ^ 2 := fun b _ => by
    cases b <;> simp [he, ← hED]
  rw [htv, henv ⟨hmean, hends⟩, tanh_eq]
  have h2 : E = exp (D / 4) * exp (D / 4) := by rw [hE, ← exp_add]; ring_nf
  have h3 : exp (D / 4) * exp (-(D / 4)) = 1 := by rw [← exp_add]; simp
  rw [div_eq_div_iff (by linarith) (by positivity), h2]
  linear_combination (2 * exp (D / 4)) * h3

open Cslib.Crypto.Privacy in
/-- **For $D > 0$ and errors with $|e(a)| \le D/2$, the bound $q(a) \le e^{D} p(a)$ on the softmax
laws $p$ of $z$ and $q$ of $z + e$ follows from the differential privacy of the exponential
mechanism with sensitivity bound $D/2$ and privacy parameter $D$.** Let $V$ be a finite nonempty set
of tokens, $z, e \in \mathbb{R}^V$, $D > 0$ and $|e(a)| \le D/2$ for every token $a$. The
exponential mechanism with privacy parameter $D$, sensitivity bound $D/2$ and scores $z + e$ and $z$
of two neighbouring databases outputs $a$ with the softmax probabilities of $z + e$ and of $z$. Then
$e^{z(a) + e(a)}/\sum_b e^{z(b) + e(b)} \le e^{D} e^{z(a)}/\sum_b e^{z(b)}$ for every token $a$. -/
theorem ratio_bound_as_exponential_mechanism {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (z e : V → ℝ) {D : ℝ} (hD : 0 < D)
    (he : ∀ a, |e a| ≤ D / 2) (a : V) :
    softmax (z + e) a ≤ exp D * softmax z a := by
  let u : Bool → V → ℝ := fun x => if x then z + e else z
  have hu : ∀ ⦃x y : Bool⦄, (fun x y => x = true ∧ y = false) x y → ∀ r,
      |u x r - u y r| ≤ D / 2 := by
    rintro x y ⟨rfl, rfl⟩ r
    simpa [u] using he r
  have hdp := expMechanism_differentiallyPrivate hD.le (by linarith : 0 < D / 2) hu
  have hprob : ∀ x r, expMechProb D (D / 2) u x r = softmax (u x) r := fun x r => by
    have h1 : ∀ y : ℝ, D * y / (2 * (D / 2)) = y := fun y => by field_simp
    unfold expMechProb expMechWeight softmax
    simp_rw [h1]
  have key := hdp (x := true) (y := false) ⟨rfl, rfl⟩ {a} (measurableSet_singleton a)
  rw [add_zero, expMechanism_apply, expMechanism_apply] at key
  have hsum : ∀ f : V → ℝ, ∑ r, ({a} : Set V).indicator f r = f a := fun f => by
    rw [Fintype.sum_eq_single a fun r hr => Set.indicator_of_notMem (by simpa using hr) f]
    exact Set.indicator_of_mem (Set.mem_singleton a) f
  rw [hsum, hsum, hprob, hprob] at key
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (exp_pos _).le (softmax_pos _ _).le)] at key
  simpa [u] using key

/-- **For texts of one token and errors at most $\varepsilon$ in absolute value, the bound on the
total variation along a path of next-token laws gives at most $\tanh(\varepsilon/2)$.** Let $V$ be a
finite nonempty set of tokens and $z, e \in \mathbb{R}^V$ with $|e(a)| \le \varepsilon$ for every
token $a$, and let $p$ and $q$ be the softmax laws of $z$ and of $z + e$. Then
$\frac12 \sum_{w} |p(w_0) - q(w_0)| \le \tanh(\varepsilon/2)$, the sum over the texts $w$ of one
token $w_0$. -/
theorem one_step_hybrid_path {V : Type*} [Fintype V] [Nonempty V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (z e : V → ℝ) {ε : ℝ} (he : ∀ a, |e a| ≤ ε) :
    (∑ w : Fin 1 → V, |softmax z (w 0) - softmax (z + e) (w 0)|) / 2 ≤ tanh (ε / 2) := by
  have h := (InformationTheory.hybrid_path_variation (fun _ => softmax z)
    (fun _ => softmax (z + e)) (fun _ x => (softmax_pos z x).le)
    (fun _ x => (softmax_pos _ x).le) (fun _ => sum_softmax z) (fun _ => sum_softmax _)
    1 []).2.2
  have hD : ∀ a b, e a - e b ≤ 2 * ε := fun a b => by
    have h1 := abs_le.1 (he a)
    have h2 := abs_le.1 (he b)
    linarith
  have h1 := (logit_errors_one_token z e hD).2.2.2
  rw [show 2 * ε / 4 = ε / 2 by ring,
    MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two] at h1
  change (∑ w : Fin 1 → V, |softmax z (w 0) * 1 - softmax (z + e) (w 0) * 1|) / 2 ≤
    (∑ x, |softmax z x - softmax (z + e) x|) / 2 + ∑ x, softmax z x * 0 at h
  simp only [mul_one, mul_zero, sum_const_zero, add_zero] at h
  exact h.trans h1

end CSLibExtTest.MachineLearning.LanguageModels.RoundedLogits
