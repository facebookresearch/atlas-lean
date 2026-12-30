/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Almost-sure and mean-square stability of stochastic gradient descent at an interpolating minimum

At a minimum where every example is fitted exactly, stochastic gradient descent on one coordinate
multiplies the distance to the minimum by $1 - \eta h$ at each step, where $\eta$ is the step and
$h$ the curvature of the example drawn. Is it stable exactly when its mean square is? No. For
independent identically distributed curvatures and a start other than $0$, the mean square is
multiplied by $\mathbb{E}(1 - \eta h)^2$ at each step, while almost every run has the rate
$\mathbb{E} \log |1 - \eta h|$ when $\eta h$ never equals $1$ and $\log |1 - \eta h|$ is integrable,
and the two conditions for convergence to $0$ differ. With curvatures $1$ and $9$ drawn with
probability $1/2$ each, the step $\eta = 19/20$ gives from $x_0 = 1$ the mean square $(11401/400)^t$
while almost every run tends to $0$.

Throughout, $\mu$ is a probability measure on $\Omega$, $h_t : \Omega \to \mathbb{R}$ are
independent and identically distributed curvatures, $\eta$ and $x_0$ are real numbers, and
$x_{t+1} = (1 - \eta h_t) x_t$, starting from $x_0$.

* `mean_square`: if every $h_t$ is measurable, then
  $\mathbb{E}[x_t^2] = x_0^2\, (\mathbb{E}[(1 - \eta h_0)^2])^t$ for every $t$.
* `almost_sure_rate`: if $x_0 \ne 0$, $\eta h_t \ne 1$ everywhere and $\log |1 - \eta h_0|$ is
  integrable with mean $L$, then for almost every $\omega$: $\frac{1}{t} \log |x_t| \to L$; if
  $L < 0$, then $x_t \to 0$; and if $L > 0$, then $|x_t| \to \infty$.
* `two_curvatures`: for curvatures $1$ and $9$ with probability $1/2$ each, the mean
  $\frac{1}{2}((1 - \eta)^2 + (1 - 9\eta)^2)$ is below $1$ exactly when $0 < \eta < 10/41$; and for
  $\eta \ne 1, 1/9$, the mean $\frac{1}{2}(\log|1 - \eta| + \log|1 - 9\eta|)$ is negative exactly
  when $0 < \eta < (5 - \sqrt 7)/9$ or $(5 + \sqrt 7)/9 < \eta < 10/9$, and positive exactly when
  $\eta < 0$, $(5 - \sqrt 7)/9 < \eta < (5 + \sqrt 7)/9$ or $\eta > 10/9$.

**Reading.** For curvatures $1$ and $9$ with probability $1/2$ each, independent and identically
distributed, and $x_0 \ne 0$: the mean square tends to $0$ exactly for $0 < \eta < 10/41$, and for
$\eta \ne 1, 1/9$ almost every run tends to $0$ when $0 < \eta < (5 - \sqrt 7)/9$ or
$(5 + \sqrt 7)/9 < \eta < 10/9$, and to infinity in absolute value when $\eta < 0$,
$(5 - \sqrt 7)/9 < \eta < (5 + \sqrt 7)/9$ or $\eta > 10/9$. So $\eta = 1/2$ diverges almost surely,
while $\eta = 19/20$ converges almost surely although its mean square grows like $(11401/400)^t$.

## References

* L. Wu, C. Ma and W. E, *How SGD selects the global minima in over-parameterized learning: a
  dynamical stability perspective*, Advances in Neural Information Processing Systems 31 (2018).
* L. Ziyin, B. Li, T. Galanti and M. Ueda, *The probabilistic stability of stochastic gradient
  descent*, arXiv preprint (2023).
-/

@[expose] public section

namespace Cslib.MachineLearning.SGDAlmostSureStability

open MeasureTheory ProbabilityTheory Filter Topology Finset Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

omit [MeasurableSpace Ω] in
-- The run is the start times the product of the factors.
private lemma run_eq_prod {h : ℕ → Ω → ℝ} {η x₀ : ℝ} {x : ℕ → Ω → ℝ} (hx0 : ∀ ω, x 0 ω = x₀)
    (hx : ∀ t ω, x (t + 1) ω = (1 - η * h t ω) * x t ω) (t : ℕ) (ω : Ω) :
    x t ω = x₀ * ∏ s ∈ range t, (1 - η * h s ω) := by
  induction t with
  | zero => simp [hx0]
  | succ t ih =>
    rw [hx, ih, prod_range_succ]
    ring

/-- **For independent identically distributed curvatures, the mean square of stochastic gradient
descent at an interpolating minimum is $x_0^2 (\mathbb{E}[(1 - \eta h)^2])^t$.** Let $\mu$ be a
measure on a measurable space $\Omega$, $h_t : \Omega \to \mathbb{R}$ for $t \in \mathbb{N}$
independent random variables under $\mu$, so that $\mu$ is a probability measure, with the law of
$h_0$, $\eta$ and $x_0$ real numbers, and $x_{t+1}(\omega) = (1 - \eta h_t(\omega)) x_t(\omega)$ for
every $t$ and $\omega$, with $x_0(\omega) = x_0$. Assume that every $h_t$ is measurable. Then
$\mathbb{E}[x_t^2] = x_0^2\, (\mathbb{E}[(1 - \eta h_0)^2])^t$ for every $t$. The integrals follow
the convention that a non-integrable function has integral $0$, so that both sides are $0$ for
$t \ge 1$ when $(1 - \eta h_0)^2$ is not integrable.

Source: in substance, L. Wu, C. Ma and W. E, *How SGD selects the global minima in
over-parameterized learning: a dynamical stability perspective*, Advances in Neural Information
Processing Systems 31 (2018), for the mean-square stability of stochastic gradient descent; written
here for one coordinate, and the proof is derived here. -/
theorem mean_square (h : ℕ → Ω → ℝ) (hmeas : ∀ t, Measurable (h t))
    (hind : iIndepFun h μ) (hid : ∀ t, IdentDistrib (h t) (h 0) μ μ) (η x₀ : ℝ)
    (x : ℕ → Ω → ℝ) (hx0 : ∀ ω, x 0 ω = x₀) (hx : ∀ t ω, x (t + 1) ω = (1 - η * h t ω) * x t ω)
    (t : ℕ) :
    ∫ ω, x t ω ^ 2 ∂μ = x₀ ^ 2 * (∫ ω, (1 - η * h 0 ω) ^ 2 ∂μ) ^ t := by
  have hg : Measurable fun y : ℝ => (1 - η * y) ^ 2 := by fun_prop
  have hsq : ∀ ω, x t ω ^ 2 = x₀ ^ 2 * ∏ s : Fin t, (fun y : ℝ => (1 - η * y) ^ 2) (h s ω) := by
    intro ω
    rw [run_eq_prod hx0 hx, mul_pow, ← prod_pow,
      Fin.prod_univ_eq_prod_range (fun s => (1 - η * h s ω) ^ 2)]
  simp_rw [hsq]
  rw [integral_const_mul]
  have hind' : iIndepFun (fun s : Fin t => h s) μ := hind.precomp Fin.val_injective
  rw [hind'.integral_fun_prod_comp (fun s => (hmeas s).aemeasurable)
    (fun s => hg.aestronglyMeasurable)]
  have hs : ∀ s : Fin t, ∫ ω, (1 - η * h s ω) ^ 2 ∂μ = ∫ ω, (1 - η * h 0 ω) ^ 2 ∂μ :=
    fun s => ((hid s).comp hg).integral_eq
  simp only [hs, prod_const, card_univ, Fintype.card_fin]

/-- **For independent identically distributed curvatures with $\eta h \ne 1$ and $\log |1 - \eta h|$
integrable, almost every run of stochastic gradient descent at an interpolating minimum from
$x_0 \ne 0$ grows or shrinks at the rate $\mathbb{E} \log |1 - \eta h|$.** Let $\mu$ be a measure on
a measurable space $\Omega$, $h_t : \Omega \to \mathbb{R}$ for $t \in \mathbb{N}$ independent random
variables under $\mu$, so that $\mu$ is a probability measure, with the law of $h_0$, $\eta$ and
$x_0$ real numbers, and $x_{t+1}(\omega) = (1 - \eta h_t(\omega)) x_t(\omega)$ for every $t$ and
$\omega$, with $x_0(\omega) = x_0$. Assume that $x_0 \ne 0$, that $\eta h_t(\omega) \ne 1$ for every
$t$ and $\omega$, and that $\log |1 - \eta h_0|$ is integrable, with mean $L$. Then for almost every
$\omega$:

1. $\frac{1}{t} \log |x_t(\omega)| \to L$ as $t \to \infty$;
2. if $L < 0$, then $x_t(\omega) \to 0$;
3. if $L > 0$, then $|x_t(\omega)| \to \infty$.

Source: the strong law of large numbers applied to
$\log |x_t| = \log |x_0| + \sum_{s < t} \log |1 - \eta h_s|$. In substance, that the sign of
$\mathbb{E} \log |1 - \eta h|$ decides the stability in probability of stochastic gradient descent
on one coordinate, also at steps where the mean square diverges, is in L. Ziyin, B. Li, T. Galanti
and M. Ueda, *The probabilistic stability of stochastic gradient descent*, arXiv preprint (2023);
the rate is the Lyapunov exponent of a product of random numbers, as in H. Furstenberg and H.
Kesten, *Products of random matrices*, The Annals of Mathematical Statistics 31 (1960), here in one
dimension. Derived here: the statement for almost every run, with its proof. -/
theorem almost_sure_rate (h : ℕ → Ω → ℝ) (hind : iIndepFun h μ)
    (hid : ∀ t, IdentDistrib (h t) (h 0) μ μ) {η x₀ : ℝ} (hx₀ : x₀ ≠ 0)
    (hne : ∀ t ω, η * h t ω ≠ 1) (hint : Integrable (fun ω => log |1 - η * h 0 ω|) μ)
    (x : ℕ → Ω → ℝ) (hx0 : ∀ ω, x 0 ω = x₀) (hx : ∀ t ω, x (t + 1) ω = (1 - η * h t ω) * x t ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * log |x t ω|) atTop
        (𝓝 (∫ ω, log |1 - η * h 0 ω| ∂μ)) ∧
      (∫ ω, log |1 - η * h 0 ω| ∂μ < 0 → Tendsto (fun t => x t ω) atTop (𝓝 0)) ∧
      (0 < ∫ ω, log |1 - η * h 0 ω| ∂μ → Tendsto (fun t => |x t ω|) atTop atTop) := by
  have hg : Measurable fun y : ℝ => log |1 - η * y| := by fun_prop
  have hslln := strong_law_ae (fun s ω => log |1 - η * h s ω|) hint
    (fun i j hij => (hind.indepFun hij).comp hg hg) (fun i => (hid i).comp hg)
  filter_upwards [hslln] with ω hω
  set L := ∫ ω, log |1 - η * h 0 ω| ∂μ
  have hfac : ∀ s, |1 - η * h s ω| ≠ 0 := fun s => abs_ne_zero.2 (sub_ne_zero.2 (hne s ω).symm)
  have hxne : ∀ t, x t ω ≠ 0 := by
    intro t
    rw [run_eq_prod hx0 hx]
    exact mul_ne_zero hx₀ (prod_ne_zero_iff.2 fun s _ => abs_ne_zero.1 (hfac s))
  have hlog : ∀ t, log |x t ω| = log |x₀| + ∑ s ∈ range t, log |1 - η * h s ω| := by
    intro t
    rw [run_eq_prod hx0 hx, abs_mul, abs_prod, log_mul (abs_ne_zero.2 hx₀)
      (prod_ne_zero_iff.2 fun s _ => hfac s), log_prod fun s _ => hfac s]
  have hrate : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * log |x t ω|) atTop (𝓝 L) := by
    have hA : Tendsto (fun t : ℕ => (t : ℝ)⁻¹ * log |x₀|) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (log |x₀|)
    have := hA.add hω
    rw [zero_add] at this
    refine this.congr fun t => ?_
    rw [hlog, smul_eq_mul]
    ring
  -- `log |x_t|` is `t` times the rate, for `t ≥ 1`
  have hev : ∀ᶠ t : ℕ in atTop, (t : ℝ) * ((t : ℝ)⁻¹ * log |x t ω|) = log |x t ω| := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have : (t : ℝ) ≠ 0 := by positivity
    field_simp
  have htop : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hexp : ∀ t, |x t ω| = exp (log |x t ω|) := fun t =>
    (exp_log (abs_pos.2 (hxne t))).symm
  refine ⟨hrate, fun hL => ?_, fun hL => ?_⟩
  · have h1 := (htop.atTop_mul_neg hL hrate).congr' hev
    have h2 : Tendsto (fun t => |x t ω|) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp h1).congr fun t => (hexp t).symm
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 h2
  · have h1 := (htop.atTop_mul_pos hL hrate).congr' hev
    exact (tendsto_exp_atTop.comp h1).congr fun t => (hexp t).symm

/-- **With curvatures $1$ and $9$ of probability $1/2$ each, the mean of $(1 - \eta h)^2$ is below
$1$ exactly for $0 < \eta < 10/41$, and, for $\eta \ne 1, 1/9$, the mean of $\log |1 - \eta h|$ is
negative exactly for $0 < \eta < (5 - \sqrt 7)/9$ or $(5 + \sqrt 7)/9 < \eta < 10/9$.** Let $\eta$
be a real number. Then:

1. $\frac{1}{2}((1 - \eta)^2 + (1 - 9\eta)^2) < 1$ exactly when $0 < \eta < 10/41$;
2. if $\eta \ne 1$ and $\eta \ne 1/9$, then $\frac{1}{2}(\log|1 - \eta| + \log|1 - 9\eta|) < 0$
   exactly when $0 < \eta < (5 - \sqrt 7)/9$ or $(5 + \sqrt 7)/9 < \eta < 10/9$;
3. if $\eta \ne 1$ and $\eta \ne 1/9$, then $\frac{1}{2}(\log|1 - \eta| + \log|1 - 9\eta|) > 0$
   exactly when $\eta < 0$, or $(5 - \sqrt 7)/9 < \eta < (5 + \sqrt 7)/9$, or $\eta > 10/9$.

These are the means of $(1 - \eta h)^2$ and of $\log |1 - \eta h|$ for a curvature $h$ equal to $1$
or $9$ with probability $1/2$ each, so with the two theorems above they give the steps for which
the mean square, and almost every run, tend to $0$.

Source: derived here, with its proof. -/
theorem two_curvatures (η : ℝ) :
    (((1 - η) ^ 2 + (1 - 9 * η) ^ 2) / 2 < 1 ↔ 0 < η ∧ η < 10 / 41) ∧
      (η ≠ 1 → η ≠ 1 / 9 →
        ((log |1 - η| + log |1 - 9 * η|) / 2 < 0 ↔
          0 < η ∧ η < (5 - √7) / 9 ∨ (5 + √7) / 9 < η ∧ η < 10 / 9) ∧
        (0 < (log |1 - η| + log |1 - 9 * η|) / 2 ↔
          η < 0 ∨ (5 - √7) / 9 < η ∧ η < (5 + √7) / 9 ∨ 10 / 9 < η)) := by
  refine ⟨⟨fun h => by constructor <;> nlinarith, fun ⟨h0, h41⟩ => by nlinarith⟩,
    fun h1 h9 => ?_⟩
  have hs : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √7 := by positivity
  have hs5 : √7 < 5 := by nlinarith
  have ha : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hb : 1 - 9 * η ≠ 0 := by
    intro h
    apply h9
    linarith
  have hP : 0 < |(1 - η) * (1 - 9 * η)| := abs_pos.2 (mul_ne_zero ha hb)
  have hsum : log |1 - η| + log |1 - 9 * η| = log |(1 - η) * (1 - 9 * η)| := by
    rw [abs_mul, log_mul (abs_ne_zero.2 ha) (abs_ne_zero.2 hb)]
  -- `P + 1 = 9 (η - r₁)(η - r₂)` with the roots `r₁, r₂ = (5 ∓ √7)/9`
  have hfac : (1 - η) * (1 - 9 * η) + 1 = 9 * (η - (5 - √7) / 9) * (η - (5 + √7) / 9) := by
    nlinarith
  have hr : (5 - √7) / 9 < (5 + √7) / 9 := by linarith
  have hr0 : 0 < (5 - √7) / 9 := by linarith
  have hr1 : (5 + √7) / 9 < 10 / 9 := by linarith
  refine ⟨?_, ?_⟩
  · rw [hsum]
    constructor
    · intro h
      obtain ⟨hlo, hhi⟩ := abs_lt.1 ((log_neg_iff hP).1 (by linarith))
      have hη0 : 0 < η := by nlinarith
      have hη10 : η < 10 / 9 := by nlinarith
      have hprod : 0 < (η - (5 - √7) / 9) * (η - (5 + √7) / 9) := by nlinarith
      rcases mul_pos_iff.1 hprod with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact Or.inr ⟨by linarith, hη10⟩
      · exact Or.inl ⟨hη0, by linarith⟩
    · intro h
      have hlt : |(1 - η) * (1 - 9 * η)| < 1 := by
        rcases h with ⟨h0, h1'⟩ | ⟨h1', h2'⟩
        · have hprod : 0 < (η - (5 - √7) / 9) * (η - (5 + √7) / 9) :=
            mul_pos_of_neg_of_neg (by linarith) (by linarith)
          exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
        · have hprod : 0 < (η - (5 - √7) / 9) * (η - (5 + √7) / 9) :=
            mul_pos (by linarith) (by linarith)
          exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have := (log_neg_iff hP).2 hlt
      linarith
  · rw [hsum]
    constructor
    · intro h
      rcases lt_abs.1 ((log_pos_iff (abs_nonneg _)).1 (by linarith)) with hgt | hgt
      · have hq : 0 < η * (9 * η - 10) := by nlinarith
        rcases mul_pos_iff.1 hq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr (Or.inr (by linarith))
        · exact Or.inl h1'
      · have hprod : (η - (5 - √7) / 9) * (η - (5 + √7) / 9) < 0 := by nlinarith
        rcases mul_neg_iff.1 hprod with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
        · exfalso
          linarith
    · intro h
      have hgt : 1 < |(1 - η) * (1 - 9 * η)| := by
        rcases h with h0 | ⟨h1', h2'⟩ | h10
        · exact lt_abs.2 (Or.inl (by nlinarith))
        · have hprod : (η - (5 - √7) / 9) * (η - (5 + √7) / 9) < 0 :=
            mul_neg_of_pos_of_neg (by linarith) (by linarith)
          exact lt_abs.2 (Or.inr (by nlinarith))
        · exact lt_abs.2 (Or.inl (by nlinarith))
      have := (log_pos_iff (abs_nonneg _)).2 hgt
      linarith

end Cslib.MachineLearning.SGDAlmostSureStability
