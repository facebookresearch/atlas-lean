/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import MathlibExt.Probability.CharFunTaylorBounds
public import MathlibExt.Probability.ClassicalLimitTheorems
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Weak limits of iterates of a centred quadratic stochastic operator

For a probability measure `G` on a finite-dimensional real inner product space `E`, the centred
quadratic stochastic operator maps probability measures `F₁` and `F₂` to `Ḟ₁ ∗ Ḟ₂ ∗ G`, the law
of `(X + X') / 2 + Y` for independent `X ∼ F₁`, `X' ∼ F₂` and `Y ∼ G`. Its iterates start from
`H^0 = F` and satisfy `H^{n+1} = Q_G(H^n, H^n)`. In terms of characteristic functions,
`φ_{Q_G(F₁, F₂)}(s) = φ_{F₁}(s / 2) φ_{F₂}(s / 2) φ_G(s)` and
`φ_{H^n}(s) = φ_F(s / 2^n) ^ 2^n ∏_{j < n} φ_G(s / 2^j) ^ 2^j`.

## Main results

* `charFun_centredQSO`, `charFun_centredQSOIter`: the two formulas above;
* `exists_tendsto_centredQSOIter`: if `F` has a finite mean `m` and `G` a finite second moment
  and mean `0`, the iterates converge weakly to a probability measure `H` with
  `φ_H(s) = lim_n exp (i ⟪m, s⟫) ∏_{j < n} φ_G(s / 2^j) ^ 2^j`;
* `charFun_eq_of_tendsto_centredQSOIter`, `exists_tendsto_centredQSOIter_iff`: a weak limit `H`
  of the iterates satisfies `φ_H(s) = φ_H(s / 2) ^ 2 φ_G(s)`, and the probability measures that
  satisfy this equation for some `G` are exactly the weak limits of iterates;
* `exists_tendsto_prod_charFun_of_norm_le`: if `‖1 - φ_G(t)‖ ≤ A ‖t‖ ^ p` near `0` with
  `p > 1`, the products `∏_{j < n} φ_G(s / 2^j) ^ 2^j` converge;
* `exists_norm_one_sub_charFun_lt_of_tail_le`, `exists_tendsto_prod_charFun_of_tail_le`: on `ℝ`,
  a symmetric `G` with `G [x, ∞) ≤ C x ^ (-(1 + ε))` for `x > 0` and some `ε ∈ (0, 1)` has
  `‖1 - φ_G(s)‖ < C' |s| ^ (1 + ε)` for `s ≠ 0`, and the products converge.

## Implementation notes

The operator is defined on probability measures, where the iterates live; the source defines it
on all finite signed measures. Weak convergence is the topology of `ProbabilityMeasure E`. The
first factor `φ_F(s / 2^n) ^ 2^n` tends to `exp (i ⟪m, s⟫)` by the first-order expansion of `φ_F`
at `0`. When `G` has mean `0`, `‖φ_G(t) - 1‖ ≤ ‖t‖ ^ 2 ∫ ‖x‖ ^ 2 dG`, so the factors of the
product differ from `1` by a summable `O(2^{-j})`, and the partial products, of norm at most `1`,
converge (Mathlib's `multipliable_one_add_of_summable`); the same bound makes the limit
continuous at `0`, and Lévy's continuity theorem in the form
`CDIS.exists_tendsto_of_tendsto_charFun`, for any finite-dimensional real inner product space,
supplies the limit measure (main's
`MathlibExt.Probability.LevyContinuityWanted.levy_continuity_of_charFun` states it on
`EuclideanSpace ℝ (Fin d)`). The heavy-tail estimate bounds `∫ (1 - cos (s x)) dG` by
`s ^ 2 / 2 ∫ min (x ^ 2, s ^ (-2)) dG` plus twice `G` of `{|x| ≥ 1 / |s|}`, and the first
integral by the layer-cake formula.

Two results of the source are not stated here. Its Theorem 4.3 (iii) also gives the weak
convergence of the laws whose characteristic functions are the partial products; only the
convergence of the product is stated. Its Corollary 5.3 says that Cauchy-type tails put `G` in the
domain of attraction of a Cauchy law.

## References

* K. Bartoszek, J. Domsta and M. Pułka, *Weak stability of centred quadratic stochastic
  operators*, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830; read in the preprint
  *Centred quadratic stochastic operators*, arXiv:1511.07506v1, whose numbering the docstrings
  use.
-/

@[expose] public section

open MeasureTheory Filter Topology Complex Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace ProbabilityTheory

-- `‖a ^ N - 1‖ ≤ N ‖a - 1‖` for `‖a‖ ≤ 1`, from main's `NormedSpace.norm_pow_sub_pow_le`.
private theorem norm_pow_sub_one_le {a : ℂ} (ha : ‖a‖ ≤ 1) (N : ℕ) :
    ‖a ^ N - 1‖ ≤ N * ‖a - 1‖ := by
  have h := NormedSpace.norm_pow_sub_pow_le a 1 N
  rw [one_pow, norm_one, max_eq_right ha, one_pow, mul_one] at h
  exact h

-- Products of complex numbers of norm at most `1` whose distances to `1` are summable converge
-- (Mathlib's `multipliable_one_add_of_summable`), and the limit is within that sum of `1`.
private theorem exists_tendsto_prod_of_summable {c : ℕ → ℂ} (hc : ∀ j, ‖c j‖ ≤ 1)
    (hs : Summable fun j ↦ ‖c j - 1‖) :
    ∃ L : ℂ, Tendsto (fun n ↦ ∏ j ∈ range n, c j) atTop (𝓝 L) ∧
      ‖L - 1‖ ≤ ∑' j, ‖c j - 1‖ := by
  have hm : Multipliable c := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable (f := fun j ↦ c j - 1) hs
  have hL := hm.tendsto_prod_tprod_nat
  refine ⟨_, hL, ?_⟩
  have hP : ∀ n, ‖∏ j ∈ range n, c j‖ ≤ 1 := fun n ↦ by
    rw [norm_prod]; exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hc j
  have hb : ∀ n, ‖∏ j ∈ range n, c j - 1‖ ≤ ∑ j ∈ range n, ‖c j - 1‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, sum_range_succ,
        show (∏ j ∈ range n, c j) * c n - 1 =
          (∏ j ∈ range n, c j) * (c n - 1) + ((∏ j ∈ range n, c j) - 1) by ring]
      calc _ ≤ ‖∏ j ∈ range n, c j‖ * ‖c n - 1‖ + ‖∏ j ∈ range n, c j - 1‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ ‖c n - 1‖ + ∑ j ∈ range n, ‖c j - 1‖ :=
            add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hP n)) ih
        _ = _ := add_comm _ _
  exact le_of_tendsto (hL.sub_const 1).norm (Eventually.of_forall fun n ↦
    (hb n).trans (hs.sum_le_tsum _ fun j _ ↦ norm_nonneg _))

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Centred quadratic stochastic operator.** For probability measures $G$, $F_1$ and $F_2$ on a
finite-dimensional real inner product space $E$, the probability measure

$$Q_G(F_1, F_2) = \dot F_1 \ast \dot F_2 \ast G,$$

where $\dot F$ is the image of $F$ under $x \mapsto x / 2$ and $\ast$ is the
convolution of measures.

Source: introduced here, for the centred quadratic stochastic operator of K. Bartoszek, J. Domsta
and M. Pułka, *Weak stability of centred quadratic stochastic operators*, Bull. Malays. Math. Sci.
Soc. 42 (2019), 1813–1830, read in the preprint *Centred quadratic stochastic operators*,
arXiv:1511.07506v1, Definition 3.1 (p. 6), where $\dot F(A) = F(2A)$ and the operator is defined on
all finite signed measures on $\mathbb{R}^d$. -/
noncomputable def centredQSO (G F₁ F₂ : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(F₁ : Measure E).map ((2 : ℝ)⁻¹ • ·) ∗ (F₂ : Measure E).map ((2 : ℝ)⁻¹ • ·) ∗ (G : Measure E),
    inferInstance⟩

/-- **Iterates of a centred quadratic stochastic operator.** For probability measures $G$ and
$F$ on a finite-dimensional real inner product space, the iterates $H^n = Q_G^n(F)$ of the map
$F \mapsto Q_G(F, F)$: $H^0 = F$ and $H^{n+1} = Q_G(H^n, H^n)$.

Source: introduced here, for the iterates of K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays.
Math. Sci. Soc. 42 (2019), 1813–1830, read in the preprint arXiv:1511.07506v1, Equations (2) and (3)
(p. 7), which are stated there on finite signed measures on $\mathbb{R}^d$. -/
noncomputable def centredQSOIter (G F : ProbabilityMeasure E) : ℕ → ProbabilityMeasure E
  | 0 => F
  | n + 1 => centredQSO G (centredQSOIter G F n) (centredQSOIter G F n)

/-- **Characteristic function of a centred quadratic stochastic operator.** For probability
measures $G$, $F_1$ and $F_2$ on a finite-dimensional real inner product space and every $s$,

$$\varphi_{Q_G(F_1, F_2)}(s) = \varphi_{F_1}(s / 2) \, \varphi_{F_2}(s / 2) \, \varphi_G(s),$$

where $\varphi_\mu$ is the characteristic function of $\mu$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, the computation of the characteristic function of
$Q_G(F, F)$ on p. 7, which is stated there on $\mathbb{R}^d$ with $F_1 = F_2$; the proof
follows the source's, by the characteristic functions of a convolution and of an image under
$x \mapsto x / 2$, and the case $F_1 \neq F_2$ is derived here. -/
theorem charFun_centredQSO (G F₁ F₂ : ProbabilityMeasure E) (s : E) :
    charFun (centredQSO G F₁ F₂ : Measure E) s =
      charFun (F₁ : Measure E) ((2 : ℝ)⁻¹ • s) * charFun (F₂ : Measure E) ((2 : ℝ)⁻¹ • s) *
        charFun (G : Measure E) s := by
  change charFun ((F₁ : Measure E).map ((2 : ℝ)⁻¹ • ·) ∗ (F₂ : Measure E).map ((2 : ℝ)⁻¹ • ·) ∗
    (G : Measure E)) s = _
  rw [charFun_conv, charFun_conv, charFun_map_smul, charFun_map_smul, mul_assoc]

/-- **Characteristic function of the iterates.** For probability measures $G$ and $F$ on a
finite-dimensional real inner product space, every $n$ and every $s$, the iterate
$H^n = Q_G^n(F)$ satisfies

$$\varphi_{H^n}(s) = \varphi_F(s / 2^n)^{2^n} \prod_{j < n} \varphi_G(s / 2^j)^{2^j},$$

where $\varphi_\mu$ is the characteristic function of $\mu$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Equation (4) (pp. 7–8), which is stated there on
$\mathbb{R}^d$; the proof follows the source's induction on $n$ from the one-step formula. -/
theorem charFun_centredQSOIter (G F : ProbabilityMeasure E) (n : ℕ) (s : E) :
    charFun (centredQSOIter G F n : Measure E) s =
      charFun (F : Measure E) (((2 : ℝ) ^ n)⁻¹ • s) ^ 2 ^ n *
        ∏ j ∈ range n, charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) ^ 2 ^ j := by
  induction n generalizing s with
  | zero => simp [centredQSOIter]
  | succ n ih =>
    rw [centredQSOIter, charFun_centredQSO, ih, prod_range_succ']
    have hs : ∀ k : ℕ, ((2 : ℝ) ^ k)⁻¹ • (2 : ℝ)⁻¹ • s = ((2 : ℝ) ^ (k + 1))⁻¹ • s := fun k ↦ by
      rw [smul_smul, ← mul_inv, pow_succ]
    simp only [hs, pow_zero, inv_one, one_smul, pow_one]
    have hP : ∏ j ∈ range n, charFun (G : Measure E) (((2 : ℝ) ^ (j + 1))⁻¹ • s) ^ 2 ^ (j + 1) =
        (∏ j ∈ range n, charFun (G : Measure E) (((2 : ℝ) ^ (j + 1))⁻¹ • s) ^ 2 ^ j) ^ 2 := by
      rw [← prod_pow]
      exact prod_congr rfl fun j _ ↦ by rw [← pow_mul, ← pow_succ]
    have ha : charFun (F : Measure E) (((2 : ℝ) ^ (n + 1))⁻¹ • s) ^ 2 ^ (n + 1) =
        (charFun (F : Measure E) (((2 : ℝ) ^ (n + 1))⁻¹ • s) ^ 2 ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    rw [hP, ha]
    ring

-- For a probability measure `G` with mean `0` and a finite second moment,
-- `‖φ_G(t) - 1‖ ≤ ‖t‖ ^ 2 ∫ ‖x‖ ^ 2 dG`.
private theorem norm_charFun_sub_one_le_of_integral_eq_zero {G : ProbabilityMeasure E}
    (hG : MemLp id 2 (G : Measure E)) (hG0 : ∫ x, x ∂(G : Measure E) = 0) (t : E) :
    ‖charFun (G : Measure E) t - 1‖ ≤ ‖t‖ ^ 2 * ∫ x, ‖x‖ ^ 2 ∂(G : Measure E) := by
  have hint : Integrable id (G : Measure E) := hG.integrable one_le_two
  have hsq : Integrable (fun x ↦ ‖x‖ ^ 2) (G : Measure E) := by
    simpa using hG.integrable_norm_pow two_ne_zero
  have hX : Measurable fun x : E ↦ ⟪x, t⟫ := by fun_prop
  have hmean : ∫ x, ⟪x, t⟫ ∂(G : Measure E) = 0 := by
    calc ∫ x, ⟪x, t⟫ ∂(G : Measure E) = ∫ x, ⟪t, id x⟫ ∂(G : Measure E) := by
          simp only [id, real_inner_comm]
      _ = ⟪t, ∫ x, id x ∂(G : Measure E)⟫ := integral_inner hint t
      _ = 0 := by simp [hG0]
  have hpt : ∀ x : E, ⟪x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖x‖ ^ 2 := fun x ↦ by
    rw [← mul_pow, mul_comm, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x t) 2
  have hX2 : Integrable (fun x ↦ ⟪x, t⟫ ^ 2) (G : Measure E) :=
    (hsq.const_mul (‖t‖ ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt x)
  have h := MathlibExt.Probability.CharFunTaylorBounds.norm_charFun_sub_one_le_sq_mul_variance
    (μ := (G : Measure E)) (fun x ↦ ⟪x, t⟫) hX hmean hX2 1
  have hcf : charFun (G : Measure E) t = charFun ((G : Measure E).map fun x ↦ ⟪x, t⟫) 1 := by
    rw [charFun_apply, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
    simp
  rw [hcf]
  refine h.trans ?_
  rw [one_pow, one_mul, ← integral_const_mul]
  exact integral_mono hX2 (hsq.const_mul _) hpt

-- For a probability measure `F` with mean `m`, `φ_F(s / 2 ^ n) ^ 2 ^ n → exp (i ⟪m, s⟫)`.
private theorem tendsto_charFun_pow_two_pow {F : ProbabilityMeasure E}
    (hF : Integrable id (F : Measure E)) (s : E) :
    Tendsto (fun n : ℕ ↦ charFun (F : Measure E) (((2 : ℝ) ^ n)⁻¹ • s) ^ 2 ^ n) atTop
      (𝓝 (cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I))) := by
  set ν : Measure ℝ := (F : Measure E).map fun x ↦ ⟪x, s⟫ with hν_def
  have hX : Measurable fun x : E ↦ ⟪x, s⟫ := by fun_prop
  have hXint : Integrable (fun x : E ↦ ⟪x, s⟫) (F : Measure E) := by
    simpa using Integrable.inner_const (𝕜 := ℝ) hF s
  have hν1 : MemLp id ((1 : ℕ) : ENNReal) ν := by
    rw [Nat.cast_one, memLp_one_iff_integrable]
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).2 hXint
  have hcf : ∀ u : ℝ, charFun (F : Measure E) (u • s) = charFun ν u := fun u ↦ by
    rw [charFun_apply, charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_smul_right, ofReal_mul]
  have hmean : ∫ x, x ∂ν = ⟪∫ x, x ∂(F : Measure E), s⟫ := by
    rw [integral_map hX.aemeasurable (by fun_prop)]
    calc ∫ x, ⟪x, s⟫ ∂(F : Measure E) = ∫ x, ⟪s, id x⟫ ∂(F : Measure E) := by
          simp only [id, real_inner_comm]
      _ = ⟪s, ∫ x, id x ∂(F : Measure E)⟫ := integral_inner hF s
      _ = ⟪∫ x, x ∂(F : Measure E), s⟫ := by simp only [id, real_inner_comm]
  have hd : HasDerivAt (charFun ν) (I * ⟪∫ x, x ∂(F : Measure E), s⟫) 0 := by
    have hdiff : Differentiable ℝ (charFun ν) := (contDiff_charFun hν1).differentiable (by simp)
    have h1 := iteratedDeriv_charFun_zero hν1
    simp only [iteratedDeriv_one, pow_one] at h1
    have h2 : I * (⟪∫ x, x ∂(F : Measure E), s⟫ : ℂ) = deriv (charFun ν) 0 := by
      rw [h1, hmean]
    rw [h2]
    exact (hdiff 0).hasDerivAt
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat,
      (eventually_ne_atTop 0).mono fun N hN ↦ by simpa using hN⟩
  have hg : Tendsto (fun N : ℕ ↦ (N : ℂ) * (charFun ν (N : ℝ)⁻¹ - 1)) atTop
      (𝓝 (I * ⟪∫ x, x ∂(F : Measure E), s⟫)) := by
    refine (hslope.comp hinv).congr fun N ↦ ?_
    simp [Complex.real_smul]
  have key := (Complex.tendsto_one_add_pow_exp_of_tendsto hg).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [mul_comm]
  refine Tendsto.congr (fun n ↦ ?_) key
  simp only [Function.comp, add_sub_cancel, ← hcf]
  push_cast
  rfl

/-- **Weak limit of the iterates of a centred quadratic stochastic operator.** Let $F$ and $G$ be
probability measures on a finite-dimensional real inner product space $E$, where $F$ has a
finite mean $m = \int x \, dF(x)$ and $G$ has a finite second moment and mean $0$. Then the
iterates $H^n = Q_G^n(F)$ converge weakly to a probability measure $H$ with

$$
\varphi_H(s) = \lim_{n \to \infty} e^{i \langle m, s \rangle}
\prod_{j < n} \varphi_G(s / 2^j)^{2^j}
$$

for every $s$, where $\varphi_\mu$ is the characteristic function of $\mu$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Theorem 4.1 (pp. 8–9), which is stated there on
$\mathbb{R}^d$; the proof is derived here, by the first-order expansion of $\varphi_F$ at $0$, the
bound $|\varphi_G(t) - 1| \le \|t\|^2 \int \|x\|^2 \, dG(x)$ and Lévy's continuity theorem, in
place of the source's strong law of large numbers and almost sure convergence of a series of
independent vectors. -/
theorem exists_tendsto_centredQSOIter (F G : ProbabilityMeasure E)
    (hF : Integrable id (F : Measure E)) (hG : MemLp id 2 (G : Measure E))
    (hG0 : ∫ x, x ∂(G : Measure E) = 0) :
    ∃ H : ProbabilityMeasure E, Tendsto (centredQSOIter G F) atTop (𝓝 H) ∧
      ∀ s : E, Tendsto (fun n ↦ cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) *
          ∏ j ∈ range n, charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) ^ 2 ^ j)
        atTop (𝓝 (charFun (H : Measure E) s)) := by
  set M : ℝ := ∫ x, ‖x‖ ^ 2 ∂(G : Measure E) with hM
  let c : E → ℕ → ℂ := fun s j ↦ charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) ^ 2 ^ j
  have hc1 : ∀ s j, ‖c s j‖ ≤ 1 := fun s j ↦ by
    simp only [c, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have hgeom : Summable fun j : ℕ ↦ ((1 : ℝ) / 2) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcb : ∀ s j, ‖c s j - 1‖ ≤ ‖s‖ ^ 2 * M * (1 / 2) ^ j := fun s j ↦ by
    calc ‖c s j - 1‖
        ≤ ((2 ^ j : ℕ) : ℝ) * ‖charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) - 1‖ :=
          norm_pow_sub_one_le (norm_charFun_le_one _) _
      _ ≤ ((2 ^ j : ℕ) : ℝ) * (‖((2 : ℝ) ^ j)⁻¹ • s‖ ^ 2 * M) := by
          gcongr
          exact norm_charFun_sub_one_le_of_integral_eq_zero hG hG0 _
      _ = ‖s‖ ^ 2 * M * (1 / 2) ^ j := by
          rw [norm_smul, norm_inv, norm_pow, Real.norm_two, one_div, inv_pow]
          push_cast
          have h2 : (0 : ℝ) < 2 ^ j := by positivity
          field_simp
  have hsum : ∀ s, Summable fun j ↦ ‖c s j - 1‖ := fun s ↦
    Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) (hcb s) (hgeom.mul_left _)
  have hex := fun s ↦ exists_tendsto_prod_of_summable (hc1 s) (hsum s)
  choose L hL hLb using hex
  set φ : E → ℂ := fun s ↦ cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) * L s with hφ
  have hlim : ∀ s, Tendsto (fun n ↦ charFun (centredQSOIter G F n : Measure E) s) atTop
      (𝓝 (φ s)) := fun s ↦ by
    simp_rw [charFun_centredQSOIter]
    exact (tendsto_charFun_pow_two_pow hF s).mul (hL s)
  have hL0 : L 0 = 1 := tendsto_nhds_unique (hL 0) (by simp [c])
  have hcont : ContinuousAt φ 0 := by
    have hφ0 : φ 0 = 1 := by simp [φ, hL0]
    rw [ContinuousAt, hφ0]
    have hb : ∀ s, ‖φ s - 1‖ ≤
        ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) - 1‖ + 2 * M * ‖s‖ ^ 2 := fun s ↦ by
      have htsum : ∑' j, ‖c s j - 1‖ ≤ 2 * M * ‖s‖ ^ 2 := by
        calc ∑' j, ‖c s j - 1‖ ≤ ∑' j, ‖s‖ ^ 2 * M * ((1 : ℝ) / 2) ^ j :=
              (hsum s).tsum_le_tsum (hcb s) (hgeom.mul_left _)
          _ = 2 * M * ‖s‖ ^ 2 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
      have hexp1 : ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I)‖ = 1 :=
        Complex.norm_exp_ofReal_mul_I _
      calc ‖φ s - 1‖ = ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) * (L s - 1) +
            (cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) - 1)‖ := by
            simp only [φ]
            ring_nf
        _ ≤ ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I)‖ * ‖L s - 1‖ +
            ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) - 1‖ := by
            rw [← norm_mul]
            exact norm_add_le _ _
        _ ≤ 1 * (2 * M * ‖s‖ ^ 2) + ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) - 1‖ := by
            rw [hexp1]
            gcongr
            exact (hLb s).trans htsum
        _ = _ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun s ↦ norm_nonneg _) hb ?_
    have h1 : Tendsto (fun s : E ↦ ‖cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) - 1‖) (𝓝 0)
        (𝓝 0) := by
      have hc : Continuous fun s : E ↦ cexp (⟪∫ x, x ∂(F : Measure E), s⟫ * I) := by fun_prop
      simpa using ((hc.tendsto 0).sub_const 1).norm
    have h2 : Tendsto (fun s : E ↦ 2 * M * ‖s‖ ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun s : E ↦ 2 * M * ‖s‖ ^ 2 := by fun_prop
      simpa using hc.tendsto 0
    simpa using h1.add h2
  obtain ⟨H, hH, hconv⟩ := CDIS.exists_tendsto_of_tendsto_charFun hcont hlim
  refine ⟨H, hconv, fun s ↦ ?_⟩
  rw [hH]
  exact tendsto_const_nhds.mul (hL s)

/-- **Fixed-point equation of a weak limit.** Let $F$, $G$ and $H$ be probability measures on a
finite-dimensional real inner product space such that the iterates $H^n = Q_G^n(F)$ converge
weakly to $H$. Then for every $s$,

$$\varphi_H(s) = \varphi_H(s / 2)^2 \, \varphi_G(s),$$

where $\varphi_\mu$ is the characteristic function of $\mu$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Theorem 4.5 (i) and Equation (8) (p. 12), which are stated
there on $\mathbb{R}$; the proof follows the source's, passing to the limit in
$\varphi_{H^{n+1}}(s) = \varphi_{H^n}(s / 2)^2 \, \varphi_G(s)$, and the statement in every finite
dimension is derived here. -/
theorem charFun_eq_of_tendsto_centredQSOIter {F G H : ProbabilityMeasure E}
    (h : Tendsto (centredQSOIter G F) atTop (𝓝 H)) (s : E) :
    charFun (H : Measure E) s =
      charFun (H : Measure E) ((2 : ℝ)⁻¹ • s) ^ 2 * charFun (G : Measure E) s := by
  have hc := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h
  have h1 := (hc s).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n ↦ charFun (centredQSOIter G F (n + 1) : Measure E) s) atTop
      (𝓝 (charFun (H : Measure E) ((2 : ℝ)⁻¹ • s) ^ 2 * charFun (G : Measure E) s)) := by
    simp only [centredQSOIter, charFun_centredQSO, ← sq]
    exact ((hc _).pow 2).mul tendsto_const_nhds
  exact tendsto_nhds_unique h1 h2

/-- **Weak limits of the iterates solve the fixed-point equation, and only they do.** A
probability measure $H$ on a finite-dimensional real inner product space is the weak limit of the
iterates $Q_G^n(F)$ for some probability measures $F$ and $G$ if and only if there is a
probability measure $G$ with

$$\varphi_H(s) = \varphi_H(s / 2)^2 \, \varphi_G(s) \quad \text{for every } s,$$

where $\varphi_\mu$ is the characteristic function of $\mu$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Theorem 4.5 (ii) (p. 12), which is stated there on
$\mathbb{R}$; the proof follows the source's: a weak limit satisfies the equation by part (i),
and a solution $H$ is a fixed point of $Q_G$, so the iterates starting from $H$ are constant. The
statement in every finite dimension is derived here. -/
theorem exists_tendsto_centredQSOIter_iff (H : ProbabilityMeasure E) :
    (∃ F G : ProbabilityMeasure E, Tendsto (centredQSOIter G F) atTop (𝓝 H)) ↔
      ∃ G : ProbabilityMeasure E, ∀ s : E, charFun (H : Measure E) s =
        charFun (H : Measure E) ((2 : ℝ)⁻¹ • s) ^ 2 * charFun (G : Measure E) s := by
  refine ⟨fun ⟨F, G, h⟩ ↦ ⟨G, charFun_eq_of_tendsto_centredQSOIter h⟩, fun ⟨G, hG⟩ ↦ ?_⟩
  have hfix : centredQSO G H H = H := by
    apply ProbabilityMeasure.toMeasure_injective
    refine Measure.ext_of_charFun (funext fun s ↦ ?_)
    rw [charFun_centredQSO, hG s, sq]
  have hiter : centredQSOIter G H = fun _ ↦ H := funext fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [centredQSOIter, ih, hfix]
  exact ⟨H, G, by rw [hiter]; exact tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Convergence of the infinite product under a power bound at the origin.** Let $G$ be a
probability measure on a real inner product space, and let $A$, $p > 1$ and $t_0 > 0$ be reals
with $|1 - \varphi_G(t)| \le A \|t\|^p$ for every $t \neq 0$ with $\|t\| \le t_0$, where
$\varphi_G$ is the characteristic function of $G$. Then for every $s$ the partial products
$\prod_{j < n} \varphi_G(s / 2^j)^{2^j}$ converge as $n \to \infty$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Theorem 4.3 (iii) and Remark 4.4 (pp. 11–12), which give
this convergence on $\mathbb{R}$, with $A > 0$ and $p \le 2$, from the bound
$|\ln \varphi_G(s)| \le A |s|^p$ for $|s| \le s_0$, and by Remark 4.4 from the same bound on
$\varphi_G - 1$; the proof follows the source's, the factors $\varphi_G(s / 2^j)^{2^j}$ differing
from $1$ by amounts summable in $j$, and the statement for every $p > 1$, on every real inner
product space and for every real $A$ is derived here. -/
theorem exists_tendsto_prod_charFun_of_norm_le {G : ProbabilityMeasure E} {A p t₀ : ℝ}
    (hp : 1 < p) (ht₀ : 0 < t₀)
    (hbound : ∀ t : E, t ≠ 0 → ‖t‖ ≤ t₀ → ‖1 - charFun (G : Measure E) t‖ ≤ A * ‖t‖ ^ p)
    (s : E) :
    ∃ L : ℂ, Tendsto (fun n ↦ ∏ j ∈ range n,
      charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) ^ 2 ^ j) atTop (𝓝 L) := by
  set r : ℝ := (2 : ℝ) ^ (1 - p)
  have hr0 : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let c : ℕ → ℂ := fun j ↦ charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) ^ 2 ^ j
  have hc1 : ∀ j, ‖c j‖ ≤ 1 := fun j ↦ by
    simp only [c, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have hsmall : ∀ᶠ j : ℕ in atTop, ‖((2 : ℝ) ^ j)⁻¹ • s‖ ≤ t₀ := by
    have h : Tendsto (fun j : ℕ ↦ ‖((2 : ℝ) ^ j)⁻¹ • s‖) atTop (𝓝 0) := by
      have h2 : Tendsto (fun j : ℕ ↦ ((2 : ℝ) ^ j)⁻¹) atTop (𝓝 0) :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).inv_tendsto_atTop
      simpa [norm_smul] using (h2.mul_const ‖s‖)
    exact h.eventually (ge_mem_nhds ht₀)
  have hcb : ∀ᶠ j : ℕ in atTop, ‖‖c j - 1‖‖ ≤ max A 0 * ‖s‖ ^ p * r ^ j := by
    filter_upwards [hsmall] with j hj
    rw [norm_norm]
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have hdev : ‖charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) - 1‖ ≤
        max A 0 * ‖((2 : ℝ) ^ j)⁻¹ • s‖ ^ p := by
      by_cases h0 : ((2 : ℝ) ^ j)⁻¹ • s = 0
      · rw [h0, charFun_zero, probReal_univ, Complex.ofReal_one, sub_self, norm_zero]
        exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [norm_sub_rev]
        exact (hbound _ h0 hj).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg (norm_nonneg _) _))
    calc ‖c j - 1‖
        ≤ ((2 ^ j : ℕ) : ℝ) * ‖charFun (G : Measure E) (((2 : ℝ) ^ j)⁻¹ • s) - 1‖ :=
          norm_pow_sub_one_le (norm_charFun_le_one _) _
      _ ≤ ((2 ^ j : ℕ) : ℝ) * (max A 0 * ‖((2 : ℝ) ^ j)⁻¹ • s‖ ^ p) := by gcongr
      _ = max A 0 * ‖s‖ ^ p * r ^ j := by
          rw [norm_smul, norm_inv, norm_pow, Real.norm_two,
            Real.mul_rpow (inv_pos.2 h2j).le (norm_nonneg _), Real.inv_rpow h2j.le,
            ← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul zero_le_two,
            show r ^ j = (2 : ℝ) ^ ((1 - p) * j) by
              rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two],
            show ((1 - p) * (j : ℝ)) = (j : ℝ) - (j : ℝ) * p by ring,
            Real.rpow_sub two_pos]
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) j]
          field_simp
  have hsum : Summable fun j ↦ ‖c j - 1‖ :=
    Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (max A 0 * ‖s‖ ^ p)) hcb
  obtain ⟨L, hL, -⟩ := exists_tendsto_prod_of_summable hc1 hsum
  exact ⟨L, hL⟩

end General

section Real

-- For a symmetric probability measure `G` on `ℝ`, `‖1 - φ_G(s)‖ = ∫ (1 - cos (s x)) dG`.
private theorem norm_one_sub_charFun_eq_integral {G : ProbabilityMeasure ℝ}
    (hsymm : (G : Measure ℝ).map Neg.neg = G) (s : ℝ) :
    ‖1 - charFun (G : Measure ℝ) s‖ = ∫ x, (1 - Real.cos (s * x)) ∂(G : Measure ℝ) := by
  set μ := (G : Measure ℝ) with hμ
  have hneg : charFun μ (-s) = charFun μ s := by
    have hfun : (fun x : ℝ ↦ (-1) * x) = Neg.neg := funext fun x ↦ by ring
    calc charFun μ (-s) = charFun μ ((-1) * s) := by rw [neg_one_mul]
      _ = charFun (μ.map ((-1) * ·)) s := (charFun_map_mul (-1) s).symm
      _ = charFun μ s := by rw [hfun, hsymm]
  have him : (charFun μ s).im = 0 := by
    have h := congrArg Complex.im (charFun_neg (μ := μ) s)
    rw [hneg, conj_im] at h
    linarith
  have hint : Integrable (fun x : ℝ ↦ cexp (s * x * I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [← ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have hcos : Integrable (fun x : ℝ ↦ Real.cos (s * x)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦
      by simpa using Real.abs_cos_le_one (s * x))
  have hre : (charFun μ s).re = ∫ x, Real.cos (s * x) ∂μ := by
    rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [RCLike.re_eq_complex_re]
    rw [← ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hval : ∫ x, (1 - Real.cos (s * x)) ∂μ = 1 - ∫ x, Real.cos (s * x) ∂μ := by
    rw [integral_sub (integrable_const _) hcos]
    simp
  have hnn : 0 ≤ ∫ x, (1 - Real.cos (s * x)) ∂μ :=
    integral_nonneg fun x ↦ sub_nonneg.2 (Real.cos_le_one (s * x))
  have h1 : 1 - charFun μ s = ((1 - ∫ x, Real.cos (s * x) ∂μ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [him, hre]
  rw [h1, Complex.norm_real, Real.norm_eq_abs, ← hval, abs_of_nonneg hnn]

-- For a symmetric probability measure `G` on `ℝ` with `G [x, ∞) ≤ C x ^ (-(1 + ε))` for `x > 0`,
-- where `0 < ε < 1`, `‖1 - φ_G(s)‖ ≤ C (2 / (1 - ε) + 4) |s| ^ (1 + ε)`.
private theorem norm_one_sub_charFun_le_of_tail_le {G : ProbabilityMeasure ℝ}
    (hsymm : (G : Measure ℝ).map Neg.neg = G) {C ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < 1) (htail : ∀ x : ℝ, 0 < x → (G : Measure ℝ).real (Set.Ici x) ≤ C * x ^ (-(1 + ε)))
    (s : ℝ) :
    ‖1 - charFun (G : Measure ℝ) s‖ ≤ C * (2 / (1 - ε) + 4) * |s| ^ (1 + ε) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Real.zero_rpow (by linarith : (1 + ε) ≠ 0)]
  rw [norm_one_sub_charFun_eq_integral hsymm]
  set μ := (G : Measure ℝ) with hμ
  set A : ℝ := |s|⁻¹ with hA
  have hs0 : 0 < |s| := abs_pos.2 hs
  have hA0 : 0 < A := inv_pos.2 hs0
  have h1ε : 0 < 1 - ε := by linarith
  have htwo : ∀ t : ℝ, 0 < t → μ.real {x | t ≤ |x|} ≤ 2 * (C * t ^ (-(1 + ε))) := fun t ht ↦ by
    have hset : {x : ℝ | t ≤ |x|} = Set.Ici t ∪ Set.Iic (-t) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']
      tauto
    have hleft : μ.real (Set.Iic (-t)) = μ.real (Set.Ici t) := by
      conv_lhs => rw [← hsymm]
      rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, ← measureReal_def]
      congr 1
      ext x
      simp
    rw [hset]
    calc μ.real (Set.Ici t ∪ Set.Iic (-t)) ≤ μ.real (Set.Ici t) + μ.real (Set.Iic (-t)) :=
          measureReal_union_le _ _
      _ = 2 * μ.real (Set.Ici t) := by rw [hleft]; ring
      _ ≤ 2 * (C * t ^ (-(1 + ε))) := by gcongr; exact htail t ht
  set f : ℝ → ℝ := fun x ↦ min (x ^ 2) (A ^ 2) with hf
  have hpt : ∀ x, 1 - Real.cos (s * x) ≤
      s ^ 2 / 2 * f x + 2 * Set.indicator {x | A ≤ |x|} (1 : ℝ → ℝ) x := fun x ↦ by
    have hf0 : 0 ≤ f x := le_min (sq_nonneg _) (sq_nonneg _)
    by_cases hx : A ≤ |x|
    · rw [Set.indicator_of_mem (show x ∈ {x | A ≤ |x|} from hx), Pi.one_apply]
      have : 0 ≤ s ^ 2 / 2 * f x := by positivity
      linarith [Real.neg_one_le_cos (s * x)]
    · rw [Set.indicator_of_notMem (show x ∉ {x | A ≤ |x|} from hx), mul_zero, add_zero]
      have hfx : f x = x ^ 2 := min_eq_left (by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) (not_le.1 hx).le 2)
      rw [hfx]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := s * x)]
  have hmeasS : MeasurableSet {x : ℝ | A ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have hf_int : Integrable f μ :=
    (integrable_const (A ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
      exact min_le_right _ _)
  have hind_int : Integrable (Set.indicator {x | A ≤ |x|} (1 : ℝ → ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hmeasS
  have hcos_int : Integrable (fun x : ℝ ↦ 1 - Real.cos (s * x)) μ :=
    (integrable_const (2 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.cos_le_one (s * x), Real.neg_one_le_cos (s * x)])
  have hI : ∫ x, (1 - Real.cos (s * x)) ∂μ ≤
      s ^ 2 / 2 * ∫ x, f x ∂μ + 2 * μ.real {x | A ≤ |x|} := by
    calc ∫ x, (1 - Real.cos (s * x)) ∂μ
        ≤ ∫ x, (s ^ 2 / 2 * f x + 2 * Set.indicator {x | A ≤ |x|} (1 : ℝ → ℝ) x) ∂μ :=
          integral_mono hcos_int ((hf_int.const_mul _).add (hind_int.const_mul _)) hpt
      _ = s ^ 2 / 2 * ∫ x, f x ∂μ + 2 * μ.real {x | A ≤ |x|} := by
          rw [integral_add (hf_int.const_mul _) (hind_int.const_mul _), integral_const_mul,
            integral_const_mul, integral_indicator_one hmeasS]
  have hr : -1 < -(1 + ε) / 2 := by linarith
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ 2 * (C * t ^ (-(1 + ε) / 2))) (Set.Ioc 0 (A ^ 2)) :=
    ((intervalIntegral.intervalIntegrable_rpow' hr).1).const_mul C |>.const_mul 2
  have hf_bound : ∫ x, f x ∂μ ≤ 4 * C * A ^ (1 - ε) / (1 - ε) := by
    rw [hf_int.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall fun x ↦ le_min (sq_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun x ↦ min_le_right _ _)]
    calc ∫ t in Set.Ioc 0 (A ^ 2), μ.real {x | t ≤ f x}
        ≤ ∫ t in Set.Ioc 0 (A ^ 2), 2 * (C * t ^ (-(1 + ε) / 2)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun t ↦ measureReal_nonneg)
            hrhs_int ?_
          refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
          have hsub : {x | t ≤ f x} ⊆ {x | √t ≤ |x|} := fun x hx ↦ by
            have hx2 : t ≤ x ^ 2 := le_trans hx (min_le_left _ _)
            calc √t ≤ √(x ^ 2) := Real.sqrt_le_sqrt hx2
              _ = |x| := Real.sqrt_sq_eq_abs x
          calc μ.real {x | t ≤ f x} ≤ μ.real {x | √t ≤ |x|} := measureReal_mono hsub
            _ ≤ 2 * (C * √t ^ (-(1 + ε))) := htwo _ (Real.sqrt_pos.2 ht.1)
            _ = 2 * (C * t ^ (-(1 + ε) / 2)) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le]
                ring_nf
      _ = 2 * (C * ((A ^ 2) ^ ((1 - ε) / 2) / ((1 - ε) / 2))) := by
          rw [integral_const_mul, integral_const_mul,
            ← intervalIntegral.integral_of_le (by positivity), integral_rpow (Or.inl hr),
            Real.zero_rpow (by linarith)]
          ring_nf
      _ = 4 * C * A ^ (1 - ε) / (1 - ε) := by
          rw [show (A ^ 2) ^ ((1 - ε) / 2) = A ^ (1 - ε) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
            ring_nf]
          field_simp
          ring
  have hAs1 : A ^ (1 - ε) * s ^ 2 = |s| ^ (1 + ε) := by
    have h : |s| ^ (1 + ε) = |s| ^ (2 : ℝ) / |s| ^ (1 - ε) := by
      rw [← Real.rpow_sub hs0]
      ring_nf
    rw [h, Real.rpow_two, sq_abs, hA, Real.inv_rpow hs0.le]
    field_simp
  have hAs2 : A ^ (-(1 + ε)) = |s| ^ (1 + ε) := by
    rw [hA, Real.inv_rpow hs0.le, Real.rpow_neg hs0.le, inv_inv]
  calc ∫ x, (1 - Real.cos (s * x)) ∂μ
      ≤ s ^ 2 / 2 * ∫ x, f x ∂μ + 2 * μ.real {x | A ≤ |x|} := hI
    _ ≤ s ^ 2 / 2 * (4 * C * A ^ (1 - ε) / (1 - ε)) + 2 * (2 * (C * A ^ (-(1 + ε)))) := by
        gcongr
        exact htwo A hA0
    _ = C * (2 / (1 - ε) + 4) * |s| ^ (1 + ε) := by
        rw [← hAs1, hAs2]
        rw [← hAs1]
        field_simp
        ring

/-- **Characteristic functions of symmetric heavy-tailed laws.** Let $G$ be a symmetric
probability measure on $\mathbb{R}$, so that $G(-\infty, -x] = G[x, \infty)$, with
$G[x, \infty) \le C x^{-(1 + \varepsilon)}$ for every $x > 0$, for some real $C$ and some
$\varepsilon \in (0, 1)$. Then there is $C' > 0$ with

$$|1 - \varphi_G(s)| < C' |s|^{1 + \varepsilon} \quad \text{for every } s \neq 0,$$

where $\varphi_G$ is the characteristic function of $G$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019), 1813–1830,
read in the preprint arXiv:1511.07506v1, Proposition 5.1 (pp. 13–14), which assumes $C > 0$ and
states the strict bound for every real $s$; the restriction to $s \neq 0$, since both sides vanish
at $s = 0$, and the extension to every real $C$ are derived here. The proof follows the source's
split of $\int (1 - \cos(s x)) \, dG(x)$ at a multiple of $1 / |s|$, and the bound on the inner
part is derived here, by the layer-cake formula in place of the source's integration by parts. -/
theorem exists_norm_one_sub_charFun_lt_of_tail_le {G : ProbabilityMeasure ℝ}
    (hsymm : (G : Measure ℝ).map Neg.neg = G) {C ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (htail : ∀ x : ℝ, 0 < x → (G : Measure ℝ).real (Set.Ici x) ≤ C * x ^ (-(1 + ε))) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ s : ℝ, s ≠ 0 →
      ‖1 - charFun (G : Measure ℝ) s‖ < C' * |s| ^ (1 + ε) := by
  set C₀ := max C 0
  have htail₀ : ∀ x : ℝ, 0 < x → (G : Measure ℝ).real (Set.Ici x) ≤ C₀ * x ^ (-(1 + ε)) :=
    fun x hx ↦ (htail x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  have hK : 0 ≤ C₀ * (2 / (1 - ε) + 4) :=
    mul_nonneg (le_max_right _ _)
      (by have := div_pos two_pos (by linarith : (0 : ℝ) < 1 - ε); linarith)
  refine ⟨C₀ * (2 / (1 - ε) + 4) + 1, by linarith, fun s hs ↦ ?_⟩
  have hpos : 0 < |s| ^ (1 + ε) := Real.rpow_pos_of_pos (abs_pos.2 hs) _
  calc ‖1 - charFun (G : Measure ℝ) s‖ ≤ C₀ * (2 / (1 - ε) + 4) * |s| ^ (1 + ε) :=
        norm_one_sub_charFun_le_of_tail_le hsymm hε₀ hε₁ htail₀ s
    _ < (C₀ * (2 / (1 - ε) + 4) + 1) * |s| ^ (1 + ε) := by nlinarith

/-- **Convergence of the infinite product under symmetric heavy tails.** Let $G$ be a symmetric
probability measure on $\mathbb{R}$ with $G[x, \infty) \le C x^{-(1 + \varepsilon)}$ for every
$x > 0$, for some real $C$ and some $\varepsilon \in (0, 1)$. Then for every $s$ the partial
products $\prod_{j < n} \varphi_G(s / 2^j)^{2^j}$ converge as $n \to \infty$, where $\varphi_G$ is
the characteristic function of $G$.

Source: K. Bartoszek, J. Domsta and M. Pułka, Bull. Malays. Math. Sci. Soc. 42 (2019),
1813–1830, read in the preprint arXiv:1511.07506v1, which derives the convergence of this product
from the bound of Proposition 5.1 (pp. 13–14), with $C > 0$, through Theorem 4.3 (iii) and
Remark 4.4 (pp. 11–12); the proof follows the source's, through the bound of Proposition 5.1 with
the exponent $p = 1 + \varepsilon$, and the statement for every real $C$ is derived here. -/
theorem exists_tendsto_prod_charFun_of_tail_le {G : ProbabilityMeasure ℝ}
    (hsymm : (G : Measure ℝ).map Neg.neg = G) {C ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (htail : ∀ x : ℝ, 0 < x → (G : Measure ℝ).real (Set.Ici x) ≤ C * x ^ (-(1 + ε)))
    (s : ℝ) :
    ∃ L : ℂ, Tendsto (fun n ↦ ∏ j ∈ range n,
      charFun (G : Measure ℝ) (((2 : ℝ) ^ j)⁻¹ * s) ^ 2 ^ j) atTop (𝓝 L) := by
  set C₀ := max C 0
  have htail₀ : ∀ x : ℝ, 0 < x → (G : Measure ℝ).real (Set.Ici x) ≤ C₀ * x ^ (-(1 + ε)) :=
    fun x hx ↦ (htail x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le _))
  obtain ⟨L, hL⟩ := exists_tendsto_prod_charFun_of_norm_le (G := G) (A := C₀ * (2 / (1 - ε) + 4))
    (by linarith : 1 < 1 + ε) one_pos (fun t _ _ ↦ by
      rw [Real.norm_eq_abs]
      exact norm_one_sub_charFun_le_of_tail_le hsymm hε₀ hε₁ htail₀ t) s
  exact ⟨L, by simpa only [smul_eq_mul] using hL⟩

end Real

end ProbabilityTheory
