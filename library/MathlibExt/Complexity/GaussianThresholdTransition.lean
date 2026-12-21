/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Distributions.GaussianTail
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open MeasureTheory ProbabilityTheory Real Set Polynomial Filter
open scoped Topology ContDiff

private lemma boundedPolynomial (P : ℤ[X]) : ∃ C : ℝ, ∀ x : ℝ,
    |aeval x P| * exp (-(x^2/2)) ≤ C := by
  induction P using Polynomial.induction_on' with
  | add P Q p q =>
    obtain ⟨C,hC⟩ := p; obtain ⟨D,hD⟩ := q; refine ⟨C+D,?_⟩; intro x
    rw [map_add]; apply (mul_le_mul_of_nonneg_right (abs_add_le ..) (exp_pos _).le).trans
    rw [add_mul]; exact add_le_add (hC x) (hD x)
  | monomial k a =>
    refine ⟨|(a:ℝ)| * (1+2^k*k.factorial),?_⟩; intro x
    rw [aeval_monomial,abs_mul,abs_pow,mul_assoc]; apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have pow := Real.pow_div_factorial_le_exp (x^2/2) (by positivity) k
    have e : |x|^k≤1+(x^2)^k := by
      by_cases small : |x|≤1
      · linarith [pow_le_one₀ (abs_nonneg _) small (n := k),pow_nonneg (sq_nonneg x) k]
      · have le := pow_le_pow_left₀ (abs_nonneg _) (show |x|≤x^2 by nlinarith [sq_abs x]) k
        linarith
    have half : 1≤exp (x^2/2) := one_le_exp (by positivity)
    rw [div_pow] at pow; field_simp at pow; nlinarith only [pow,e,half]

/-- **A Gaussian-smoothed threshold has a controlled transition band and explicit derivatives.**
Let $Z$ be a standard normal variable and let $F_{u,s}(x)$ be the probability of $x+sZ\le u$.
For $0<s<1/2$ and every real $u$, the function $F_{u,s}$ is strictly decreasing and smooth,
$F_{u,s}(x)=\Phi((u-x)/s)$ for every $x$, where $\Phi$ is the standard normal distribution
function, and whenever $|x-u|\ge s\sqrt{2\ln(1/s)}$ the distance from $F_{u,s}(x)$ to the
indicator of $x\le u$ is at most $s/2$. For each $k\in\mathbb{N}$ there is a constant $C_k$
such that for all real $u$, all $s>0$ and all real $x$, writing $z=(u-x)/s$, the derivative of
order $k+1$ of $F_{u,s}$ at $x$ equals $-H_k(z)\varphi(z)/s^{k+1}$, where $H_k$ is the monic
(probabilists') Hermite polynomial and $\varphi$ the standard normal density, and its absolute
value is at most $C_k/s^{k+1}$.

Sources: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.41(a), pp. 380–381, which asks that the smoothed threshold
be decreasing, lie strictly below the indicator to the left of the threshold and strictly above
it to the right, approximate the indicator away from the threshold, and have scaled derivative
bounds; the strict comparison with the indicator is not formalized here.
The Hermite form of the Gaussian derivatives is from the same book, Definition 11.29,
equation (11.10), p. 338 (not read; unverified). The rescaled derivative formula for $F_{u,s}$
(its sign and the factor $s^{-(k+1)}$), the exact Gaussian CDF expression and the explicit
transition width with error $s/2$ are derived here. -/
theorem gaussian_threshold_transition :
    let μ := gaussianReal 0 1
    let F := fun u s x : ℝ => μ.real {z | x+s*z ≤ u}
    (∀ u s : ℝ, s ∈ Ioo (0:ℝ) (1/2) → StrictAnti (F u s) ∧ ContDiff ℝ ∞ (F u s) ∧
      ∀ x, (F u s x = cdf μ ((u-x)/s)) ∧ (s*sqrt (2*log (1/s)) ≤ |x-u| →
        |F u s x - (if x≤u then 1 else 0)| ≤ s/2)) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ u s : ℝ, 0 < s → ∀ x,
        let z := (u-x)/s
        iteratedDeriv (k+1) (F u s) x = -(aeval z (hermite k))*gaussianPDFReal 0 1 z/s^(k+1) ∧
          |iteratedDeriv (k+1) (F u s) x| ≤ C/s^(k+1) := by
  intro μ F; let φ := gaussianPDFReal 0 1; let Φ := fun x => cdf μ x
  have form u {s : ℝ} (sp : 0<s) x : F u s x = Φ ((u-x)/s) := by
    dsimp only [F,Φ]; rw [cdf_eq_real]; congr 1; ext z; change x+s*z≤u ↔ z≤_
    rw [le_div_iff₀ sp]; constructor <;> intro h <;> linarith
  have df : deriv Φ = φ := funext fun x => (hasDerivAt_stdNormal_cdf x).deriv
  have sm : ContDiff ℝ ∞ Φ := contDiff_infty_iff_deriv.mpr ⟨fun x =>
    (hasDerivAt_stdNormal_cdf x).differentiableAt,by
      rw [df]; change ContDiff ℝ ∞ (gaussianPDFReal 0 1)
      rw [gaussianPDFReal_def]; fun_prop⟩
  constructor
  · intro u s hs; have pos := hs.1; rw [funext (form u pos)]
    have inc := strictMono_cdf_gaussianReal 0 (one_ne_zero : (1:NNReal)≠0)
    refine ⟨fun x y h => inc (div_lt_div_of_pos_right (by linarith) pos),
      sm.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (u-x)/s)),?_⟩
    intro x; refine ⟨rfl,?_⟩; intro away
    let h := sqrt (2*log (1/s))
    have lpos : 0<log (1/s) := log_pos ((one_lt_div pos).mpr (by linarith [hs.2]))
    have hpos : 0<h := sqrt_pos.mpr (by positivity)
    have tail : 1-Φ h ≤ s/2 := by
      have v := gaussianReal_Ioi_le_half_exp (u := h) hpos.le
      have bound := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) v
      rw [ENNReal.toReal_ofReal (by positivity), ← measureReal_def,← compl_Iic,
        probReal_compl_eq_one_sub measurableSet_Iic] at bound
      have z : -(h^2)/2= -log (1/s) := by dsimp [h]; rw [sq_sqrt (by positivity)]; ring
      rw [z,exp_neg,exp_log (by positivity),one_div,inv_inv] at bound
      simpa [Φ,μ,cdf_eq_real] using bound
    by_cases lo : x≤u
    · rw [ite_eq_left lo,abs_of_nonpos (sub_nonpos.mpr (cdf_le_one μ _))]
      have le : h ≤ (u-x)/s := by
        rw [le_div_iff₀ pos]; rwa [abs_of_nonpos (sub_nonpos.mpr lo),neg_sub,mul_comm] at away
      linarith only [inc.monotone le,tail]
    · rw [ite_eq_right lo,sub_zero,abs_of_nonneg (cdf_nonneg μ _)]
      have le : (u-x)/s ≤ -h := by
        rw [div_le_iff₀ pos]; rw [abs_of_nonneg (by linarith)] at away; linarith
      have sym := cdf_gaussianReal_neg h; apply (inc.monotone le).trans
      rw [sym]; exact tail
  · intro k; obtain ⟨B,bound⟩ := boundedPolynomial (hermite k)
    let A := (sqrt (2*π))⁻¹; refine ⟨A*B,?_⟩; intro u s sp x z
    have f : F u s = fun y => (fun t => Φ (s⁻¹*t)) (u-y) := by
      funext y; rw [form _ sp,div_eq_inv_mul]
    have pdf : φ=fun t : ℝ => A*exp (-(t^2/2)) := by funext t; simp [A,φ,gaussianPDFReal,neg_div]
    have d := iteratedDeriv_comp_const_mul (sm.of_le (by simp)) s⁻¹ (n := k+1)
    have D : iteratedDeriv (k+1) (F u s) x = -(aeval z (hermite k))*φ z/s^(k+1) := by
      rw [f,iteratedDeriv_comp_const_sub (k+1) (fun t => Φ (s⁻¹*t)) u,d]
      have d' : iteratedDeriv (k+1) Φ=iteratedDeriv k φ := by rw [iteratedDeriv_succ',df]
      simp only [d',pdf,iteratedDeriv_const_mul_field,iteratedDeriv_eq_iterate,
        deriv_gaussian_eq_hermite_mul_gaussian,smul_eq_mul]
      dsimp only [z]; rw [div_eq_inv_mul]; simp only [pow_succ,inv_pow]; ring_nf; simp
    refine ⟨D,?_⟩
    rw [D,abs_div,abs_mul,abs_neg,abs_of_nonneg (gaussianPDFReal_nonneg ..),
      abs_of_pos (pow_pos sp _)]
    apply div_le_div_of_nonneg_right _ (pow_nonneg sp.le _)
    change |aeval z (hermite k)| * φ z ≤ A*B; rw [pdf]; rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bound z) (by positivity)

end MathlibExt.Complexity
