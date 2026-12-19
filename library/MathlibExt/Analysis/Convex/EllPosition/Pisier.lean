/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.MeasureTheory.Function.L2Space
public import MathlibExt.Analysis.Convex.EllPosition.Density
public import MathlibExt.Analysis.Convex.EllPosition.HilbertBound
public import MathlibExt.Analysis.Convex.EllPosition.Lewis
public import MathlibExt.Analysis.Convex.EllPosition.ThreeLines
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pisier's bound on the Gaussian projection

Let `N` be a norm on a finite-dimensional real inner product space `E` and `H` a function with
`⟪x, y⟫ ≤ N x * H y` (for instance the dual norm). Suppose a linear isomorphism `S` satisfies
`N x ≤ ‖S x‖ ≤ d N x`. Then for every `0 < r ≤ 1` and all trigonometric polynomials `ψ, G`,

`|gaussPair ψ G| ≤ d ^ ((4 / π) arctan r) / r · (∫ H (ψ x)² dγ)^{1/2} (∫ N (G x)² dγ)^{1/2}`,

where `gaussPair ψ G` pairs the Gaussian-projection coefficients of `ψ` and `G`;
`PisierL2` extends the bound to `L²`. This is the estimate for the Gaussian projection on
`L²(γ; (E, N))` in G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge
University Press, 1989, Chapter 2 (not read; unverified). When `log d ≥ π / 4`, the choice
`r = π / (4 log d)` gives the bound `(4 e / π) log d`.

The proof: for trigonometric polynomials the pairing is the derivative at `0` of the entire
function `TrigPoly.pair ψ G`, which is bounded by `m = ‖ψ‖ ‖G‖` on `[-1, 1]` (the Gaussian
rotation averages `TrigPoly.mehler`, the classical Mehler operator restricted to trigonometric
polynomials, are contractions of `L²(γ; (E, N))`) and by `d m` on the unit disc (the
Hilbert-space bound); the two-constants bound and Cauchy's estimate give the claim.

The fields of `DualGauges` already force `N` to be bounded below by a multiple of the norm:
`‖x‖² = ⟪x, x⟫ ≤ N x * H x ≤ C N x ‖x‖` (`DualGauges.norm_le_mul_N`).

## References

* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*,
  Ann. of Math. 115 (1982) (not read; unverified).
* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989, Chapter 2 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A pair of dual gauges.** Let $E$ be a real inner product space. A pair of dual gauges on $E$
consists of two functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even
($N(-x) = N(x)$ and $H(-x) = H(x)$) and subadditive, such that $N$ is positively homogeneous
($N(cx) = c N(x)$ for $c \ge 0$), each of $N$ and $H$ is bounded by a constant multiple of the norm
of $E$, and $\langle x, y\rangle \le N(x) H(y)$ for all $x, y \in E$. The model case is a norm $N$
with its dual norm $H(y) = \sup\{\langle x, y\rangle : N(x) \le 1\}$; the definition does not ask
that $H$ be homogeneous or exactly the dual of $N$. That $N(x) = 0$ only for $x = 0$ is not a field:
it follows from the others, since $\lVert x\rVert^2 \le N(x) H(x) \le C N(x) \lVert x\rVert$.

Source: defined here. -/
structure DualGauges (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- The function $N$, which plays the role of a norm. -/
  N : E → ℝ
  /-- The function $H$, which plays the role of the dual norm. -/
  H : E → ℝ
  N_nonneg : ∀ x, 0 ≤ N x
  H_nonneg : ∀ x, 0 ≤ H x
  N_cont : Continuous N
  H_cont : Continuous H
  N_neg : ∀ x, N (-x) = N x
  H_neg : ∀ x, H (-x) = H x
  N_add : ∀ x y, N (x + y) ≤ N x + N y
  H_add : ∀ x y, H (x + y) ≤ H x + H y
  N_smul : ∀ (c : ℝ) x, 0 ≤ c → N (c • x) = c * N x
  N_le : ∃ C, 0 ≤ C ∧ ∀ x, N x ≤ C * ‖x‖
  H_le : ∃ C, 0 ≤ C ∧ ∀ x, H x ≤ C * ‖x‖
  inner_le : ∀ x y, ⟪x, y⟫ ≤ N x * H y

namespace DualGauges

variable (D : DualGauges E)

/-- **Two-sided inner-product bound for dual gauges.** Let $E$ be a real inner product space and
$(N, H)$ a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are
nonnegative, continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a
constant multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$.
Then $|\langle x, y\rangle| \le N(x) H(y)$ for all $x, y \in E$. -/
theorem abs_inner_le (x y : E) : |⟪x, y⟫| ≤ N D x * H D y := by
  rw [abs_le]
  constructor
  · have := D.inner_le (-x) y
    rw [inner_neg_left, D.N_neg] at this
    linarith
  · exact D.inner_le x y

/-- **Convexity of the first gauge.** Let $E$ be a real inner product space and $(N, H)$ a pair of
dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous,
even and subadditive, with $N$ positively homogeneous, each bounded by a constant multiple of the
norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then $N$ is a convex
function on $E$. -/
theorem convexOn_N : ConvexOn ℝ univ D.N := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc D.N (a • x + b • y) ≤ D.N (a • x) + D.N (b • y) := D.N_add _ _
    _ = a • D.N x + b • D.N y := by rw [D.N_smul a x ha, D.N_smul b y hb]; rfl

/-- **Convexity of the squared first gauge.** Let $E$ be a real inner product space and $(N, H)$ a
pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative,
continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a constant
multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Then
$x \mapsto N(x)^2$ is a convex function on $E$. -/
theorem convexOn_N_sq : ConvexOn ℝ univ (fun x ↦ D.N x ^ 2) :=
  D.convexOn_N.pow (fun x _ ↦ D.N_nonneg x) 2

/-- **Norm bounded by a multiple of the first gauge.** Let $E$ be a real inner product space and
$(N, H)$ a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are
nonnegative, continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a
constant multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$.
Then there is a real $C \ge 0$ with $\lVert x\rVert \le C \, N(x)$ for every $x \in E$; one may take
for $C$ any constant with $H(y) \le C \lVert y\rVert$ for all $y$. -/
theorem norm_le_mul_N : ∃ C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * D.N x := by
  obtain ⟨C, hC, hle⟩ := D.H_le
  refine ⟨C, hC, fun x ↦ ?_⟩
  rcases (norm_nonneg x).lt_or_eq with hx | hx
  · have h1 : ‖x‖ ^ 2 ≤ D.N x * (C * ‖x‖) := by
      rw [← real_inner_self_eq_norm_sq]
      exact (D.inner_le x x).trans (mul_le_mul_of_nonneg_left (hle x) (D.N_nonneg x))
    nlinarith
  · rw [← hx]
    exact mul_nonneg hC (D.N_nonneg x)

/-- **Positive lower bound of the first gauge by the norm.** Let $E$ be a real inner product space
and $(N, H)$ a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are
nonnegative, continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a
constant multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$.
Then there is a real $c > 0$ with $c \lVert x\rVert \le N(x)$ for every $x \in E$. -/
theorem exists_pos_mul_norm_le_N : ∃ c > 0, ∀ x, c * ‖x‖ ≤ D.N x := by
  obtain ⟨C, hC, hle⟩ := D.norm_le_mul_N
  refine ⟨(C + 1)⁻¹, by positivity, fun x ↦ ?_⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [hle x, D.N_nonneg x]

/-- **Nondegeneracy of the first gauge.** Let $E$ be a real inner product space and $(N, H)$ a pair
of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative,
continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a constant
multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. If
$N(x) = 0$, then $x = 0$. -/
theorem eq_zero_of_N_eq_zero {x : E} (hx : D.N x = 0) : x = 0 := by
  obtain ⟨C, -, hle⟩ := D.norm_le_mul_N
  have h := hle x
  rw [hx, mul_zero] at h
  exact norm_le_zero_iff.1 h

end DualGauges

section CauchySchwarz

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Cauchy–Schwarz inequality `∫ f g ≤ √(∫ f²) √(∫ g²)` for nonnegative square-integrable `f,
g`. -/
private theorem integral_mul_le_sqrt_mul_sqrt {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x)
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ f x ^ 2) μ) (hg : Integrable (fun x ↦ g x ^ 2) μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hfg : Integrable (fun x ↦ f x * g x) μ := by
    refine ((hf.add hg).div_const 2).mono' (hfm.mul hgm) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 x) (hg0 x))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f x - g x)]
  refine Real.le_sqrt_mul_sqrt_of_forall (integral_nonneg fun x ↦ sq_nonneg _)
    (integral_nonneg fun x ↦ sq_nonneg _) fun l hl ↦ ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hf.const_mul _)
    (hg.const_mul _), ← integral_div]
  refine integral_mono hfg (((hf.const_mul _).add (hg.const_mul _)).div_const _) fun x ↦ ?_
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  have : 0 ≤ l⁻¹ * (l * f x - g x) ^ 2 := by positivity
  have hll : l⁻¹ * l = 1 := inv_mul_cancel₀ hl.ne'
  change f x * g x ≤ (l * f x ^ 2 + l⁻¹ * g x ^ 2) / 2
  nlinarith [this, hll]

end CauchySchwarz

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

namespace DualGauges

variable (D : DualGauges E)

/-- **Square-integrability of the first gauge of a trigonometric polynomial.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $(N, H)$ be a pair of dual gauges on
$E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and
subadditive, with $N$ positively homogeneous, each bounded by a constant multiple of the norm of
$E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Let $G$ be a trigonometric
polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine coefficients $b_j$
in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x, t_j\rangle\, a_j +
\sin\langle x, t_j\rangle\, b_j)$. Then $x \mapsto N(G(x))^2$ is integrable with respect to
$\gamma$. -/
theorem integrable_N_sq_eval (G : TrigPoly E) :
    Integrable (fun x ↦ D.N (G.eval x) ^ 2) (stdGaussian E) := by
  obtain ⟨C, hC, hle⟩ := D.N_le
  refine integrable_stdGaussian_of_bounded ((D.N_cont.comp G.continuous_eval).pow 2)
    ((C * ∑ j, (‖G.cosCoef j‖ + ‖G.sinCoef j‖)) ^ 2) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (D.N_nonneg _)
    ((hle _).trans (mul_le_mul_of_nonneg_left (G.norm_eval_le x) hC)) 2

/-- **Square-integrability of the second gauge of a trigonometric polynomial.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $(N, H)$ be a pair of dual gauges on
$E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and
subadditive, with $N$ positively homogeneous, each bounded by a constant multiple of the norm of
$E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Let $G$ be a trigonometric
polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine coefficients $b_j$
in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x, t_j\rangle\, a_j +
\sin\langle x, t_j\rangle\, b_j)$. Then $x \mapsto H(G(x))^2$ is integrable with respect to
$\gamma$. -/
theorem integrable_H_sq_eval (G : TrigPoly E) :
    Integrable (fun x ↦ D.H (G.eval x) ^ 2) (stdGaussian E) := by
  obtain ⟨C, hC, hle⟩ := D.H_le
  refine integrable_stdGaussian_of_bounded ((D.H_cont.comp G.continuous_eval).pow 2)
    ((C * ∑ j, (‖G.cosCoef j‖ + ‖G.sinCoef j‖)) ^ 2) fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (D.H_nonneg _)
    ((hle _).trans (mul_le_mul_of_nonneg_left (G.norm_eval_le x) hC)) 2

/-- **Contraction bound for Gaussian rotation averages.** Let $E$ be a finite-dimensional real inner
product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect
to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let $(N, H)$ be
a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative,
continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a constant
multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Let $\psi$
and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients
$\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$
and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x,
s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and
$w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights. For a real $\rho$ with $|\rho| \le 1$,
let $G_\rho$ be the trigonometric polynomial with frequencies $\rho t_j$, cosine coefficients
$e^{-(1-\rho^2)\lVert t_j\rVert^2/2} a_j$ and sine coefficients
$e^{-(1-\rho^2)\lVert t_j\rVert^2/2} b_j$. Then

$$
|\langle \psi, G_\rho\rangle_2| \le \Bigl(\int_E H(\psi(x))^2 \, d\gamma(x)\Bigr)^{1/2}
\Bigl(\int_E N(G(x))^2 \, d\gamma(x)\Bigr)^{1/2},
$$

where for trigonometric polynomials $\psi$ and $G$ written as above, $\langle \psi, G\rangle_2$ is
the closed-form sum

$$
\langle \psi, G\rangle_2 = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh\langle s_l, t_j\rangle + \langle \beta_l, b_j\rangle \sinh\langle s_l, t_j\rangle\bigr)
$$
-/
theorem abs_inner2_mehler_le (ψ G : TrigPoly E) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    |TrigPoly.inner2 ψ (G.mehler ρ)| ≤
      √(∫ x, D.H (ψ.eval x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, D.N (G.eval x) ^ 2 ∂(stdGaussian E)) := by
  set γ := stdGaussian E
  set σ := √(1 - ρ ^ 2)
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ρ, sq_abs ρ]
  have hρσ : ρ ^ 2 + σ ^ 2 = 1 := by rw [Real.sq_sqrt (by linarith)]; ring
  set M := (G.mehler ρ).eval
  have hM : ∀ x, M x = ∫ y, G.eval (ρ • x + σ • y) ∂γ := fun x ↦
    (G.integral_eval_rotation hρσ x).symm
  rw [← TrigPoly.integral_inner_eval]
  have hint1 : Integrable (fun x ↦ ⟪ψ.eval x, M x⟫) γ := by
    rw [show (fun x ↦ ⟪ψ.eval x, M x⟫) = fun x ↦ ⟪ψ.eval x, (G.mehler ρ).eval x⟫ from rfl]
    exact integrable_stdGaussian_of_bounded
      (ψ.continuous_eval.inner (G.mehler ρ).continuous_eval) _ fun x ↦
        (norm_inner_le_norm _ _).trans (mul_le_mul (ψ.norm_eval_le x)
          ((G.mehler ρ).norm_eval_le x) (norm_nonneg _)
          (Finset.sum_nonneg fun j _ ↦ by positivity))
  have hHψ := D.integrable_H_sq_eval ψ
  have hNM := D.integrable_N_sq_eval (G.mehler ρ)
  have hmeasH : AEStronglyMeasurable (fun x ↦ D.H (ψ.eval x)) γ :=
    (D.H_cont.comp ψ.continuous_eval).aestronglyMeasurable
  have hmeasN : AEStronglyMeasurable (fun x ↦ D.N (M x)) γ :=
    (D.N_cont.comp (G.mehler ρ).continuous_eval).aestronglyMeasurable
  have hprod : Integrable (fun x ↦ D.H (ψ.eval x) * D.N (M x)) γ := by
    refine ((hHψ.add hNM).div_const 2).mono' (hmeasH.mul hmeasN) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (D.H_nonneg _) (D.N_nonneg _))]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (D.H (ψ.eval x) - D.N (M x))]
  have h1 : |∫ x, ⟪ψ.eval x, M x⟫ ∂γ| ≤ ∫ x, D.H (ψ.eval x) * D.N (M x) ∂γ := by
    refine (abs_integral_le_integral_abs).trans (integral_mono hint1.abs hprod fun x ↦ ?_)
    rw [real_inner_comm]
    exact (D.abs_inner_le _ _).trans_eq (mul_comm _ _)
  have h2 := integral_mul_le_sqrt_mul_sqrt (μ := γ) (fun x ↦ D.H_nonneg (ψ.eval x))
    (fun x ↦ D.N_nonneg (M x)) hmeasH hmeasN hHψ hNM
  -- Jensen and rotation invariance
  have hrot := integrable_rotation_stdGaussian hρσ (D.integrable_N_sq_eval G)
  have h3 : ∫ x, D.N (M x) ^ 2 ∂γ ≤ ∫ x, D.N (G.eval x) ^ 2 ∂γ := by
    rw [← integral_integral_rotation_stdGaussian hρσ (D.integrable_N_sq_eval G)]
    refine integral_mono hNM hrot.integral_prod_left fun x ↦ ?_
    have hfint : Integrable (fun y ↦ G.eval (ρ • x + σ • y)) γ :=
      integrable_stdGaussian_of_bounded
        (G.continuous_eval.comp (by fun_prop : Continuous fun y : E ↦ ρ • x + σ • y)) _
        fun y ↦ G.norm_eval_le _
    have hgint : Integrable (fun y ↦ D.N (G.eval (ρ • x + σ • y)) ^ 2) γ := by
      obtain ⟨C, hC, hle⟩ := D.N_le
      refine integrable_stdGaussian_of_bounded
        ((D.N_cont.comp (G.continuous_eval.comp
          (by fun_prop : Continuous fun y : E ↦ ρ • x + σ • y))).pow 2)
        ((C * ∑ j, (‖G.cosCoef j‖ + ‖G.sinCoef j‖)) ^ 2) fun y ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (D.N_nonneg _)
        ((hle _).trans (mul_le_mul_of_nonneg_left (G.norm_eval_le _) hC)) 2
    have hJ := D.convexOn_N_sq.map_integral_le (μ := γ)
      (D.N_cont.pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hfint hgint
    change D.N (M x) ^ 2 ≤ ∫ y, D.N (G.eval (ρ • x + σ • y)) ^ 2 ∂γ
    rw [hM x]
    exact hJ
  calc |∫ x, ⟪ψ.eval x, M x⟫ ∂γ| ≤ ∫ x, D.H (ψ.eval x) * D.N (M x) ∂γ := h1
    _ ≤ √(∫ x, D.H (ψ.eval x) ^ 2 ∂γ) * √(∫ x, D.N (M x) ^ 2 ∂γ) := h2
    _ ≤ _ := by gcongr

/-- **Hilbert-space bound on the complex pairing function.** Let $E$ be a finite-dimensional real
inner product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect
to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let $(N, H)$ be
a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative,
continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a constant
multiple of the norm of $E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Let
$S : E \to E$ be an invertible continuous linear map and $d \ge 0$ a real number with
$N(x) \le \lVert S x\rVert \le d \, N(x)$ for every $x \in E$. Let $\psi$ and $G$ be trigonometric
polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients $\alpha_l$ and sine
coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x, s_l\rangle\,
\alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x, t_j\rangle\,
a_j + \sin\langle x, t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and
$w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights. Then for every complex $z$ with
$|z| \le 1$,

$$
|\Pi_{\psi,G}(z)| \le d \Bigl(\int_E H(\psi(x))^2 \, d\gamma(x)\Bigr)^{1/2}
\Bigl(\int_E N(G(x))^2 \, d\gamma(x)\Bigr)^{1/2},
$$

where $\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem norm_pair_le (S : E ≃L[ℝ] E) {d : ℝ} (hd : 0 ≤ d) (hS1 : ∀ x, D.N x ≤ ‖S x‖)
    (hS2 : ∀ x, ‖S x‖ ≤ d * D.N x) (ψ G : TrigPoly E) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖TrigPoly.pair ψ G z‖ ≤ d * (√(∫ x, D.H (ψ.eval x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, D.N (G.eval x) ^ 2 ∂(stdGaussian E))) := by
  set γ := stdGaussian E
  set S' : E →L[ℝ] E := ContinuousLinearMap.adjoint (S.symm : E →L[ℝ] E)
  have hS' : ∀ u v, ⟪S' u, (S : E →L[ℝ] E) v⟫ = ⟪u, v⟫ := fun u v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp
  have hS'H : ∀ y, ‖S' y‖ ≤ D.H y := by
    intro y
    have h1 : ‖S' y‖ ^ 2 ≤ ‖S' y‖ * D.H y := by
      rw [← real_inner_self_eq_norm_sq]
      have e1 : S' y = (S : E →L[ℝ] E) (S.symm (S' y)) := by simp
      calc ⟪S' y, S' y⟫ = ⟪S' y, (S : E →L[ℝ] E) (S.symm (S' y))⟫ := by rw [← e1]
        _ = ⟪y, S.symm (S' y)⟫ := hS' _ _
        _ = ⟪S.symm (S' y), y⟫ := real_inner_comm _ _
        _ ≤ D.N (S.symm (S' y)) * D.H y := D.inner_le _ _
        _ ≤ ‖S (S.symm (S' y))‖ * D.H y :=
            mul_le_mul_of_nonneg_right (hS1 _) (D.H_nonneg _)
        _ = ‖S' y‖ * D.H y := by simp
    rcases (norm_nonneg (S' y)).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; exact D.H_nonneg y
  rw [← TrigPoly.pair_map ψ G S' S hS' z]
  refine (TrigPoly.norm_pair_le (ψ.map S') (G.map S) hz).trans ?_
  rw [← TrigPoly.integral_inner_eval, ← TrigPoly.integral_inner_eval]
  simp_rw [TrigPoly.eval_map, real_inner_self_eq_norm_sq]
  have hA : √(∫ x, ‖S' (ψ.eval x)‖ ^ 2 ∂γ) ≤ √(∫ x, D.H (ψ.eval x) ^ 2 ∂γ) := by
    refine Real.sqrt_le_sqrt (integral_mono ?_ (D.integrable_H_sq_eval ψ) fun x ↦ ?_)
    · have := (ψ.map S').memLp_eval
      simpa [TrigPoly.eval_map] using
        (memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this
    · exact pow_le_pow_left₀ (norm_nonneg _) (hS'H _) 2
  have hB : √(∫ x, ‖(S : E →L[ℝ] E) (G.eval x)‖ ^ 2 ∂γ) ≤
      d * √(∫ x, D.N (G.eval x) ^ 2 ∂γ) := by
    rw [show d * √(∫ x, D.N (G.eval x) ^ 2 ∂γ) = √(∫ x, d ^ 2 * D.N (G.eval x) ^ 2 ∂γ) by
      rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd]]
    refine Real.sqrt_le_sqrt (integral_mono ?_ ((D.integrable_N_sq_eval G).const_mul _)
      fun x ↦ ?_)
    · have := (G.map (S : E →L[ℝ] E)).memLp_eval
      simpa [TrigPoly.eval_map] using
        (memLp_two_iff_integrable_sq_norm this.aestronglyMeasurable).1 this
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS2 _) 2
  calc √(∫ x, ‖S' (ψ.eval x)‖ ^ 2 ∂γ) * √(∫ x, ‖(S : E →L[ℝ] E) (G.eval x)‖ ^ 2 ∂γ)
      ≤ √(∫ x, D.H (ψ.eval x) ^ 2 ∂γ) * (d * √(∫ x, D.N (G.eval x) ^ 2 ∂γ)) :=
        mul_le_mul hA hB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Bound on the Gaussian projection for trigonometric polynomials.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $(N, H)$ be a pair of dual gauges on
$E$, that is, functions $N, H : E \to \mathbb{R}$ that are nonnegative, continuous, even and
subadditive, with $N$ positively homogeneous, each bounded by a constant multiple of the norm of
$E$, and with $\langle x, y\rangle \le N(x) H(y)$ for all $x, y$. Let $S : E \to E$ be an invertible
continuous linear map and $d \ge 1$ a real number with $N(x) \le \lVert S x\rVert \le d \, N(x)$ for
every $x \in E$, and let $0 < r \le 1$. Let $e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed
once and for all, and for $F : E \to E$ let $c_{ik}(F) = \int_E \langle y, e_i\rangle \langle e_k,
F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is not integrable). Let
$\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine
coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
Then

$$
\Bigl|\sum_{i,k} c_{ik}(\psi) \, c_{ik}(G)\Bigr| \le \frac{d^{(4/\pi) \arctan r}}{r}
\Bigl(\int_E H(\psi(x))^2 \, d\gamma(x)\Bigr)^{1/2}
\Bigl(\int_E N(G(x))^2 \, d\gamma(x)\Bigr)^{1/2},
$$

where $d^{(4/\pi) \arctan r}$ is a real power of $d$. -/
theorem abs_gaussPair_eval_le (S : E ≃L[ℝ] E) {d : ℝ} (hd : 1 ≤ d)
    (hS1 : ∀ x, D.N x ≤ ‖S x‖) (hS2 : ∀ x, ‖S x‖ ≤ d * D.N x) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (ψ G : TrigPoly E) :
    |gaussPair ψ.eval G.eval| ≤ d ^ (4 / Real.pi * Real.arctan r) / r *
      (√(∫ x, D.H (ψ.eval x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, D.N (G.eval x) ^ 2 ∂(stdGaussian E))) := by
  set m := √(∫ x, D.H (ψ.eval x) ^ 2 ∂(stdGaussian E)) *
    √(∫ x, D.N (G.eval x) ^ 2 ∂(stdGaussian E))
  have hm : 0 ≤ m := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hreal : ∀ ρ : ℝ, |ρ| ≤ 1 → ‖TrigPoly.pair ψ G ρ‖ ≤ m := fun ρ hρ ↦ by
    rw [TrigPoly.pair_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact D.abs_inner2_mehler_le ψ G hρ
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖TrigPoly.pair ψ G z‖ ≤ d * m := fun z hz ↦
    D.norm_pair_le S (by linarith) hS1 hS2 ψ G hz
  have h := norm_deriv_zero_le_of_strip_bounds (TrigPoly.pair ψ G)
    (TrigPoly.differentiable_pair ψ G) (TrigPoly.pair_conj ψ G) hm hd hreal hdisc hr0 hr1
  rw [deriv_pair_zero_eq_gaussPair, Complex.norm_real, Real.norm_eq_abs] at h
  calc |gaussPair ψ.eval G.eval| ≤ m * d ^ (4 / Real.pi * Real.arctan r) / r := h
    _ = _ := by ring

end DualGauges

end MathlibExt.ConvexGeometry
