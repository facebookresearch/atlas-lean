/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import MathlibExt.Analysis.Convex.EllPosition.Gaussian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Trigonometric polynomials and the Gaussian projection

A *trigonometric polynomial* `G : E → E` is a finite sum
`G x = ∑ⱼ (cos ⟪x, tⱼ⟫ • aⱼ + sin ⟪x, tⱼ⟫ • bⱼ)`, stored as its list of frequencies and
coefficients (`TrigPoly`). This file computes, against the standard Gaussian measure `γ`:

* the `L²` pairing `∫ ⟪ψ x, G x⟫ dγ` of two trigonometric polynomials (`TrigPoly.inner2`);
* the Gaussian rotation average `x ↦ ∫ G (ρ x + σ y) dγ(y)` (`ρ² + σ² = 1`), which is the
  classical Mehler operator; on a trigonometric polynomial it acts on the coefficient lists
  (`TrigPoly.mehler`, a construction defined here) and gives again a trigonometric polynomial;
* the entire function `TrigPoly.pair ψ G : ℂ → ℂ` whose value at real `ρ` is the pairing of
  `ψ` with the rotation average of `G`, and whose derivative at `0` is the pairing of `ψ` with
  the Gaussian projection of `G`.

The *Gaussian projection* of `F : E → E` is defined by its coefficients in an orthonormal basis
(`gaussCoef`, `gaussProj`). When `F` is almost everywhere strongly measurable and
`y ↦ ‖y‖ ‖F y‖` is integrable it is the map `x ↦ ∫ ⟪y, x⟫ F y dγ(y)`
(`gaussProj_eq_integral` in `FTJ`), and `gaussPair ψ F = ∫ ⟪ψ x, gaussProj F x⟫ dγ(x)` for
square-integrable `ψ`.

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989, Chapter 2 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Helpers

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of a product of two bounded ridge functions.** Let $E$ be a finite-dimensional
real inner product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$,
the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let
$f, g : \mathbb{R} \to \mathbb{R}$ be continuous with $|f(u)| \le 1$ and $|g(u)| \le 1$ for every
real $u$. Then for all $s, t \in E$ and every real $c$, the function $x \mapsto f(\langle x,
s\rangle) \, g(\langle x, t\rangle) \, c$ is integrable with respect to $\gamma$. -/
theorem integrable_trig_mul_trig {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf1 : ∀ u, |f u| ≤ 1) (hg1 : ∀ u, |g u| ≤ 1) (s t : E) (c : ℝ) :
    Integrable (fun x : E ↦ f ⟪x, s⟫ * g ⟪x, t⟫ * c) (stdGaussian E) :=
  integrable_stdGaussian_of_bounded (by fun_prop) |c| fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |f ⟪x, s⟫| * |g ⟪x, t⟫| * |c| ≤ 1 * 1 * |c| := by
          gcongr
          · exact hf1 _
          · exact hg1 _
      _ = |c| := by ring

/-- **Integrability of a bounded ridge function times a linear functional.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $f : \mathbb{R} \to \mathbb{R}$ be
continuous with $|f(u)| \le 1$ for every real $u$. Then for all $s, e \in E$ and every real $c$, the
function $x \mapsto f(\langle x, s\rangle) \, \langle x, e\rangle \, c$ is integrable with respect
to $\gamma$. -/
theorem integrable_trig_mul_inner {f : ℝ → ℝ} (hf : Continuous f) (hf1 : ∀ u, |f u| ≤ 1)
    (s e : E) (c : ℝ) :
    Integrable (fun x : E ↦ f ⟪x, s⟫ * ⟪x, e⟫ * c) (stdGaussian E) := by
  refine ((integrable_norm_stdGaussian (E := E)).mul_const (‖e‖ * |c|)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 := hf1 ⟪x, s⟫
  have h2 : |⟪x, e⟫| ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
  calc |f ⟪x, s⟫| * |⟪x, e⟫| * |c| ≤ 1 * (‖x‖ * ‖e‖) * |c| := by gcongr
    _ = ‖x‖ * (‖e‖ * |c|) := by ring

end Helpers

/-- **Trigonometric polynomials, as coefficient lists.** Let $E$ be any type. A trigonometric
polynomial on $E$ consists of a number $m \ge 0$ of terms and, for $1 \le j \le m$, a frequency
$t_j \in E$, a cosine coefficient $a_j \in E$ and a sine coefficient $b_j \in E$. When $E$ is a real
inner product space it stands for the function $x \mapsto \sum_{j=1}^m (\cos\langle x, t_j\rangle \,
a_j + \sin\langle x, t_j\rangle \, b_j)$ from $E$ to $E$ (its evaluation, defined next); different
lists may give the same function.

Source: defined here. -/
structure TrigPoly (E : Type*) where
  /-- The number $m \ge 0$ of terms. -/
  m : ℕ
  /-- The frequencies $t_1, \dots, t_m$. -/
  freq : Fin m → E
  /-- The cosine coefficients $a_1, \dots, a_m$. -/
  cosCoef : Fin m → E
  /-- The sine coefficients $b_1, \dots, b_m$. -/
  sinCoef : Fin m → E

namespace TrigPoly

/-- **Evaluation of a trigonometric polynomial.** Let $E$ be a real inner product space. A
trigonometric polynomial $G$ with frequencies $t_j$, cosine coefficients $a_j$ and sine coefficients
$b_j$ ($1 \le j \le m$) defines the function $E \to E$, $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle \, a_j + \sin\langle x, t_j\rangle \, b_j)$.

Source: defined here. -/
noncomputable def eval (G : TrigPoly E) (x : E) : E :=
  ∑ j, (Real.cos ⟪x, G.freq j⟫ • G.cosCoef j + Real.sin ⟪x, G.freq j⟫ • G.sinCoef j)

/-- **Continuity of a trigonometric polynomial.** Let $E$ be a real inner product space. Let $G$ be
a trigonometric polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Then $G : E \to E$ is continuous. -/
theorem continuous_eval (G : TrigPoly E) : Continuous G.eval := by
  unfold eval; fun_prop

/-- **Uniform bound on a trigonometric polynomial.** Let $E$ be a real inner product space. Let $G$
be a trigonometric polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Then $\lVert G(x)\rVert \le \sum_j (\lVert
a_j\rVert + \lVert b_j\rVert)$ for every $x \in E$. -/
theorem norm_eval_le (G : TrigPoly E) (x : E) :
    ‖G.eval x‖ ≤ ∑ j, (‖G.cosCoef j‖ + ‖G.sinCoef j‖) := by
  unfold eval
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)


/-- **Image of a trigonometric polynomial under a linear map.** Let $E$ be a real inner product
space. For a trigonometric polynomial $G$ with frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$, and a continuous linear map $S : E \to E$, this is the trigonometric polynomial
with the same frequencies $t_j$, cosine coefficients $S a_j$ and sine coefficients $S b_j$.

Source: defined here. -/
def map (G : TrigPoly E) (S : E →L[ℝ] E) : TrigPoly E :=
  ⟨G.m, G.freq, fun j ↦ S (G.cosCoef j), fun j ↦ S (G.sinCoef j)⟩

/-- **Evaluation of the image under a linear map.** Let $E$ be a real inner product space. Let $G$
be a trigonometric polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Let $S : E \to E$ be a continuous linear map.
Then the trigonometric polynomial with frequencies $t_j$ and coefficients $S a_j$, $S b_j$ takes the
value $S(G(x))$ at every $x \in E$. -/
theorem eval_map (G : TrigPoly E) (S : E →L[ℝ] E) (x : E) :
    (G.map S).eval x = S (G.eval x) := by
  simp only [eval, map, map_sum, map_add, map_smul]
  rfl

/-- **Gaussian weights of a trigonometric polynomial.** Let $E$ be a normed additive commutative
group. For a trigonometric polynomial with frequencies $t_1, \dots, t_m \in E$, the weight of the
$j$-th term is $w_j = e^{-\lVert t_j\rVert^2/2}$.

Source: defined here. -/
noncomputable def wt (G : TrigPoly E) (j : Fin G.m) : ℝ := Real.exp (-(‖G.freq j‖ ^ 2 / 2))

omit [InnerProductSpace ℝ E] in
/-- **Positivity of the Gaussian weights.** Let $E$ be a normed additive commutative group and
consider a trigonometric polynomial on $E$ with frequencies $t_1, \dots, t_m$. Then each weight
$w_j = e^{-\lVert t_j\rVert^2/2}$ is positive. -/
theorem wt_pos (G : TrigPoly E) (j : Fin G.m) : 0 < G.wt j := Real.exp_pos _

/-- **Closed-form Gaussian pairing of two trigonometric polynomials.** Let $E$ be a real inner
product space. Let $\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies
$s_l$, cosine coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$,
cosine coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
The closed-form pairing of $\psi$ and $G$ is the real number

$$
\langle \psi, G\rangle_2 = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh\langle s_l, t_j\rangle + \langle \beta_l, b_j\rangle \sinh\langle s_l, t_j\rangle\bigr).
$$

When $E$ is finite-dimensional it equals $\int_E \langle \psi(x), G(x)\rangle \, d\gamma(x)$ for the
standard Gaussian measure $\gamma$ on $E$ with its Borel σ-algebra (proved below).

Source: defined here. -/
noncomputable def inner2 (ψ G : TrigPoly E) : ℝ :=
  ∑ l, ∑ j, ψ.wt l * G.wt j *
    (⟪ψ.cosCoef l, G.cosCoef j⟫ * Real.cosh ⟪ψ.freq l, G.freq j⟫ +
      ⟪ψ.sinCoef l, G.sinCoef j⟫ * Real.sinh ⟪ψ.freq l, G.freq j⟫)

omit [InnerProductSpace ℝ E] in
/-- `exp (-(‖s‖² + ‖t‖²) / 2) = exp (-‖s‖² / 2) exp (-‖t‖² / 2)`. -/
private theorem exp_neg_sum_sq (s t : E) :
    Real.exp (-((‖s‖ ^ 2 + ‖t‖ ^ 2) / 2)) =
      Real.exp (-(‖s‖ ^ 2 / 2)) * Real.exp (-(‖t‖ ^ 2 / 2)) := by
  rw [← Real.exp_add]; ring_nf

/-- **Gaussian rotation average of a trigonometric polynomial.** Let $E$ be a real inner product
space. For a trigonometric polynomial $G$ with frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$, and a real number $\rho$, this is the trigonometric polynomial $G_\rho$ with
frequencies $\rho t_j$, cosine coefficients $e^{-(1-\rho^2)\lVert t_j\rVert^2/2} a_j$ and sine
coefficients $e^{-(1-\rho^2)\lVert t_j\rVert^2/2} b_j$: an operation on coefficient lists, defined
for every real $\rho$. When $E$ is finite-dimensional with its Borel σ-algebra and
$\rho^2 + \sigma^2 = 1$, the evaluation of $G_\rho$ is $x \mapsto \int_E G(\rho x + \sigma y) \,
d\gamma(y)$, with $\gamma$ the standard Gaussian measure (proved below); that integral operator is
the classical Mehler operator, which this construction computes on trigonometric polynomials.

Source: defined here. -/
noncomputable def mehler (G : TrigPoly E) (ρ : ℝ) : TrigPoly E :=
  ⟨G.m, fun j ↦ ρ • G.freq j,
    fun j ↦ Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.cosCoef j,
    fun j ↦ Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.sinCoef j⟩

/-- **Complex pairing function of two trigonometric polynomials.** Let $E$ be a real inner product
space. Let $\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$,
cosine coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
This is the function $\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$,

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr).
$$

At a real number $\rho$ it is the closed-form Gaussian pairing of $\psi$ with the rotation average
$G_\rho$ of $G$, and, when $E$ is finite-dimensional, its derivative at $0$ is the pairing of the
Gaussian-projection coefficients of $\psi$ and $G$ (both proved below).

Source: defined here. -/
noncomputable def pair (ψ G : TrigPoly E) (z : ℂ) : ℂ :=
  ∑ l, ∑ j, ((ψ.wt l * G.wt j : ℝ) : ℂ) *
    ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) * Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) +
      (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) * Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫))

/-- **Complex pairing function at a real point.** Let $E$ be a real inner product space. Let $\psi$
and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients
$\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$
and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x,
s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and
$w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights. For every real number $\rho$,
$\Pi_{\psi,G}(\rho) = \langle \psi, G_\rho\rangle_2$, where $G_\rho$ is the trigonometric polynomial
with frequencies $\rho t_j$, cosine coefficients $e^{-(1-\rho^2)\lVert t_j\rVert^2/2} a_j$ and sine
coefficients $e^{-(1-\rho^2)\lVert t_j\rVert^2/2} b_j$, where for trigonometric polynomials written
as above $\langle \psi, G\rangle_2 = \Pi_{\psi,G}(1)$ is the closed-form Gaussian pairing, and where
$\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem pair_ofReal (ψ G : TrigPoly E) (ρ : ℝ) :
    pair ψ G ρ = (inner2 ψ (G.mehler ρ) : ℂ) := by
  rw [inner2, Complex.ofReal_sum]
  unfold pair
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (G.mehler ρ).wt j = Real.exp (-(ρ ^ 2 * ‖G.freq j‖ ^ 2 / 2)) := by
    change Real.exp (-(‖ρ • G.freq j‖ ^ 2 / 2)) = _
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h2 : (G.mehler ρ).cosCoef j =
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.cosCoef j := rfl
  have h3 : (G.mehler ρ).sinCoef j =
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) • G.sinCoef j := rfl
  have h4 : (G.mehler ρ).freq j = ρ • G.freq j := rfl
  have hw : Real.exp (-(ρ ^ 2 * ‖G.freq j‖ ^ 2 / 2)) *
      Real.exp (-((1 - ρ ^ 2) * ‖G.freq j‖ ^ 2 / 2)) = G.wt j := by
    rw [wt, ← Real.exp_add]; ring_nf
  have key : ψ.wt l * (G.mehler ρ).wt j *
      (⟪ψ.cosCoef l, (G.mehler ρ).cosCoef j⟫ * Real.cosh ⟪ψ.freq l, (G.mehler ρ).freq j⟫ +
        ⟪ψ.sinCoef l, (G.mehler ρ).sinCoef j⟫ * Real.sinh ⟪ψ.freq l, (G.mehler ρ).freq j⟫) =
      ψ.wt l * G.wt j * (⟪ψ.cosCoef l, G.cosCoef j⟫ * Real.cosh (ρ * ⟪ψ.freq l, G.freq j⟫) +
        ⟪ψ.sinCoef l, G.sinCoef j⟫ * Real.sinh (ρ * ⟪ψ.freq l, G.freq j⟫)) := by
    rw [h1, h2, h3, h4, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination (ψ.wt l * (⟪ψ.cosCoef l, G.cosCoef j⟫ *
      Real.cosh (ρ * ⟪ψ.freq l, G.freq j⟫) + ⟪ψ.sinCoef l, G.sinCoef j⟫ *
        Real.sinh (ρ * ⟪ψ.freq l, G.freq j⟫))) * hw
  rw [key]
  push_cast
  ring

/-- **Invariance of the complex pairing function under adjoint maps.** Let $E$ be a real inner
product space. Let $\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies
$s_l$, cosine coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$,
cosine coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
Let $S', S : E \to E$ be continuous linear maps with $\langle S' u, S v\rangle = \langle u,
v\rangle$ for all $u, v \in E$. Replacing the coefficients $\alpha_l, \beta_l$ of $\psi$ by
$S' \alpha_l, S' \beta_l$ and the coefficients $a_j, b_j$ of $G$ by $S a_j, S b_j$ (keeping the
frequencies) does not change $\Pi_{\psi,G}(z)$, for any complex $z$, where
$\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem pair_map (ψ G : TrigPoly E) (S' S : E →L[ℝ] E) (hS : ∀ u v, ⟪S' u, S v⟫ = ⟪u, v⟫)
    (z : ℂ) : pair (ψ.map S') (G.map S) z = pair ψ G z := by
  simp only [pair, map, wt, hS]
  rfl

/-- **Complex pairing function at a conjugate point.** Let $E$ be a real inner product space. Let
$\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine
coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
Then $\Pi_{\psi,G}(\bar z) = \overline{\Pi_{\psi,G}(z)}$ for every complex $z$, where
$\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem pair_conj (ψ G : TrigPoly E) (z : ℂ) :
    pair ψ G ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pair ψ G z) := by
  simp only [pair, map_sum, map_mul, map_add, Complex.conj_ofReal, ← Complex.cosh_conj,
    ← Complex.sinh_conj]

/-- **Derivative of the complex pairing function.** Let $E$ be a real inner product space. Let
$\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine
coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
At every complex $z$ the function $\Pi_{\psi,G}$ has the complex derivative $\sum_{l,j} v_l w_j
c_{lj} \bigl(\langle \alpha_l, a_j\rangle \sinh(z c_{lj}) + \langle \beta_l, b_j\rangle \cosh(z
c_{lj})\bigr)$, where $c_{lj} = \langle s_l, t_j\rangle$ and where
$\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem hasDerivAt_pair (ψ G : TrigPoly E) (z : ℂ) :
    HasDerivAt (pair ψ G) (∑ l, ∑ j, ((ψ.wt l * G.wt j : ℝ) : ℂ) *
      ((⟪ψ.cosCoef l, G.cosCoef j⟫ : ℂ) *
          (Complex.sinh (z * ⟪ψ.freq l, G.freq j⟫) * ⟪ψ.freq l, G.freq j⟫) +
        (⟪ψ.sinCoef l, G.sinCoef j⟫ : ℂ) *
          (Complex.cosh (z * ⟪ψ.freq l, G.freq j⟫) * ⟪ψ.freq l, G.freq j⟫))) z := by
  unfold pair
  refine HasDerivAt.fun_sum fun l _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasDerivAt (fun w : ℂ ↦ w * (⟪ψ.freq l, G.freq j⟫ : ℂ)) ⟪ψ.freq l, G.freq j⟫ z := by
    simpa using (hasDerivAt_id z).mul_const (⟪ψ.freq l, G.freq j⟫ : ℂ)
  exact ((hlin.ccosh.const_mul _).add (hlin.csinh.const_mul _)).const_mul _

/-- **Complex differentiability of the pairing function.** Let $E$ be a real inner product space.
Let $\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine
coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
Then $\Pi_{\psi,G}$ is complex differentiable at every point of $\mathbb{C}$, where
$\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem differentiable_pair (ψ G : TrigPoly E) : Differentiable ℂ (pair ψ G) :=
  fun z ↦ (hasDerivAt_pair ψ G z).differentiableAt

/-- **Derivative of the complex pairing function at the origin.** Let $E$ be a real inner product
space. Let $\psi$ and $G$ be trigonometric polynomials on $E$: $\psi$ given by frequencies $s_l$,
cosine coefficients $\alpha_l$ and sine coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l
(\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j
(\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Write
$v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights.
The derivative of $\Pi_{\psi,G}$ at $0$ is the real number $\sum_{l,j} v_l w_j \langle \beta_l,
b_j\rangle \langle s_l, t_j\rangle$, where $\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire
function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem deriv_pair_zero (ψ G : TrigPoly E) :
    deriv (pair ψ G) 0 = ((∑ l, ∑ j, ψ.wt l * G.wt j *
      (⟪ψ.sinCoef l, G.sinCoef j⟫ * ⟪ψ.freq l, G.freq j⟫) : ℝ) : ℂ) := by
  rw [(hasDerivAt_pair ψ G 0).deriv]
  push_cast
  simp

section Measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of a trigonometric polynomial.** Let $E$ be a finite-dimensional real inner
product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect
to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let $G$ be a
trigonometric polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Then $G$ is integrable with respect to
$\gamma$. -/
theorem integrable_eval (G : TrigPoly E) : Integrable G.eval (stdGaussian E) :=
  integrable_stdGaussian_of_bounded G.continuous_eval _ G.norm_eval_le

/-- **Gaussian integral of the inner product of two trigonometric polynomials.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $\psi$ and $G$ be trigonometric
polynomials on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients $\alpha_l$ and sine
coefficients $\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$, all in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x, s_l\rangle\,
\alpha_l + \sin\langle x, s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x, t_j\rangle\,
a_j + \sin\langle x, t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and
$w_j = e^{-\lVert t_j\rVert^2/2}$ for their Gaussian weights. Then $\int_E \langle \psi(x),
G(x)\rangle \, d\gamma(x) = \langle \psi, G\rangle_2$, where $\langle \psi, G\rangle_2$ is the
double sum

$$
\langle \psi, G\rangle_2 = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh\langle s_l, t_j\rangle + \langle \beta_l, b_j\rangle \sinh\langle s_l, t_j\rangle\bigr)
$$
-/
theorem integral_inner_eval (ψ G : TrigPoly E) :
    ∫ x, ⟪ψ.eval x, G.eval x⟫ ∂(stdGaussian E) = inner2 ψ G := by
  have hexp : ∀ x, ⟪ψ.eval x, G.eval x⟫ = ∑ l, ∑ j,
      (Real.cos ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.cosCoef j⟫ +
        Real.cos ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.sinCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.cosCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.sinCoef j⟫) := by
    intro x
    simp only [eval]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  have hcc := integrable_trig_mul_trig (E := E) Real.continuous_cos Real.continuous_cos
    Real.abs_cos_le_one Real.abs_cos_le_one
  have hcs := integrable_trig_mul_trig (E := E) Real.continuous_cos Real.continuous_sin
    Real.abs_cos_le_one Real.abs_sin_le_one
  have hsc := integrable_trig_mul_trig (E := E) Real.continuous_sin Real.continuous_cos
    Real.abs_sin_le_one Real.abs_cos_le_one
  have hss := integrable_trig_mul_trig (E := E) Real.continuous_sin Real.continuous_sin
    Real.abs_sin_le_one Real.abs_sin_le_one
  have hterm : ∀ l j, Integrable (fun x : E ↦
      Real.cos ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.cosCoef j⟫ +
        Real.cos ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.cosCoef l, G.sinCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.cos ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.cosCoef j⟫ +
        Real.sin ⟪x, ψ.freq l⟫ * Real.sin ⟪x, G.freq j⟫ * ⟪ψ.sinCoef l, G.sinCoef j⟫)
      (stdGaussian E) := fun l j ↦
    (((hcc _ _ _).fun_add (hcs _ _ _)).fun_add (hsc _ _ _)).fun_add (hss _ _ _)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun j _ ↦ hterm l j]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hterm l j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (((hcc _ _ _).fun_add (hcs _ _ _)).fun_add (hsc _ _ _)) (hss _ _ _),
    integral_add ((hcc _ _ _).fun_add (hcs _ _ _)) (hsc _ _ _),
    integral_add (hcc _ _ _) (hcs _ _ _), integral_mul_const, integral_mul_const,
    integral_mul_const, integral_mul_const, integral_cos_mul_cos_stdGaussian,
    integral_cos_mul_sin_stdGaussian, integral_sin_mul_cos_stdGaussian,
    integral_sin_mul_sin_stdGaussian, exp_neg_sum_sq, wt, wt]
  ring

/-- **Gaussian rotation average as an integral.** Let $E$ be a finite-dimensional real inner product
space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let $G$ be a
trigonometric polynomial on $E$, given by frequencies $t_j$, cosine coefficients $a_j$ and sine
coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) = \sum_{j=1}^m (\cos\langle x,
t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. If $\rho, \sigma$ are real numbers with
$\rho^2 + \sigma^2 = 1$, then for every $x \in E$,

$$
\int_E G(\rho x + \sigma y) \, d\gamma(y) = \sum_j e^{-(1-\rho^2)\lVert t_j\rVert^2/2}
\bigl(\cos\langle x, \rho t_j\rangle \, a_j + \sin\langle x, \rho t_j\rangle \, b_j\bigr),
$$

the value at $x$ of the trigonometric polynomial with frequencies $\rho t_j$ and coefficients
$e^{-(1-\rho^2)\lVert t_j\rVert^2/2} a_j$, $e^{-(1-\rho^2)\lVert t_j\rVert^2/2} b_j$. -/
theorem integral_eval_rotation (G : TrigPoly E) {ρ σ : ℝ} (h : ρ ^ 2 + σ ^ 2 = 1) (x : E) :
    ∫ y, G.eval (ρ • x + σ • y) ∂(stdGaussian E) = (G.mehler ρ).eval x := by
  have hexp : ∀ y, G.eval (ρ • x + σ • y) = ∑ j,
      (Real.cos ⟪y, σ • G.freq j⟫ • (Real.cos ⟪x, ρ • G.freq j⟫ • G.cosCoef j +
          Real.sin ⟪x, ρ • G.freq j⟫ • G.sinCoef j) +
        Real.sin ⟪y, σ • G.freq j⟫ • (Real.cos ⟪x, ρ • G.freq j⟫ • G.sinCoef j -
          Real.sin ⟪x, ρ • G.freq j⟫ • G.cosCoef j)) := by
    intro y
    simp only [eval]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : ⟪ρ • x + σ • y, G.freq j⟫ = ⟪x, ρ • G.freq j⟫ + ⟪y, σ • G.freq j⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right]
    rw [h1, Real.cos_add, Real.sin_add]
    simp only [smul_add, smul_sub, smul_smul, sub_smul, add_smul]
    have e1 : Real.cos ⟪y, σ • G.freq j⟫ * Real.cos ⟪x, ρ • G.freq j⟫ =
      Real.cos ⟪x, ρ • G.freq j⟫ * Real.cos ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e2 : Real.cos ⟪y, σ • G.freq j⟫ * Real.sin ⟪x, ρ • G.freq j⟫ =
      Real.sin ⟪x, ρ • G.freq j⟫ * Real.cos ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e3 : Real.sin ⟪y, σ • G.freq j⟫ * Real.cos ⟪x, ρ • G.freq j⟫ =
      Real.cos ⟪x, ρ • G.freq j⟫ * Real.sin ⟪y, σ • G.freq j⟫ := mul_comm _ _
    have e4 : Real.sin ⟪y, σ • G.freq j⟫ * Real.sin ⟪x, ρ • G.freq j⟫ =
      Real.sin ⟪x, ρ • G.freq j⟫ * Real.sin ⟪y, σ • G.freq j⟫ := mul_comm _ _
    rw [e1, e2, e3, e4]
    abel
  simp_rw [hexp]
  have hc : ∀ (t : E) (v : E), Integrable (fun y : E ↦ Real.cos ⟪y, t⟫ • v) (stdGaussian E) :=
    fun t v ↦ (integrable_cos_inner_stdGaussian t).smul_const v
  have hs : ∀ (t : E) (v : E), Integrable (fun y : E ↦ Real.sin ⟪y, t⟫ • v) (stdGaussian E) :=
    fun t v ↦ (integrable_sin_inner_stdGaussian t).smul_const v
  rw [integral_finsetSum _ fun j _ ↦ (hc _ _).fun_add (hs _ _)]
  simp only [eval, mehler]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (hc _ _) (hs _ _), integral_smul_const, integral_smul_const,
    integral_cos_inner_stdGaussian, integral_sin_inner_stdGaussian, zero_smul, add_zero,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, show σ ^ 2 = 1 - ρ ^ 2 by linarith,
    smul_add, smul_smul, smul_smul]
  module

end Measure

end TrigPoly

/-- Reordering a quadruple finite sum. -/
private theorem sum_sum_sum_sum_comm {α β γ δ M : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [AddCommMonoid M] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

section GaussProj

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Coefficients of the Gaussian projection.** Let $E$ be a finite-dimensional real inner product
space with any σ-algebra and $\gamma$ the standard Gaussian measure on $E$: the image of the product
of $n = \dim E$ standard normal laws under $(u_1, \dots, u_n) \mapsto \sum_i u_i e_i$, where
$e_1, \dots, e_n$ is the orthonormal basis of $E$ fixed once and for all (for the Borel σ-algebra,
$\gamma$ is the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with
respect to Lebesgue measure). For a function $F : E \to E$ and indices $1 \le i, k \le n$, this is
the real number $c_{ik}(F) = \int_E \langle y, e_i\rangle \, \langle e_k, F(y)\rangle \,
d\gamma(y)$, a Bochner integral, hence $0$ when the integrand is not integrable.

Source: defined here. -/
noncomputable def gaussCoef (F : E → E) (i k : Fin (finrank ℝ E)) : ℝ :=
  ∫ y, ⟪y, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E k, F y⟫ ∂(stdGaussian E)

/-- **The Gaussian projection.** Let $E$ be a finite-dimensional real inner product space with any
σ-algebra and $\gamma$ the standard Gaussian measure on $E$: the image of the product of
$n = \dim E$ standard normal laws under $(u_1, \dots, u_n) \mapsto \sum_i u_i e_i$, where
$e_1, \dots, e_n$ is the orthonormal basis of $E$ fixed once and for all (for the Borel σ-algebra,
$\gamma$ is the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with
respect to Lebesgue measure). For $F : E \to E$ write $c_{ik}(F) = \int_E \langle y, e_i\rangle
\langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is not
integrable). The Gaussian projection of $F$ is the linear map $P_F : E \to E$ defined by these
coefficients, $P_F(x) = \sum_{i,k} c_{ik}(F) \, \langle e_i, x\rangle \, e_k$. When $F$ is almost
everywhere strongly measurable and $y \mapsto \lVert y\rVert \, \lVert F(y)\rVert$ is integrable,
$P_F(x) = \int_E \langle y, x\rangle \, F(y) \, d\gamma(y)$ for every $x$ (proved in a later file),
so $P_F$ then does not depend on the basis. For the Borel σ-algebra and $F$ in $L^2(\gamma; E)$
(almost everywhere strongly measurable with $\int_E \lVert F\rVert^2 \, d\gamma < \infty$),
$y \mapsto P_F(y)$ is the orthogonal projection of $F$ onto the linear maps, because the maps
$y \mapsto \langle y, e_i\rangle e_k$ are orthonormal in $L^2(\gamma; E)$.

Source: the Gaussian projection on $L^2(\gamma; X)$, for a Banach space $X$, in G. Pisier, *The
volume of convex bodies and Banach space geometry*, Cambridge University Press, 1989,
Chapter 2 (not read; unverified). -/
noncomputable def gaussProj (F : E → E) : E →L[ℝ] E :=
  ∑ i, ∑ k, gaussCoef F i k •
    (innerSL ℝ (stdOrthonormalBasis ℝ E i)).smulRight (stdOrthonormalBasis ℝ E k)

/-- **Coefficient pairing of two maps.** Let $E$ be a finite-dimensional real inner product space
with any σ-algebra and $\gamma$ the standard Gaussian measure on $E$: the image of the product of
$n = \dim E$ standard normal laws under $(u_1, \dots, u_n) \mapsto \sum_i u_i e_i$, where
$e_1, \dots, e_n$ is the orthonormal basis of $E$ fixed once and for all (for the Borel σ-algebra,
$\gamma$ is the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with
respect to Lebesgue measure). For $F : E \to E$ write $c_{ik}(F) = \int_E \langle y, e_i\rangle
\langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is not
integrable). For $\psi, F : E \to E$ this is the real number $\sum_{i,k} c_{ik}(\psi) \, c_{ik}(F)$.
For the Borel σ-algebra and $\psi$ in $L^2(\gamma; E)$ it equals $\int_E \langle \psi(x),
P_F(x)\rangle \, d\gamma(x)$, where $P_F(x) = \sum_{i,k} c_{ik}(F) \langle e_i, x\rangle e_k$ is the
Gaussian projection of $F$ (proved in a later file).

Source: defined here. -/
noncomputable def gaussPair (ψ F : E → E) : ℝ :=
  ∑ i, ∑ k, gaussCoef ψ i k * gaussCoef F i k

omit [BorelSpace E] in
/-- **Value of the Gaussian projection.** Let $E$ be a finite-dimensional real inner product space
with any σ-algebra and $\gamma$ the standard Gaussian measure on $E$: the image of the product of
$n = \dim E$ standard normal laws under $(u_1, \dots, u_n) \mapsto \sum_i u_i e_i$, where
$e_1, \dots, e_n$ is the orthonormal basis of $E$ fixed once and for all (for the Borel σ-algebra,
$\gamma$ is the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with
respect to Lebesgue measure). For $F : E \to E$ write $c_{ik}(F) = \int_E \langle y, e_i\rangle
\langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is not
integrable). Then the Gaussian projection $P_F$ of $F$ satisfies $P_F(x) = \sum_{i,k}
\bigl(c_{ik}(F) \, \langle e_i, x\rangle\bigr) \, e_k$ for every $x \in E$. -/
theorem gaussProj_apply (F : E → E) (x : E) :
    gaussProj F x = ∑ i, ∑ k, (gaussCoef F i k * ⟪stdOrthonormalBasis ℝ E i, x⟫) •
      stdOrthonormalBasis ℝ E k := by
  simp [gaussProj, smul_smul]

/-- **Gaussian-projection coefficients of a trigonometric polynomial.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $e_1, \dots, e_n$ be the orthonormal
basis of $E$ fixed once and for all, and for $F : E \to E$ let $c_{ik}(F) = \int_E \langle y,
e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is
not integrable). Let $G$ be a trigonometric polynomial on $E$, given by frequencies $t_j$, cosine
coefficients $a_j$ and sine coefficients $b_j$ in $E$ ($1 \le j \le m$) and evaluated as $G(x) =
\sum_{j=1}^m (\cos\langle x, t_j\rangle\, a_j + \sin\langle x, t_j\rangle\, b_j)$. Then for all
indices $i, k$, $c_{ik}(G) = \sum_j w_j \, \langle t_j, e_i\rangle \, \langle e_k, b_j\rangle$,
where $w_j = e^{-\lVert t_j\rVert^2/2}$. -/
theorem gaussCoef_eval (G : TrigPoly E) (i k : Fin (finrank ℝ E)) :
    gaussCoef G.eval i k = ∑ j, G.wt j * ⟪G.freq j, stdOrthonormalBasis ℝ E i⟫ *
      ⟪stdOrthonormalBasis ℝ E k, G.sinCoef j⟫ := by
  unfold gaussCoef
  set b := stdOrthonormalBasis ℝ E
  have hexp : ∀ y, ⟪y, b i⟫ * ⟪b k, G.eval y⟫ = ∑ j,
      (Real.cos ⟪y, G.freq j⟫ * ⟪y, b i⟫ * ⟪b k, G.cosCoef j⟫ +
        Real.sin ⟪y, G.freq j⟫ * ⟪y, b i⟫ * ⟪b k, G.sinCoef j⟫) := by
    intro y
    rw [TrigPoly.eval, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  have hc := integrable_trig_mul_inner (E := E) Real.continuous_cos Real.abs_cos_le_one
  have hs := integrable_trig_mul_inner (E := E) Real.continuous_sin Real.abs_sin_le_one
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ ↦ (hc _ _ _).fun_add (hs _ _ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_add (hc _ _ _) (hs _ _ _), integral_mul_const, integral_mul_const,
    integral_cos_inner_mul_inner_stdGaussian, integral_sin_inner_mul_inner_stdGaussian,
    TrigPoly.wt]
  ring

/-- **Coefficient pairing of two trigonometric polynomials.** Let $E$ be a finite-dimensional real
inner product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect
to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and for $F : E \to E$ let
$c_{ik}(F) = \int_E \langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner
integral, $0$ when the integrand is not integrable). Let $\psi$ and $G$ be trigonometric polynomials
on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients $\alpha_l$ and sine coefficients
$\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$ and sine coefficients $b_j$, all
in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x,
s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j + \sin\langle x,
t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$
for their Gaussian weights. Then $\sum_{i,k} c_{ik}(\psi) \, c_{ik}(G) = \sum_{l,j} v_l w_j \,
\langle \beta_l, b_j\rangle \, \langle s_l, t_j\rangle$. -/
theorem gaussPair_eval (ψ G : TrigPoly E) :
    gaussPair ψ.eval G.eval = ∑ l, ∑ j, ψ.wt l * G.wt j *
      (⟪ψ.sinCoef l, G.sinCoef j⟫ * ⟪ψ.freq l, G.freq j⟫) := by
  set b := stdOrthonormalBasis ℝ E
  unfold gaussPair
  simp_rw [gaussCoef_eval, Finset.sum_mul_sum]
  rw [sum_sum_sum_sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : ∑ i, ⟪ψ.freq l, b i⟫ * ⟪G.freq j, b i⟫ = ⟪ψ.freq l, G.freq j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm (b i) (G.freq j)]
  have h2 : ∑ k, ⟪b k, ψ.sinCoef l⟫ * ⟪b k, G.sinCoef j⟫ = ⟪ψ.sinCoef l, G.sinCoef j⟫ := by
    rw [← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (b k) (ψ.sinCoef l)]
  calc ∑ i, ∑ k, ψ.wt l * ⟪ψ.freq l, b i⟫ * ⟪b k, ψ.sinCoef l⟫ *
          (G.wt j * ⟪G.freq j, b i⟫ * ⟪b k, G.sinCoef j⟫)
      = ψ.wt l * G.wt j * ((∑ i, ⟪ψ.freq l, b i⟫ * ⟪G.freq j, b i⟫) *
          (∑ k, ⟪b k, ψ.sinCoef l⟫ * ⟪b k, G.sinCoef j⟫)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by rw [h1, h2]; ring

/-- **Derivative at the origin as a coefficient pairing.** Let $E$ be a finite-dimensional real
inner product space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect
to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and for $F : E \to E$ let
$c_{ik}(F) = \int_E \langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner
integral, $0$ when the integrand is not integrable). Let $\psi$ and $G$ be trigonometric polynomials
on $E$: $\psi$ given by frequencies $s_l$, cosine coefficients $\alpha_l$ and sine coefficients
$\beta_l$, and $G$ by frequencies $t_j$, cosine coefficients $a_j$ and sine coefficients $b_j$, all
in $E$; as functions, $\psi(x) = \sum_l (\cos\langle x, s_l\rangle\, \alpha_l + \sin\langle x,
s_l\rangle\, \beta_l)$ and $G(x) = \sum_j (\cos\langle x, t_j\rangle\, a_j + \sin\langle x,
t_j\rangle\, b_j)$. Write $v_l = e^{-\lVert s_l\rVert^2/2}$ and $w_j = e^{-\lVert t_j\rVert^2/2}$
for their Gaussian weights. Then the derivative at $0$ of $\Pi_{\psi,G}$ is
$\sum_{i,k} c_{ik}(\psi) \, c_{ik}(G)$, the pairing of the Gaussian-projection coefficients of
$\psi$ and $G$, where $\Pi_{\psi,G} : \mathbb{C} \to \mathbb{C}$ is the entire function

$$
\Pi_{\psi,G}(z) = \sum_{l,j} v_l w_j \bigl(\langle \alpha_l, a_j\rangle
\cosh(z\langle s_l, t_j\rangle) + \langle \beta_l, b_j\rangle \sinh(z\langle s_l, t_j\rangle)\bigr)
$$
-/
theorem deriv_pair_zero_eq_gaussPair (ψ G : TrigPoly E) :
    deriv (TrigPoly.pair ψ G) 0 = (gaussPair ψ.eval G.eval : ℂ) := by
  rw [TrigPoly.deriv_pair_zero, gaussPair_eval]

end GaussProj

end MathlibExt.ConvexGeometry
