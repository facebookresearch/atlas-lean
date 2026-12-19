/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Constructions.SumProd
public import MathlibExt.Analysis.Convex.EllPosition.Pisier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The bound on the Gaussian projection in `L²`

This file extends `DualGauges.abs_gaussPair_eval_le` from trigonometric polynomials to all
square-integrable functions, by continuity of both sides on `L²(γ; E) × L²(γ; E)` and density
of trigonometric polynomials (`dense_range_toL2`). The Gaussian projection is the one defined in
`TrigClass` by its coefficients `gaussCoef F i k = ∫ ⟪y, eᵢ⟫ ⟪eₖ, F y⟫ dγ(y)`; for `F` in
`L²(γ; E)` it is the Gaussian projection of G. Pisier, *The volume of convex bodies and Banach
space geometry*, Cambridge University Press, 1989, Chapter 2 (not read; unverified).

## References

* G. Pisier, *Holomorphic semigroups and the geometry of Banach spaces*, Ann. of Math. 115 (1982)
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [BorelSpace E] in
/-- **Coefficients of the Gaussian projection under almost-everywhere equality.** Let $E$ be a
finite-dimensional real inner product space of dimension $n$, with any $\sigma$-algebra, let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and let $\gamma$ be the
standard Gaussian measure on $E$: the image of the standard Gaussian measure on $\mathbb{R}^n$ under
the map $u \mapsto \sum_i u_i e_i$. For the Borel $\sigma$-algebra of $E$, $\gamma$ is the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. For $F : E \to E$
write $c_{ik}(F) = \int \langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ for the
coefficients that define the Gaussian projection of $F$ (a Bochner integral, $0$ when the integrand
is not integrable). If $F, G : E \to E$ agree $\gamma$-almost everywhere, then
$c_{ik}(F) = c_{ik}(G)$ for all indices $i, k$. -/
theorem gaussCoef_congr {F G : E → E} (h : F =ᵐ[stdGaussian E] G) (i k : Fin (finrank ℝ E)) :
    gaussCoef F i k = gaussCoef G i k :=
  integral_congr_ae (h.mono fun x hx ↦ by simp only [hx])

omit [BorelSpace E] in
/-- **Coefficient pairing under almost-everywhere equality.** Let $E$ be a finite-dimensional real
inner product space of dimension $n$, with any $\sigma$-algebra, let $e_1, \dots, e_n$ be the
orthonormal basis of $E$ fixed once and for all, and let $\gamma$ be the standard Gaussian measure
on $E$: the image of the standard Gaussian measure on $\mathbb{R}^n$ under the map
$u \mapsto \sum_i u_i e_i$. For the Borel $\sigma$-algebra of $E$, $\gamma$ is the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$. For $F : E \to E$ write $c_{ik}(F) =
\int \langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ for the coefficients that define
the Gaussian projection of $F$ (a Bochner integral, $0$ when the integrand is not integrable). If
$\psi = \psi'$ and $F = F'$ hold $\gamma$-almost everywhere, then $\sum_{i,k} c_{ik}(\psi) \,
c_{ik}(F) = \sum_{i,k} c_{ik}(\psi') \, c_{ik}(F')$. -/
theorem gaussPair_congr {ψ ψ' F F' : E → E} (hψ : ψ =ᵐ[stdGaussian E] ψ')
    (hF : F =ᵐ[stdGaussian E] F') : gaussPair ψ F = gaussPair ψ' F' := by
  simp only [gaussPair, gaussCoef_congr hψ, gaussCoef_congr hF]

/-- **Square-integrability of the linear coordinate maps.** Let $E$ be a finite-dimensional real
inner product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Let $e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all. For
all indices $i, k$, the function $y \mapsto \langle y, e_i\rangle \, e_k$ is square-integrable with
respect to $\gamma$: it is $\gamma$-almost everywhere strongly measurable and its squared norm is
$\gamma$-integrable. -/
theorem memLp_coordVec (i k : Fin (finrank ℝ E)) :
    MemLp (fun y : E ↦ ⟪y, stdOrthonormalBasis ℝ E i⟫ • stdOrthonormalBasis ℝ E k) 2
      (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).of_le (by fun_prop)
    (ae_of_all _ fun y ↦ by
      rw [norm_smul, (stdOrthonormalBasis ℝ E).orthonormal.1 k, mul_one, Real.norm_eq_abs, id]
      calc |⟪y, stdOrthonormalBasis ℝ E i⟫| ≤ ‖y‖ * ‖stdOrthonormalBasis ℝ E i‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖y‖ := by rw [(stdOrthonormalBasis ℝ E).orthonormal.1 i, mul_one])

/-- **Gaussian-projection coefficients as inner products in $L^2$.** Let $E$ be a finite-dimensional
real inner product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its
Borel $\sigma$-algebra: the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with respect to the Lebesgue measure
that gives the unit cube of an orthonormal basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert
space of classes, modulo equality $\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly
measurable functions $F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable,
with norm $\lVert F\rVert_{L^2} = (\int_E \lVert F\rVert^2 \, d\gamma)^{1/2}$. Let $e_1, \dots, e_n$
be the orthonormal basis of $E$ fixed once and for all. For $F : E \to E$ write $c_{ik}(F) = \int
\langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ for the coefficients that define the
Gaussian projection of $F$ (a Bochner integral, $0$ when the integrand is not integrable). For every
$F \in L^2(\gamma; E)$ (evaluated through any representative) and all indices $i, k$, $c_{ik}(F)$ is
the inner product in $L^2(\gamma; E)$ of the class of $y \mapsto \langle y, e_i\rangle \, e_k$ with
$F$. -/
theorem gaussCoef_eq_inner (F : Lp E 2 (stdGaussian E)) (i k : Fin (finrank ℝ E)) :
    gaussCoef (F : E → E) i k = ⟪(memLp_coordVec i k).toLp _, F⟫ := by
  rw [MeasureTheory.L2.inner_def]
  unfold gaussCoef
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_coordVec (E := E) i k)] with y hy
  rw [hy, real_inner_smul_left]

/-- **Continuity of the coefficient pairing on $L^2$.** Let $E$ be a finite-dimensional real inner
product space and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel
$\sigma$-algebra: the probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$,
where $n = \dim E$, with respect to the Lebesgue measure that gives the unit cube of an orthonormal
basis volume $1$. Write $L^2(\gamma; E)$ for the Hilbert space of classes, modulo equality
$\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable functions
$F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable, with norm $\lVert
F\rVert_{L^2} = (\int_E \lVert F\rVert^2 \, d\gamma)^{1/2}$. Let $e_1, \dots, e_n$ be the
orthonormal basis of $E$ fixed once and for all. For $F : E \to E$ write $c_{ik}(F) = \int \langle
y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ for the coefficients that define the Gaussian
projection of $F$ (a Bochner integral, $0$ when the integrand is not integrable). The map
$(\psi, F) \mapsto \sum_{i,k} c_{ik}(\psi) \, c_{ik}(F)$, computed on representatives, is continuous
on $L^2(\gamma; E) \times L^2(\gamma; E)$. -/
theorem continuous_gaussPair :
    Continuous fun p : Lp E 2 (stdGaussian E) × Lp E 2 (stdGaussian E) ↦
      gaussPair (p.1 : E → E) (p.2 : E → E) := by
  simp_rw [gaussPair, gaussCoef_eq_inner]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun k _ ↦
    (continuous_const.inner continuous_fst).mul (continuous_const.inner continuous_snd)

omit [BorelSpace E] in
/-- **The $L^2$ norm as the square root of an integral.** Let $E$ be a finite-dimensional real inner
product space of dimension $n$, with any $\sigma$-algebra, let $e_1, \dots, e_n$ be the orthonormal
basis of $E$ fixed once and for all, and let $\gamma$ be the standard Gaussian measure on $E$: the
image of the standard Gaussian measure on $\mathbb{R}^n$ under the map $u \mapsto \sum_i u_i e_i$.
For the Borel $\sigma$-algebra of $E$, $\gamma$ is the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the Lebesgue measure that gives the unit
cube of an orthonormal basis volume $1$. Write $L^2(\gamma; E)$ for the normed space of classes,
modulo equality $\gamma$-almost everywhere, of $\gamma$-almost everywhere strongly measurable
functions $F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable. For every
$F \in L^2(\gamma; E)$, its norm is $\lVert F\rVert = \bigl(\int_E \lVert F(x)\rVert^2 \,
d\gamma(x)\bigr)^{1/2}$, computed on any representative. -/
theorem norm_Lp_eq_sqrt (F : Lp E 2 (stdGaussian E)) :
    ‖F‖ = √(∫ x, ‖F x‖ ^ 2 ∂(stdGaussian E)) := by
  have h : (⟪F, F⟫ : ℝ) = ∫ x, ⟪F x, F x⟫ ∂(stdGaussian E) := MeasureTheory.L2.inner_def F F
  simp only [real_inner_self_eq_norm_sq] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

section Phi

variable {Φ : E → ℝ} (hc : Continuous Φ) (hnn : ∀ x, 0 ≤ Φ x)
  (hadd : ∀ x y, Φ (x + y) ≤ Φ x + Φ y) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ x, Φ x ≤ C * ‖x‖)
include hc hnn hle hC

omit [BorelSpace E] hC in
/-- **Integrability of the square of a linearly bounded function of a square-integrable map.** Let
$E$ be a finite-dimensional real inner product space of dimension $n$, with any $\sigma$-algebra,
let $e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and let $\gamma$ be
the standard Gaussian measure on $E$: the image of the standard Gaussian measure on $\mathbb{R}^n$
under the map $u \mapsto \sum_i u_i e_i$. For the Borel $\sigma$-algebra of $E$, $\gamma$ is the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let
$\Phi : E \to \mathbb{R}$ be continuous with $0 \le \Phi(x) \le C \lVert x\rVert$ for every $x$, for
some real $C$. If $F : E \to E$ is $\gamma$-almost everywhere strongly measurable and
$x \mapsto \lVert F(x)\rVert^2$ is $\gamma$-integrable, then $x \mapsto \Phi(F(x))^2$ is
$\gamma$-integrable. -/
theorem integrable_comp_sq_of_memLp {F : E → E} (hF : MemLp F 2 (stdGaussian E)) :
    Integrable (fun x ↦ Φ (F x) ^ 2) (stdGaussian E) := by
  have hint := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  refine (hint.const_mul (C ^ 2)).mono' ((hc.comp_aestronglyMeasurable
    hF.aestronglyMeasurable).pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (hnn _) (hle _) 2

omit [BorelSpace E] in
include hadd in
/-- **Triangle-type estimate for the quadratic mean of a subadditive function.** Let $E$ be a
finite-dimensional real inner product space of dimension $n$, with any $\sigma$-algebra, let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and let $\gamma$ be the
standard Gaussian measure on $E$: the image of the standard Gaussian measure on $\mathbb{R}^n$ under
the map $u \mapsto \sum_i u_i e_i$. For the Borel $\sigma$-algebra of $E$, $\gamma$ is the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Write $L^2(\gamma; E)$
for the Hilbert space of classes, modulo equality $\gamma$-almost everywhere, of $\gamma$-almost
everywhere strongly measurable functions $F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is
$\gamma$-integrable, with norm $\lVert F\rVert_{L^2} = (\int_E \lVert F\rVert^2 \, d\gamma)^{1/2}$.
Let $\Phi : E \to \mathbb{R}$ be continuous, nonnegative and subadditive, with
$\Phi(x) \le C \lVert x\rVert$ for every $x$, for some real $C \ge 0$. For all
$F, G \in L^2(\gamma; E)$, evaluated through any representatives, $\bigl(\int_E \Phi(F(x))^2 \,
d\gamma(x)\bigr)^{1/2} \le \bigl(\int_E \Phi(G(x))^2 \, d\gamma(x)\bigr)^{1/2} + C \lVert F -
G\rVert_{L^2}$. -/
theorem sqrt_integral_comp_sq_le (F G : Lp E 2 (stdGaussian E)) :
    √(∫ x, Φ (F x) ^ 2 ∂(stdGaussian E)) ≤
      √(∫ x, Φ (G x) ^ 2 ∂(stdGaussian E)) + C * ‖F - G‖ := by
  have hFG : √(∫ x, Φ ((F - G) x) ^ 2 ∂(stdGaussian E)) ≤ C * ‖F - G‖ := by
    rw [norm_Lp_eq_sqrt, show C * √(∫ x, ‖(F - G) x‖ ^ 2 ∂(stdGaussian E)) =
      √(∫ x, C ^ 2 * ‖(F - G) x‖ ^ 2 ∂(stdGaussian E)) by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]]
    refine Real.sqrt_le_sqrt (integral_mono
      (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp _)) ?_ fun x ↦ ?_)
    · exact ((memLp_two_iff_integrable_sq_norm (Lp.memLp (F - G)).aestronglyMeasurable).1
        (Lp.memLp _)).const_mul _
    · rw [← mul_pow]
      exact pow_le_pow_left₀ (hnn _) (hle _) 2
  refine (sqrt_integral_sq_le_add (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp G))
    (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp (F - G)))
    (integrable_comp_sq_of_memLp hc hnn hle (Lp.memLp F)) ?_).trans
    (add_le_add (le_refl _) hFG)
  filter_upwards [Lp.coeFn_sub F G] with x hx
  rw [abs_of_nonneg (hnn _), abs_of_nonneg (hnn _), abs_of_nonneg (hnn _)]
  calc Φ (F x) = Φ (G x + (F x - G x)) := by rw [add_sub_cancel]
    _ ≤ Φ (G x) + Φ ((F x - G x)) := hadd _ _
    _ = Φ (G x) + Φ ((F - G) x) := by rw [hx, Pi.sub_apply]

omit [BorelSpace E] in
include hadd in
/-- **Continuity of the quadratic mean of a subadditive function on $L^2$.** Let $E$ be a
finite-dimensional real inner product space of dimension $n$, with any $\sigma$-algebra, let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all, and let $\gamma$ be the
standard Gaussian measure on $E$: the image of the standard Gaussian measure on $\mathbb{R}^n$ under
the map $u \mapsto \sum_i u_i e_i$. For the Borel $\sigma$-algebra of $E$, $\gamma$ is the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$ with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Write $L^2(\gamma; E)$
for the Hilbert space of classes, modulo equality $\gamma$-almost everywhere, of $\gamma$-almost
everywhere strongly measurable functions $F : E \to E$ such that $x \mapsto \lVert F(x)\rVert^2$ is
$\gamma$-integrable, with norm $\lVert F\rVert_{L^2} = (\int_E \lVert F\rVert^2 \, d\gamma)^{1/2}$.
Let $\Phi : E \to \mathbb{R}$ be continuous, nonnegative and subadditive, with
$\Phi(x) \le C \lVert x\rVert$ for every $x$, for some real $C \ge 0$. Then $F \mapsto \bigl(\int_E
\Phi(F(x))^2 \, d\gamma(x)\bigr)^{1/2}$, computed on any representative, is continuous on
$L^2(\gamma; E)$. -/
theorem continuous_sqrt_integral_comp_sq :
    Continuous fun F : Lp E 2 (stdGaussian E) ↦ √(∫ x, Φ (F x) ^ 2 ∂(stdGaussian E)) := by
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun F G ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC, abs_le]
  have h1 := sqrt_integral_comp_sq_le hc hnn hadd hC hle F G
  have h2 := sqrt_integral_comp_sq_le hc hnn hadd hC hle G F
  rw [norm_sub_rev] at h2
  constructor <;> linarith

end Phi

namespace DualGauges

variable (D : DualGauges E)

/-- **Bound on the Gaussian projection.** Let $E$ be a finite-dimensional real inner product space
and $\gamma$ the standard Gaussian measure on $E$, where $E$ carries its Borel $\sigma$-algebra: the
probability measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, where $n = \dim E$, with
respect to the Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let
$(N, H)$ be a pair of dual gauges on $E$, that is, functions $N, H : E \to \mathbb{R}$ that are
nonnegative, continuous, even and subadditive, with $N$ positively homogeneous, each bounded by a
constant multiple of the Euclidean norm, and with $\langle x, y\rangle \le N(x) H(y)$ for all
$x, y$. Let $S : E \to E$ be an invertible continuous linear map and $d \ge 1$ a real number with
$N(x) \le \lVert S x\rVert \le d \, N(x)$ for every $x \in E$, and let $0 < r \le 1$. Let
$e_1, \dots, e_n$ be the orthonormal basis of $E$ fixed once and for all. For $F : E \to E$ write
$c_{ik}(F) = \int \langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ for the coefficients
that define the Gaussian projection of $F$ (a Bochner integral, $0$ when the integrand is not
integrable). Then for all $\psi, F : E \to E$ that are $\gamma$-almost everywhere strongly
measurable with $\gamma$-integrable squared norm,

$$
\sum_{i,k} c_{ik}(\psi) \, c_{ik}(F) \le \frac{d^{(4/\pi) \arctan r}}{r}
\Bigl(\int_E H(\psi(x))^2 \, d\gamma(x)\Bigr)^{1/2}
\Bigl(\int_E N(F(x))^2 \, d\gamma(x)\Bigr)^{1/2}.
$$

The left-hand side equals $\int_E \langle \psi(x), P_F(x)\rangle \, d\gamma(x)$, where
$P_F(x) = \sum_{i,k} c_{ik}(F) \langle e_i, x\rangle e_k$ is the Gaussian projection of $F$ as
defined here. For $F$ in $L^2(\gamma; E)$, $F \mapsto P_F$ is the Gaussian projection of
$L^2(\gamma; E)$ onto the linear maps $E \to E$, as in G. Pisier, *The volume of convex bodies and
Banach space geometry*, Cambridge University Press, 1989, Chapter 2 (not read; unverified). -/
theorem gaussPair_le (S : E ≃L[ℝ] E) {d : ℝ} (hd : 1 ≤ d)
    (hS1 : ∀ x, D.N x ≤ ‖S x‖) (hS2 : ∀ x, ‖S x‖ ≤ d * D.N x) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) {ψ F : E → E} (hψ : MemLp ψ 2 (stdGaussian E))
    (hF : MemLp F 2 (stdGaussian E)) :
    gaussPair ψ F ≤ d ^ (4 / Real.pi * Real.arctan r) / r *
      (√(∫ x, D.H (ψ x) ^ 2 ∂(stdGaussian E)) * √(∫ x, D.N (F x) ^ 2 ∂(stdGaussian E))) := by
  set κ := d ^ (4 / Real.pi * Real.arctan r) / r
  obtain ⟨CN, hCN, hleN⟩ := D.N_le
  obtain ⟨CH, hCH, hleH⟩ := D.H_le
  have hcN := continuous_sqrt_integral_comp_sq D.N_cont D.N_nonneg D.N_add hCN hleN
  have hcH := continuous_sqrt_integral_comp_sq D.H_cont D.H_nonneg D.H_add hCH hleH
  set P : Set (Lp E 2 (stdGaussian E) × Lp E 2 (stdGaussian E)) :=
    {p | gaussPair (p.1 : E → E) (p.2 : E → E) ≤
      κ * (√(∫ x, D.H (p.1 x) ^ 2 ∂(stdGaussian E)) *
        √(∫ x, D.N (p.2 x) ^ 2 ∂(stdGaussian E)))} with hP
  have hclosed : IsClosed P :=
    isClosed_le continuous_gaussPair
      (continuous_const.mul ((hcH.comp continuous_fst).mul (hcN.comp continuous_snd)))
  have hsub : range (TrigPoly.toL2 (E := E)) ×ˢ range (TrigPoly.toL2 (E := E)) ⊆ P := by
    rintro ⟨_, _⟩ ⟨⟨ψ', rfl⟩, ⟨G', rfl⟩⟩
    have e1 : ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) : E → E) =ᵐ[stdGaussian E]
        ψ'.eval := MemLp.coeFn_toLp _
    have e2 : ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) : E → E) =ᵐ[stdGaussian E]
        G'.eval := MemLp.coeFn_toLp _
    have i1 : ∫ x, D.H ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
        ∫ x, D.H (ψ'.eval x) ^ 2 ∂(stdGaussian E) :=
      integral_congr_ae (e1.mono fun x hx ↦ by simp only [hx])
    have i2 : ∫ x, D.N ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
        ∫ x, D.N (G'.eval x) ^ 2 ∂(stdGaussian E) :=
      integral_congr_ae (e2.mono fun x hx ↦ by simp only [hx])
    change gaussPair _ _ ≤ κ * (√(∫ x, D.H ((TrigPoly.toL2 ψ' : Lp E 2 (stdGaussian E)) x) ^ 2
      ∂(stdGaussian E)) * √(∫ x, D.N ((TrigPoly.toL2 G' : Lp E 2 (stdGaussian E)) x) ^ 2
        ∂(stdGaussian E)))
    rw [gaussPair_congr e1 e2, i1, i2]
    exact (le_abs_self _).trans (D.abs_gaussPair_eval_le S hd hS1 hS2 hr0 hr1 ψ' G')
  have hdense : Dense (range (TrigPoly.toL2 (E := E)) ×ˢ range (TrigPoly.toL2 (E := E))) :=
    dense_range_toL2.prod dense_range_toL2
  have hall : ∀ p, p ∈ P := fun p ↦
    hclosed.closure_subset_iff.2 hsub (hdense.closure_eq ▸ mem_univ p)
  have h := hall (hψ.toLp ψ, hF.toLp F)
  simp only [hP, Set.mem_ofPred_eq] at h
  have i1 : ∫ x, D.H ((hψ.toLp ψ : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
      ∫ x, D.H (ψ x) ^ 2 ∂(stdGaussian E) :=
    integral_congr_ae ((MemLp.coeFn_toLp hψ).mono fun x hx ↦ by simp only [hx])
  have i2 : ∫ x, D.N ((hF.toLp F : Lp E 2 (stdGaussian E)) x) ^ 2 ∂(stdGaussian E) =
      ∫ x, D.N (F x) ^ 2 ∂(stdGaussian E) :=
    integral_congr_ae ((MemLp.coeFn_toLp hF).mono fun x hx ↦ by simp only [hx])
  rw [gaussPair_congr (MemLp.coeFn_toLp hψ) (MemLp.coeFn_toLp hF), i1, i2] at h
  exact h

end DualGauges

end MathlibExt.ConvexGeometry
