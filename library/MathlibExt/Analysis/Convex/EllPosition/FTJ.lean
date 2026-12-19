/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.MeasureTheory.Function.L2Space
public import MathlibExt.Analysis.Convex.EllPosition.TrigClass
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integral, trace and pairing identities for the Gaussian projection

For `F : E → E` almost everywhere strongly measurable with `‖y‖ ‖F y‖` integrable against the
standard Gaussian measure `γ`, `gaussProj F x = ∫ ⟪y, x⟫ F y dγ(y)` (`gaussProj_eq_integral`) and
`tr (gaussProj F) = ∫ ⟪y, F y⟫ dγ(y)` (`trace_gaussProj`); for square-integrable `ψ`,
`gaussPair ψ F = ∫ ⟪ψ x, gaussProj F x⟫ dγ(x)` (`gaussPair_eq_integral`). The trace and pairing
identities are the two steps of the argument of T. Figiel and N. Tomczak-Jaegermann as presented
in G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
1989, Chapter 3 (not read; unverified).

## References

* T. Figiel and N. Tomczak-Jaegermann, *Projections onto Hilbertian subspaces of Banach spaces*,
  Israel J. Math. 33 (1979) (not read; unverified).
* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989, Chapter 3 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Integrability of coordinate products against a dominated map.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $f : E \to E$ be almost everywhere
strongly measurable with $y \mapsto \lVert y\rVert \, \lVert f(y)\rVert$ integrable with respect to
$\gamma$. Then for all $u, v \in E$ with $\lVert u\rVert \le 1$ and $\lVert v\rVert \le 1$, the
function $y \mapsto \langle y, u\rangle \, \langle v, f(y)\rangle$ is integrable with respect to
$\gamma$. -/
theorem integrable_inner_mul_inner_of_le {f : E → E} (hf : AEStronglyMeasurable f (stdGaussian E))
    (hfint : Integrable (fun y ↦ ‖y‖ * ‖f y‖) (stdGaussian E)) (u v : E) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) :
    Integrable (fun y ↦ ⟪y, u⟫ * ⟪v, f y⟫) (stdGaussian E) := by
  refine hfint.mono' ((by fun_prop : Continuous fun y : E ↦ ⟪y, u⟫).aestronglyMeasurable.mul
    (aestronglyMeasurable_const.inner hf)) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |⟪y, u⟫| ≤ ‖y‖ := (abs_real_inner_le_norm _ _).trans
    (by nlinarith [norm_nonneg y, norm_nonneg u])
  have h2 : |⟪v, f y⟫| ≤ ‖f y‖ := (abs_real_inner_le_norm _ _).trans
    (by nlinarith [norm_nonneg v, norm_nonneg (f y)])
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

/-- **Gaussian projection as a vector integral.** Let $E$ be a finite-dimensional real inner product
space with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the probability
measure with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the
Lebesgue measure that gives the unit cube of an orthonormal basis volume $1$. Let $e_1, \dots, e_n$
be the orthonormal basis of $E$ fixed once and for all. For $F : E \to E$ write $c_{ik}(F) = \int_E
\langle y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the
integrand is not integrable) and $P_F(x) = \sum_{i,k} c_{ik}(F) \langle e_i, x\rangle e_k$ for the
Gaussian projection of $F$. If $F$ is almost everywhere strongly measurable and $y \mapsto \lVert
y\rVert \, \lVert F(y)\rVert$ is integrable with respect to $\gamma$, then $P_F(x) = \int_E \langle
y, x\rangle \, F(y) \, d\gamma(y)$ (a Bochner integral) for every $x \in E$. -/
theorem gaussProj_eq_integral {F : E → E} (hF : AEStronglyMeasurable F (stdGaussian E))
    (hFint : Integrable (fun y ↦ ‖y‖ * ‖F y‖) (stdGaussian E)) (x : E) :
    gaussProj F x = ∫ y, ⟪y, x⟫ • F y ∂(stdGaussian E) := by
  set b := stdOrthonormalBasis ℝ E
  have hnb : ∀ i, ‖b i‖ ≤ 1 := fun i ↦ (b.orthonormal.1 i).le
  have hint : ∀ i k, Integrable (fun y ↦ (⟪y, b i⟫ * ⟪b k, F y⟫ * ⟪b i, x⟫) • b k)
      (stdGaussian E) := fun i k ↦
    ((integrable_inner_mul_inner_of_le hF hFint _ _ (hnb i) (hnb k)).mul_const _).smul_const _
  have hexp : ∀ y, ⟪y, x⟫ • F y = ∑ i, ∑ k, (⟪y, b i⟫ * ⟪b k, F y⟫ * ⟪b i, x⟫) • b k := by
    intro y
    conv_lhs => rw [← b.sum_inner_mul_inner y x, ← b.sum_repr' (F y)]
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ hint i k, gaussProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ hint i k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_const, integral_mul_const, gaussCoef]

/-- **Trace of the Gaussian projection.** Let $E$ be a finite-dimensional real inner product space
with its Borel σ-algebra and $\gamma$ the standard Gaussian measure on $E$, the probability measure
with density $(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue
measure that gives the unit cube of an orthonormal basis volume $1$. Let $e_1, \dots, e_n$ be the
orthonormal basis of $E$ fixed once and for all. For $F : E \to E$ write $c_{ik}(F) = \int_E \langle
y, e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is
not integrable) and $P_F(x) = \sum_{i,k} c_{ik}(F) \langle e_i, x\rangle e_k$ for the Gaussian
projection of $F$. If $F$ is almost everywhere strongly measurable and $y \mapsto \lVert y\rVert \,
\lVert F(y)\rVert$ is integrable with respect to $\gamma$, then $\operatorname{tr} P_F = \int_E
\langle y, F(y)\rangle \, d\gamma(y)$. -/
theorem trace_gaussProj {F : E → E} (hF : AEStronglyMeasurable F (stdGaussian E))
    (hFint : Integrable (fun y ↦ ‖y‖ * ‖F y‖) (stdGaussian E)) :
    LinearMap.trace ℝ E (gaussProj F) = ∫ y, ⟪y, F y⟫ ∂(stdGaussian E) := by
  have hb : ∀ i j, ⟪stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E j⟫ =
      if i = j then 1 else 0 := fun i j ↦
    orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ E).orthonormal i j
  have hnb : ∀ i, ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := fun i ↦
    ((stdOrthonormalBasis ℝ E).orthonormal.1 i).le
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  have h1 : ∀ l, ⟪stdOrthonormalBasis ℝ E l,
      (gaussProj F : E →ₗ[ℝ] E) (stdOrthonormalBasis ℝ E l)⟫ = gaussCoef F l l := by
    intro l
    change ⟪stdOrthonormalBasis ℝ E l, gaussProj F (stdOrthonormalBasis ℝ E l)⟫ = _
    rw [gaussProj_apply]
    simp only [inner_sum, real_inner_smul_right, hb]
    simp
  simp_rw [h1, gaussCoef]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_inner_mul_inner_of_le hF hFint
    (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) (hnb i) (hnb i)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  exact (stdOrthonormalBasis ℝ E).sum_inner_mul_inner y (F y)

/-- **Coefficient pairing as an integral against the Gaussian projection.** Let $E$ be a
finite-dimensional real inner product space with its Borel σ-algebra and $\gamma$ the standard
Gaussian measure on $E$, the probability measure with density
$(2\pi)^{-n/2} e^{-\lVert x\rVert^2/2}$, $n = \dim E$, with respect to the Lebesgue measure that
gives the unit cube of an orthonormal basis volume $1$. Let $e_1, \dots, e_n$ be the orthonormal
basis of $E$ fixed once and for all. For $F : E \to E$ write $c_{ik}(F) = \int_E \langle y,
e_i\rangle \langle e_k, F(y)\rangle \, d\gamma(y)$ (a Bochner integral, $0$ when the integrand is
not integrable) and $P_F(x) = \sum_{i,k} c_{ik}(F) \langle e_i, x\rangle e_k$ for the Gaussian
projection of $F$. If $\psi : E \to E$ lies in $L^2(\gamma; E)$, that is, it is almost everywhere
strongly measurable with $\int_E \lVert \psi\rVert^2 \, d\gamma < \infty$, then for every
$F : E \to E$, $\sum_{i,k} c_{ik}(\psi) \, c_{ik}(F) = \int_E \langle \psi(x), P_F(x)\rangle \,
d\gamma(x)$. -/
theorem gaussPair_eq_integral {ψ : E → E} (hψ : MemLp ψ 2 (stdGaussian E)) (F : E → E) :
    gaussPair ψ F = ∫ x, ⟪ψ x, gaussProj F x⟫ ∂(stdGaussian E) := by
  have hnb : ∀ i, ‖stdOrthonormalBasis ℝ E i‖ ≤ 1 := fun i ↦
    ((stdOrthonormalBasis ℝ E).orthonormal.1 i).le
  have hψint : Integrable (fun y ↦ ‖y‖ * ‖ψ y‖) (stdGaussian E) := by
    have h1 := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).1 hψ
    refine ((integrable_norm_sq_stdGaussian.add h1).div_const 2).mono'
      (continuous_norm.aestronglyMeasurable.mul hψ.aestronglyMeasurable.norm)
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖y‖ - ‖ψ y‖)]
  have hint : ∀ i k, Integrable (fun x ↦ ⟪x, stdOrthonormalBasis ℝ E i⟫ *
      ⟪stdOrthonormalBasis ℝ E k, ψ x⟫) (stdGaussian E) := fun i k ↦
    integrable_inner_mul_inner_of_le hψ.aestronglyMeasurable hψint _ _ (hnb i) (hnb k)
  have hexp : ∀ x, ⟪ψ x, gaussProj F x⟫ = ∑ i, ∑ k, gaussCoef F i k *
      (⟪x, stdOrthonormalBasis ℝ E i⟫ * ⟪stdOrthonormalBasis ℝ E k, ψ x⟫) := by
    intro x
    rw [gaussProj_apply]
    simp only [inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_comm (stdOrthonormalBasis ℝ E i) x,
      real_inner_comm (ψ x) (stdOrthonormalBasis ℝ E k)]
    ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦ (hint i k).const_mul _]
  unfold gaussPair
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦ (hint i k).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, mul_comm]
  rfl

end MathlibExt.ConvexGeometry
