/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.Convex.SecondOrderCondition

/-!
# Conservative–dissipative decomposition of a Hamiltonian vector field

Let `E` be a real Hilbert space and `H : E → X → ℝ` a Hamiltonian, written `H p x` for a
momentum `p` and a state `x`. Its zero-momentum vector field is `x ↦ ∇ₚ H(0, x)`. For a state `x`
put `h = H(·, x)`. Given a momentum `q`, for instance `q = ∇ψ(x)` for a steady solution `ψ` of the
Hamilton–Jacobi equation `H(∇ψ(x), x) = 0`, the segment averages

* `W = ∫₀¹ ∇h(θ q) dθ` (`conservativePart h q`) and
* `K = ∫₀¹ (1 - θ) D(∇h)(θ q) dθ` (`dissipationOperator h q`), where `D(∇h)(p) : E →L[ℝ] E` is
  the derivative of the gradient map, the Hessian operator of `h` at `p`,

split the field as `∇h(0) = W - K q` whenever `h` is `C²`. When `h` is moreover convex with
`h 0 = h q = 0`, the first part is orthogonal to `q` and `K` is symmetric and positive
semidefinite. So if, along a solution `x(t)` of `ẋ = ∇ₚ H(0, x)` on an interval (two-sided
derivatives), each `H(·, x(t))` is convex and `C²` with `H(0, x(t)) = 0`, and `ψ` is
differentiable at each `x(t)` with `H(∇ψ(x(t)), x(t)) = 0`, then every nondecreasing function of
`ψ` that is differentiable at the values `ψ(x(t))` is nonincreasing along the solution.

## Main results

* `gradient_zero_eq_conservativePart_sub`: `∇h(0) = W - K q` for every `C²` function `h`.
* `inner_conservativePart`: `⟪W, q⟫ = h q - h 0` for every `C¹` function `h`.
* `isPositive_dissipationOperator`: `K` is symmetric and positive semidefinite when `h` is `C²`
  and convex.
* `conservative_dissipative_decomposition`: for convex `C²` `h` with `h 0 = h q = 0`, the field
  is `W - K q` with `⟪W, q⟫ = 0`, `W = A q` for the antisymmetric operator
  `A = ‖q‖⁻² (W ⊗ q - q ⊗ W)` when `q ≠ 0`, and `K` positive.
* `lyapunov_of_steadySolution`: let `x` solve `ẋ = ∇ₚ H(0, x)` (two-sided derivatives) at every
  point of an interval `I`, with each `H(·, x(t))` convex and `C²` and `H(0, x(t)) = 0`; let `ψ`
  be differentiable at each `x(t)` with `H(∇ψ(x(t)), x(t)) = 0`, put `q = ∇ψ(x(t))`, and let `φ`
  be nondecreasing and differentiable at each `ψ(x(t))`. Then `φ ∘ ψ ∘ x` has derivative
  `-φ'(ψ(x(t))) ⟪K q, q⟫ ≤ 0` at each `t ∈ I` and is nonincreasing on `I`.
* `conservativePart_eq_zero_of_symmetric`: if `h` is `C²` and `h p = h (q - p)` for all `p`, then
  `W = 0` and `∇h(0) = -K q`.

## Implementation notes

Gradients are Mathlib's `gradient` (the Riesz representative of `fderiv`), and the Hessian operator
of `h` at `p` is `fderiv ℝ (gradient h) p`. The rank-one operator `(a ⊗ b) z = ⟪b, z⟫ a` is
`InnerProductSpace.rankOne ℝ a b`. The decomposition is pointwise in the state, so `W` and `K` are
never differentiated with respect to it.

## References

* [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
  reactions from a Hamiltonian viewpoint* (§3.2 and Proposition 4.4)][gao2022macroscopic]
-/

@[expose] public section

open InnerProductSpace Set
open scoped RealInnerProductSpace

namespace MathlibExt.Dynamics.ConservativeDissipative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Conservative part of a Hamiltonian along a segment.** For a real Hilbert space $E$, a function
$h : E \to \mathbb{R}$ and a vector $q \in E$, this is the vector

$$W = \int_0^1 \nabla h(\theta q)\, d\theta \in E,$$

the average of the gradient of $h$ over the segment from $0$ to $q$. The gradient $\nabla h(p)$ is
the vector representing the derivative of $h$ at $p$, read as $0$ where $h$ is not differentiable,
and the integral is read as $0$ when the integrand is not integrable.

Source: introduced here, for the conservative part $W(\vec x)$ of [Y. Gao and J.-G. Liu, *Revisit of
macroscopic dynamics for some non-equilibrium chemical reactions from a Hamiltonian viewpoint*
(Theorem 3.2, (3.15), p. 21)][gao2022macroscopic], which is defined there for
$h = H(\cdot, \vec x)$, with $H(\vec p, \vec x)$ a convex Hamiltonian satisfying
$H(\vec 0, \vec x) = 0$, and $q = \nabla \psi^{ss}(\vec x)$ for a steady solution $\psi^{ss}$ of the
Hamilton–Jacobi equation, $H(\nabla\psi^{ss}(\vec x), \vec x) = 0$. -/
noncomputable def conservativePart (h : E → ℝ) (q : E) : E :=
  ∫ θ in (0 : ℝ)..1, gradient h (θ • q)

/-- **Dissipation operator of a Hamiltonian along a segment.** For a real Hilbert space $E$, a
function $h : E \to \mathbb{R}$ and a vector $q \in E$, this is the bounded linear operator

$$K = \int_0^1 (1 - \theta)\, \nabla^2 h(\theta q)\, d\theta : E \to E,$$

where $\nabla^2 h(p) : E \to E$, the Hessian operator of $h$ at $p$, is the derivative at $p$ of the
gradient map $p \mapsto \nabla h(p)$. The gradient and its derivative are read as $0$ where they do
not exist, and the integral is read as $0$ when the integrand is not integrable.

Source: introduced here, for the operator $K(\vec x)$ of [Y. Gao and J.-G. Liu, *Revisit of
macroscopic dynamics for some non-equilibrium chemical reactions from a Hamiltonian viewpoint*
(Theorem 3.2, (3.15), p. 21)][gao2022macroscopic], which is defined there for
$h = H(\cdot, \vec x)$, with $H(\vec p, \vec x)$ a convex Hamiltonian satisfying
$H(\vec 0, \vec x) = 0$, and $q = \nabla \psi^{ss}(\vec x)$ for a steady solution $\psi^{ss}$ of the
Hamilton–Jacobi equation, $H(\nabla\psi^{ss}(\vec x), \vec x) = 0$. -/
noncomputable def dissipationOperator (h : E → ℝ) (q : E) : E →L[ℝ] E :=
  ∫ θ in (0 : ℝ)..1, (1 - θ) • fderiv ℝ (gradient h) (θ • q)

/-- The interval integral commutes with pairing against a fixed vector. -/
private theorem inner_intervalIntegral {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (v : E) :
    ⟪∫ θ in a..b, f θ, v⟫ = ∫ θ in a..b, ⟪f θ, v⟫ := by
  have := (innerSL ℝ v).intervalIntegral_comp_comm hf
  simp only [innerSL_apply_apply] at this
  rw [real_inner_comm, ← this]
  exact intervalIntegral.integral_congr fun θ _ => real_inner_comm _ _

/-- Regularity of the gradient map of a `C²` function along the segment `θ ↦ θ • q`: the map is
continuous with continuous derivative, and its derivative in `θ` is the Hessian operator applied to
`q`. -/
private theorem gradient_segment {h : E → ℝ} (hh : ContDiff ℝ 2 h) (q : E) :
    Continuous (gradient h) ∧ Continuous (fderiv ℝ (gradient h)) ∧
      (∀ p, DifferentiableAt ℝ (gradient h) p) ∧
      ∀ θ : ℝ, HasDerivAt (fun t : ℝ => gradient h (t • q))
        (fderiv ℝ (gradient h) (θ • q) q) θ := by
  have hg : ContDiff ℝ 1 (gradient h) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ h) := hh.fderiv_right (by norm_num)
    have heq : gradient h = fun p => (toDual ℝ E).symm (fderiv ℝ h p) := rfl
    rw [heq]
    exact (toDual ℝ E).symm.contDiff.comp hd
  have hdiff : ∀ p, DifferentiableAt ℝ (gradient h) p := fun p => hg.differentiable one_ne_zero p
  refine ⟨hg.continuous, hg.continuous_fderiv one_ne_zero, hdiff, fun θ => ?_⟩
  have hline : HasDerivAt (fun t : ℝ => t • q) q θ := by
    simpa using (hasDerivAt_id θ).smul_const q
  exact (hdiff (θ • q)).hasFDerivAt.comp_hasDerivAt θ hline

/-- The Hessian operator pairs as the second derivative: `⟪D(∇h)(p) u, v⟫ = D²h(p) u v`. -/
private theorem inner_fderiv_gradient {h : E → ℝ} (hh : ContDiff ℝ 2 h) (p u v : E) :
    ⟪fderiv ℝ (gradient h) p u, v⟫ = fderiv ℝ (fderiv ℝ h) p u v := by
  obtain ⟨-, -, hg, -⟩ := gradient_segment hh u
  have hd2 : DifferentiableAt ℝ (fderiv ℝ h) p :=
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) p
  -- Both sides are the derivative at `p`, in the direction `u`, of `y ↦ ⟪∇h(y), v⟫ = Dh(y) v`.
  have h1 : HasFDerivAt (fun y => ⟪v, gradient h y⟫)
      ((innerSL ℝ v).comp (fderiv ℝ (gradient h) p)) p :=
    (innerSL ℝ v).hasFDerivAt.comp p (hg p).hasFDerivAt
  have h2 : HasFDerivAt (fun y => fderiv ℝ h y v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ h) p)) p :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd2.hasFDerivAt
  have heq : (fun y => ⟪v, gradient h y⟫) = fun y => fderiv ℝ h y v := by
    funext y
    rw [real_inner_comm]
    exact inner_gradient_left
  rw [heq] at h1
  have := congrArg (fun L => L u) (h1.unique h2)
  simpa [real_inner_comm] using this

/-- Pairing the dissipation operator: `⟪K u, v⟫ = ∫₀¹ (1 - θ) D²h(θ q) u v dθ`. -/
private theorem inner_dissipationOperator {h : E → ℝ} (hh : ContDiff ℝ 2 h) (q u v : E) :
    ⟪dissipationOperator h q u, v⟫ =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * fderiv ℝ (fderiv ℝ h) (θ • q) u v := by
  obtain ⟨-, hD, -, -⟩ := gradient_segment hh q
  have hcs : Continuous fun θ : ℝ => θ • q := continuous_id.smul continuous_const
  have hint : IntervalIntegrable (fun θ : ℝ => (1 - θ) • fderiv ℝ (gradient h) (θ • q))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).smul (hD.comp hcs)).intervalIntegrable 0 1
  have hint' : IntervalIntegrable (fun θ : ℝ => ((1 - θ) • fderiv ℝ (gradient h) (θ • q)) u)
      MeasureTheory.volume 0 1 :=
    (((continuous_const.sub continuous_id).smul (hD.comp hcs)).clm_apply
      continuous_const).intervalIntegrable 0 1
  unfold dissipationOperator
  rw [ContinuousLinearMap.intervalIntegral_apply hint u, inner_intervalIntegral hint' v]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [smul_apply, real_inner_smul_left, inner_fderiv_gradient hh]

/-- **Gradient at the origin through segment averages.** Let $E$ be a real Hilbert space,
$h : E \to \mathbb{R}$ twice continuously differentiable and $q \in E$. Then

$$\nabla h(0) = W - K q, \qquad W = \int_0^1 \nabla h(\theta q)\, d\theta, \qquad
K = \int_0^1 (1 - \theta)\, \nabla^2 h(\theta q)\, d\theta,$$

where $\nabla h$ is the gradient of $h$ and $\nabla^2 h(p) : E \to E$ is the derivative of the
gradient map at $p$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* ((3.18), p. 21)][gao2022macroscopic], which states it in the
proof of Theorem 3.2 for $h = H(\cdot, \vec x)$ and $q = \nabla \psi^{ss}(\vec x)$. -/
theorem gradient_zero_eq_conservativePart_sub {h : E → ℝ} (hh : ContDiff ℝ 2 h) (q : E) :
    gradient h 0 = conservativePart h q - dissipationOperator h q q := by
  obtain ⟨hc, hD, -, hderiv⟩ := gradient_segment hh q
  have hcs : Continuous fun θ : ℝ => θ • q := continuous_id.smul continuous_const
  have hK : IntervalIntegrable (fun θ : ℝ => (1 - θ) • fderiv ℝ (gradient h) (θ • q))
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).smul (hD.comp hcs)).intervalIntegrable 0 1
  have hKq : IntervalIntegrable (fun θ : ℝ => (1 - θ) • fderiv ℝ (gradient h) (θ • q) q)
      MeasureTheory.volume 0 1 :=
    ((continuous_const.sub continuous_id).smul
      ((hD.comp hcs).clm_apply continuous_const)).intervalIntegrable 0 1
  have hW : IntervalIntegrable (fun θ : ℝ => gradient h (θ • q)) MeasureTheory.volume 0 1 :=
    (hc.comp hcs).intervalIntegrable 0 1
  have hf : ∀ θ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => (1 - t) • gradient h (t • q))
      ((1 - θ) • fderiv ℝ (gradient h) (θ • q) q - gradient h (θ • q)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub (1 : ℝ)
    convert h1.smul (hderiv θ) using 1
    simp only [neg_smul, one_smul]
    abel
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hKq.sub hW)
  rw [intervalIntegral.integral_sub hKq hW] at hftc
  simp only [sub_self, zero_smul, sub_zero, one_smul, zero_sub] at hftc
  -- `hftc : ∫ (1 - θ) • D(∇h)(θ q) q - ∫ ∇h(θ q) = -∇h(0)`
  have hKapp : dissipationOperator h q q =
      ∫ θ in (0 : ℝ)..1, (1 - θ) • fderiv ℝ (gradient h) (θ • q) q := by
    unfold dissipationOperator
    rw [ContinuousLinearMap.intervalIntegral_apply hK q]
    simp only [smul_apply]
  rw [hKapp]
  unfold conservativePart
  rw [← neg_sub, hftc, neg_neg]

/-- **Pairing of the conservative part with the segment.** Let $E$ be a real Hilbert space,
$h : E \to \mathbb{R}$ continuously differentiable and $q \in E$. Then
$W = \int_0^1 \nabla h(\theta q)\, d\theta$, the average of the gradient of $h$ over the segment
from $0$ to $q$, satisfies $\langle W, q \rangle = h(q) - h(0)$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* ((3.19), p. 21)][gao2022macroscopic], which states it in the
proof of Theorem 3.2 for $h = H(\cdot, \vec x)$ and $q = \nabla \psi^{ss}(\vec x)$. -/
theorem inner_conservativePart {h : E → ℝ} (hh : ContDiff ℝ 1 h) (q : E) :
    ⟪conservativePart h q, q⟫ = h q - h 0 := by
  have hcs : Continuous fun θ : ℝ => θ • q := continuous_id.smul continuous_const
  have hc : Continuous (gradient h) := by
    have heq : gradient h = fun p => (toDual ℝ E).symm (fderiv ℝ h p) := rfl
    rw [heq]
    exact (toDual ℝ E).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)
  have hd : ∀ θ ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => h (t • q)) ⟪gradient h (θ • q), q⟫ θ := by
    intro θ _
    have hline : HasDerivAt (fun t : ℝ => t • q) q θ := by
      simpa using (hasDerivAt_id θ).smul_const q
    have := ((hh.differentiable one_ne_zero) (θ • q)).hasFDerivAt.comp_hasDerivAt θ hline
    rw [← inner_gradient_left] at this
    exact this
  have hint : IntervalIntegrable (fun θ : ℝ => ⟪gradient h (θ • q), q⟫) MeasureTheory.volume 0 1 :=
    ((hc.comp hcs).inner continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  simp only [one_smul, zero_smul] at hftc
  have hW : IntervalIntegrable (fun θ : ℝ => gradient h (θ • q)) MeasureTheory.volume 0 1 :=
    (hc.comp hcs).intervalIntegrable 0 1
  unfold conservativePart
  rw [inner_intervalIntegral hW q]
  exact hftc

/-- **The dissipation operator of a convex function is positive.** Let $E$ be a real Hilbert space,
$h : E \to \mathbb{R}$ convex and twice continuously differentiable, and $q \in E$. Then
$K = \int_0^1 (1 - \theta)\, \nabla^2 h(\theta q)\, d\theta$, where $\nabla^2 h(p) : E \to E$ is the
derivative of the gradient map of $h$ at $p$, is symmetric and positive semidefinite:
$\langle K u, v \rangle = \langle u, K v \rangle$ and $\langle K v, v \rangle \ge 0$ for all
$u, v \in E$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Theorem 3.2(ii), p. 21)][gao2022macroscopic], which states
that $K$ is nonnegative definite for $h = H(\cdot, \vec x)$ with $H$ convex and
$q = \nabla \psi^{ss}(\vec x)$; its symmetry is recalled in the proof of Proposition 4.4 (p. 32). -/
theorem isPositive_dissipationOperator {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hconv : ConvexOn ℝ univ h) (q : E) : (dissipationOperator h q).IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff]
  have hsymm : ∀ p, IsSymmSndFDerivAt ℝ h p := fun p =>
    hh.contDiffAt.isSymmSndFDerivAt (by simp)
  refine ⟨fun u v => ?_, fun v => ?_⟩
  · change ⟪dissipationOperator h q u, v⟫ = ⟪u, dissipationOperator h q v⟫
    rw [inner_dissipationOperator hh, real_inner_comm, inner_dissipationOperator hh]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hsymm (θ • q) u v]
  · rw [inner_dissipationOperator hh]
    refine intervalIntegral.integral_nonneg zero_le_one fun θ hθ => ?_
    have hd1 : ∀ z ∈ (univ : Set E), HasFDerivAt h (fderiv ℝ h z) z := fun z _ =>
      ((hh.differentiable two_ne_zero) z).hasFDerivAt
    have hd2 : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (θ • q)) (θ • q) :=
      (((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) (θ • q)).hasFDerivAt
    exact mul_nonneg (by linarith [hθ.2])
      (MathlibExt.Analysis.Convex.SecondOrderCondition.hessian_nonneg_of_convexOn ⟨0, by simp⟩
        hconv hd1 (mem_univ _) hd2 v)

/-- **Conservative–dissipative decomposition of the zero-momentum vector field.** Let $E$ be a real
Hilbert space, $X$ a set of states and $H : E \times X \to \mathbb{R}$, $(p, x) \mapsto H(p, x)$.
Fix a state $x$ such that $p \mapsto H(p, x)$ is convex and twice continuously differentiable with
$H(0, x) = 0$, and a vector $q \in E$ with $H(q, x) = 0$ (for a steady solution $\psi$ of the
Hamilton–Jacobi equation, $H(\nabla \psi(x), x) = 0$, one takes $q = \nabla \psi(x)$). Put

$$W = \int_0^1 \nabla_p H(\theta q, x)\, d\theta, \qquad
K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x)\, d\theta,$$

where $\nabla_p H(p, x)$ is the gradient of $H(\cdot, x)$ at $p$ and
$\nabla^2_{pp} H(p, x) : E \to E$ its derivative in $p$, and let
$A = \|q\|^{-2} (W \otimes q - q \otimes W)$, where $(a \otimes b) z = \langle b, z \rangle a$ and
$\|q\|^{-2}$ is read as $0$ when $q = 0$. Then:

1. the zero-momentum vector field splits as $\nabla_p H(0, x) = W - K q$;
2. $\langle W, q \rangle = 0$;
3. $A$ is antisymmetric, $\langle A u, v \rangle = -\langle u, A v \rangle$ for all $u, v \in E$,
   and $W = A q$ when $q \neq 0$;
4. $K$ is symmetric and positive semidefinite: $\langle K u, v \rangle = \langle u, K v \rangle$ and
   $\langle K v, v \rangle \ge 0$ for all $u, v \in E$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Theorem 3.2, (3.15), (3.16) and part (ii),
p. 21)][gao2022macroscopic], which states it for a convex Hamiltonian $H(\vec p, \vec x)$ with
$H(\vec 0, \vec x) = 0$ and $q = \nabla \psi^{ss}(\vec x)$ for a steady solution $\psi^{ss}$, the
reaction rate equation being $\dot{\vec x} = \nabla_p H(\vec 0, \vec x)$. -/
theorem conservative_dissipative_decomposition {X : Type*} (H : E → X → ℝ) (x : X) (q : E)
    (hH : ContDiff ℝ 2 fun p => H p x) (hconv : ConvexOn ℝ univ fun p => H p x)
    (hzero : H 0 x = 0) (hq : H q x = 0) :
    let W := conservativePart (fun p => H p x) q
    let K := dissipationOperator (fun p => H p x) q
    let A := (‖q‖ ^ 2)⁻¹ • (rankOne ℝ W q - rankOne ℝ q W)
    gradient (fun p => H p x) 0 = W - K q ∧ ⟪W, q⟫ = 0 ∧
      (∀ u v, ⟪A u, v⟫ = -⟪u, A v⟫) ∧ (q ≠ 0 → W = A q) ∧ K.IsPositive := by
  intro W K A
  have horth : ⟪W, q⟫ = 0 := by
    rw [inner_conservativePart (hH.of_le (by norm_num)) q, hq, hzero, sub_self]
  refine ⟨gradient_zero_eq_conservativePart_sub hH q, horth, fun u v => ?_, fun hq0 => ?_,
    isPositive_dissipationOperator hH hconv q⟩
  · simp only [A, smul_apply, sub_apply, rankOne_apply, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right]
    rw [real_inner_comm u q, real_inner_comm u W]
    ring
  · have hn : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq0)
    simp only [A, smul_apply, sub_apply, rankOne_apply, real_inner_self_eq_norm_sq, horth,
      zero_smul, sub_zero, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- **Steady solutions of the Hamilton–Jacobi equation give Lyapunov functions.** Let $E$ be a real
Hilbert space, $H : E \times E \to \mathbb{R}$, $\psi : E \to \mathbb{R}$,
$\varphi : \mathbb{R} \to \mathbb{R}$ nondecreasing, $I \subseteq \mathbb{R}$ an interval and
$x : \mathbb{R} \to E$ with $\dot x(t) = \nabla_p H(0, x(t))$ for every $t \in I$, the derivative
being the two-sided derivative of $x$ on $\mathbb{R}$, also at endpoints of $I$. Suppose that for
every $t \in I$ the function $p \mapsto H(p, x(t))$ is convex and twice continuously differentiable
with $H(0, x(t)) = 0$, that $\psi$ is differentiable at $x(t)$ with
$H(\nabla \psi(x(t)), x(t)) = 0$, and that $\varphi$ is differentiable at $\psi(x(t))$. Then for
every $t \in I$, with $q = \nabla \psi(x(t))$ and
$K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x(t))\, d\theta$,

$$\frac{d}{dt} \varphi(\psi(x(t))) = -\varphi'(\psi(x(t)))\, \langle K q, q \rangle \le 0,$$

and $t \mapsto \varphi(\psi(x(t)))$ is nonincreasing on $I$. Here $\nabla_p H(p, y)$ is the gradient
of $H(\cdot, y)$ at $p$ and $\nabla^2_{pp} H(p, y) : E \to E$ its derivative in $p$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Theorem 3.2(ii), (3.17) and (3.20),
p. 21)][gao2022macroscopic], which states it for a convex Hamiltonian with $H(\vec 0, \vec x) = 0$,
a steady solution $\psi^{ss}$ and any increasing function $\varphi$, along the reaction rate
equation $\dot{\vec x} = \nabla_p H(\vec 0, \vec x)$. -/
theorem lyapunov_of_steadySolution (H : E → E → ℝ) (ψ : E → ℝ) (φ : ℝ → ℝ) (x : ℝ → E)
    {I : Set ℝ} (hI : Convex ℝ I)
    (hH : ∀ t ∈ I, ContDiff ℝ 2 fun p => H p (x t))
    (hconv : ∀ t ∈ I, ConvexOn ℝ univ fun p => H p (x t))
    (hzero : ∀ t ∈ I, H 0 (x t) = 0)
    (hψ : ∀ t ∈ I, DifferentiableAt ℝ ψ (x t))
    (hsteady : ∀ t ∈ I, H (gradient ψ (x t)) (x t) = 0)
    (hx : ∀ t ∈ I, HasDerivAt x (gradient (fun p => H p (x t)) 0) t)
    (hφ : ∀ t ∈ I, DifferentiableAt ℝ φ (ψ (x t))) (hmono : Monotone φ) :
    (∀ t ∈ I, HasDerivAt (fun s => φ (ψ (x s)))
        (-(deriv φ (ψ (x t)) *
          ⟪dissipationOperator (fun p => H p (x t)) (gradient ψ (x t)) (gradient ψ (x t)),
            gradient ψ (x t)⟫)) t ∧
      -(deriv φ (ψ (x t)) *
          ⟪dissipationOperator (fun p => H p (x t)) (gradient ψ (x t)) (gradient ψ (x t)),
            gradient ψ (x t)⟫) ≤ 0) ∧
    AntitoneOn (fun s => φ (ψ (x s))) I := by
  have key : ∀ t ∈ I, HasDerivAt (fun s => φ (ψ (x s)))
      (-(deriv φ (ψ (x t)) *
        ⟪dissipationOperator (fun p => H p (x t)) (gradient ψ (x t)) (gradient ψ (x t)),
          gradient ψ (x t)⟫)) t ∧
      -(deriv φ (ψ (x t)) *
        ⟪dissipationOperator (fun p => H p (x t)) (gradient ψ (x t)) (gradient ψ (x t)),
          gradient ψ (x t)⟫) ≤ 0 := by
    intro t ht
    obtain ⟨hdec, horth, -, -, hK⟩ := conservative_dissipative_decomposition H (x t)
      (gradient ψ (x t)) (hH t ht) (hconv t ht) (hzero t ht) (hsteady t ht)
    have hcomp : HasDerivAt (fun s => ψ (x s))
        ⟪gradient ψ (x t), gradient (fun p => H p (x t)) 0⟫ t := by
      have := (hψ t ht).hasFDerivAt.comp_hasDerivAt t (hx t ht)
      rw [← inner_gradient_left] at this
      exact this
    have hval : ⟪gradient ψ (x t), gradient (fun p => H p (x t)) 0⟫ =
        -⟪dissipationOperator (fun p => H p (x t)) (gradient ψ (x t)) (gradient ψ (x t)),
          gradient ψ (x t)⟫ := by
      rw [hdec, inner_sub_right, real_inner_comm, horth, zero_sub, real_inner_comm]
    refine ⟨?_, ?_⟩
    · have := (hφ t ht).hasDerivAt.comp t hcomp
      rw [hval, mul_neg] at this
      exact this
    · have h1 : 0 ≤ deriv φ (ψ (x t)) := hmono.deriv_nonneg
      have h2 := hK.inner_nonneg_left (gradient ψ (x t))
      nlinarith
  refine ⟨key, ?_⟩
  refine antitoneOn_of_deriv_nonpos hI ?_ ?_ ?_
  · exact fun t ht => (key t ht).1.continuousAt.continuousWithinAt
  · exact fun t ht => ((key t (interior_subset ht)).1.differentiableAt).differentiableWithinAt
  · intro t ht
    rw [(key t (interior_subset ht)).1.deriv]
    exact (key t (interior_subset ht)).2

/-- **Symmetric Hamiltonians have no conservative part.** Let $E$ be a real Hilbert space, $X$ a set
of states, $H : E \times X \to \mathbb{R}$, $x \in X$ such that $p \mapsto H(p, x)$ is twice
continuously differentiable, and $q \in E$ with $H(p, x) = H(q - p, x)$ for all $p \in E$. Then
$W = \int_0^1 \nabla_p H(\theta q, x)\, d\theta = 0$ and $\nabla_p H(0, x) = -K q$ with
$K = \int_0^1 (1 - \theta)\, \nabla^2_{pp} H(\theta q, x)\, d\theta$, where $\nabla_p H(p, x)$ is
the gradient of $H(\cdot, x)$ at $p$ and $\nabla^2_{pp} H(p, x) : E \to E$ its derivative in $p$.

Source: [Y. Gao and J.-G. Liu, *Revisit of macroscopic dynamics for some non-equilibrium chemical
reactions from a Hamiltonian viewpoint* (Proposition 4.4, (4.17) and (4.19)–(4.21),
pp. 31–32)][gao2022macroscopic], which states it for the Hamiltonian of a chemical reaction under
the symmetry $H(\vec p, \vec x) = H(\nabla \psi^{ss}(\vec x) - \vec p, \vec x)$ of (1.26), that is,
for $q = \nabla \psi^{ss}(\vec x)$. -/
theorem conservativePart_eq_zero_of_symmetric {X : Type*} (H : E → X → ℝ) (x : X) (q : E)
    (hH : ContDiff ℝ 2 fun p => H p x) (hsymm : ∀ p, H p x = H (q - p) x) :
    conservativePart (fun p => H p x) q = 0 ∧
      gradient (fun p => H p x) 0 = -dissipationOperator (fun p => H p x) q q := by
  set h := fun p => H p x with hdef
  have hdiff : Differentiable ℝ h := hH.differentiable two_ne_zero
  -- `∇h(p) = -∇h(q - p)`, from `h = h ∘ (q - ·)`.
  have hgrad : ∀ p, gradient h p = -gradient h (q - p) := by
    intro p
    have hin : HasFDerivAt (fun y : E => q - y) (-ContinuousLinearMap.id ℝ E) p := by
      simpa using (hasFDerivAt_id p).const_sub q
    have h1 : HasFDerivAt (fun y => h (q - y)) (-fderiv ℝ h (q - p)) p := by
      have := ((hdiff (q - p)).hasFDerivAt).comp p hin
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at this
      exact this
    have hfun : (fun y => h (q - y)) = h := funext fun y => (hsymm y).symm
    rw [hfun] at h1
    simp only [gradient, h1.fderiv, map_neg]
  have hW : conservativePart h q = -conservativePart h q := by
    unfold conservativePart
    have hsub : (∫ θ in (0 : ℝ)..1, gradient h ((1 - θ) • q)) =
        ∫ θ in (0 : ℝ)..1, gradient h (θ • q) := by
      have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun θ : ℝ => gradient h (θ • q)) (1 : ℝ)
      simpa using this
    rw [← intervalIntegral.integral_neg, ← hsub]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hgrad (θ • q), neg_neg, sub_smul, one_smul]
  have hW0 : conservativePart h q = 0 := by
    have h2 : (2 : ℝ) • conservativePart h q = 0 := by
      rw [two_smul]
      nth_rewrite 1 [hW]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  refine ⟨hW0, ?_⟩
  rw [gradient_zero_eq_conservativePart_sub hH q, hW0, zero_sub]

end MathlibExt.Dynamics.ConservativeDissipative
