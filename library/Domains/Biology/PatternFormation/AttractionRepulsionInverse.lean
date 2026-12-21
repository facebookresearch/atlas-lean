/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import MathlibExt.Analysis.ODE.AdjointMoment
public import MathlibExt.Analysis.PDE.ScreenedNeumann
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Variations and compatible measurements in attraction–repulsion chemotaxis

With elliptic signals, a spatially constant population trace solves the logistic ODE.
We prove the variations of its reaction term, the first-order adjoint moment in the constant
spatial mode, and recovery of its two growth coefficients from a nonconstant trace. The
elliptic equation also imposes a compatibility condition at the initial time. Suppose `u` is
continuous on `ℝⁿ`, `v` and `w` are globally `C¹` on `ℝⁿ`, and both signals solve the weak
Neumann equation `-Δs + b s = u` on the same open bounded domain with the same decay rate `b > 0`.
Then shifting both sensitivities by the same amount leaves the net flux unchanged. These results
do not assert recovery of all five parameters of the general spatial measurement map.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace AttractionRepulsion

/-- **All orders of variation of logistic growth.**
For real `r`, `μ`, a natural `n` and a real curve `u` of class `Cⁿ` at `e`, the `n`th ordinary
derivative in the perturbation parameter of `r u - μ u²` is `r u⁽ⁿ⁾` minus `μ` times the
binomial convolution of the derivatives of `u` at `e`. Derivatives are not divided by `n!`.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.15), §§2.3–2.4,
https://arxiv.org/abs/2509.04850v1. The stated all-order formula is derived here. -/
theorem iteratedDeriv_logisticReaction (r μ : ℝ) {n : ℕ} {u : ℝ → ℝ} {e : ℝ}
    (hu : ContDiffAt ℝ n u e) :
    iteratedDeriv n (fun s => r * u s - μ * (u s) ^ 2) e = r * iteratedDeriv n u e -
      μ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i u e * iteratedDeriv (n - i) u e := by
  have h₁ : ContDiffAt ℝ n (fun s => r * u s) e := contDiffAt_const.mul hu
  have h₂ : ContDiffAt ℝ n (fun s => μ * (u * u) s) e := contDiffAt_const.mul (hu.mul hu)
  simp only [pow_two]
  change iteratedDeriv n ((fun s => r * u s) - fun s => μ * (u * u) s) e = _
  rw [iteratedDeriv_sub h₁ h₂, iteratedDeriv_const_mul_field r u,
    iteratedDeriv_const_mul_field μ (u * u), iteratedDeriv_mul hu hu]

/-- **Polarization of a quadratic signal reaction.**
For arbitrary real coefficients `a,b,c` and perturbation amplitudes `p,q`, evaluate
`a u² + b u v + c v²` along the joint perturbation `(u,v) = (s p,s q)` and subtract its values
along `(s p,0)` and `(0,s q)`. The ordinary second variation at `s=0` is `2 b p q`.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.16), (2.5), §2.3,
https://arxiv.org/abs/2509.04850v1. Derived from the monomial coefficients of (2.5) with the
ordinary, not factorial-normalized, second derivative. -/
theorem secondVariation_mixedKinetics (a b c p q : ℝ) :
    iteratedDeriv 2 (fun s : ℝ =>
      (a * (s * p) ^ 2 + b * (s * p) * (s * q) + c * (s * q) ^ 2) -
        a * (s * p) ^ 2 - c * (s * q) ^ 2) 0 = 2 * b * p * q := by
  have he : (fun s : ℝ => (a * (s * p) ^ 2 + b * (s * p) * (s * q) + c * (s * q) ^ 2) -
      a * (s * p) ^ 2 - c * (s * q) ^ 2) = fun s => (b * p * q) * s ^ 2 := by
    funext s
    ring
  rw [he, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
  norm_num [Nat.factorial]
  ring

/-- **First-variation moment in the spatially constant mode.**
Let `T ≥ 0` and let real curves `u₁,u₂,w` be continuous on `[0,T]`. On `(0,T)` assume
`uⱼ' = rⱼ uⱼ` and `w' = -r₁ w`. If the population variations agree initially and finally,
the integral of `(r₁-r₂)u₂ w` over the observation interval is zero.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, §2.2, (2.7)–(2.12),
https://arxiv.org/abs/2509.04850v1. This is the spatially homogeneous specialization. -/
theorem growthVariation_moment {T r₁ r₂ : ℝ} (hT : 0 ≤ T) {u₁ u₂ w : ℝ → ℝ}
    (hc₁ : ContinuousOn u₁ (Icc 0 T)) (hc₂ : ContinuousOn u₂ (Icc 0 T))
    (hcw : ContinuousOn w (Icc 0 T))
    (hd₁ : ∀ t ∈ Ioo 0 T, HasDerivAt u₁ (r₁ * u₁ t) t)
    (hd₂ : ∀ t ∈ Ioo 0 T, HasDerivAt u₂ (r₂ * u₂ t) t)
    (hdw : ∀ t ∈ Ioo 0 T, HasDerivAt w (-(r₁ * w t)) t)
    (h₀ : u₁ 0 = u₂ 0) (hfinal : u₁ T = u₂ T) :
    ∫ t in (0 : ℝ)..T, (r₁ - r₂) * u₂ t * w t = 0 := by
  have hint : IntervalIntegrable (fun t => (r₁ - r₂) * u₂ t * w t) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact (continuousOn_const.mul hc₂).mul hcw
  have hm := ScalarVariation.integral_source_mul_adjoint hT (p := fun _ => r₁)
    (q := fun t => (r₁ - r₂) * u₂ t) (hc₁.sub hc₂) hcw
    (fun t ht => ((hd₁ t ht).sub (hd₂ t ht)).congr_deriv (by dsimp; ring)) hdw hint
  simpa [h₀, hfinal] using hm

/-- **Recovery of both logistic coefficients from a homogeneous population trace.**
Let two spatially homogeneous population curves solve `uⱼ' = rⱼ uⱼ - μⱼ uⱼ²` on the open
observation interval `(0,T)`. Suppose their observed traces agree there and the first curve
has distinct, nonzero values at two times in that interval. Then `r₁ = r₂` and `μ₁ = μ₂`.
In this mode a boundary value is the population value throughout the domain. The result does
not claim that a constant equilibrium trace, or one trace of a nonhomogeneous solution, suffices.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.11), (1.15), (1.18),
https://arxiv.org/abs/2509.04850v1. This two-level homogeneous recovery is derived here. -/
theorem growthRates_eq_of_homogeneousTrace {T r₁ r₂ μ₁ μ₂ s t : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hd₁ : ∀ z ∈ Ioo 0 T, HasDerivAt u₁ (r₁ * u₁ z - μ₁ * u₁ z ^ 2) z)
    (hd₂ : ∀ z ∈ Ioo 0 T, HasDerivAt u₂ (r₂ * u₂ z - μ₂ * u₂ z ^ 2) z)
    (hobs : EqOn u₁ u₂ (Ioo 0 T)) (hs : s ∈ Ioo 0 T) (ht : t ∈ Ioo 0 T)
    (hus : u₁ s ≠ 0) (hut : u₁ t ≠ 0) (hne : u₁ s ≠ u₁ t) : r₁ = r₂ ∧ μ₁ = μ₂ := by
  have perCapita (z : ℝ) (hz : z ∈ Ioo 0 T) (huz : u₁ z ≠ 0) :
      r₁ - μ₁ * u₁ z = r₂ - μ₂ * u₁ z := by
    have he : u₁ =ᶠ[𝓝 z] u₂ := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with x hx using hobs hx
    have h := (hd₁ z hz).unique ((hd₂ z hz).congr_of_eventuallyEq he)
    rw [← hobs hz] at h
    apply mul_right_cancel₀ huz
    linear_combination h
  have h₁ := perCapita s hs hus
  have h₂ := perCapita t ht hut
  have hd : (μ₁ - μ₂) * (u₁ s - u₁ t) = 0 := by linear_combination h₂ - h₁
  have hμ := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hne))
  exact ⟨by simpa [hμ] using h₁, hμ⟩

/-- **Compatibility at the initial time of an elliptic signal.**
At a point `x` of a finite-dimensional real inner product space, suppose the equation
`Δv(t,x) + α u(t,x) - β v(t,x) = 0` holds for `0 < t < T`, with `T > 0` and real constants
`α,β`. Suppose `u(t,x)`, `v(t,x)` and the spatial Laplacian `Δv(t,x)` tend from the right
to their respective initial values. Then the same elliptic constraint holds at time zero.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, §1, (1.18) with `τ = 0`,
https://arxiv.org/abs/2509.04850v1. Initial compatibility is derived here. -/
theorem elliptic_initial_compatibility {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T α β : ℝ} (hT : 0 < T) {u v : ℝ → E → ℝ} (x : E)
    (hu : Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (u 0 x)))
    (hv : Tendsto (fun t => v t x) (𝓝[>] 0) (𝓝 (v 0 x)))
    (hΔ : Tendsto (fun t => Laplacian.laplacian (v t) x) (𝓝[>] 0)
      (𝓝 (Laplacian.laplacian (v 0) x)))
    (heq : ∀ t ∈ Ioo 0 T, Laplacian.laplacian (v t) x + α * u t x - β * v t x = 0) :
    Laplacian.laplacian (v 0) x + α * u 0 x - β * v 0 x = 0 := by
  have hlim := (hΔ.add (tendsto_const_nhds (x := α) |>.mul hu)).sub
    (tendsto_const_nhds (x := β) |>.mul hv)
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht using (heq t ht).symm

/-- **A common shift of both sensitivities leaves the flux unchanged for matched signals.**
Let `Ω ⊆ ℝⁿ` be open and bounded. Assume the population `u` is continuous on the ambient
`ℝⁿ` and both signal fields `v,w` are globally `C¹` on `ℝⁿ`. Suppose both solve `-Δs + b s = u`
on `Ω` with the same positive constant decay rate `b > 0` and weak Neumann data: their screened
pairings against every ambient `C¹` test `φ` equal `∫_Ω u φ`.
For any real sensitivities `χ,ξ` and shift `c`, the net flux `(ξu)∇w - (χu)∇v` agrees on
`Ω` with the flux for `(χ+c,ξ+c)`. This statement compares fluxes, not just constant states.

Sources: Y. Li, H. Liu and C. W. K. Lo, arXiv:2509.04850v1, (1.18), `τ=0`,
https://arxiv.org/abs/2509.04850v1. The shift invariance for identical production and decay
is derived here. -/
theorem flux_eq_of_matched_signal_kinetics {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) {b : ℝ} (hb : 0 < b)
    (u : C(EuclideanSpace ℝ (Fin n), ℝ)) {v w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (hvEq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      ScreenedNeumann.pairing Ω b v φ = ∫ x in Ω, u x * φ x)
    (hwEq : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 φ →
      ScreenedNeumann.pairing Ω b w φ = ∫ x in Ω, u x * φ x) (χ ξ c : ℝ) :
    EqOn (fun x => ((ξ + c) * u x) • gradient w x - ((χ + c) * u x) • gradient v x)
      (fun x => (ξ * u x) • gradient w x - (χ * u x) • gradient v x) Ω := by
  have heq := ScreenedNeumann.eqOn_of_pairing_eq hopen hbdd hb hv hw
    (fun φ hφ => (hvEq φ hφ).trans (hwEq φ hφ).symm)
  intro x hx
  have hloc : v =ᶠ[𝓝 x] w := by filter_upwards [hopen.mem_nhds hx] with y hy using heq hy
  simp only [hloc.gradient_eq, add_mul, add_smul]
  abel

end AttractionRepulsion
