/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Linear time reversal of autonomous ODEs

A linear reversor exchanges the stable and unstable sets defined by half-line solutions.
-/

public section

namespace MathlibExt.Analysis.ODE

open Filter Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}

private lemma reverse_curve {γ : ℝ → E} {s : Set ℝ} (R : E ≃L[ℝ] E)
    (hR : ∀ x, R (f x) = -f (R x)) (hγ : IsIntegralCurveOn γ (fun _ => f) s) :
    IsIntegralCurveOn (fun t => R (γ (-t))) (fun _ => f) {t | -t ∈ s} := by
  intro t ht
  have h := hγ.comp_mul (-1) t (by simpa using ht)
  simpa [Function.comp_def, hR] using R.hasFDerivAt.comp_hasDerivWithinAt t h

/-- **Stable and unstable sets under time reversal.** Let $E$ be a real normed space and
$f:E\to E$ a vector field. If a continuous linear automorphism $R$ with continuous inverse
satisfies $R f(x)=-f(Rx)$ for every $x$, then for every equilibrium $p$, $Rp$ is an equilibrium
and $W^u(Rp)=R(W^s(p))$. Here $W^s(p)$ consists of initial values at time zero of solutions
of $x'=f(x)$ on $[0,\infty)$ tending to $p$ at positive infinity. For $W^u$ use $(-\infty,0]$
and negative infinity instead. No uniqueness or global flow is assumed.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§2, Theorem 2.5) (not read; unverified)][church2026spatial]. -/
theorem equilibrium_and_unstableSet_eq_image (R : E ≃L[ℝ] E) (hR : ∀ x, R (f x) = -f (R x))
    {p : E} (hp : f p = 0) :
    f (R p) = 0 ∧
      {z | ∃ γ : ℝ → E, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => f) (Iic 0) ∧
        Tendsto γ atBot (𝓝 (R p))} =
      R '' {z | ∃ γ : ℝ → E, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧
        Tendsto γ atTop (𝓝 p)} := by
  refine ⟨by simpa [hp] using (hR p).symm, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨γ, rfl, hγ, hlim⟩
    have hinv : ∀ x, R.symm (f x) = -f (R.symm x) := by
      intro x
      apply R.injective
      simp [hR]
    refine ⟨R.symm (γ 0), ⟨fun t => R.symm (γ (-t)), by simp, ?_, ?_⟩, by simp⟩
    · exact (reverse_curve R.symm hinv hγ).mono fun t ht => neg_nonpos.mpr ht
    · simpa [Function.comp_def] using
        (R.symm.continuous.tendsto (R p)).comp (hlim.comp tendsto_neg_atTop_atBot)
  · rintro _ ⟨_, ⟨γ, rfl, hγ, hlim⟩, rfl⟩
    refine ⟨fun t => R (γ (-t)), by simp, ?_, ?_⟩
    · exact (reverse_curve R hR hγ).mono fun t ht => neg_nonneg.mpr ht
    · exact (R.continuous.tendsto p).comp (hlim.comp tendsto_neg_atBot_atTop)

end MathlibExt.Analysis.ODE
