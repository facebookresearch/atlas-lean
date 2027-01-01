/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Origin normalization of the entire free radial solution

For an integer `ℓ ≥ 0`, the first-kind solution `F_ℓ(z, r) = k^(-ℓ) r j_ℓ(k r)` (`k² = z`) of the
free reduced radial equation `-u'' + ℓ(ℓ + 1) u / r² = z u`, extended to an entire function of
the energy `z`, behaves like `2^ℓ ℓ! / (2ℓ + 1)! · r^(ℓ + 1)` as `r ↓ 0`, is square integrable
near zero, and for `ℓ = 0` satisfies the origin condition `F₀ - r ∂_r F₀ → 0`.

The solution `F_ℓ` is the one of
`MathlibExt.Analysis.SpecialFunctions.FreeRadialSolutionPair.free_radial_entire_solution_pair`;
there it is given by its two characterizing properties, which are the hypotheses here.

## References

* [G. Teschl, *Mathematical Methods in Quantum Mechanics* (§10.4)][teschl2014mathematical]
-/

@[expose] public section

namespace WantedExt.Analysis.FreeRadialOriginNormalizationWanted

open Asymptotics Filter MeasureTheory Set Topology

/-- **Origin normalization of the entire free radial solution.** Fix an integer $\ell\ge0$.
For $w\ne0$ write $D_w=w^{-1}\frac{d}{dw}$ and let $j_\ell(w)=(-w)^\ell D_w^\ell\frac{\sin w}{w}$
be the spherical Bessel function of the entire solution pair. Let $F_\ell(z,r)$ be the
first-kind solution of that pair: for each $r>0$ it is complex differentiable in $z$ on all of
$\mathbb C$, and $F_\ell(z,r)=k^{-\ell}rj_\ell(kr)$ for every $z\ne0$, every $k$ with $k^2=z$ and
every $r>0$ (so its value at $z=0$ is the entire extension). Then for every fixed
$z\in\mathbb C$:

* as $r\downarrow0$,
  $$F_\ell(z,r)=\frac{2^\ell\ell!}{(2\ell+1)!}\,r^{\ell+1}\bigl(1+O(r^2)\bigr);$$
* $r\mapsto F_\ell(z,r)$ is square integrable near zero for the reduced radial measure $dr$:
  it lies in $L^2$ of Lebesgue measure on $(0,\varepsilon]$ for some $\varepsilon>0$;
* for $\ell=0$ it satisfies the origin condition
  $\lim_{r\downarrow0}\bigl(F_0(z,r)-r\,\partial_rF_0(z,r)\bigr)=0$.

Here $O(r^2)$ is a function bounded by a constant times $r^2$ for small $r>0$, and $\partial_r$
is the derivative in the real variable $r$.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS Graduate Studies
in Mathematics 157, 2014), §10.4, first line of (10.57) and the endpoint assertion following
it, p. 267; the reduced spatial measure and origin condition are (10.49)–(10.51),
p. 266][teschl2014mathematical]. -/
theorem_wanted origin_normalization (ℓ : ℕ) (F : ℂ → ℝ → ℂ) :
    let D : (ℂ → ℂ) → ℂ → ℂ := fun f w => w⁻¹ * deriv f w
    let j : ℂ → ℂ := fun w => (-w) ^ ℓ * D^[ℓ] (fun w => Complex.sin w / w) w
    let c : ℂ := 2 ^ ℓ * (ℓ.factorial : ℂ) / ((2 * ℓ + 1).factorial : ℂ)
    ∀ (_hentire : ∀ r : ℝ, 0 < r → Differentiable ℂ (fun z => F z r))
      (_hF : ∀ z : ℂ, z ≠ 0 → ∀ k : ℂ, k ^ 2 = z → ∀ r : ℝ, 0 < r →
        F z r = k ^ (-(ℓ : ℤ)) * r * j (k * r)),
    ∀ z : ℂ,
      (∃ g : ℝ → ℂ, g =O[𝓝[>] (0 : ℝ)] (fun r : ℝ => r ^ 2) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ), F z r = c * (r : ℂ) ^ (ℓ + 1) * (1 + g r)) ∧
      (∃ ε : ℝ, 0 < ε ∧ MemLp (fun r : ℝ => F z r) 2 (volume.restrict (Ioc 0 ε))) ∧
      (ℓ = 0 → Tendsto (fun r : ℝ => F z r - (r : ℂ) * deriv (fun s : ℝ => F z s) r)
        (𝓝[>] (0 : ℝ)) (𝓝 0))

end WantedExt.Analysis.FreeRadialOriginNormalizationWanted
