/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Wanted: local existence for the free boundary problem of branching Brownian motion with selection

In the Brunet–Derrida selection model, `N` Brownian particles on the line branch independently at
rate `1` and the leftmost particle is removed at each branching, so the population size stays `N`.
As `N → ∞` the empirical density converges, and a classical solution of the free boundary problem
below is that limit density. This file states Lee's local-in-time existence result for that
problem, together with the Neumann value at the boundary, the boundary's velocity law and the
equivalent Stefan-type problem for `v = e^{-t}ρ_x`.

## References

* Jimyeong Lee, "Free boundary problems and biological systems with selection rules",
  *Archiv der Mathematik* 114 (2020), 85–95,
  [doi:10.1007/s00013-019-01362-1](https://doi.org/10.1007/s00013-019-01362-1); read in the
  preprint "A free boundary problem in biological selection models",
  [arXiv:1707.01232](https://doi.org/10.48550/arXiv.1707.01232), the only version, whose
  numbering the locators below follow.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.PopulationGenetics.NBBMFreeBoundaryWanted

open MeasureTheory Set

/-- The initial data the problem fixes: `ρ₀` is twice continuously differentiable with compact
support in `[b, ∞)`, vanishes at `b`, has derivative `2` there, and has integral `1`. The support
condition is read as `ρ₀` vanishing off a compact subset of `[b, ∞)`, as a function of
`[b, ∞)`.

Source: Lee, Section 1, the hypotheses on `ρ₀` fixing the free boundary problem (*). -/
structure IsInitialDatum (b : ℝ) (ρ₀ : ℝ → ℝ) (ρ₀' : ℝ → ℝ) : Prop where
  /-- `ρ₀'` is the derivative of `ρ₀` at every point of `[b, ∞)`, from within that set. -/
  hasDerivWithinAt : ∀ x ∈ Ici b, HasDerivWithinAt ρ₀ (ρ₀' x) (Ici b) x
  /-- `ρ₀` is twice continuously differentiable on `[b, ∞)`. -/
  contDiffOn : ContDiffOn ℝ 2 ρ₀ (Ici b)
  /-- `ρ₀` vanishes outside a compact subset of `[b, ∞)`. -/
  compactSupport : ∃ R, b < R ∧ ∀ x, R ≤ x → ρ₀ x = 0
  /-- `ρ₀` vanishes at the initial boundary point. -/
  boundary : ρ₀ b = 0
  /-- `ρ₀` has slope `2` at the initial boundary point. -/
  slope : ρ₀' b = 2
  /-- `ρ₀` has total mass `1`. -/
  mass : ∫ x in Ioi b, ρ₀ x = 1

/-- The open region `{(x, t) : L t < x, 0 < t < T}` above the moving boundary.

Source: Lee, Section 2, the domain `D_{L,T}` of the definition of a classical solution. -/
def region (L : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | L p.2 < p.1 ∧ 0 < p.2 ∧ p.2 < T}

/-- `ρt`, `ρx` and `ρxx` are the time derivative, the space derivative and the second space
derivative of `ρ` on the region, all continuous there: this is `ρ ∈ C^{2,1}(D_{L,T})`.

Source: Lee, Section 2, the regularity `C^{2,1}(D_{L,T})` of the definition of a classical
solution. -/
structure IsSmoothOnRegion (L : ℝ → ℝ) (T : ℝ) (ρ ρt ρx ρxx : ℝ → ℝ → ℝ) : Prop where
  /-- The time derivative. -/
  time : ∀ p ∈ region L T, HasDerivAt (fun s => ρ p.1 s) (ρt p.1 p.2) p.2
  /-- The space derivative. -/
  space : ∀ p ∈ region L T, HasDerivAt (fun y => ρ y p.2) (ρx p.1 p.2) p.1
  /-- The second space derivative. -/
  space2 : ∀ p ∈ region L T, HasDerivAt (fun y => ρx y p.2) (ρxx p.1 p.2) p.1
  /-- All three are continuous on the region. -/
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => (ρ p.1 p.2, ρt p.1 p.2, ρx p.1 p.2, ρxx p.1 p.2))
    (region L T)

/-- A **classical solution of the free boundary problem** on `[0, T]`: a curve `L` of class `C¹`
with `L 0 = b`, and a density `ρ` continuous on the closure of the region and `C^{2,1}` inside it,
satisfying the heat equation with unit growth above the boundary, the Dirichlet condition
`ρ(L t, t) = 0`, the initial condition `ρ(·, 0) = ρ₀` on `[b, ∞)`, and the unit-mass constraint
`∫_{L t}^∞ ρ(x, t) dx = 1` for `t > 0`.

Source: Lee, Section 2, the definition of a classical solution of (*), with (*) of Section 1. -/
structure IsClassicalSolution (b T : ℝ) (ρ₀ : ℝ → ℝ) (L : ℝ → ℝ) (L' : ℝ → ℝ)
    (ρ ρt ρx ρxx : ℝ → ℝ → ℝ) : Prop where
  /-- The time horizon is positive. -/
  pos : 0 < T
  /-- The boundary starts at `b`. -/
  initial : L 0 = b
  /-- `L'` is the derivative of `L` on `[0, T]`, and it is continuous there: `L ∈ C¹([0, T])`. -/
  curve : (∀ t ∈ Icc 0 T, HasDerivWithinAt L (L' t) (Icc 0 T) t) ∧ ContinuousOn L' (Icc 0 T)
  /-- `ρ` is continuous on the closure of the region. -/
  continuousOn : ContinuousOn (fun p : ℝ × ℝ => ρ p.1 p.2) (closure (region L T))
  /-- `ρ` is `C^{2,1}` inside the region, with the stated derivatives. -/
  smooth : IsSmoothOnRegion L T ρ ρt ρx ρxx
  /-- The equation `ρ_t = ρ_xx / 2 + ρ` holds above the boundary. -/
  pde : ∀ p ∈ region L T, ρt p.1 p.2 = ρxx p.1 p.2 / 2 + ρ p.1 p.2
  /-- The density vanishes on the boundary. -/
  dirichlet : ∀ t ∈ Icc 0 T, ρ (L t) t = 0
  /-- The initial condition. -/
  initialDatum : ∀ x ∈ Ici b, ρ x 0 = ρ₀ x
  /-- The mass above the boundary stays `1`. -/
  mass : ∀ t ∈ Ioc 0 T, ∫ x in Ioi (L t), ρ x t = 1

/-- A **classical solution of the equivalent Stefan-type problem** on `[0, T]` for
`v = e^{-t}ρ_x`: the heat equation above the boundary, the Dirichlet datum `2e^{-t}` on it, the
initial datum `h`, and the velocity law `L̇ t = -e^{t} v_x(L t, t)/4`.

Source: Lee, Section 2, the free boundary problem (**) and Theorem 2. -/
structure IsStefanSolution (b T : ℝ) (h : ℝ → ℝ) (L : ℝ → ℝ) (L' : ℝ → ℝ)
    (v vt vx vxx : ℝ → ℝ → ℝ) : Prop where
  /-- The time horizon is positive. -/
  pos : 0 < T
  /-- The boundary starts at `b`. -/
  initial : L 0 = b
  /-- `L'` is the derivative of `L` on `[0, T]`, and it is continuous there. -/
  curve : (∀ t ∈ Icc 0 T, HasDerivWithinAt L (L' t) (Icc 0 T) t) ∧ ContinuousOn L' (Icc 0 T)
  /-- `v` is `C^{2,1}` inside the region, with the stated derivatives. -/
  smooth : IsSmoothOnRegion L T v vt vx vxx
  /-- The heat equation above the boundary. -/
  heat : ∀ p ∈ region L T, vt p.1 p.2 = vxx p.1 p.2 / 2
  /-- The Dirichlet datum on the boundary, as the limit from inside. -/
  dirichlet : ∀ t ∈ Ioo 0 T,
    Filter.Tendsto (fun y => v y t) (nhdsWithin (L t) (Ioi (L t))) (nhds (2 * Real.exp (-t)))
  /-- The initial datum, as the limit from inside the region: `v` tends to `h x` at every
  `x > b` as `(y, s)` approaches `(x, 0)` from inside. Continuity on the whole closure is not
  asked for, since at the corner `(b, 0)` it would force `h b = 2`, which the source does not
  assume. -/
  initialDatum : ∀ x ∈ Ioi b, Filter.Tendsto (fun p : ℝ × ℝ => v p.1 p.2)
    (nhdsWithin (x, 0) (region L T)) (nhds (h x))
  /-- `v` takes the initial datum on `[b, ∞)` at time `0`. -/
  initialValue : ∀ x ∈ Ici b, v x 0 = h x
  /-- The velocity law, with the boundary space derivative taken as the limit from inside. -/
  velocity : ∀ t ∈ Ioo 0 T, ∃ c : ℝ,
    Filter.Tendsto (fun y => vx y t) (nhdsWithin (L t) (Ioi (L t))) (nhds c) ∧
      L' t = -(Real.exp t * c) / 4

/-- **Local existence for the free boundary problem of branching Brownian motion with selection.**
Fix `b > 0` and initial data `ρ₀` with derivative `ρ₀'` as above: twice continuously
differentiable with compact support in `[b, ∞)`, with `ρ₀(b) = 0`, `ρ₀'(b) = 2` and
`∫_b^∞ ρ₀ = 1`. Then:

* there are `T > 0`, a curve `L` and a density `ρ` forming a classical solution of the free
  boundary problem on `[0, T]`: `ρ_t = ρ_xx/2 + ρ` above the boundary, `ρ(L t, t) = 0`,
  `ρ(·, 0) = ρ₀` and `∫_{L t}^∞ ρ(x, t) dx = 1`;
* for this solution the space derivative `ρ_x(x, t)` has a limit as `x ↓ L t`, that limit is `2`
  and wherever the second space derivative has a limit `c` as `x ↓ L t`
  the boundary moves with speed `L̇ t = -c/4`;
* the equivalent Stefan-type problem has a classical solution on some `T > 0`, for every initial
  datum `h` that is continuously differentiable with compact support in `[b, ∞)` and satisfies
  `h b = 2`: the heat equation `v_t = v_xx/2` above the boundary, the Dirichlet datum
  `v(L t, t) = 2e^{-t}`, the initial datum `h`, and the velocity law
  `L̇ t = -e^{t}v_x(L t, t)/4`.

The boundary values of `ρ_x` and `ρ_xx`, which the source writes `ρ_x(L_t, t)` and
`ρ_{xx}(L_t, t)`, are the limits from inside the region, as the source's proof obtains them. The
source states them for every `t ∈ [0, T]`; they are stated here for `0 < t < T`, the times at
which the region determines the solution's derivatives, the endpoints then following from the
continuity a classical solution has. For the same reason the Stefan-type problem's initial datum
is a limit from inside the region besides being the value of `v` at time `0`: on the open region
alone the values at `t = 0` would be free. Continuity of `v` on the whole closure is not asked
for, since at the corner `(b, 0)` it would force `h b = 2`, which the source does not assume of
`h`; for `ρ` it is asked for, as the source's definition does, and the corner values agree there
because `ρ₀ b = 0`. The source's region for the Stefan-type problem includes `t = T`, so this
statement is weaker at that one time.

The condition `h b = 2` is the corner compatibility between the initial datum `h` and the
boundary datum `2e^{-t}`, which meet at `(b, 0)`. The source prints Theorem 2 for every
`h` in `C¹_c([b, ∞))`, without that condition; the condition is added here because without it
the theorem is not true in the stated class. Near an incompatible corner the solution of the
heat equation behaves like the error-function profile with the jump `h b - 2`, whose flux at the
boundary grows like `t^{-1/2}` as `t ↓ 0`, so by the velocity law `L̇ t` would be unbounded and
no `L` of class `C¹([0, T])` could exist. The source's own use of Theorem 2 takes `h = ρ₀'`, for
which `h b = ρ₀'(b) = 2` by the hypotheses on `ρ₀`, so the condition costs it nothing.

The source derives the second and third parts in this order: it proves the Stefan-type problem
first and the free boundary problem from it, taking `h` to be `ρ₀'`. Uniqueness is not stated
here: the source attributes it to the particle-system limit of De Masi, Ferrari, Presutti and
Soprano-Loto, and does not prove it.

Source: Jimyeong Lee, "Free boundary problems and biological systems with selection rules",
*Archiv der Mathematik* 114 (2020), 85–95,
[doi:10.1007/s00013-019-01362-1](https://doi.org/10.1007/s00013-019-01362-1); read in the preprint
"A free boundary problem in biological selection models",
[arXiv:1707.01232](https://doi.org/10.48550/arXiv.1707.01232), whose numbering these locators
follow: the problems (*) and (**) and the definition of a classical solution in Sections 1 and 2,
Theorem 1 (local existence for (*)) and Theorem 2 (local existence for (**)) in Section 2, with
the paragraph after Theorem 1 for the boundary slope `2` and the velocity law. -/
public theorem_wanted exists_classicalSolution_nbbm_freeBoundary
    (b : ℝ) (hb : 0 < b) (ρ₀ ρ₀' : ℝ → ℝ) (hρ₀ : IsInitialDatum b ρ₀ ρ₀') :
    (∃ (T : ℝ) (L L' : ℝ → ℝ) (ρ ρt ρx ρxx : ℝ → ℝ → ℝ),
      IsClassicalSolution b T ρ₀ L L' ρ ρt ρx ρxx ∧
      (∀ t ∈ Ioo 0 T,
        Filter.Tendsto (fun y => ρx y t) (nhdsWithin (L t) (Ioi (L t))) (nhds 2)) ∧
      (∀ t ∈ Ioo 0 T, ∀ c : ℝ,
        Filter.Tendsto (fun y => ρxx y t) (nhdsWithin (L t) (Ioi (L t))) (nhds c) →
          L' t = -c / 4)) ∧
    ∀ h : ℝ → ℝ, ContDiffOn ℝ 1 h (Ici b) → (∃ R, b < R ∧ ∀ x, R ≤ x → h x = 0) → h b = 2 →
      ∃ (T : ℝ) (L L' : ℝ → ℝ) (v vt vx vxx : ℝ → ℝ → ℝ),
        IsStefanSolution b T h L L' v vt vx vxx

end WantedExt.Biology.PopulationGenetics.NBBMFreeBoundaryWanted
