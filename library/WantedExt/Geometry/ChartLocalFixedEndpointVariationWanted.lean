/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# Fixed-endpoint variations in a surface chart

The target is a variation of a smooth path with prescribed velocity in the variation
parameter, for a tangent field supported inside one chart interval.
-/

namespace WantedExt.Geometry

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open SurfaceTangentPlaneWanted Set
open scoped ContDiff

/-- **Realizing a chart-supported tangent field by a variation.** Let `S` be a smooth embedded
surface without boundary in Euclidean three-space, so each point lies in a smooth regular
surface chart. Let `c` be a smooth path in `S` on `[a,b]`, with `a < b`. On an open interval
`J = (l,r)` contained in `(a,b)`, the path lies in the image of a smooth regular chart `ψ`
with open domain `Ω` and smooth inverse `φ`. Let `V` be a smooth field along `c`, tangent to
`S` at each `c(t)` in the sense of velocities of smooth curves in `S`. The closure of the
set of times in `[a,b]` where `V` is nonzero must be compact and contained in `J`.

For `t ∈ J` put `u(t) = φ(c(t))`. There is a unique vector `w(t)` with
`Dψ(u(t)) w(t) = V(t)`. For some `ε > 0` and all `|s| < ε`, the points `u(t) + s w(t)`
stay in `Ω` for `t ∈ J`. The family given there by `F(s,t) = ψ(u(t) + s w(t))` and
elsewhere on `[a,b]` by `F(s,t) = c(t)` is jointly smooth into `S`, fixes both endpoints,
and has value `c(t)` and derivative `V(t)` in `s` at zero for every `t ∈ [a,b]`.

Source: [J. W. Robbin and D. A. Salamon, *Introduction to Differential Geometry*, ETH Zürich
lecture notes, 12 January 2011 version (§2.2.3, Exercise 2.16 and its coordinate hint, p. 91,
restricted to fields compactly supported in one chart)][robbinSalamon2011geometry]
(not read; unverified). -/
public theorem_wanted chartLocalFixedEndpointVariation {S : Set Space}
    (_hS : ∀ p ∈ S, ∃ (σ : ℝ × ℝ → Space) (D : Set (ℝ × ℝ)), IsSurfaceChart S σ D ∧ p ∈ σ '' D)
    {a b l r : ℝ} (_hab : a < b) (_hJ : Ioo l r ⊆ Ioo a b)
    {c V : ℝ → Space} (_hc : ContDiffOn ℝ ∞ c (Icc a b)) (_hcS : MapsTo c (Icc a b) S)
    {ψ : ℝ × ℝ → Space} {Ω : Set (ℝ × ℝ)} (_hψ : IsSurfaceChart S ψ Ω)
    {φ : Space → ℝ × ℝ} (_hinv : LeftInvOn φ ψ Ω) (_hφ : ContDiffOn ℝ ∞ φ (ψ '' Ω))
    (_hcJ : MapsTo c (Ioo l r) (ψ '' Ω)) (_hV : ContDiffOn ℝ ∞ V (Icc a b))
    (_htan : ∀ t ∈ Icc a b, V t ∈ tangentVectors S (c t))
    (_hsupp : IsCompact (closure {t ∈ Icc a b | V t ≠ 0}) ∧
      closure {t ∈ Icc a b | V t ≠ 0} ⊆ Ioo l r) :
    let u := φ ∘ c
    ∃ w : ℝ → ℝ × ℝ,
      (∀ t ∈ Ioo l r, ∀ v, fderiv ℝ ψ (u t) v = V t ↔ v = w t) ∧
      ∃ ε > (0 : ℝ), ∃ F : ℝ × ℝ → Space,
        ContDiffOn ℝ ∞ F (Ioo (-ε) ε ×ˢ Icc a b) ∧
        MapsTo F (Ioo (-ε) ε ×ˢ Icc a b) S ∧
        (∀ s ∈ Ioo (-ε) ε,
          (∀ t ∈ Ioo l r, u t + s • w t ∈ Ω ∧ F (s, t) = ψ (u t + s • w t)) ∧
          (∀ t ∈ Icc a b \ Ioo l r, F (s, t) = c t) ∧
          F (s, a) = c a ∧ F (s, b) = c b) ∧
        ∀ t ∈ Icc a b, F (0, t) = c t ∧ HasDerivAt (fun s => F (s, t)) (V t) 0

end WantedExt.Geometry
