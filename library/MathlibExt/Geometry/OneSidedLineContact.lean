/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.HopfUmlaufsatz
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# A supporting line at a regular point of a plane curve

The height of the curve in a normal direction has a local extremum at contact.
Its derivative vanishes, so the velocity spans the direction of the supporting line.
-/

open MathlibExt.Geometry.HopfUmlaufsatzWanted.Geometry.HopfUmlaufsatz
open Set Filter
open scoped ContDiff EuclideanSpace RealInnerProductSpace Topology

namespace PlaneCurve

/-- **A line at one-sided contact is tangent.** Let `γ` be smooth on `(-a, a)` with
nonzero velocity at zero. Fix a nonzero normal `n` to a line through `γ 0`. If all points
`γ t` with `|t| < ε`, where `0 < ε < a`, lie in one closed half-plane bounded by the line,
then the line consists exactly of `γ 0 + c • velocity γ 0` for all real `c`. In particular,
any two such lines coincide.

Source: [A. Petrunin and S. Zamora Barrera, *What is differential geometry? Curves and
surfaces* (§7B, Definition–Observation 7.1 and the preceding crossing argument, p. 65,
third printing)][petrunin2025curves]. This is the line case of local support. Regularity is
only needed at contact here. -/
public theorem supporting_line_eq_tangent {γ : ℝ → Plane} {a ε : ℝ} {n : Plane}
    (hε : 0 < ε) (hεa : ε < a) (hγ : ContDiffOn ℝ ∞ γ (Ioo (-a) a))
    (hv : velocity γ 0 ≠ 0) (hn : n ≠ 0)
    (hside : (∀ t : ℝ, |t| < ε → ⟪n, γ 0⟫ ≤ ⟪n, γ t⟫) ∨
      (∀ t : ℝ, |t| < ε → ⟪n, γ t⟫ ≤ ⟪n, γ 0⟫)) :
    {x : Plane | ⟪n, x⟫ = ⟪n, γ 0⟫} = Set.range (fun c : ℝ => γ 0 + c • velocity γ 0) := by
  have ha : 0 < a := hε.trans hεa
  have h₀ : (0 : ℝ) ∈ Ioo (-a) a := ⟨neg_lt_zero.mpr ha, ha⟩
  have hd : HasDerivAt γ (velocity γ 0) 0 :=
    ((hγ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds h₀)).hasDerivAt
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, |t| < ε :=
    Filter.mem_of_superset (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) fun _ ht => abs_lt.mpr ht
  have he : IsLocalExtr (fun t => ⟪n, γ t⟫) 0 := by
    rcases hside with h | h
    · exact Or.inl (hnear.mono h)
    · exact Or.inr (hnear.mono h)
  have hperp : ⟪n, velocity γ 0⟫ = 0 :=
    he.hasDerivAt_eq_zero ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt 0 hd)
  ext x
  change ⟪n, x⟫ = ⟪n, γ 0⟫ ↔ ∃ c : ℝ, γ 0 + c • velocity γ 0 = x
  constructor
  · intro hx
    have heq : ⟪n, x - γ 0⟫ = 0 := by rw [inner_sub_right, hx, sub_self]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero (𝕜 := ℝ) hn hv heq hperp)
    exact ⟨c, by rw [hc, add_comm, sub_add_cancel]⟩
  · rintro ⟨c, rfl⟩
    rw [inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]

end PlaneCurve
