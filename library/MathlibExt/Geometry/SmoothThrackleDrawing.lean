/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SmoothPlaneDrawing

/-! # The one-meeting rule for smooth thrackle drawings -/

@[expose] public section

open Set

namespace MathlibExt.Geometry.SmoothPlaneDrawing

variable {V : Type*} {G : SimpleGraph V}

/-- **The one-meeting rule for thrackle drawings.** A smooth plane drawing of a finite
simple graph is a thrackle if every two distinct edges meet at exactly one point and their
tangent lines there have distinct directions. The comparison uses the full traces, so a
common endpoint counts as the meeting point. Both parameters lie in $[0, 1]$; the tangent at
an endpoint uses the derivative within that interval. This is an exact-one rule, not an
odd-crossing rule or a bound on the number of edges.

Sources: The Open Problems Project, Problem 30, "Thrackles", https://topp.openproblem.net/p30,
for the smooth-arc and distinct-tangent convention; R. Fulek and J. Pach, *Thrackles: An
Improved Upper Bound*, GD 2017, abstract and §1, p. 160,
https://doi.org/10.1007/978-3-319-73915-1_14, for the one-meeting rule in the
topological-graph setting. -/
def IsThrackle (D : SmoothPlaneDrawing G) : Prop :=
  Finite V ∧ ∀ ⦃e f : G.edgeSet⦄, e ≠ f →
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      D.curve e t = D.curve f s ∧
      D.trace e ∩ D.trace f = {D.curve e t} ∧
      D.tangentDirection e t ≠ D.tangentDirection f s

variable {D : SmoothPlaneDrawing G} {e f : G.edgeSet}

/-- **Uniqueness of a thrackle meeting point.** Any two points on both of two distinct
edge traces of a smooth thrackle are equal.

Source: derived here from the singleton intersection in the one-meeting rule. -/
theorem IsThrackle.eq_of_mem_inter (h : D.IsThrackle) (hef : e ≠ f)
    {p q : ℝ × ℝ} (hp : p ∈ D.trace e ∩ D.trace f) (hq : q ∈ D.trace e ∩ D.trace f) :
    p = q := by
  obtain ⟨t, _, s, _, _, htrace, _⟩ := h.2 hef
  rw [htrace, mem_singleton_iff] at hp hq
  exact hp.trans hq.symm

/-- **Different tangent directions at a thrackle meeting.** At any parameters in $[0, 1]$
that give a common point of two distinct edges of a smooth thrackle, the line directions
are different. This includes common endpoints.

Source: derived here from the one-meeting rule and injectivity of both parametrizations. -/
theorem IsThrackle.tangentDirection_ne_of_meeting (h : D.IsThrackle) (hef : e ≠ f)
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) (hmeet : D.curve e t = D.curve f s) :
    D.tangentDirection e t ≠ D.tangentDirection f s := by
  obtain ⟨u, hu, v, hv, huv, htrace, htan⟩ := h.2 hef
  have hp : D.curve e t ∈ D.trace e ∩ D.trace f :=
    ⟨⟨t, ht, rfl⟩, ⟨s, hs, hmeet.symm⟩⟩
  rw [htrace, mem_singleton_iff] at hp
  have htu : t = u := D.curve_injOn e ht hu hp
  have hsv : s = v := D.curve_injOn f hs hv (hmeet.symm.trans (hp.trans huv))
  simpa only [htu, hsv] using htan

end MathlibExt.Geometry.SmoothPlaneDrawing
