/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Unbounded derivatives on bounded intervals

A derivative bound controls the oscillation by the diameter of the interval. If a continuous
function is unbounded on a bounded open interval, no compact subset of the interior can account
for this: the function is unbounded arbitrarily near at least one endpoint.
-/

public section

open Set Metric Bornology

namespace Real

/-- **Bounded intervals are characterized by the bounded derivative implication.**
A real interval $S$ is bounded if and only if the following holds for every pair of real
functions $f,g$: if $f$ has derivative $g(x)$ at every $x\in S$ relative to $S$, and $g(S)$
is bounded, then $f(S)$ is bounded.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.10 and its remark, p. 169, pose as an exercise that an unbounded differentiable
function on a bounded open interval has an unbounded derivative, and remark that the boundedness
of the interval is important; this characterization for all intervals using relative derivatives
is derived here. -/
theorem isBounded_iff_bounded_images_of_bounded_derivatives {s : Set ℝ} (hs : s.OrdConnected) :
    IsBounded s ↔ ∀ f g : ℝ → ℝ, (∀ x ∈ s, HasDerivWithinAt f (g x) s x) →
      IsBounded (g '' s) → IsBounded (f '' s) := by
  constructor
  · intro hb f g hd hg
    obtain ⟨K, hK⟩ := hg.exists_norm_le
    let M := max K 0
    have bound (z : ℝ) (hz : z ∈ s) : ‖g z‖ ≤ M :=
      (hK _ (mem_image_of_mem g hz)).trans (le_max_left _ _)
    refine isBounded_image_iff.mpr ⟨M * diam s, fun x hx y hy => ?_⟩
    have h := (hs.convex (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd bound hy hx
    calc
      dist (f x) (f y) ≤ M * dist x y := by simpa only [dist_eq_norm] using h
      _ ≤ M * diam s := mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hx hy) (le_max_right _ _)
  · intro h
    have h1 : IsBounded ((fun _ : ℝ => (1 : ℝ)) '' s) :=
      (isBounded_singleton (x := (1 : ℝ))).subset (by rintro _ ⟨x, _, rfl⟩; rfl)
    simpa only [image_id] using h id (fun _ => 1) (fun x _ => hasDerivWithinAt_id x s) h1

/-- **An unbounded differentiable function on a bounded open interval has unbounded derivative.**
If a real function $f$ is differentiable on $(a,b)$ and its image there is unbounded, the image
of $(a,b)$ under $f'$ is unbounded as well.

Source: The problem is posed as an exercise in Jiří Lebl, [*Basic Analysis
I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2, Exercise 4.2.10, p. 169. -/
theorem not_isBounded_deriv_image_Ioo {a b : ℝ} {f : ℝ → ℝ} (hd : DifferentiableOn ℝ f (Ioo a b))
    (hu : ¬ IsBounded (f '' Ioo a b)) : ¬ IsBounded (deriv f '' Ioo a b) := by
  intro hb
  exact hu ((isBounded_iff_bounded_images_of_bounded_derivatives
    (s := Ioo a b) inferInstance).mp (isBounded_Ioo a b) f (deriv f)
    (fun x hx => (hd.differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.hasDerivWithinAt) hb)

private theorem unbounded_near_endpoint {a b : ℝ} {f : ℝ → ℝ} (hc : ContinuousOn f (Ioo a b))
    (hu : ¬ IsBounded (f '' Ioo a b)) :
    (∀ c ∈ Ioo a b, ¬ IsBounded (f '' Ioo a c)) ∨
      (∀ c ∈ Ioo a b, ¬ IsBounded (f '' Ioo c b)) := by
  classical
  by_contra! h
  obtain ⟨⟨l, hl, hL⟩, ⟨r, hr, hR⟩⟩ := h
  have hmid := isCompact_Icc.image_of_continuousOn (hc.mono (Icc_subset_Ioo hl.1 hr.2))
  apply hu ((hL.union (hmid.isBounded.union hR)).subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  rcases lt_or_ge x l with hxl | hlx
  · exact Or.inl (mem_image_of_mem f ⟨hx.1, hxl⟩)
  rcases le_or_gt x r with hxr | hrx
  · exact Or.inr (Or.inl (mem_image_of_mem f ⟨hlx, hxr⟩))
  · exact Or.inr (Or.inr (mem_image_of_mem f ⟨hrx, hx.2⟩))

/-- **Unbounded function and derivative values occur near a common endpoint.**
If $f$ is differentiable and unbounded on $(a,b)$, one endpoint has the following property:
both $f$ and $f'$ are unbounded on every open subinterval extending from that endpoint to an
interior point. The endpoint is the same for all such subintervals.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.2,
Exercise 4.2.10 (posed as an exercise), p. 169, asks for unboundedness of the derivative on the
whole interval; localization at a common endpoint is derived here. -/
theorem unbounded_function_and_deriv_near_same_endpoint {a b : ℝ} {f : ℝ → ℝ}
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hu : ¬ IsBounded (f '' Ioo a b)) :
    (∀ c ∈ Ioo a b, ¬ IsBounded (f '' Ioo a c) ∧ ¬ IsBounded (deriv f '' Ioo a c)) ∨
    (∀ c ∈ Ioo a b, ¬ IsBounded (f '' Ioo c b) ∧ ¬ IsBounded (deriv f '' Ioo c b)) := by
  rcases unbounded_near_endpoint hd.continuousOn hu with hl | hr
  · exact Or.inl fun c hc => ⟨hl c hc,
      not_isBounded_deriv_image_Ioo (hd.mono (Ioo_subset_Ioo le_rfl hc.2.le)) (hl c hc)⟩
  · exact Or.inr fun c hc => ⟨hr c hc,
      not_isBounded_deriv_image_Ioo (hd.mono (Ioo_subset_Ioo hc.1.le le_rfl)) (hr c hc)⟩

end Real
