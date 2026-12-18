/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Derivatives of inverse maps between real intervals

All derivatives are taken within the respective intervals. No differentiability or continuity
assumption on a total representative outside its interval is needed.
-/

public section

open Set Filter Topology

namespace Real

variable {I J : Set ℝ} [I.OrdConnected] [J.OrdConnected] {f g : ℝ → ℝ}

omit [I.OrdConnected] [J.OrdConnected] in
private theorem inverse_strict (hm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hg : MapsTo g J I) (hi : RightInvOn g f J) : StrictMonoOn g J ∨ StrictAntiOn g J := by
  rcases hm with h | h
  · exact Or.inl fun x hx y hy hxy => (h.lt_iff_lt (hg hx) (hg hy)).mp (by simpa [hi hx, hi hy])
  · exact Or.inr fun x hx y hy hxy => (h.lt_iff_gt (hg hx) (hg hy)).mp (by simpa [hi hx, hi hy])

private theorem continuousOn_interval_order_bij (hm : StrictMonoOn f I ∨ StrictAntiOn f I)
    (hf : MapsTo f I J) (hs : SurjOn f I J) : ContinuousOn f I := by
  let F := hf.restrict f I J
  have hs' : Function.Surjective F := by
    intro y
    obtain ⟨x, hx, he⟩ := hs y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun x : I => (F x : ℝ))
  apply Continuous.subtype_val
  rcases hm with hm | hm
  · have hF : StrictMono F := fun x y h => hm x.2 y.2 h
    exact (hF.orderIsoOfSurjective F hs').continuous
  · have hF : StrictAnti F := fun x y h => hm x.2 y.2 h
    have hsurj := OrderDual.toDual.surjective.comp hs'
    exact continuous_ofDual.comp (hF.dual_right.orderIsoOfSurjective _ hsurj).continuous

/-- **Reciprocal derivative for a monotone bijection of intervals.**
Let $f:I\to J$ be a strictly increasing or strictly decreasing bijection between real intervals,
with inverse $g:J\to I$. If $f$ has nonzero derivative $d$ at $x\in I$ relative to $I$, then
$g$ has derivative $1/d$ at $f(x)$ relative to $J$. Derivatives here are limits of divided
differences within the indicated sets (so any proposed derivative works on a singleton).

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.4,
Lemma 4.4.1, p. 176, pointwise assertion; allowing singleton intervals is derived here. -/
theorem hasDerivWithinAt_inverse_interval {x d : ℝ} (hx : x ∈ I)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I) (hf : MapsTo f I J) (hg : MapsTo g J I)
    (hi : InvOn g f I J) (hd : HasDerivWithinAt f d I x) (h0 : d ≠ 0) :
    HasDerivWithinAt g d⁻¹ J (f x) := by
  have hgc := continuousOn_interval_order_bij (inverse_strict hm hg hi.2) hg (hi.1.surjOn hf)
  have ht := (hgc _ (hf hx)).tendsto_nhdsWithin hg
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 d h0)
  have he : HasFDerivWithinAt f (e : ℝ →L[ℝ] ℝ) I (g (f x)) := by rwa [hi.1 hx]
  have hfg : ∀ᶠ y in 𝓝[J] f x, f (g y) = y := by
    filter_upwards [self_mem_nhdsWithin] with y hy using hi.2 hy
  have hD := HasFDerivWithinAt.of_local_left_inverse (f' := e) ht he (hf hx) hfg
  simpa [e] using hD.hasDerivWithinAt

/-- **Continuous differentiability of a monotone interval inverse.**
Let $I$ be a nondegenerate real interval, $J$ a real interval, and $f:I\to J$ a strictly
monotone bijection with inverse $g:J\to I$. If $f$ is $C^1$ on $I$ and its relative derivative
never vanishes on $I$, then $g$ is $C^1$ on $J$, including its endpoints when they belong to $J$.

Source: Jiří Lebl, [*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.4,
Lemma 4.4.1, p. 176, continuous-differentiability assertion. -/
theorem contDiffOn_inverse_interval (hI : I.Nontrivial)
    (hm : StrictMonoOn f I ∨ StrictAntiOn f I) (hf : MapsTo f I J) (hg : MapsTo g J I)
    (hi : InvOn g f I J) (hd : ContDiffOn ℝ 1 f I) (h0 : ∀ x ∈ I, derivWithin f I x ≠ 0) :
    ContDiffOn ℝ 1 g J := by
  have hJ : J.Nontrivial := by
    obtain ⟨x, hx, y, hy, hne⟩ := hI
    exact ⟨f x, hf hx, f y, hf hy, hi.1.injOn.ne hx hy hne⟩
  have hconvI : Convex ℝ I := OrdConnected.convex inferInstance
  have hconvJ : Convex ℝ J := OrdConnected.convex inferInstance
  have huI := uniqueDiffOn_convex hconvI (hconvI.nontrivial_iff_nonempty_interior.mp hI)
  have huJ := uniqueDiffOn_convex hconvJ (hconvJ.nontrivial_iff_nonempty_interior.mp hJ)
  obtain ⟨hdiff, hcont⟩ := (contDiffOn_one_iff_derivWithin huI).mp hd
  have hgc := continuousOn_interval_order_bij (inverse_strict hm hg hi.2) hg (hi.1.surjOn hf)
  have hD (y) (hy : y ∈ J) : HasDerivWithinAt g (derivWithin f I (g y))⁻¹ J y := by
    simpa only [hi.2 hy] using hasDerivWithinAt_inverse_interval (hg hy) hm hf hg hi
      (hdiff _ (hg hy)).hasDerivWithinAt (h0 _ (hg hy))
  exact (contDiffOn_one_iff_derivWithin huJ).mpr ⟨fun y hy => (hD y hy).differentiableWithinAt,
    ((hcont.comp hgc hg).inv₀ fun y hy => h0 _ (hg hy)).congr fun y hy =>
      (hD y hy).derivWithin (huJ y hy)⟩

/-- **Differentiability when the interval inverse has a derivative.**
Let $I,J$ be real intervals, with $I$ nondegenerate, and let $f:I\to J$ be a monotone bijection
with inverse $g$. Suppose $g$ has relative derivative $d$ at $f(x)$ for $x\in I$. Then $f$ is
differentiable at $x$ relative to $I$ if and only if $d\ne 0$.

Source: posed as an exercise in Jiří Lebl,
[*Basic Analysis I*](https://www.jirka.org/ra/realanal.pdf), v6.3, §4.4, Exercise 4.4.8(a,b),
p. 179, for a monotone map of an interval onto an interval whose inverse is differentiable at the
image point. -/
theorem differentiableWithinAt_iff_inverse_deriv_ne_zero {x d : ℝ} (hx : x ∈ I) (hI : I.Nontrivial)
    (hm : MonotoneOn f I ∨ AntitoneOn f I) (hf : MapsTo f I J) (hg : MapsTo g J I)
    (hi : InvOn g f I J) (hd : HasDerivWithinAt g d J (f x)) :
    DifferentiableWithinAt ℝ f I x ↔ d ≠ 0 := by
  have hstrict : StrictMonoOn f I ∨ StrictAntiOn f I := by
    have hinj := hi.1.injOn
    rcases hm with hm | hm
    · exact Or.inl fun a ha b hb h => lt_of_le_of_ne (hm ha hb h.le) (hinj.ne ha hb h.ne)
    · exact Or.inr fun a ha b hb h => lt_of_le_of_ne (hm ha hb h.le) (hinj.ne hb ha h.ne')
  constructor
  · rintro hdf rfl
    have hconvI : Convex ℝ I := OrdConnected.convex inferInstance
    have huI := uniqueDiffOn_convex hconvI (hconvI.nontrivial_iff_nonempty_interior.mp hI)
    exact not_differentiableWithinAt_of_local_left_inverse_hasDerivWithinAt_zero hx (huI x hx) hd hf
      (hi.1.eqOn.eventuallyEq_nhdsWithin) hdf
  · intro h0
    have hD := hasDerivWithinAt_inverse_interval (hf hx) (inverse_strict hstrict hg hi.2) hg hf
      hi.symm hd h0
    simpa only [hi.1 hx] using hD.differentiableWithinAt

end Real
