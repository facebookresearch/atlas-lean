/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Reparametrizing regular simple arcs

Compactness and injectivity identify the two parameter intervals continuously. The nonzero
velocity of the second path then recovers the derivative of the time change, including the
one-sided derivatives at the endpoints.
-/

public section

open Set Function Filter
open scoped Topology RealInnerProductSpace

namespace RegularArcReparametrization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Derivative of a continuous time change between two parametrized curves.**
Let $h:S\to T$ be continuous at $s\in S$ relative to $S$, and suppose $\alpha(h(u))=\gamma(u)$
for $u\in S$. If the two curves have relative derivatives $v\ne 0$ at $h(s)$ and $w$ at $s$,
respectively, in a real inner product space, then $h$ has relative derivative
$\langle v,w\rangle/\lVert v\rVert^2$ at $s$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise
9.2.11(a), p. 81, asks for a smooth reparametrization of Euclidean arcs. This pointwise formula
on arbitrary parameter sets is derived here. -/
theorem hasDerivWithinAt_timeChange {S T : Set ℝ} {h : ℝ → ℝ} {α γ : ℝ → E} {s : ℝ}
    {v w : E} (hs : s ∈ S) (hm : MapsTo h S T) (hc : ContinuousWithinAt h S s)
    (he : EqOn (α ∘ h) γ S) (ha : HasDerivWithinAt α v T (h s)) (hv : v ≠ 0)
    (hg : HasDerivWithinAt γ w S s) : HasDerivWithinAt h (⟪v, w⟫ / ‖v‖ ^ 2) S s := by
  let L : E →L[ℝ] ℝ := (‖v‖ ^ 2)⁻¹ • innerSL ℝ v
  have hl : LeftInverse L (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    intro t
    simp [L, norm_ne_zero_iff.mpr hv, mul_comm t]
  have H := ha.hasFDerivWithinAt.of_comp_of_leftInverse (hc.tendsto_nhdsWithin hm)
    hg.hasFDerivWithinAt (he.eventuallyEq_of_mem self_mem_nhdsWithin) hl hs
  simpa [L, div_eq_inv_mul] using H.hasDerivWithinAt

/-- **A continuous factorization through a regular curve has a regular time change.**
Suppose two $C^1$ curves $\alpha:T\to E$ and $\gamma:S\to E$ in a real inner product space
have nowhere-zero velocities, with derivatives unique relative to their parameter sets. If
$h:S\to T$ is continuous and $\alpha\circ h=\gamma$ on $S$, then $h$ is $C^1$ on $S$ with
nonzero relative derivative everywhere on $S$.

Source: The Euclidean simple-arc problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §9.2, Exercise 9.2.11(a), p. 81. The
factorization result without compactness or injectivity and on general parameter sets is
derived here. -/
theorem regular_timeChange {S T : Set ℝ} (huS : UniqueDiffOn ℝ S) (huT : UniqueDiffOn ℝ T)
    {h : ℝ → ℝ} {α γ : ℝ → E} (ha : ContDiffOn ℝ 1 α T) (hg : ContDiffOn ℝ 1 γ S)
    (hra : ∀ t ∈ T, derivWithin α T t ≠ 0) (hrg : ∀ s ∈ S, derivWithin γ S s ≠ 0)
    (hm : MapsTo h S T) (hc : ContinuousOn h S) (he : EqOn (α ∘ h) γ S) :
    ContDiffOn ℝ 1 h S ∧ ∀ s ∈ S, derivWithin h S s ≠ 0 := by
  let v := fun s => derivWithin α T (h s)
  let w := derivWithin γ S
  let d := fun s => ⟪v s, w s⟫ / ‖v s‖ ^ 2
  have hd (s) (hs : s ∈ S) : HasDerivWithinAt h (d s) S s :=
    hasDerivWithinAt_timeChange hs hm (hc s hs) he
      ((ha.differentiableOn one_ne_zero) _ (hm hs)).hasDerivWithinAt (hra _ (hm hs))
      ((hg.differentiableOn one_ne_zero) s hs).hasDerivWithinAt
  have heq (s) (hs : s ∈ S) : derivWithin h S s = d s := (hd s hs).derivWithin (huS s hs)
  have hv : ContinuousOn v S := (ha.continuousOn_derivWithin huT le_rfl).comp hc hm
  have hw : ContinuousOn w S := hg.continuousOn_derivWithin huS le_rfl
  have hdc : ContinuousOn d S := (hv.inner hw).div (hv.norm.pow 2)
    (fun _ hs => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hra _ (hm hs))))
  refine ⟨(contDiffOn_one_iff_derivWithin huS).mpr
    ⟨fun s hs => (hd s hs).differentiableWithinAt, hdc.congr heq⟩, ?_⟩
  intro s hs hz
  have H := (((ha.differentiableOn one_ne_zero) _ (hm hs)).hasDerivWithinAt.scomp s
    (hd s hs) hm).congr_of_mem (fun _ hu => (he hu).symm) hs
  have H' := H.derivWithin (huS s hs)
  rw [← heq s hs, hz, zero_smul] at H'
  exact hrg s hs H'

/-- **Injective regular arcs with the same image differ by a smooth reparametrization.**
Let $\gamma:[a,b]\to\mathbb R^n$ and $\alpha:[c,d]\to\mathbb R^n$ be injective $C^1$ paths on
nondegenerate closed intervals with identical images. Suppose neither path has zero velocity,
including its one-sided velocities at its endpoints. There is a $C^1$ bijection
$h:[a,b]\to[c,d]$ with nowhere-zero derivative such that $\alpha(h(s))=\gamma(s)$ throughout
$[a,b]$. The values of such a time change on $[a,b]$ are unique.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§9.2, Exercise 9.2.11(a), p. 81, using Definitions 9.2.1, p. 71, and 9.2.5, p. 73. The explicit
uniqueness clause follows from injectivity and is derived here. -/
theorem exists_reparametrization {n : ℕ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {γ α : ℝ → EuclideanSpace ℝ (Fin n)} (hg : ContDiffOn ℝ 1 γ (Icc a b))
    (ha : ContDiffOn ℝ 1 α (Icc c d)) (hgi : InjOn γ (Icc a b)) (hai : InjOn α (Icc c d))
    (hrg : ∀ s ∈ Icc a b, derivWithin γ (Icc a b) s ≠ 0)
    (hra : ∀ t ∈ Icc c d, derivWithin α (Icc c d) t ≠ 0)
    (himg : γ '' Icc a b = α '' Icc c d) :
    ∃ h : ℝ → ℝ, BijOn h (Icc a b) (Icc c d) ∧ ContDiffOn ℝ 1 h (Icc a b) ∧
      (∀ s ∈ Icc a b, derivWithin h (Icc a b) s ≠ 0) ∧ EqOn (α ∘ h) γ (Icc a b) ∧
      ∀ k : ℝ → ℝ, MapsTo k (Icc a b) (Icc c d) → EqOn (α ∘ k) γ (Icc a b) →
        EqOn k h (Icc a b) := by
  let S := Icc a b
  let T := Icc c d
  let h := fun s => invFunOn α T (γ s)
  have hmem {s} (hs : s ∈ S) : γ s ∈ α '' T := himg ▸ mem_image_of_mem γ hs
  have hm : MapsTo h S T := fun _ hs => invFunOn_mem (hmem hs)
  have he : EqOn (α ∘ h) γ S := fun _ hs => invFunOn_eq (hmem hs)
  have hb : BijOn h S T := by
    refine ⟨hm, fun s hs t ht hh => hgi hs ht ((he hs).symm.trans ((congrArg α hh).trans (he ht))),
      fun t ht => ?_⟩
    obtain ⟨s, hs, hst⟩ := (show α t ∈ γ '' S from himg.symm ▸ mem_image_of_mem α ht)
    exact ⟨s, hs, hai (hm hs) ht ((he hs).trans hst)⟩
  have hc : ContinuousOn h S := by
    let : CompactSpace T := isCompact_iff_compactSpace.mp isCompact_Icc
    have emb := ha.continuousOn.domRestrict.isClosedEmbedding hai.injective
    have H : Continuous (hm.restrict h S T) := emb.isEmbedding.continuous_iff.mpr
      (hg.continuousOn.domRestrict.congr fun s => (he s.property).symm)
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp H)
  obtain ⟨hC, hvel⟩ := regular_timeChange (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc hcd)
    ha hg hra hrg hm hc he
  refine ⟨h, hb, hC, hvel, he, fun k hkm hke s hs => ?_⟩
  exact hai (hkm hs) (hm hs) ((hke hs).trans (he hs).symm)

end RegularArcReparametrization
