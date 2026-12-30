/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.BoundedEuler
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Components
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Projection
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Subsets
public import MathlibExt.AlgebraicGeometry.SchemeComponentIntersectionModels

/-!
# The mixed degree is additive over the fundamental cycle

Assume that derived pullbacks and pushforwards of complexes of sheaves of modules exist and that
`M ↦ M~` preserves finite limits. Let `L` be a family of `d` line bundles on a proper scheme `X` of
pure dimension `d` over a field. Suppose given degree data for `L`, a presentation of the
irreducible components of `X` with their finite multiplicities, and degree data for the restrictions
of `L` to the reduced components. Then the mixed degree of `L` is the sum of the mixed degrees of
these restrictions, each multiplied by the length of the local ring of `X` at the generic point of
the component (`totalDegree`). That such presentations always exist is not proved here.

Source: Yuan--Zhang, arXiv:2105.13587v9, Lemma 4.2.2 and Appendix A.6.2.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WantedExt.AlgebraicGeometry.SchemeComponentIntersectionModels

open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RelativeDeterminantPairings
open MathlibExt.AlgebraicGeometry.SchemeComponentIntersectionModels
open MathlibExt.AlgebraicGeometry.ModelIntersectionDegrees
open MathlibExt.AlgebraicGeometry.ModulesCohomology

variable [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPullbacks.{0}]
  [MathlibExt.AlgebraicGeometry.FourierMukai.HasDerivedPushforwards.{0}]
  [∀ R : CommRingCat.{0}, PreservesFiniteLimits (tilde.functor R)]

private theorem mixedDegree_eq_mix {K : Type} [Field K] {X : Over (Spec (.of K))} {d : ℕ}
    {L : Fin d → X.left.Modules} (D : DegreeData X d L) :
    mixedDegree D = mix X.hom d L (structureModule X.left) := by
  classical
  rw [← sum_subsetTensor, mixedDegree]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [boundedEuler_presentation]
  by_cases h : IsPositive s
  · rw [ite_eq_left h, Even.neg_one_pow h, one_mul]
  · rw [ite_eq_right h, Odd.neg_one_pow (Nat.not_even_iff_odd.1 h), neg_one_mul]

/-- **The mixed degree is additive over the fundamental cycle.** Assume that derived pullbacks and
pushforwards of complexes of sheaves of modules exist and that $M \mapsto \tilde M$ preserves
finite limits. Let $K$ be a field, $X$ a $K$-scheme and $L_1, \dots, L_d$ sheaves of modules on $X$,
with degree data $D$ (so $X$ is proper, locally of finite type and of pure dimension $d$ over $K$,
the $L_i$ are line bundles, and the derived direct images of their partial tensor products have
finite projective presentations) and component data $S$ (finitely many irreducible components
$C$, each with its reduced closed subscheme, a finite multiplicity $\ell_C$, the length of the
local ring of $X$ at its generic point, and degree data for the restricted $L_i$). Then
$\sum_C \ell_C \deg(L|_C) = \deg(L)$, where $\deg$ is the mixed degree
$\sum_{s \subseteq \{1, \dots, d\}} (-1)^{d - |s|} \chi(\bigotimes_{i \in s} L_i)$. -/
theorem totalDegree (K : Type) [Field K] (X : Over (Spec (.of K)))
    (d : ℕ) (L : Fin d → X.left.Modules) (D : DegreeData X d L)
    (S : ComponentIntersectionSources X d L) :
    componentTotalDegree S = mixedDegree D := by
  have := D.proper
  have := S.components.finite
  rw [mixedDegree_eq_mix, mix_structureModule X.hom d D.pureDimension L D.line S.components]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  exact congrArg _ ((mixedDegree_eq_mix (S.degree C)).trans (mix_pushforward
    (S.components.frame C).inclusion _ X.hom d L D.line isQC_structureModule))

end WantedExt.AlgebraicGeometry.SchemeComponentIntersectionModels
