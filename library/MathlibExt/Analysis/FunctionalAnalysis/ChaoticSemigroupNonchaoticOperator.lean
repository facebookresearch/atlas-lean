/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FunctionalAnalysis.ChaoticSemigroup

/-!
# A chaotic `C₀`-semigroup with a non-chaotic operator

`chaoticSemigroupEveryOperatorChaotic_refuted`: there are a chaotic `C₀`-semigroup `T` on a
separable complex Banach space and a time `t > 0` such that the operator `T t` is not chaotic.

Source: A. Peris and J. A. Conejero, Chaotic operators in C0-semigroups, open problem 5, in
Mini-Workshop: Hypercyclicity and Linear Chaos, Oberwolfach Reports 3 (2006), Report 37/2006, p.
2272, DOI 10.4171/OWR/2006/37. UnsolvedMath record UM-30000576 (`OWR-1323-013`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted

/-- Question 1 (Peris-Conejero): in a chaotic `C₀`-semigroup on a separable complex Banach space,
every operator `T t`, `t > 0`, is chaotic. -/
def chaoticSemigroupEveryOperatorChaotic : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (T : NNReal → X →L[ℂ] X),
    IsCZeroSemigroup T → IsChaoticSemigroup T → ∀ t > 0, IsChaoticOperator (T t)

/--
Resolved false: Bayart and Bermúdez constructed chaotic `C₀`-semigroups that contain no chaotic
operator, and chaotic `C₀`-semigroups with `T_{t₀}` not chaotic and `T_{t₁}` chaotic; either kind
has an operator `T_t`, `t > 0`, that is not chaotic. Source: A. Peris and J. A. Conejero, Chaotic
operators in C0-semigroups, open problem 5, in Mini-Workshop: Hypercyclicity and Linear Chaos,
Oberwolfach Reports 3 (2006), Report 37/2006, p. 2272, DOI 10.4171/OWR/2006/37; resolution: F.
Bayart and T. Bermúdez, Semigroups of chaotic operators, Bull. Lond. Math. Soc. 41 (2009), no. 5,
823-830, DOI 10.1112/blms/bdp055, Zbl 1182.47007; E. M. Mangino and A. Peris, Frequently hypercyclic
semigroups, Studia Math. 202 (2011), no. 3, 227-242, DOI 10.4064/sm202-3-2, Bayart-Bermúdez,
abstract: 'We prove the existence of chaotic semigroups of operators that do not contain any chaotic
operator. In particular, we obtain a chaotic operator T such that λT is not chaotic for some
unimodular complex number λ'; Mangino-Peris, p. 235 (before Proposition 2.6), with chaos defined on
p. 227 as hypercyclicity plus density of {x | ∃ t > 0, T_t x = x} on a separable Banach space: 'by
recent results of Bayart and Bermúdez [4], there are chaotic C0-semigroups (T_t)_{t≥0} such that no
single operator T_t is chaotic, and chaotic C0-semigroups (T_t)_{t≥0} containing non-chaotic
operators T_t0, t0 > 0, and at the same time chaotic T_t1 for some t1 > 0',
https://doi.org/10.1112/blms/bdp055.
-/
theorem chaoticSemigroupEveryOperatorChaotic_refuted :
    ¬ chaoticSemigroupEveryOperatorChaotic := fun h =>
  chaoticSemigroupSomeOperatorChaotic_refuted fun X _ _ _ _ T hT hc =>
    ⟨1, one_pos, h X T hT hc 1 one_pos⟩

end MathlibExt.Analysis.ChaoticSemigroupOperatorsOWR1323Problem013Wanted
