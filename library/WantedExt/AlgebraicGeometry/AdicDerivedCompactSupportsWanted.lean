/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward
public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports
public import MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupportsModuleInjectives
public import MathlibExt.AlgebraicGeometry.AdicImageDerivedAdjunction

@[expose] public noncomputable section

/-!
# Constructions for derived compact supports over the continuous coefficient ring

For sheaves of modules over the continuous coefficient ring `E_X` on small pro-étale sites:

* the module categories have enough injectives (they are Grothendieck abelian; Mathlib proves this
  for small sites, and the small pro-étale site is essentially small);
* derived extension by zero along an open immersion is left adjoint to derived restriction,
  with the expected unit;
* direct images compose along a refinement of compactifications, compatibly with the pasting of
  base changes; global sections of a direct image are global sections; derived global sections of a
  derived direct image are the derived functor of the composite (Stacks 0D6E);
* open base change: for a refinement of compactifications (a Cartesian square of open immersions
  over a proper map), the exchange map `j_{d!} K ⟶ r^* j_{c!} K` is an isomorphism.
  `refinementExchange` is proved in `MathlibExt.AlgebraicGeometry.AdicRefinementExchange`.

References: Stacks Project, Tags 07A6, 0D6E and 09AH; Bhatt--Scholze, *The pro-étale topology for
schemes*, §6.1.
-/

namespace WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdicRingedSiteOperations
open MathlibExt.AlgebraicGeometry.AdicDerivedCompactSupports

attribute [local instance] HasDerivedCategory.standard

@[deprecated (since := "2026-12-03")]
alias sectionsPushforwardNormalization :=
  MathlibExt.AlgebraicGeometry.AdicModuleSectionsPushforward.sectionsPushforwardNormalization

end WantedExt.AlgebraicGeometry.AdicDerivedCompactSupportsWanted
