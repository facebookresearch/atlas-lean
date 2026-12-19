/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.CategoryTheory.Abelian.IntegralDualNumberNativeMappedCokernel
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Actual integral coextension preserves native homology from earned original data

The actual native right adjunction preserves kernels and earns additivity.
The original rank-two projective lift gives epimorphism preservation. Native
abelian homology preservation follows from these actual properties, without
assuming exactness or a comparison outcome.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegralDualNumberNativeHomologyPreservation

open MathlibExtTest.IntegralDualNumberNativeFreeUnitRetraction
open MathlibExtTest.IntegralDualNumberNativeCoextensionEpi

private instance : F.Additive := by infer_instance
private instance : G.Additive := nativeAdjunction.right_adjoint_additive
private instance : PreservesFiniteLimits G := by
  letI : PreservesLimits G := nativeAdjunction.rightAdjoint_preservesLimits
  infer_instance

/-- **The actual native integral coextension preserves original epimorphisms.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and native coextension
$G:\operatorname{ModuleCat}^{0}(\mathbb Z)\to\operatorname{ModuleCat}^{0}(R)$.
For every original epi $g:X\to Y$, the actual $G(g)$ is epic by the original
rank-two projective Hom lift. This gives the native preservation class from
the proved carrier surjectivity, with no preservation outcome as a premise.

Source: derived here. -/
lemma native_coextension_preservesEpimorphisms : G.PreservesEpimorphisms where
  preserves g := native_coextension_map_epi g

/-- **The actual native integral coextension preserves original homology.**
Fix $R=\mathbb Z\ltimes\mathbb Z$ and native restriction/coextension $F\dashv G$.
The actual $G$ preserves native short-complex homology.
The native right adjunction preserves kernels, and the proved original
projective-ring lift preserves epimorphisms. Native
preservesHomology_of_preservesEpis_and_kernels applies these earned properties.
No expected homology isomorphism, global exactness or mapped projectivity is assumed.

Source: derived here. -/
lemma native_coextension_preservesHomology : G.PreservesHomology := by
  letI : G.PreservesEpimorphisms := native_coextension_preservesEpimorphisms
  exact Functor.preservesHomology_of_preservesEpis_and_kernels G

end MathlibExtTest.IntegralDualNumberNativeHomologyPreservation
