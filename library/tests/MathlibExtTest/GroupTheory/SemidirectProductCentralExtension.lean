/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SemidirectProductCentralExtension

/-!
# Tests for central semidirect-product extensions

The direct product case `θ = 1` with a commutative kernel is central, and a central
semidirect-product extension has a trivial action.

Source: J. S. Milne, Group Theory, version 4.01 (2025), Chapter 3, "Extensions of groups",
pp. 50–51, https://www.jmilne.org/math/CourseNotes/GT.pdf.
-/

@[expose] public section

namespace MathlibExtTest.GroupTheory.SemidirectProductCentralExtension

open MathlibExt.GroupTheory.CentralExtensionWanted
open MathlibExt.GroupTheory.SemidirectProductCentralExtensionWanted

example {N Q : Type*} [CommGroup N] [Group Q] :
    IsCentral (SemidirectProduct.toGroupExtension (1 : Q →* MulAut N)) :=
  (semidirect_product_extension_central_iff 1).mpr ⟨rfl, inferInstance⟩

example {N Q : Type*} [Group N] [Group Q] (θ : Q →* MulAut N)
    (h : IsCentral (SemidirectProduct.toGroupExtension θ)) (q : Q) (n : N) : θ q n = n := by
  rw [((semidirect_product_extension_central_iff θ).mp h).1]
  rfl

end MathlibExtTest.GroupTheory.SemidirectProductCentralExtension
