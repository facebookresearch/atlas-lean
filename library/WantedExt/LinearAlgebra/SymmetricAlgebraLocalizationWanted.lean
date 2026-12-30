/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Localization.Basic

/-!
# Symmetric algebras commute with localization

A target statement: localizing the symmetric algebra of a module gives the symmetric
algebra of the localized module over the localized ring.
-/

namespace WantedExt.LinearAlgebra.SymmetricAlgebraLocalization

/-- Symmetric algebras commute with localization. Let `R` be a commutative ring, `S` a
submonoid of `R` and `M` an `R`-module. Then there is an isomorphism of
`Localization S`-algebras from the localization of `SymmetricAlgebra R M` at the image of
`S` to the symmetric algebra `SymmetricAlgebra (Localization S) (LocalizedModule S M)` of
the localized module over the localized ring. It is compatible with the canonical maps: for
every `x : M` it sends the fraction `ι x / 1` to `ι (x / 1)`.

Source: [The Stacks project authors, *The Stacks Project*
(Tag 0C6F, Lemma 10.13.6)][stacks-project]. -/
public theorem_wanted localization_symmetricAlgebra_algEquiv
    {R : Type*} [CommRing R] (S : Submonoid R) (M : Type*) [AddCommGroup M] [Module R M] :
    ∃ e : Localization (Algebra.algebraMapSubmonoid (SymmetricAlgebra R M) S) ≃ₐ[Localization S]
        SymmetricAlgebra (Localization S) (LocalizedModule S M),
      ∀ x : M, e (algebraMap (SymmetricAlgebra R M) _ (SymmetricAlgebra.ι R M x)) =
        SymmetricAlgebra.ι (Localization S) (LocalizedModule S M)
          (LocalizedModule.mkLinearMap S M x)

end WantedExt.LinearAlgebra.SymmetricAlgebraLocalization
