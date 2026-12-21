/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.RootsSheafRepresentable

/-! Tests for `MathlibExt.AlgebraicGeometry.RootsSheafRepresentable`. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

namespace RootsSheafRepresentableTest

#check @rootsSheafSectionsIso
#check @kerPowerMapEquiv
#check @rootsSheafSectionsEquiv
#check @rootsSheafSectionsEquiv_map
#check @rootsSheafSectionsEquivHom

variable (X : Scheme.{0}) (G : MultiplicativeNormalization X)

/-- For `l = 2`, sections of main's `μ₂` over an étale `X`-scheme are morphisms to the scheme
`μ₂`. -/
noncomputable example (U : X.Etale) :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)).obj
        (rootsSheaf X G 2) ≃
      ((Scheme.Etale.forget X).obj U ⟶ rootsOfUnityOver X 2) :=
  rootsSheafSectionsEquivHom X G 2 U

/-- Sections of main's `μ_l` over an étale `X`-scheme are `l`-th roots of unity, for every `l`. -/
noncomputable example (l : ℕ) (U : X.Etale) :
    ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)).obj
        (rootsSheaf X G l) ≃ rootsOfUnity l Γ(U.left, ⊤) :=
  rootsSheafSectionsEquiv X G l U

/-- A section of main's `μ_l`, sent through the kernel isomorphism and then the kernel-to-roots
equivalence, is the unit given by the kernel inclusion into `𝔾_m`. -/
example (l : ℕ) (U : X.Etale)
    (s : ((sheafSections X.smallEtaleTopology (ModuleCat.{1} Scalar)).obj (op U)).obj
      (rootsSheaf X G l)) :
    ((kerPowerMapEquiv X G l U ((rootsSheafSectionsIso X G l U).hom s) : (Γ(U.left, ⊤))ˣ)) =
      unitOf X ((kernel.ι (powerMap X G l)).hom.app (op U) s) :=
  coe_rootsSheafSectionsEquiv X G l U s

end RootsSheafRepresentableTest
