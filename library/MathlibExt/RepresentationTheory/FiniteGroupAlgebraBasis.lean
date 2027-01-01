/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FreeModule.Basic

@[expose] public noncomputable section

namespace MonoidAlgebra

/-- For a finite group $G$ and a commutative ring $R$ with identity, the group algebra $R[G]$
is free over $R$ on the basis $(e_g)_{g \in G}$. Multiplication is $R$-bilinear and satisfies
$e_g e_h = e_{gh}$ for all $g,h \in G$. Finiteness specifies the setting but is not needed
for the construction.

Source: Peter Webb, *A Course in Finite Group Representation Theory*, author’s prepublication
version of 23 February 2016, §1.1, pp. 1 and 4 (standing assumptions and construction). -/
def finiteGroupAlgebraBasis (R G : Type*) [CommRing R] [Group G] [_finite : Finite G] :
    {e : Module.Basis G R R[G] // Module.Free R R[G] ∧
      IsBilinearMap R (fun x y : R[G] ↦ x * y) ∧ ∀ g h : G, e g * e h = e (g * h)} := by
  refine ⟨basis G R, Module.Free.of_basis (basis G R),
    ⟨add_mul, smul_mul_assoc, mul_add, mul_smul_comm⟩, ?_⟩
  intro g h
  simp only [basis_apply, single_mul_single, one_mul]

end MonoidAlgebra
