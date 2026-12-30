/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.RingTheory.Kaehler.Basic

/-!
# The left first jet module

The product coordinates are additive, but the universal derivation contributes a cross term
in the scalar action. Its Leibniz rule gives associativity of that action.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace KaehlerDifferential

variable (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module B M]

/-- For a unital map $A \to B$ of commutative rings and a $B$-module $M$, the left first jet
module $J^1_{B/A}(M)$ has additive group $(\Omega_{B/A} \otimes_B M) \oplus M$. For $b \in B$
its action on a pair is $b \cdot (w,x) = (bw + d(b) \otimes x, bx)$, where $d$ is the universal
$A$-derivation of $B$ and $b$ acts on the tensor product through the first factor.

Source: [H. Maakestad, *On jets, extensions and characteristic classes II*
(§2, formula (2.2.1) and Definition 2.3, pp. 3–4, and
Example 2.11, p. 6) (not read; unverified)][maakestad2011jets]. -/
def FirstJet := (Ω[B⁄A] ⊗[B] M) × M

namespace FirstJet

variable {A B M}

instance instAddCommGroup : AddCommGroup (FirstJet A B M) :=
  inferInstanceAs (AddCommGroup ((Ω[B⁄A] ⊗[B] M) × M))

/-- For a unital map $A \to B$ of commutative rings and a $B$-module $M$, taking the two
coordinates identifies the left first jet module additively with
$(\Omega_{B/A} \otimes_B M) \times M$. -/
def coords : FirstJet A B M ≃+ (Ω[B⁄A] ⊗[B] M) × M := AddEquiv.refl _

instance instSMul : SMul B (FirstJet A B M) where
  smul b z := coords.symm (b • (coords z).1 + D A B b ⊗ₜ[B] (coords z).2, b • (coords z).2)

@[simp]
theorem coords_smul (b : B) (z : FirstJet A B M) :
    coords (b • z) = (b • (coords z).1 + D A B b ⊗ₜ[B] (coords z).2, b • (coords z).2) := rfl

instance instModule : Module B (FirstJet A B M) := by
  apply Module.ofMinimalAxioms
  · intro b z z'
    apply coords.injective
    simp [smul_add, TensorProduct.tmul_add, add_add_add_comm]
  · intro b c z
    apply coords.injective
    simp [add_smul, TensorProduct.add_tmul, add_add_add_comm]
  · intro b c z
    apply coords.injective
    simp [Derivation.leibniz, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      mul_smul, smul_add, add_assoc]
  · intro z
    apply coords.injective
    simp

end FirstJet

end KaehlerDifferential
