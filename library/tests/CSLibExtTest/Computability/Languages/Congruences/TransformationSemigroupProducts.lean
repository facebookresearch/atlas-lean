/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.TransformationSemigroupProducts

/-!
# Tests for semidirect and wreath products of transformation semigroups

The product of the semidirect product, the action law of the wreath product, faithfulness of the
wreath product of two semigroups on $S^1 \times T^1$, and the embedding of semidirect products.
-/

open MulOpposite
open scoped RightActions
open Cslib.TransformationSemigroup

namespace CSLibExtTest.Computability.Languages.Congruences.TransformationSemigroupProducts

variable {P Q S T : Type*} [Semigroup S] [Semigroup T]

-- The semidirect product multiplies pairs by `(s, t)(s', t') = (s (t • s'), t t')`.
example [SemigroupAction T S] [SMulDistribClass T S S] (s s' : S) (t t' : T) :
    (⟨s, t⟩ * ⟨s', t'⟩ : SemigroupSemidirectProduct S T) = ⟨s * t • s', t * t'⟩ := by
  ext <;> simp

-- Acting by a product of the wreath product is acting by its factors in turn.
example [SemigroupAction Tᵐᵒᵖ Q] [SemigroupAction Sᵐᵒᵖ P] (x : P × Q)
    (w w' : WreathProduct Q S T) : x <• (w * w') = (x <• w) <• w' := by
  rw [op_mul, SemigroupAction.mul_smul]

-- The wreath product of two semigroups acts faithfully on `S¹ × T¹`.
example : FaithfulSMul (SemigroupWreathProduct S T)ᵐᵒᵖ (WithOne S × WithOne T) :=
  WreathProduct.faithfulSMul

-- Every semidirect product of `S` and `T` embeds in `S ∘ T`.
example [SemigroupAction T S] [SMulDistribClass T S S] :
    ∃ φ : SemigroupSemidirectProduct S T →ₙ* SemigroupWreathProduct S T, Function.Injective φ :=
  exists_injective_semigroupSemidirectProduct_mulHom

end CSLibExtTest.Computability.Languages.Congruences.TransformationSemigroupProducts
