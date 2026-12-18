/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IrreducibleIdealLength

open NumberField

#print axioms NumberField.irreducible_ideal_length_le_classNumber

example {K : Type*} [Field K] [NumberField K] (hK : NumberField.classNumber K = 1)
    {a : 𝓞 K} (ha : Irreducible a) {n : ℕ} (P : Fin n → Ideal (𝓞 K))
    (hz : ∀ i, P i ≠ ⊥) (hp : ∀ i, (P i).IsPrime) (H : ∏ i, P i = Ideal.span {a}) : n ≤ 1 := by
  simpa [hK] using NumberField.irreducible_ideal_length_le_classNumber ha P hz hp H
