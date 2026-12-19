/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant

/-!
# Model structures with the same cofibrations

The actual cofibration class determines the trivial fibration class through
the original weak factorization system. The same class also gives the same
cofibrant objects. Both models remain explicitly selected, on the original
category, and none of their factorization or replacement algorithms is chosen.
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory Limits MorphismProperty

namespace HomotopicalAlgebra.ModelCategory

variable {C : Type u} [Category.{v} C]

/-- Equal actual cofibrations force equal actual trivial fibrations. -/
theorem trivialFibrations_eq_of_cofibrations_eq
    (M₀ M₁ : ModelCategory C)
    (hCof : (let : ModelCategory C := M₀; cofibrations C) =
      (let : ModelCategory C := M₁; cofibrations C)) :
    (let : ModelCategory C := M₀; trivialFibrations C) =
      (let : ModelCategory C := M₁; trivialFibrations C) := by
  have h₀ : (let : ModelCategory C := M₀; cofibrations C).rlp =
      (let : ModelCategory C := M₀; trivialFibrations C) := by
    let : ModelCategory C := M₀
    exact cofibrations_rlp C
  have h₁ : (let : ModelCategory C := M₁; cofibrations C).rlp =
      (let : ModelCategory C := M₁; trivialFibrations C) := by
    let : ModelCategory C := M₁
    exact cofibrations_rlp C
  exact h₀.symm.trans ((congrArg MorphismProperty.rlp hCof).trans h₁)

/-- Equal actual cofibrations give exactly the same cofibrant objects. -/
theorem isCofibrant_iff_of_cofibrations_eq
    (M₀ M₁ : ModelCategory C)
    (hCof : (let : ModelCategory C := M₀; cofibrations C) =
      (let : ModelCategory C := M₁; cofibrations C)) (X : C) :
    (let : ModelCategory C := M₀; IsCofibrant X) ↔
      (let : ModelCategory C := M₁; IsCofibrant X) := by
  let : ModelCategory C := M₀
  simp only [cofibration_iff]
  change (let : ModelCategory C := M₀; cofibrations C) (initial.to X) ↔
    (let : ModelCategory C := M₁; cofibrations C) (initial.to X)
  rw [hCof]

end HomotopicalAlgebra.ModelCategory
