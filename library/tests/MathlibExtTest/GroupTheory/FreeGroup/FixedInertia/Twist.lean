/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Twist
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

namespace FreeGroup.FixedInertia.Tests

variable (interpolate : ∀ {J I V W : Type} [Finite J] [Finite I]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W],
  FreeGroupBasis J (FreeGroup Unit) → ∀ (w : I → FreeGroup Unit)
    (ρ σ : Representation ℝ (FreeGroup Unit) V) (τ : Representation ℝ (FreeGroup Unit) W),
    ∃ η : Representation ℝ (FreeGroup Unit) V,
      defect η w ≤ defect ρ w ∧ defect (η.tprod τ) w ≤ defect (σ.tprod τ) w)

include interpolate

-- The singleton action leaves the argument fixed.
example {I : Type} [Finite I] (w : I → FreeGroup Unit) (hw : SmallDefect w) :
    ∃ (X : Type) (_ : Fintype X) (ρ : Representation ℝ (FreeGroup Unit) (X → ℝ))
      (η : Representation ℝ (FreeGroup Unit) (Unit → X → ℝ)),
      (∀ g v, η g v () = ρ g (v ())) ∧ defect η w < Fintype.card X := by
  obtain ⟨X, fint, ρ, η, he, h⟩ := twist_defect (FreeGroupBasis.ofFreeGroup Unit)
    interpolate w hw 1 () (fun t => ⟨1, Subsingleton.elim _ _⟩)
  exact ⟨X, fint, ρ, η, fun g v => he g v (), h⟩

-- A generator rotating three slots reads slot 2 at slot 0 under inverse pullback.
example :
    ∃ (X : Type) (_ : Fintype X) (ρ : Representation ℝ (FreeGroup Unit) (X → ℝ))
      (η : Representation ℝ (FreeGroup Unit) (Fin 3 → X → ℝ)),
      (∀ v, η (FreeGroup.of ()) v 0 = ρ (FreeGroup.of ()) (v 2)) ∧
        defect η FreeGroup.of < Fintype.card X := by
  let a := FreeGroupBasis.ofFreeGroup Unit
  have hw : SmallDefect (FreeGroup.of : Unit → FreeGroup Unit) := by
    intro k
    let ρ := Representation.trivial ℝ (FreeGroup Unit) (Unit → ℝ)
    refine ⟨Unit, inferInstance, ρ, ?_⟩
    change defect ρ (fun i => a (Function.Embedding.refl Unit i)) * k < Fintype.card Unit
    rw [defect, values_basis, finrank_top, Nat.sub_self, zero_mul]
    exact Fintype.card_pos
  let τ := FreeGroup.lift fun _ : Unit => finRotate 3
  have hτ : τ (FreeGroup.of ()) = finRotate 3 := by simp [τ]
  have hi : τ (FreeGroup.of ())⁻¹ 0 = 2 := by rw [_root_.map_inv, hτ]; decide
  have ht (t : Fin 3) : ∃ g, τ g 0 = t := by
    fin_cases t
    · exact ⟨1, by simp⟩
    · exact ⟨FreeGroup.of (), by rw [hτ]; decide⟩
    · exact ⟨(FreeGroup.of ())⁻¹, hi⟩
  obtain ⟨X, fint, ρ, η, he, h⟩ := twist_defect a interpolate FreeGroup.of hw τ 0 ht
  exact ⟨X, fint, ρ, η, fun v => by rw [he, hi], h⟩

end FreeGroup.FixedInertia.Tests
