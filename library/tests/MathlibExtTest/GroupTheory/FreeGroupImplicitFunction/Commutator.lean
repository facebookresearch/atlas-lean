/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.EquivFin
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator

/-! # Tests for the implicit function theorem for one commutator equation -/

namespace MathlibExtTest.GroupTheory.FreeGroupImplicitFunction.Commutator

open FreeGroup
open scoped commutatorElement

-- One unknown and the equation `x y z⁻¹ = 1`: the word reads the letters as `x` and `y`.
example {d : FreeGroup (Fin 2)} (hd : d ≠ 1) : ∃ w : FreeGroup (Fin 2 ⊕ Fin 2),
    ∀ x y : FreeGroup (Fin 2), ⁅x, y⁆ * d = 1 → x * y = lift (Sum.elim of ![x, y]) w := by
  obtain ⟨P, hP⟩ := exists_words_of_commutator_mul_eq_one hd
    (of (.inr (.inl 0)) * of (.inr (.inl 1)) * (of (.inr (.inr ())))⁻¹)
    (fun x y _ => ⟨fun _ => x * y, by simp⟩)
  exact ⟨P (), fun x y h => by simpa [mul_inv_eq_one] using hP x y h⟩

-- Constants stay constants, and there may be infinitely many unknowns.
example {d : FreeGroup Bool} (hd : d ≠ 1) (T : FreeGroup (Bool ⊕ Fin 2 ⊕ ℕ))
    (h : ∀ x y : FreeGroup Bool, ⁅x, y⁆ * d = 1 →
      ∃ z : ℕ → FreeGroup Bool, lift (Sum.elim of (Sum.elim ![x, y] z)) T = 1) :
    ∃ P : ℕ → FreeGroup (Bool ⊕ Fin 2), ∀ x y : FreeGroup Bool, ⁅x, y⁆ * d = 1 →
      lift (Sum.elim of (Sum.elim ![x, y] fun i => lift (Sum.elim of ![x, y]) (P i))) T = 1 :=
  exists_words_of_commutator_mul_eq_one hd T h

-- In rank one the equation has no solution, so the hypothesis on `T` holds for every `T`.
example {d : FreeGroup Unit} (hd : d ≠ 1) (T : FreeGroup (Unit ⊕ Fin 2 ⊕ Empty)) :
    ∃ P : Empty → FreeGroup (Unit ⊕ Fin 2), ∀ x y : FreeGroup Unit, ⁅x, y⁆ * d = 1 →
      lift (Sum.elim of (Sum.elim ![x, y] fun i => lift (Sum.elim of ![x, y]) (P i))) T = 1 := by
  refine exists_words_of_commutator_mul_eq_one hd T fun x y h => (hd ?_).elim
  have hc := IsFreeGroup.isCyclic_iff_isMulCommutative.mp
    (isCyclic_iff_subsingleton.mpr (inferInstance : Subsingleton Unit))
  rwa [commutatorElement_def, hc.is_comm.comm x y, mul_inv_cancel_right, mul_inv_cancel,
    one_mul] at h

end MathlibExtTest.GroupTheory.FreeGroupImplicitFunction.Commutator
