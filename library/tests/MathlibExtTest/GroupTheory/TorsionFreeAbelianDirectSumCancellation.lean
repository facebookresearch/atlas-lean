/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellation
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.ZMod.Basic

/-!
# Tests for direct-summand absorption

Check the torsion-free predicate on an infinite cyclic group and a finite cyclic group.
Use the refutation with isomorphic summands to rule out absorption even for equal summands.
-/

open MathlibExt.GroupTheory.TorsionFreeAbelianDirectSumCancellationKourovka17Problem21Wanted

example : IsTorsionFreeAddGroup ℤ := by
  intro n a hn ha
  simpa [nsmul_eq_mul, hn] using ha

example : ¬ IsTorsionFreeAddGroup (ZMod 2) := by
  intro h
  exact one_ne_zero (h 2 1 (by decide) (by decide))

example : ¬ ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B],
    IsTorsionFreeAddGroup A → IsTorsionFreeAddGroup B →
      Nonempty (A ≃+ A × B × B) → Nonempty (A ≃+ A × B) := by
  intro h
  apply torsionFreeAbsorbsDirectSummandOfIso_refuted
  rintro A B C _ _ _ hA hB _ ⟨e⟩ ⟨f⟩
  exact h A B hA hB ⟨f.trans ((AddEquiv.refl A).prodCongr ((AddEquiv.refl B).prodCongr e.symm))⟩

#print axioms torsionFreeAbsorbsDirectSummand_refuted
#print axioms torsionFreeAbsorbsDirectSummandOfIso_refuted
