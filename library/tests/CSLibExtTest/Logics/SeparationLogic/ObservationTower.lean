/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SeparationLogic.ObservationTower

/-! A coherent observation missing from the natural numbers, and its forced finite observations. -/

namespace Cslib.Logics.OFE.Tests

-- At level n all values at least n are indistinguishable. The common tail of
-- possibilities is nonempty at each finite level but has empty intersection.
private abbrev cap (n x y : ℕ) : Prop := min n x = min n y

private theorem cap_mono {n m x y : ℕ} (le : m ≤ n) (h : cap n x y) : cap m x y := by
  change min m x = min m y
  rw [← Nat.min_eq_left le, Nat.min_assoc, h, ← Nat.min_assoc, Nat.min_eq_left le]

private theorem capOFE : (orderedFamilyOfEquivalences ℕ).val cap := by
  apply ((orderedFamilyOfEquivalences ℕ).property.1 cap).mpr
  refine ⟨fun _ => ?_, fun _ _ le _ _ eq => cap_mono le eq, fun x y => ?_⟩
  · exact { refl := fun _ => rfl, symm := fun _ _ h => h.symm,
            trans := fun _ _ _ h j => h.trans j }
  · refine ⟨fun eq _ => eq ▸ rfl, fun all => ?_⟩
    have h := all (max x y)
    change min (max x y) x = min (max x y) y at h
    omega

private def missing : Tower capOFE := ⟨fun n => Quotient.mk _ n, fun m n le => by
  apply @Quotient.sound _ (levelSetoid capOFE m); exact (Nat.min_eq_left le).trans (Nat.min_self m).symm⟩

example : (∀ n, ∃ x, ∀ m ≤ n, (observe capOFE x).val m = missing.val m) ∧
    ¬ ∃ x, observe capOFE x = missing := by
  refine ⟨(observe_injective_and_finite_realization capOFE).2 missing, ?_⟩
  rintro ⟨x, eq⟩
  have hx : cap (x + 1) x (x + 1) := Quotient.exact
    (congrArg (fun q : Tower capOFE => q.val (x + 1)) eq)
  simp [cap] at hx

example : ¬ ChainComplete cap := by
  intro complete
  have chain (n m : ℕ) (le : n ≤ m) : cap n m n := by simp [cap, le]
  obtain ⟨x, hx⟩ := complete id chain
  simpa [cap] using hx (x + 1)

-- For a discrete OFE, even level zero fixes the whole value. No carrier inhabitant
-- is assumed, so this also covers the empty discrete OFE.
example (T : Type*) : Function.Bijective (observe ((orderedFamilyOfEquivalences T).property.2)) := by
  refine ⟨(observe_injective_and_finite_realization _).1, (complete_iff_observe_surjective _).mp ?_⟩
  intro c chain
  exact ⟨c 0, fun n => chain 0 n (Nat.zero_le _)⟩

private abbrev capFin (n : ℕ) (x y : Fin 3) : Prop := cap n x.val y.val

private theorem finOFE : (orderedFamilyOfEquivalences (Fin 3)).val capFin := by
  apply ((orderedFamilyOfEquivalences _).property.1 _).mpr
  refine ⟨fun _ => ?_, fun _ _ le _ _ eq => cap_mono le eq, fun x y => ?_⟩
  · exact { refl := fun _ => rfl, symm := fun _ _ h => h.symm,
            trans := fun _ _ _ h j => h.trans j }
  · refine ⟨fun eq _ => eq ▸ rfl, fun all => Fin.ext ?_⟩
    simpa [capFin, cap, Nat.min_eq_right (Nat.le_of_lt x.isLt),
      Nat.min_eq_right (Nat.le_of_lt y.isLt)] using all 3

private theorem finComplete : ChainComplete capFin := by
  intro c chain
  refine ⟨c 3, fun n => ?_⟩
  rcases Nat.le_total n 3 with le | le
  · exact (chain n 3 le).symm
  · have h := chain 3 n le
    have eq : (c n).val = (c 3).val := by
      simpa [capFin, cap, Nat.min_eq_right (Nat.le_of_lt (c n).isLt),
        Nat.min_eq_right (Nat.le_of_lt (c 3).isLt)] using h
    exact congrArg (min n) eq

-- Among non-expansive extensions, truncation to 2 extends uniquely and sends the new point to 2.
example : let f := fun x : ℕ => (⟨min 2 x, by omega⟩ : Fin 3)
    ∃ F : Tower capOFE → Fin 3, (∀ x, F (observe capOFE x) = f x) ∧ F missing = 2 := by
  intro f
  have pres (n x y) (h : cap n x y) : capFin n (f x) (f y) := by
    change min n (min 2 x) = min n (min 2 y)
    simpa only [Nat.min_left_comm n 2] using congrArg (min 2) h
  obtain ⟨F, ⟨agrees, nonexp⟩, _⟩ := existsUnique_extension capOFE finOFE finComplete f pres
  refine ⟨F, agrees, Fin.ext ?_⟩
  have h := nonexp 3 missing (observe capOFE 3) rfl
  rw [agrees] at h
  simpa [capFin, cap, Nat.min_eq_right (Nat.le_of_lt (F missing).isLt), f] using h

end Cslib.Logics.OFE.Tests
