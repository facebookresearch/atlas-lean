/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeAbelianPresentation
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped commutatorElement

namespace MathlibExt.GroupTheory

private def commutators (n : ℕ) : Set (FreeGroup (Fin n)) :=
  {w | ∃ i j : Fin n, i < j ∧ w = ⁅FreeGroup.of i, FreeGroup.of j⁆}

-- In rank zero the quotient has no generators, so the identity and trivial homomorphisms agree.
example (x : PresentedGroup (commutators 0)) : x = 1 := by
  have h : MonoidHom.id (PresentedGroup (commutators 0)) = 1 :=
    PresentedGroup.ext (fun i => i.elim0)
  exact DFunLike.congr_fun h x

private noncomputable def rankTwoCoordinates :
    PresentedGroup (commutators 2) →* Multiplicative (Fin 2 → ℤ) :=
  PresentedGroup.toGroup (f := fun i => Multiplicative.ofAdd (Pi.single i 1)) (by
    rintro _ ⟨i, j, -, rfl⟩
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _))

private theorem rankTwoCoordinates_of (i : Fin 2) :
    rankTwoCoordinates (PresentedGroup.of i) = Multiplicative.ofAdd (Pi.single i 1) :=
  PresentedGroup.toGroup.of _

-- Compute all coordinates of the two generators directly via von Dyck's map.
example : (rankTwoCoordinates (PresentedGroup.of 0)).toAdd = ![1, 0] ∧
    (rankTwoCoordinates (PresentedGroup.of 1)).toAdd = ![0, 1] := by
  rw [rankTwoCoordinates_of, rankTwoCoordinates_of]
  constructor <;> ext j <;> fin_cases j <;> decide

example : (rankTwoCoordinates (PresentedGroup.of 0 ^ (2 : ℤ) *
    PresentedGroup.of 1 ^ (-3 : ℤ))).toAdd = ![2, -3] := by
  rw [map_mul, map_zpow, map_zpow, rankTwoCoordinates_of, rankTwoCoordinates_of]
  ext j
  fin_cases j <;> decide

-- Independently construct and check the unique lift into the additive group of ℤ/5ℤ
-- that sends the first basis vector to 1 and the second to 2.
example : ∃! g : (Fin 2 → ℤ) →+ ZMod 5, g (Pi.single 0 1) = 1 ∧ g (Pi.single 1 1) = 2 := by
  let lift : (Fin 2 → ℤ) →+ ZMod 5 :=
    { toFun := fun v => (v 0 : ZMod 5) + 2 * (v 1 : ZMod 5)
      map_zero' := by simp
      map_add' := fun x y => by simp [mul_add]; abel }
  refine ⟨lift, ⟨by decide, by decide⟩, ?_⟩
  intro g hg
  apply AddMonoidHom.ext
  intro v
  have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℤ) + v 1 • (Pi.single 1 1 : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> simp
  have hgv := congrArg g hv
  rw [map_add, map_zsmul, map_zsmul, hg.1, hg.2] at hgv
  simpa [lift, zsmul_eq_mul, mul_comm] using hgv

-- Client exercise of the new isomorphism, with a check on the zero-rank boundary.
example (x : PresentedGroup (commutators 0)) : x = 1 := by
  obtain ⟨e, _⟩ := (exists_mulEquiv_pi_int_of_commutator_relations.{0} 0).1
  exact e.injective (Subsingleton.elim (e x) (e 1))

example : ∃! g : (Fin 2 → ℤ) →+ ZMod 5, g (Pi.single 0 1) = 1 ∧ g (Pi.single 1 1) = 2 := by
  let f : Fin 2 → ZMod 5 := ![1, 2]
  refine (existsUnique_congr ?_).mpr ((exists_mulEquiv_pi_int_of_commutator_relations 2).2 _ f)
  intro g
  constructor
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1⟩

end MathlibExt.GroupTheory
