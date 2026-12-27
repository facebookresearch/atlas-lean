/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.CircleArcExhaustion
import Mathlib.Tactic

noncomputable section
open Set HomotopyUnion Topology HomotopyGroup ContinuousMap

-- In the ordinary union the actual winding-one class is missed by every stage inclusion.
example : ∃ (S : ℕ →o Set (AddCircle (1 : ℝ))) (hx : ∀ i, (0 : AddCircle (1 : ℝ)) ∈ S i),
    (⋃ i, S i) = univ ∧ ∃ a : π_ 1 (AddCircle (1 : ℝ)) 0,
      AddCircle.windingNumber (pi1MulEquivFundamentalGroup a) = 1 ∧
      ∀ i (b : π_ 1 (S i) ⟨0, hx i⟩), mapOfEq (subtypeVal (S i)) rfl b ≠ a := by
  obtain ⟨S, hx, cover, shape, _⟩ := closed_arcs
  let e := (pi1MulEquivFundamentalGroup (X := AddCircle (1 : ℝ)) (x := 0)).trans
    (AddCircle.windingNumberIso 0)
  let a := e.symm (Multiplicative.ofAdd (1 : ℤ))
  have ea : e a = Multiplicative.ofAdd (1 : ℤ) := e.apply_symm_apply _
  refine ⟨S, hx, cover, a, congrArg Multiplicative.toAdd ea, ?_⟩
  intro i b eq
  obtain ⟨arc, _⟩ := (shape i).2.2.2
  have trivial := (arc.symm.subsingleton_homotopyGroup_iff (Fin 1) ⟨0, hx i⟩).mpr
    ((convex_Icc (0 : ℝ) _).subsingleton_homotopyGroup _)
  have eb := trivial.elim b 1
  rw [eb] at eq
  have one : mapOfEq (N := Fin 1) (subtypeVal (S i)) (x := ⟨0, hx i⟩) rfl 1 = 1 := by
    simpa only [coe_mapOfEqMonoidHom] using
      map_one (mapOfEqMonoidHom (N := Fin 1) (subtypeVal (S i)) (x := ⟨0, hx i⟩) rfl)
  have h := (congrArg e (eq.symm.trans one)).trans e.map_one
  have contra := congrArg Multiplicative.toAdd (ea.symm.trans h)
  change (1 : ℤ) = 0 at contra; exact one_ne_zero contra

end
