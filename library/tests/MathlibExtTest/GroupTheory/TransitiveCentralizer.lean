/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Perm
import MathlibExt.GroupTheory.TransitiveCentralizer

/-! # Tests for centralizers of transitive permutation groups -/

open Equiv Subgroup

namespace MathlibExtTest.GroupTheory.TransitiveCentralizer

-- On a singleton even the trivial subgroup acts transitively.
example : Nat.card (centralizer ((⊥ : Subgroup (Perm Unit)) : Set (Perm Unit))) = 1 := by
  have hdvd := (isCancelSMul_centralizer_and_card_dvd_of_isPretransitive
    (⊥ : Subgroup (Perm Unit))).2
  rw [Nat.card_unique (α := Unit)] at hdvd
  exact Nat.dvd_one.mp hdvd

-- The full symmetric group on three letters is transitive but not abelian.
example : Nat.card (centralizer ((⊤ : Subgroup (Perm (Fin 3))) : Set (Perm (Fin 3)))) ∣ 3 := by
  let H : Subgroup (Perm (Fin 3)) := ⊤
  have : MulAction.IsPretransitive H (Fin 3) :=
    ⟨fun x y => ⟨⟨swap x y, mem_top _⟩, swap_apply_left x y⟩⟩
  simpa only [Nat.card_fin] using (isCancelSMul_centralizer_and_card_dvd_of_isPretransitive H).2

-- For the left regular action of S₃, right multiplication by a transposition belongs to
-- the centralizer and moves every point.
example (x : Perm (Fin 3)) : x * swap 0 1 ≠ x := by
  let G := Perm (Fin 3)
  let H := (MulAction.toPermHom G G).range
  have : MulAction.IsPretransitive H G :=
    MulAction.IsPretransitive.of_smul_eq (MulAction.toPermHom G G).rangeRestrict rfl
  let C := centralizer (H : Set (Perm G))
  have hfree : IsCancelSMul C G := (isCancelSMul_centralizer_and_card_dvd_of_isPretransitive H).1
  let τ : G := swap 0 1
  have hmem : Equiv.mulRight τ ∈ C := by
    apply mem_centralizer_iff.mpr
    rintro _ ⟨g, rfl⟩
    exact Perm.ext fun y => (mul_assoc g y τ).symm
  let c : C := ⟨Equiv.mulRight τ, hmem⟩
  intro hx
  have hc : c = 1 := IsCancelSMul.eq_one_of_smul (show c • x = x from hx)
  have he : (1 : G) * τ = 1 := congrArg (fun d : C => d • (1 : G)) hc
  rw [one_mul] at he
  have hzero : swap (0 : Fin 3) 1 0 = 0 := DFunLike.congr_fun he 0
  simp at hzero

end MathlibExtTest.GroupTheory.TransitiveCentralizer
