/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11Faithful

open MathlibExt.GroupTheory.ArtinD4FreeNormalSubgroupKourovka8Problem11Wanted

local notation "x" => (PresentedGroup.of 0 : artinGroupM)
local notation "y" => (PresentedGroup.of 1 : artinGroupM)
local notation "t" => (PresentedGroup.of 3 : artinGroupM)

-- The homomorphism from `H` to the automorphisms of `N` given by conjugation is injective.
example [subgroupN.Normal] :
    Function.Injective ((MulAut.conjNormal (H := subgroupN)).comp subgroupH.subtype) := by
  rw [injective_iff_map_eq_one]
  intro h hh
  refine Subtype.ext (subgroupHActsFaithfully_holds h h.2 fun n hn => ?_)
  simpa using congrArg Subtype.val (DFunLike.congr_fun hh ⟨n, hn⟩)

-- The word `(xty)⁴` in `H` has exponent sum `12`, so it moves some element of `N`.
example : ∃ n ∈ subgroupN, (x * t * y) ^ 4 * n * ((x * t * y) ^ 4)⁻¹ ≠ n := by
  by_contra! hc
  have mem {i : Fin 4} (hi : i = 0 ∨ i = 3 ∨ i = 1) :
      (PresentedGroup.of i : artinGroupM) ∈ subgroupH :=
    Subgroup.subset_closure (by rcases hi with rfl | rfl | rfl <;> simp)
  have h := subgroupHActsFaithfully_holds _
    (pow_mem (mul_mem (mul_mem (mem (.inl rfl)) (mem (.inr (.inl rfl)))) (mem (.inr (.inr rfl)))) 4)
    hc
  let f : artinGroupM →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp)
  have h12 : (12 : ℤ) = 0 := by simpa [f, ← ofAdd_add, ← ofAdd_nsmul] using congrArg f h
  norm_num at h12
