/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.PolynomialFunctions
import MathlibExt.GroupTheory.PolynomialFunctions

/-!
# Tests for integer-valued polynomial functions on groups

The first examples check what the degree bound means for constants, homomorphisms and squares. The
others apply the results on free groups.
-/

open MathlibExt.GroupTheory.PolynomialFunctions FreeGroup

namespace MathlibExtTest.GroupTheory.FreeGroup.PolynomialFunctions

-- Constant functions have degree less than `1`.
example {G : Type*} [Group G] (c : ℤ) : (fun _ => c) ∈ polyLT G 1 :=
  mem_polyLT_succ.mpr fun h => mem_polyLT_zero.mpr (by ext w; simp)

-- Homomorphisms to the integers have degree less than `2`.
private theorem hom_mem {G : Type*} [Group G] (f : G →* Multiplicative ℤ) :
    (fun w => (f w).toAdd) ∈ polyLT G 2 :=
  mem_polyLT_succ.mpr fun h => mem_polyLT_succ.mpr fun h' => mem_polyLT_zero.mpr (by ext w; simp)

-- The square function on the integers has degree less than `3`, but not less than `2`.
private theorem sq_mem : (fun w => w.toAdd ^ 2) ∈ polyLT (Multiplicative ℤ) 3 := by
  intro a b c
  refine mem_polyLT_zero.mpr ?_
  ext w
  simp only [toAdd_mul, Pi.zero_apply]
  ring

example : (fun w => w.toAdd ^ 2) ∉ polyLT (Multiplicative ℤ) 2 := by
  intro hg
  have h := congrFun (mem_polyLT_zero.mp (hg (.ofAdd 1) (.ofAdd 1))) 1
  simp at h

-- Pulling back the square along the exponent sum of a free group.
example : (fun w => (lift (fun _ : ℕ => Multiplicative.ofAdd (1 : ℤ)) w).toAdd ^ 2) ∈
    polyLT (FreeGroup ℕ) 5 :=
  polyLT_mono (by norm_num) (comp_mem_polyLT _ sq_mem)

-- On a free group of infinite rank, a function of degree less than `2` is determined by its values
-- at `1` and at the generators.
example {g : FreeGroup ℕ → ℤ} (hg : g ∈ polyLT (FreeGroup ℕ) 2) (h₁ : g 1 = 0)
    (h : ∀ i, g (of i) = 0) : g = 0 := by
  refine eq_zero_of_mem_polyLT hg fun l hl => ?_
  match l, hl with
  | [], _ => simpa using h₁
  | [i], _ => simpa using h i

example (d : ℕ) : Module.Finite ℤ (polyLT (FreeGroup Bool) d) := inferInstance

example (d : ℕ) : Module.Free ℤ (polyLT (FreeGroup Bool) d) := inferInstance

-- The commutator of the two generators has length `4`, so a polynomial function of degree at most
-- `(2 * 2 + 1) * 4 = 20` separates it from `1`.
example : ∃ g ∈ polyLT (FreeGroup (Fin 2)) 21, g (of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹) ≠ g 1 :=
  exists_polyLT_ne (n := 2) (R := 4) (by decide) (by decide) (by decide)

end MathlibExtTest.GroupTheory.FreeGroup.PolynomialFunctions
