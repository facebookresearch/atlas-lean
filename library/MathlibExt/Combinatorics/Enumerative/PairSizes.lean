/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CombinatorialClass
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Prod
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice

/-! # Cartesian products of combinatorial classes -/

@[expose] public section

open MetaMathlibExt Set

namespace PairSizes

universe u v

private lemma finite_le (Z : CombinatorialClass) (n : ℕ) : (Z.size ⁻¹' Iic n).Finite :=
  (finite_Iic n).preimage' fun k _ ↦ Z.finite_layer k

variable (X : CombinatorialClass.{u}) (Y : CombinatorialClass.{v})

/-- **Cartesian product of combinatorial classes.** Objects are ordered pairs $(x,y)$ with
$x$ from $X$ and $y$ from $Y$. The size of $(x,y)$ is the sum of the two component sizes.
Either or both components may have size zero.

Source: [Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics* (1st ed.,
Definition I.6, p. 23)][flajolet2009analytic] (not read; unverified). -/
def pairs : CombinatorialClass.{max u v} where
  Obj := X.Obj × Y.Obj
  countable_obj := by
    have := X.countable_obj
    have := Y.countable_obj
    infer_instance
  size z := X.size z.1 + Y.size z.2
  finite_layer n := by
    change {z : X.Obj × Y.Obj | X.size z.1 + Y.size z.2 = n}.Finite
    apply ((finite_le X n).prod (finite_le Y n)).subset
    rintro ⟨x, y⟩ h
    change X.size x + Y.size y = n at h
    exact ⟨(Nat.le_add_right _ _).trans_eq h, (Nat.le_add_left _ _).trans_eq h⟩

/-- Pair sizes add. The size-$n$ layer is the union of the products of the size-$i$ layer
of $X$ with the size-$(n-i)$ layer of $Y$ over all $0\le i\le n$, including both endpoints. -/
lemma rules :
    (∀ x y, (pairs X Y).size (x, y) = X.size x + Y.size y) ∧
    (∀ n, {z : X.Obj × Y.Obj | (pairs X Y).size z = n} =
      ⋃ i ∈ Iic n, {x | X.size x = i} ×ˢ {y | Y.size y = n - i}) := by
  refine ⟨fun _ _ ↦ rfl, ?_⟩
  intro n
  ext ⟨x, y⟩
  simp only [mem_iUnion, mem_Iic, mem_prod, mem_ofPred_eq, exists_prop]
  change X.size x + Y.size y = n ↔ ∃ i, i ≤ n ∧ X.size x = i ∧ Y.size y = n - i
  constructor
  · rintro rfl
    exact ⟨X.size x, Nat.le_add_right _ _, rfl, (Nat.add_sub_cancel_left _ _).symm⟩
  · rintro ⟨i, hi, hx, hy⟩
    rw [hx, hy, Nat.add_sub_of_le hi]

end PairSizes
