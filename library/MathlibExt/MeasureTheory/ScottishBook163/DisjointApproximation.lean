/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Disjointed
public import Mathlib.Order.Hom.BoundedLattice

/-!
# Controlling errors when making approximations disjoint

Let `x` be a pairwise disjoint sequence in a Boolean algebra and `a` any sequence of
approximants. Each `x n` lies below the join of `disjointed a n` and the symmetric differences
`x i ∆ a i` for `i ≤ n`. Bounded lattice homomorphisms commute with this disjointification.

## References

* [M. Talagrand, *Maharam's problem* (§7, (7.2))][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- A disjoint target sequence is covered termwise by the corresponding disjointified
approximant and the finite union of all errors through that term. -/
theorem le_disjointed_sup_errors {B : Type*} [BooleanAlgebra B] (x a : ℕ → B)
    (hd : Pairwise fun i j ↦ Disjoint (x i) (x j)) (n : ℕ) :
    x n ≤ disjointed a n ⊔ (range (n + 1)).sup (fun i ↦ x i ∆ a i) := by
  let D := (range (n + 1)).sup (fun i ↦ x i ∆ a i)
  have hD {i : ℕ} (hi : i ≤ n) : x i ∆ a i ≤ D :=
    le_sup (f := fun i ↦ x i ∆ a i) (mem_range.mpr (Nat.lt_succ_of_le hi))
  change x n ≤ disjointed a n ⊔ D
  rw [← sdiff_le_iff', disjointed_apply, Nat.Iio_eq_range, le_sdiff]
  refine ⟨?_, Finset.disjoint_sup_right.mpr ?_⟩
  · rw [sdiff_le_iff']
    exact sdiff_le_iff.mp (le_sup_left.trans (hD (i := n) le_rfl) : x n \ a n ≤ D)
  · intro i hi
    have hin := mem_range.mp hi
    have hdis : Disjoint (x n \ D) (x i ⊔ D) :=
      ((hd hin.ne').mono_left sdiff_le).sup_right disjoint_sdiff_self_left
    exact hdis.mono_right (sdiff_le_iff.mp (le_sup_right.trans (hD hin.le) : a i \ x i ≤ D))

/-- Bounded lattice homomorphisms commute with disjointification. -/
theorem map_disjointed_nat {A B : Type*} [BooleanAlgebra A] [BooleanAlgebra B]
    (e : BoundedLatticeHom A B) (a : ℕ → A) (n : ℕ) :
    e (disjointed a n) = disjointed (fun i ↦ e (a i)) n := by
  simp only [disjointed_apply, map_sdiff', map_finset_sup, Function.comp_def]

end MathlibExt.MeasureTheory.BooleanSubmeasure
