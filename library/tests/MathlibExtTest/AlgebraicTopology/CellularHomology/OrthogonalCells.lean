/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.Orthogonal.GroupModel

open OrthogonalCells CategoryTheory HomologicalComplex

noncomputable section

private abbrev word (p q : Slot) : Cell (odd 2) := (p,q,())
private abbrev vec (p q : Slot) : V (odd 2) := Pi.single (word p q) 1

-- The word [4,2] has two different boundary terms, both positive before taking another boundary.
example : labels (odd 2) (word .upper .upper) = [4,2] ∧
    half (odd 2) (vec .upper .upper) (word .lower .upper) = 1 ∧
    half (odd 2) (vec .upper .upper) (word .upper .lower) = 1 := by decide +kernel

-- The prefix [4,3] blocks replacement of 4 by a second 3 and reverses the suffix sign.
example : half (odd 2) (vec .both .upper) (word .both .lower) = -1 ∧
    half (odd 2) (vec .lower .upper) (word .lower .lower) = -1 := by decide +kernel

-- The lower-end cycle in weight five is a sum, not either of its summands by itself.
example : let x := vec .lower .upper + vec .upper .lower
    half (odd 2) x = 0 ∧ half (odd 2) (vec .lower .upper) ≠ 0 := by
  intro x
  have hx : x = half (odd 2) (vec .upper .upper) := by
    funext (p,q,u); cases u; cases p <;> cases q <;> decide +kernel
  refine ⟨hx ▸ square .., fun h => ?_⟩
  have e := congrFun h (word .lower .lower); exact (by decide : (-1 : ℤ) ≠ 0) e

-- Distinct degree-three summands in SO(5): one free class and one of order two.
example : Fintype.card (Index (odd 2) 3 .free) = 1 ∧ Fintype.card (Index (odd 2) 3 .low) = 1 ∧
    Fintype.card (Index (odd 2) 7 .low) = 0 := by decide +kernel

example : addOrderOf ((homologyEquiv (odd 2) 3).symm
    (0, Pi.single (⟨word .lower .empty, by decide, by decide⟩ : Index (odd 2) 3 .low) 1)) = 2 :=
  lower_order ..

-- No torsion class of higher order is missed in odd or even matrix size.
example (m : ℕ) (n : ℤ) (x : (chains (groupShape m)).homology n) (hx : IsOfFinAddOrder x) :
    (2 : ℕ) • x = 0 := (torsion_coordinates _ n x).2.mp hx

-- The size-two case adds the one-dimensional free coordinate to the point model.
example : Fintype.card (Index (groupShape 1) 1 .free) = 1 ∧
    Fintype.card (Index (groupShape 1) 1 .low) = 0 := by decide +kernel

-- Reading a native cycle before passing to homology retains the parity of its lower-end terms.
example (z : (chains (odd 2)).cycles 5) (i : Index (odd 2) 5 .low) :
    ((homologyEquiv (odd 2) 5) ((chains (odd 2)).homologyπ 5 z)).2 i =
      (((basisChange (odd 2)).symm ((chains (odd 2)).iCycles 5 z).val i.val : ℤ) : ZMod 2) := by
  rw [homologyEquiv_cycle]; rfl

-- The unpaired highest odd slot can have the same weight as an existing full pair:
-- SO(4) has two independent free degree-three classes, not just one.
example : Fintype.card (Index (even 1) 3 .free) = 2 ∧
    Fintype.card (Index (even 1) 4 .low) = 1 := by decide +kernel

-- The unpaired odd prefix reverses the incidence sign on the lower block.
example : let u : V (even 1) := Pi.single (true, Slot.upper, ()) 1
    (2 : ℤ) * half (even 1) u (true, Slot.lower, ()) = -2 := by decide +kernel

-- Interior and stabilizer cannot be confused: the last-column chart inverts its moving factor.
example (k : ℕ) (x : Reflection.Away k) (h : Reflection.Fixed k) :
    Reflection.lastCol k (((Reflection.movingChart k).symm (x,h)).val) = x.val.val := by
  let g := (Reflection.movingChart k).symm (x,h)
  change Reflection.lastCol k g.val = x.val.val
  rw [← Reflection.movingChart_column k g]
  exact congrArg (fun p : Reflection.Away k × Reflection.Fixed k => p.1.val.val)
    ((Reflection.movingChart k).apply_symm_apply _)

example (k : ℕ) (v : ℕ → {x : Reflection.Vec k // x ≠ 0}) :
    Reflection.lastCol k (Reflection.normalWord k v []) = Reflection.pole k :=
  Reflection.fixed_word k v [] (by simp)
