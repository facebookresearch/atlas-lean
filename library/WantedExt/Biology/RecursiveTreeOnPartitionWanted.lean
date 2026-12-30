/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Setoid.Partition

/-!
# Recursive trees on partition blocks

A recursive tree is represented by the choice of a parent for each non-root block.
-/

namespace WantedExt.Biology.RecursiveTreeOnPartitionWanted

/-- **Recursive trees on partition blocks.** Let `blocks` be a nonempty partition of a finite
set `A` of positive integers. Order the blocks by their least elements. The root is the block
containing the least element of `A`. A tree assigns each non-root block a parent block whose
least element is smaller than its own. For a one-block partition the sole tree has no parent
assignments.

Source: [N. Berestycki, *Recent progress in coalescent theory* (§1.1 and §6.1.1, Definition 6.3,
numbering as in arXiv:0909.3985) (not read; unverified)][berestycki2009coalescent]. -/
public abbrev RecursiveTree {A : Finset ℕ+} (blocks : Finset (Finset A))
    (_hPartition : Setoid.IsPartition
      ((fun B : Finset A => (B : Set A)) '' (blocks : Set (Finset A))))
    (_hNonempty : blocks.Nonempty) :=
  (child : ↥(blocks.filter fun B => B.min ≠ (Finset.univ : Finset A).min)) →
    ↥(blocks.filter fun parent => parent.min < child.val.min)

end WantedExt.Biology.RecursiveTreeOnPartitionWanted
