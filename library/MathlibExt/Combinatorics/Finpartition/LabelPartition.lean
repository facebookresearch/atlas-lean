/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Setoid.Basic

namespace Finpartition

/-- The partition of a finite type into the nonempty fibres of a labelling. -/
@[expose] public def labelPartition {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (lab : V → L) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofSetoid (Setoid.ker lab)

end Finpartition
