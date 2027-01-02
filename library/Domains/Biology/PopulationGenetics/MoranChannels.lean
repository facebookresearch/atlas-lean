/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Tactic.DeriveFintype

/-!
# Channels of the two-type Moran model
-/

@[expose] public section

namespace WantedExt.Biology.MoranGraphicalRepresentationWanted

/-- A graphical channel on `N` individuals: a neutral arrow from a tail to a tip, a selective
arrow from a tail to a tip, or a mutation mark at an individual with a destination type `0` or
`1`. Arrows from an individual to itself are included. -/
inductive Channel (N : ℕ)
  | neutral (tail tip : Fin N)
  | selective (tail tip : Fin N)
  | mutation (individual : Fin N) (type : Fin 2)
  deriving DecidableEq, Fintype

instance (N : ℕ) : MeasurableSpace (Channel N) := ⊤

end WantedExt.Biology.MoranGraphicalRepresentationWanted
