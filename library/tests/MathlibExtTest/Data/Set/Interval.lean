/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Interval
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

-- Normal API use: set–interval intersections are fintypes.
noncomputable example (S : Set ℕ) (a b : ℕ) : Fintype (S ∩ Set.Icc a b : Set ℕ) :=
  inferInstance

-- On a locally finite order without `OrderBot`, arbitrary sets still get the fallback.
noncomputable example (S : Set ℤ) (a b : ℤ) : Fintype (S ∩ Set.Icc a b : Set ℤ) :=
  inferInstance

-- Decidable membership should select Mathlib's computable instance, not the fallback.
example (S : Set ℕ) [DecidablePred (· ∈ S)] (a b : ℕ) :
    (inferInstance : Fintype (S ∩ Set.Icc a b : Set ℕ)) =
      Set.fintypeInterOfRight S (Set.Icc a b) := rfl

noncomputable example (S : Set ℕ) (b : ℕ) : Fintype (S ∩ Set.Iio b : Set ℕ) :=
  inferInstance
