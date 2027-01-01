/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Spread

open MathlibExt.GraphTheory.CayleyReturn

-- Averaging the point mass over the empty set uses the zero convention.
example {G : Type*} [Group G] [DecidableEq G] (x : G) : avg ∅ point x = 0 := by simp [avg]
