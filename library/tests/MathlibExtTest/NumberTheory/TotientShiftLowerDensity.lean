/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientShiftLowerDensity

open MathlibExt.NumberTheory.ErdosProblem822Wanted

example : 0 < (Set.range fun n : ℕ => n + Nat.totient n).lowerDensity := conjecture_holds

#print axioms MathlibExt.NumberTheory.ErdosProblem822Wanted.conjecture_holds
