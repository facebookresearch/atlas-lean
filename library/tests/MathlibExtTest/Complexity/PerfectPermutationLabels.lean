/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PerfectPermutationLabels
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset

example (rootPerm : Equiv.Perm Bool) := perfect_permutation_labels
  (V := Unit) (E := Unit) (L := Bool) (fun _ => ()) (fun _ => ()) (fun _ => rootPerm)
  () (fun _ => Equiv.refl Bool) rfl (by intro x H start _; cases x; exact start)
