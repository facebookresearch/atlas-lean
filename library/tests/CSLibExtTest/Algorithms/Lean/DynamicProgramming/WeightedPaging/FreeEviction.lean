/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DynamicProgramming.WeightedPaging.FreeEviction

/-! A page may be dropped after service, but must fit alongside every other retained page then. -/

namespace Cslib.Algorithms.Lean.WeightedPaging.TestsFreeEviction
open Cslib.Algorithms.Lean.OfflineCaching

example : FreeTrace 1 (fun p : ℕ => p+1) {0} [1] 2 := by
  exact FreeTrace.cons (p := 1) (d := ∅) (s := {0}) (v := 0) (by decide) (by decide) (.nil _)
example : ¬ (insert 1 ({0} : Finset ℕ)).card ≤ 1 := by decide
example (k h : ℕ) (hk : 0 < k) (le : k ≤ h) {xs : List ℕ} {a b e f s t}
    (small : solve k (fun i => i+1) [] xs = some (a,e,s))
    (large : solve h (fun i => i+1) [] xs = some (b,f,t)) : b ≤ a :=
  resource_mono hk le (fun _ => Nat.zero_le _) (Finset.Subset.refl _) small large

end Cslib.Algorithms.Lean.WeightedPaging.TestsFreeEviction
