/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.RecursiveRootSplitting
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open MathlibExt.Coding.RecursiveRootSplitting Finset

namespace MathlibExtTest.Coding.RecursiveRootSplitting

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Independent choices in two recursive branches.** Over the field of five elements split
four roots $0,1,2,3$ with mask $\{0,1\}$, unit slopes and depth two. Using translations
$0,1,-1$ at the parent, left and right children gives all four singletons after three trials.
Keeping the parent and left keys but changing the right translation to zero leaves a pair
unresolved and reports failure, not a partial root set as a success.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, Appendix D, Algorithm D.7.2, p. 540, uses fresh affine choices
recursively; the particular two-level outcomes are checked here. -/
public theorem separate_children :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F := ZMod 5
    let H : Finset F := {0,1}
    let S : Finset F := {0,1,2,3}
    let child (b : F) : Seed (Fˣ × F) 1 := ((1,b), PUnit.unit, PUnit.unit)
    let u (b : F) : Seed (Fˣ × F) 2 := ((1,0), child 1, child b)
    (run H 2 S (u (-1))).2 = 3 ∧ (run H 2 S (u (-1))).1.length = 4 ∧
      recover H 2 S (u (-1)) = some S ∧ recover H 2 S (u 0) = none := by decide +kernel

-- At the parent key both roots lie outside the mask. A fresh translation on the unchanged
-- right child splits them; recycling the initial key would time out instead.
example : let H : Finset (ZMod 5) := {0,1}
    let S : Finset (ZMod 5) := {2,3}
    let child (b : ZMod 5) : Seed ((ZMod 5)ˣ × ZMod 5) 1 := ((1,b), PUnit.unit, PUnit.unit)
    let u (b : ZMod 5) : Seed ((ZMod 5)ˣ × ZMod 5) 2 := ((1,0), child 0, child b)
    (run H 2 S (u (-1))).2 = 2 ∧ recover H 2 S (u (-1)) = some S ∧ recover H 2 S (u 0) = none := by
  decide +kernel

end MathlibExtTest.Coding.RecursiveRootSplitting
