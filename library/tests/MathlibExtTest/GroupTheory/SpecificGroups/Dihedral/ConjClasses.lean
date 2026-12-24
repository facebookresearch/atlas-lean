/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecificGroups.Dihedral.ConjClasses

/-!
# Tests for the conjugacy classes of dihedral groups

* $D_4$ ($m = 2$): the singleton of the half-turn $r^2$ is a class, the two classes of
  reflections are $\{s, r^2 s\}$ and $\{r s, r^3 s\}$, and they are different.
* $D_2$ ($m = 1$, below the source's range): the reflections $s$ and $r s$ are alone in their
  classes, since this group is abelian.
* $D_3$ ($m = 1$): the three reflections form one class.
* $D_1$ ($m = 0$, below the source's range): the reflection $s$ is alone in its class.
* The source's statements apply to $D_6$ and $D_5$.
-/

open DihedralGroup BurnsidePaqb

namespace MathlibExtTest.GroupTheory.SpecificGroups.Dihedral.ConjClasses

/-- In $D_4$ the half-turn $r^2$ is alone in its conjugacy class. -/
example : ({r 2} : Finset (DihedralGroup (2 * 2))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 2))) := by
  rw [(range_conjClass_two_mul 2 0).1]
  left; left; right
  decide

/-- In $D_4$ the reflections $s$ and $r^2 s$ form a conjugacy class. -/
example : ({sr 0, sr 2} : Finset (DihedralGroup (2 * 2))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 2))) := by
  rw [(range_conjClass_two_mul 2 0).1]
  right; left
  decide

/-- In $D_4$ the reflections $r s$ and $r^3 s$ form a conjugacy class. -/
example : ({sr 1, sr 3} : Finset (DihedralGroup (2 * 2))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 2))) := by
  rw [(range_conjClass_two_mul 2 0).1]
  right; right
  decide

/-- In $D_2$ the reflection $r s$ is alone in its conjugacy class. -/
example : ({sr 1} : Finset (DihedralGroup (2 * 1))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 1))) := by
  rw [(range_conjClass_two_mul 1 0).1]
  right; right
  decide

/-- In $D_3$ the three reflections form one conjugacy class. -/
example : ({sr 0, sr 1, sr 2} : Finset (DihedralGroup (2 * 1 + 1))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 1 + 1))) := by
  rw [range_conjClass_two_mul_add_one 1 0]
  right
  decide

/-- In $D_1$ the reflection $s$ is alone in its conjugacy class. -/
example : ({sr 0} : Finset (DihedralGroup (2 * 0 + 1))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 0 + 1))) := by
  rw [range_conjClass_two_mul_add_one 0 0]
  right
  decide

/-- The source's statement for even rotation order applies to $D_6$, whose two classes of
reflections differ. -/
example : (Finset.range 3).image (fun j => r 1 ^ (2 * j) * sr (0 : ZMod (2 * 3))) ≠
    (Finset.range 3).image (fun j => r 1 ^ (2 * j + 1) * sr (0 : ZMod (2 * 3))) :=
  (range_conjClass_two_mul_of_two_le (m := 3) (by norm_num) 0).2

/-- The source's statement for odd rotation order applies to $D_5$. -/
example : ({sr 0, sr 1, sr 2, sr 3, sr 4} : Finset (DihedralGroup (2 * 2 + 1))) ∈
    Set.range (conjClass (G := DihedralGroup (2 * 2 + 1))) := by
  rw [range_conjClass_two_mul_add_one_of_one_le (m := 2) (by norm_num) 0]
  right
  decide

end MathlibExtTest.GroupTheory.SpecificGroups.Dihedral.ConjClasses
