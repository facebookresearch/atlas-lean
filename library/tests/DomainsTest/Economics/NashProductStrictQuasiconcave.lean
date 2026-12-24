/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.NashProductStrictQuasiconcave
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

/-! # Tests for the strict quasi-concavity of the Nash product -/

namespace DomainsTest.Economics.NashProductStrictQuasiconcave

open MathlibExt.GameTheory.NashBargainingSolution

/-- On the whole plane, which is not compact, the Nash product relative to the origin is strictly
quasi-concave on the open positive quadrant. -/
example :
    MathlibExt.Economics.Consumer.StrictQuasiconcaveOn
      {s ∈ (Set.univ : Set (ℝ × ℝ)) | (0 : ℝ × ℝ).1 < s.1 ∧ (0 : ℝ × ℝ).2 < s.2}
      fun s : ℝ × ℝ ↦ (s.1 - (0 : ℝ × ℝ).1) * (s.2 - (0 : ℝ × ℝ).2) :=
  strictQuasiconcaveOn_nashProduct_of_convex convex_univ 0

/-- The unit square with disagreement point the origin satisfies the hypotheses, and the
conclusion compares the Nash product at the midpoint of `(1, 1/4)` and `(1/4, 1)` with the products
at these two points. -/
example :
    min ((fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0)) (1, 1 / 4))
        ((fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0)) (1 / 4, 1)) <
      (fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0))
        ((1 / 2 : ℝ) • ((1 : ℝ), (1 / 4 : ℝ)) + (1 / 2 : ℝ) • ((1 / 4 : ℝ), (1 : ℝ))) := by
  have hS : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hd : ((0 : ℝ), (0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by norm_num
  have hstrict : ∃ s ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1,
      ((0 : ℝ), (0 : ℝ)).1 < s.1 ∧ ((0 : ℝ), (0 : ℝ)).2 < s.2 :=
    ⟨(1, 1), by norm_num, by norm_num, by norm_num⟩
  obtain ⟨-, h⟩ := strictQuasiconcaveOn_nashProduct hS hconv hd hstrict
  exact @h ((1 : ℝ), (1 / 4 : ℝ)) (by norm_num) ((1 / 4 : ℝ), (1 : ℝ)) (by norm_num)
    (by norm_num [Prod.ext_iff]) (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)

/-- The product at that midpoint is `25/64`, and at `(1, 1/4)` it is `1/4`. -/
example :
    (fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0))
        ((1 / 2 : ℝ) • ((1 : ℝ), (1 / 4 : ℝ)) + (1 / 2 : ℝ) • ((1 / 4 : ℝ), (1 : ℝ))) = 25 / 64 ∧
      (fun s : ℝ × ℝ ↦ (s.1 - 0) * (s.2 - 0)) (1, 1 / 4) = 1 / 4 := by
  norm_num

end DomainsTest.Economics.NashProductStrictQuasiconcave
