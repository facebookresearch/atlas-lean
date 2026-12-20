/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CompositionalCoherence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Balance at a community-tree split

At an internal node of a binary tree, only the leaf sets of its two children enter its balance.
Their union need not be the entire tree. We take the left child as the numerator and use
strictly positive compositions, without choosing a replacement for zero counts.

## References

* J. J. Egozcue and V. Pawlowsky-Glahn, “Groups of Parts and Their Balances in Compositional Data
  Analysis”, *Mathematical Geology* 37 (2005), 795–828: balances between groups of parts.
  https://doi.org/10.1007/s11004-005-7381-9
* J. T. Morton et al., “Balance Trees Reveal Microbial Niche Differentiation”, *mSystems* 2
  (2017), e00162-16, “Concept”, Eq. (1): the tree application with the left child as numerator.
  https://doi.org/10.1128/mSystems.00162-16
-/

@[expose] public section

open Finset MathlibExt.Biology.Omics.Normalization MathlibExt.Biology.Omics.CompositionalCoherence

namespace Domains.Biology.Omics.CommunityTreeBalance

/-- The two ordered, disjoint, nonempty sets of leaves below the children of a node. -/
structure OrientedSplit (ι : Type*) where
  left : Finset ι
  right : Finset ι
  left_nonempty : left.Nonempty
  right_nonempty : right.Nonempty
  disjoint : Disjoint left right

namespace OrientedSplit

variable {ι : Type*}

/-- Reverse the orientation of a split by exchanging its two children. -/
def swap (p : OrientedSplit ι) : OrientedSplit ι :=
  ⟨p.right, p.left, p.right_nonempty, p.left_nonempty, p.disjoint.symm⟩

/-- The oriented balance compares the geometric means `g(L)` and `g(R)` of a positive
composition by `√(rs / (r + s)) * log (g(L) / g(R))`, where `r = #L` and `s = #R`. -/
noncomputable def balance (p : OrientedSplit ι) (x : PosComposition ι) : ℝ :=
  let g (s : Finset ι) := (∏ i ∈ s, x.1 i) ^ (1 / (s.card : ℝ))
  Real.sqrt ((p.left.card : ℝ) * p.right.card / (p.left.card + p.right.card : ℝ)) *
    Real.log (g p.left / g p.right)

/-- Equivalently, the balance is the normalized difference of the two within-group
averages of log parts. Each group is averaged using its own cardinality. -/
theorem balance_eq_mean_log_sub (p : OrientedSplit ι) (x : PosComposition ι) :
    p.balance x = Real.sqrt ((p.left.card : ℝ) * p.right.card / (p.left.card + p.right.card : ℝ)) *
      ((∑ i ∈ p.left, Real.log (x.1 i)) / p.left.card -
       (∑ i ∈ p.right, Real.log (x.1 i)) / p.right.card) := by
  have hpos (s : Finset ι) : 0 < ∏ i ∈ s, x.1 i := prod_pos fun i _ => x.2 i
  have hlog (s : Finset ι) : Real.log ((∏ i ∈ s, x.1 i) ^ (1 / (s.card : ℝ))) =
      (∑ i ∈ s, Real.log (x.1 i)) / s.card := by
    rw [Real.log_rpow (hpos s), Real.log_prod fun i _ => (x.2 i).ne']
    ring
  dsimp only [balance]
  rw [Real.log_div (Real.rpow_pos_of_pos (hpos _) _).ne' (Real.rpow_pos_of_pos (hpos _) _).ne',
    hlog, hlog]

/-- Exchanging the numerator and denominator children negates the balance. -/
@[simp] theorem balance_swap (p : OrientedSplit ι) (x : PosComposition ι) :
    p.swap.balance x = -p.balance x := by
  simp only [balance_eq_mean_log_sub, swap, ← mul_neg, neg_sub]
  rw [mul_comm (p.right.card : ℝ), add_comm (p.right.card : ℝ)]

/-- Multiplying every part by the same positive scalar leaves the balance unchanged. -/
@[simp] theorem balance_smul (p : OrientedSplit ι) (t : ℝ) (ht : 0 < t) (x : PosComposition ι) :
    p.balance (x.smul t ht) = p.balance x := by
  have shift (s : Finset ι) (hs : s.Nonempty) :
      (∑ i ∈ s, Real.log ((x.smul t ht).1 i)) / s.card =
        Real.log t + (∑ i ∈ s, Real.log (x.1 i)) / s.card := by
    have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs.card_pos.ne'
    simp only [PosComposition.smul, Pi.smul_apply, smul_eq_mul,
      Real.log_mul ht.ne' (x.2 _).ne', sum_add_distrib, sum_const, nsmul_eq_mul, add_div]
    rw [mul_div_cancel_left₀ _ hc]
  rw [balance_eq_mean_log_sub, shift _ p.left_nonempty, shift _ p.right_nonempty,
    add_sub_add_left_eq_sub, balance_eq_mean_log_sub]

/-- Closing a finite positive composition to total one leaves the balance unchanged. -/
@[simp] theorem balance_closureOp [Fintype ι] [Nonempty ι] (p : OrientedSplit ι)
    (x : PosComposition ι) : p.balance (closureOp x) = p.balance x := by
  rw [closureOp_eq_smul, balance_smul]

end OrientedSplit

end Domains.Biology.Omics.CommunityTreeBalance
