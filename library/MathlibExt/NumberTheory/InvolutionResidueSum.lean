/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The sum of nonidentity square roots of one

Over a composite modulus there can be many more square roots of one than the two signs.
Their residues come in pairs under negation. Removing the identity leaves sum minus one.

## References

* H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
  Theorem 1.6(2), pp. 2 and 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1).
-/

namespace MathlibExt.NumberTheory

open Finset

/-- **Sum of residues of order two.** For every modulus $m>2$, the sum of all units of
multiplicative order exactly two is $-1$ modulo $m$. This includes noncyclic unit groups.

Source: H. Zhong and T. Cai, *A generalization of a result of Gauss on primitive root*,
Theorem 1.6(2), p. 2 and proof on p. 5, [arXiv:1911.08176v1](https://arxiv.org/abs/1911.08176v1). -/
public theorem sum_units_order_two (m : ℕ) [NeZero m] (hm : 2 < m) :
    ∑ x ∈ univ.filter (fun x : (ZMod m)ˣ ↦ orderOf x = 2), (x : ZMod m) = -1 := by
  classical
  have : Fact (2 < m) := ⟨hm⟩
  let S := univ.filter (fun x : (ZMod m)ˣ ↦ x ^ 2 = 1)
  have h1 : (1 : (ZMod m)ˣ) ∈ S := mem_filter.mpr ⟨mem_univ _, one_pow 2⟩
  have hs : ∑ x ∈ S, (x : ZMod m) = 0 := by
    refine sum_involution (fun x _ ↦ -x) (fun x _ ↦ by simp) ?_ ?_ (fun x _ ↦ neg_neg x)
    · intro x _ _ he
      have H : (-1 : (ZMod m)ˣ) = 1 := mul_right_cancel
        (show (-1 : (ZMod m)ˣ) * x = 1 * x by simpa using he)
      exact ZMod.neg_one_ne_one (congrArg Units.val H)
    · intro x hx; exact mem_filter.mpr ⟨mem_univ _, (neg_sq x).trans (mem_filter.mp hx).2⟩
  have hset : univ.filter (fun x : (ZMod m)ˣ ↦ orderOf x = 2) = S.erase 1 := by
    ext x; simp [S, orderOf_eq_prime_iff, and_comm]
  rw [hset]
  simpa only [Units.val_one, ← eq_neg_iff_add_eq_zero] using (sum_erase_add _ _ h1).trans hs

end MathlibExt.NumberTheory
