/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Prime-adic valuation of rational products

For a prime `p`, the valuation of a finite product of nonzero rationals, over a finset or a
multiset, is the sum of the valuations of its factors.
-/

namespace MetaMathlibExt

public section

/-- **Valuation of a finite product.** At a prime `p`, the `p`-adic valuation of a finite
product of nonzero rationals is the sum of the valuations of its factors. -/
theorem padicValRat_finset_prod {ι : Type*} (p : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Valuation of a multiset product.** At a prime $p$, the $p$-adic valuation of the product of a
finite multiset $s$ of nonzero rationals is the sum of the valuations of its elements, counted with
multiplicity: $v_p\left(\prod_{x \in s} x\right) = \sum_{x \in s} v_p(x)$.

Source: derived here. -/
theorem padicValRat_multiset_prod (p : ℕ) [Fact p.Prime] (s : Multiset ℚ)
    (hs : ∀ x ∈ s, x ≠ 0) : padicValRat p s.prod = (s.map (padicValRat p)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      padicValRat.mul (hs a (Multiset.mem_cons_self a s))
        (Multiset.prod_ne_zero fun h => hs 0 (Multiset.mem_cons_of_mem h) rfl),
      ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)]

end

end MetaMathlibExt
