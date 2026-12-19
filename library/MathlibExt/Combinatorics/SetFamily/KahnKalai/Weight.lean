/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The `p`-biased product measure as finite sums

Identities for the weights `KahnKalai.bweight p W = p ^ |W| * (1 - p) ^ |X \ W|` on the subsets
of a finite type: they sum to `1`, the union of independent `a`- and `b`-biased subsets is
`(1 - (1 - a) (1 - b))`-biased, and the probability of containing a member of a family is
monotone in `p`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

-- The `p`-biased weights are nonnegative for `p ∈ [0, 1]`.
theorem bweight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset X) :
    0 ≤ bweight p W :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.2 hp1) _)

-- The `p`-biased weights of all subsets sum to `1`.
theorem sum_bweight (p : ℝ) : ∑ W : Finset X, bweight p W = 1 := by
  have h := sum_pow_mul_eq_add_pow p (1 - p) (univ : Finset X)
  rw [add_sub_cancel, one_pow, powerset_univ] at h
  rw [← h]
  refine sum_congr rfl fun W _ => ?_
  simp [bweight, card_compl]

private theorem bweight_eq_prod (p : ℝ) (W : Finset X) :
    bweight p W = ∏ x, if x ∈ W then p else 1 - p := by
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, bweight]
  simp [filter_not, compl_eq_univ_sdiff]

private theorem sum_union_eq (a b : ℝ) (W : Finset X) :
    ∑ A, ∑ B, (if A ∪ B = W then bweight a A * bweight b B else 0) =
      bweight (1 - (1 - a) * (1 - b)) W := by
  have hfac : ∀ x : X, (if x ∈ W then 1 - (1 - a) * (1 - b) else 1 - (1 - (1 - a) * (1 - b))) =
      ∑ st : Bool × Bool, (if st.1 then a else 1 - a) * (if st.2 then b else 1 - b) *
        (if (st.1 || st.2) = decide (x ∈ W) then 1 else 0) := by
    intro x
    by_cases hx : x ∈ W <;> simp [hx, Fintype.sum_prod_type]
    ring
  rw [bweight_eq_prod, prod_congr rfl fun x _ => hfac x, Fintype.prod_sum,
    ← Fintype.sum_prod_type']
  let e : (X → Bool × Bool) ≃ Finset X × Finset X :=
    { toFun := fun φ => (univ.filter fun x => (φ x).1, univ.filter fun x => (φ x).2)
      invFun := fun AB x => (decide (x ∈ AB.1), decide (x ∈ AB.2))
      left_inv := fun φ => by funext x; simp
      right_inv := fun AB => by ext x <;> simp }
  refine (Fintype.sum_equiv e _ _ fun φ => ?_).symm
  rw [prod_mul_distrib, prod_mul_distrib, prod_boole, bweight_eq_prod, bweight_eq_prod]
  simp only [e, Equiv.coe_fn_mk, mem_filter, mem_univ, true_and]
  rw [mul_ite, mul_one, mul_zero]
  refine if_congr ?_ rfl rfl
  simp only [Finset.ext_iff, mem_union, mem_filter, mem_univ, true_and, forall_const]
  refine forall_congr' fun i => ?_
  cases (φ i).1 <;> cases (φ i).2 <;> by_cases hi : i ∈ W <;> simp [hi]

/-- **Unions of independent biased subsets.** For reals $a$ and $b$ and every function $f$ on
the subsets of $X$,
$\sum_W w_{1-(1-a)(1-b)}(W) f(W) = \sum_A \sum_B w_a(A) w_b(B) f(A \cup B)$; for
$a, b \in [0, 1]$, the union of independent $a$- and $b$-biased random subsets is
$(1 - (1 - a)(1 - b))$-biased. -/
theorem sum_bweight_union (a b : ℝ) (f : Finset X → ℝ) :
    ∑ W, bweight (1 - (1 - a) * (1 - b)) W * f W =
      ∑ A, ∑ B, bweight a A * bweight b B * f (A ∪ B) := by
  have key : ∀ A B : Finset X, bweight a A * bweight b B * f (A ∪ B) =
      ∑ W, (if A ∪ B = W then bweight a A * bweight b B else 0) * f W := by
    intro A B
    simp [ite_mul]
  simp_rw [key]
  conv_rhs => arg 2; ext A; rw [sum_comm]
  rw [sum_comm]
  simp_rw [← sum_mul, sum_union_eq]

-- `upProb` as a weighted sum of an indicator.
theorem upProb_eq_sum (p : ℝ) (H : Finset (Finset X)) :
    upProb p H = ∑ W, bweight p W * (if ∃ S ∈ H, S ⊆ W then 1 else 0) := by
  simp [upProb, sum_filter]

-- `upProb` is nonnegative for `p ∈ [0, 1]`.
theorem upProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : Finset (Finset X)) :
    0 ≤ upProb p H :=
  sum_nonneg fun W _ => bweight_nonneg hp0 hp1 W

-- `upProb` is at most `1` for `p ∈ [0, 1]`.
theorem upProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : Finset (Finset X)) :
    upProb p H ≤ 1 := by
  rw [← sum_bweight (X := X) p]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun W _ _ => bweight_nonneg hp0 hp1 W

-- At `p = 0` the random subset is empty.
theorem upProb_zero (H : Finset (Finset X)) :
    upProb 0 H = if (∅ : Finset X) ∈ H then 1 else 0 := by
  have h0 : ∀ W : Finset X, bweight 0 W = if W = ∅ then 1 else 0 := by
    intro W
    simp [bweight, zero_pow_eq, card_eq_zero]
  simp [upProb, h0, subset_empty]

/-- **Monotonicity in p.** For $0 \le p \le p' \le 1$,
$\Pr_p[W \supseteq S \text{ for some } S \in H] \le
\Pr_{p'}[W \supseteq S \text{ for some } S \in H]$. -/
theorem upProb_mono {p p' : ℝ} (hp0 : 0 ≤ p) (hpp' : p ≤ p') (hp'1 : p' ≤ 1)
    (H : Finset (Finset X)) : upProb p H ≤ upProb p' H := by
  rcases (hpp'.trans hp'1).eq_or_lt with h1 | h1
  · rw [show p' = p by linarith]
  have h1p : 0 < 1 - p := by linarith
  set b := (p' - p) / (1 - p) with hb
  have hb0 : 0 ≤ b := div_nonneg (by linarith) h1p.le
  have hb1 : b ≤ 1 := (div_le_one h1p).2 (by linarith)
  have hp' : 1 - (1 - p) * (1 - b) = p' := by
    rw [hb]
    field_simp
    ring
  have hmono : ∀ A B : Finset X, ((if ∃ S ∈ H, S ⊆ A then 1 else 0) : ℝ) ≤
      if ∃ S ∈ H, S ⊆ A ∪ B then 1 else 0 := by
    intro A B
    by_cases h : ∃ S ∈ H, S ⊆ A
    · have h' : ∃ S ∈ H, S ⊆ A ∪ B := by
        obtain ⟨S, hS, hSA⟩ := h
        exact ⟨S, hS, hSA.trans subset_union_left⟩
      simp only [h, h', ite_true, le_refl]
    · simp only [h, ite_false]
      split_ifs <;> norm_num
  rw [upProb_eq_sum, upProb_eq_sum, ← hp', sum_bweight_union p b]
  calc ∑ W, bweight p W * (if ∃ S ∈ H, S ⊆ W then 1 else 0)
      = ∑ A, ∑ B, bweight p A * bweight b B * (if ∃ S ∈ H, S ⊆ A then 1 else 0) := by
        simp_rw [mul_right_comm (bweight p _) (bweight b _), ← mul_sum, sum_bweight, mul_one]
    _ ≤ _ := sum_le_sum fun A _ => sum_le_sum fun B _ => mul_le_mul_of_nonneg_left (hmono A B)
        (mul_nonneg (bweight_nonneg hp0 h1.le A) (bweight_nonneg hb0 hb1 B))

end KahnKalai
