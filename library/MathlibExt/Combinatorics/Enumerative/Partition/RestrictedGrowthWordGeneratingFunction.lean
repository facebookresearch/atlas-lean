/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Order
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-! # Restricted-growth word multivariate generating function

This file proves the product formula for the multivariate generating function of
restricted-growth words with prescribed letter multiplicities.
-/

@[expose] public section

namespace MetaMathlibExt

private def rgwFrom (m : ℕ) {n k : ℕ} (u : Fin n → Fin k) : Prop :=
  ∀ i : Fin n, (u i : ℕ) ≤ m ∨ ∃ j : Fin n, j < i ∧ (u i : ℕ) ≤ (u j : ℕ) + 1

private noncomputable def rgwCount (k n m : ℕ) (e : Fin k → ℕ) : ℕ :=
  Nat.card {u : Fin n → Fin k //
    rgwFrom m u ∧ ∀ a : Fin k, Nat.card {i : Fin n // u i = a} = e a}

private theorem rgw_from_cons_iff (k n m : ℕ) (a : Fin k) (w : Fin n → Fin k) :
    rgwFrom m (Fin.cons (α := fun _ => Fin k) a w) ↔
      (a : ℕ) ≤ m ∧ rgwFrom (max m ((a : ℕ) + 1)) w := by
  simp [rgwFrom, Fin.forall_fin_succ, Fin.exists_fin_succ, le_max_iff, or_assoc]

private theorem rgw_card_cons_fiber (k n : ℕ) (a b : Fin k) (w : Fin n → Fin k) :
    Nat.card {i : Fin (n+1) // Fin.cons (α := fun _ => Fin k) a w i = b} =
      (if a = b then 1 else 0) + Nat.card {i : Fin n // w i = b} := by
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fin.card_filter_univ_succ']
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]

private theorem rgw_count_zero (k m : ℕ) (e : Fin k → ℕ) :
    rgwCount k 0 m e = (if ∀ a, e a = 0 then 1 else 0) := by
  simp only [rgwCount, rgwFrom, IsEmpty.forall_iff, true_and, Nat.card_of_isEmpty, @eq_comm ℕ 0]
  by_cases h : ∀ a, e a = 0 <;> simp [h]

private theorem rgw_fiber_pred_pos (k n m : ℕ) (e : Fin k → ℕ) (a : Fin k)
    (ha : (a : ℕ) ≤ m) (he : 1 ≤ e a) (w : Fin n → Fin k) :
    (rgwFrom m (Fin.cons (α := fun _ => Fin k) a w) ∧
      ∀ b, Nat.card {i : Fin (n+1) // Fin.cons (α := fun _ => Fin k) a w i = b} = e b) ↔
    (rgwFrom (max m ((a : ℕ) + 1)) w ∧
      ∀ b, Nat.card {i : Fin n // w i = b} = Function.update e a (e a - 1) b) := by
  simp only [rgw_from_cons_iff, ha, true_and, rgw_card_cons_fiber]
  refine and_congr_right' (forall_congr' fun b => ?_)
  by_cases hab : a = b
  · subst b
    simp only [Function.update_self, ↓reduceIte]
    omega
  · simp [hab, Ne.symm hab]

private theorem rgw_count_succ (k n m : ℕ) (e : Fin k → ℕ) :
    rgwCount k (n+1) m e = ∑ a : Fin k,
      (if (a : ℕ) ≤ m ∧ 1 ≤ e a then
        rgwCount k n (max m ((a : ℕ)+1)) (Function.update e a (e a - 1)) else 0) := by
  let cons := Fin.consEquiv (n := n) fun _ => Fin k
  let splitWord (p : (Fin (n+1) → Fin k) → Prop) :=
    (Equiv.subtypeEquivOfSubtype (p := p) cons).symm.trans
      (Equiv.subtypeProdEquivSigmaSubtype fun a w => p (cons (a, w)))
  rw [rgwCount, Nat.card_congr (splitWord _), Nat.card_sigma]
  simp only [cons, Fin.consEquiv_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split
  next h =>
    exact Nat.card_congr (Equiv.subtypeEquivRight (rgw_fiber_pred_pos k n m e a h.1 h.2))
  next h =>
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨?_⟩
    rintro ⟨w, hgr, hmul⟩
    refine h ⟨((rgw_from_cons_iff k n m a w).mp hgr).1, ?_⟩
    rw [← hmul a, rgw_card_cons_fiber, ite_eq_left rfl]
    exact Nat.le_add_right _ _

private def rgwShift (k m : ℕ) (c : Fin k →₀ ℕ) : Fin k → ℕ :=
  fun a => c a + (if m ≤ (a : ℕ) then 1 else 0)

private theorem rgw_shift_update_lt (k m : ℕ) (c : Fin k →₀ ℕ) (a : Fin k)
    (h : (a : ℕ) < m) :
    Function.update (rgwShift k m c) a (rgwShift k m c a - 1) =
      rgwShift k m (c - Finsupp.single a (1 : ℕ)) := by
  funext b
  by_cases hab : b = a
  · subst b
    simp [rgwShift, h.not_ge]
  · simp [rgwShift, hab, Finsupp.single_eq_of_ne hab]

private theorem rgw_shift_update_eq (k m : ℕ) (c : Fin k →₀ ℕ) (a : Fin k)
    (hm : (a : ℕ) = m) :
    Function.update (rgwShift k m c) a (rgwShift k m c a - 1) =
      rgwShift k (m + 1) c := by
  funext b
  by_cases hab : b = a
  · subst b
    simp [rgwShift, hm]
  · have hne : (b : ℕ) ≠ a := mt Fin.ext hab
    have hmb : m ≤ (b : ℕ) ↔ m + 1 ≤ (b : ℕ) := by omega
    simp [Function.update_of_ne hab, rgwShift, hmb]

private noncomputable def rgwCoeff (k m : ℕ) (c : Fin k →₀ ℕ) : ℕ :=
  rgwCount k ((k - m) + c.degree) m (rgwShift k m c)

private theorem rgw_count_succ_term (k m : ℕ) (c : Fin k →₀ ℕ) (n' : ℕ)
    (hlen : n' + 1 = (k - m) + c.degree) (a : Fin k) :
    (if (a : ℕ) ≤ m ∧ 1 ≤ rgwShift k m c a then
      rgwCount k n' (max m ((a : ℕ) + 1))
        (Function.update (rgwShift k m c) a (rgwShift k m c a - 1)) else 0) =
    (if (a : ℕ) < m ∧ 1 ≤ c a then rgwCoeff k m (c - Finsupp.single a (1 : ℕ))
      else 0) +
    (if (a : ℕ) = m then rgwCoeff k (m + 1) c else 0) := by
  rcases lt_trichotomy (a : ℕ) m with h | h | h
  · rw [rgw_shift_update_lt k m c a h, max_eq_left (Nat.succ_le_of_lt h)]
    have ha : rgwShift k m c a = c a := by simp [rgwShift, h.not_ge]
    simp only [ha, h, h.le, h.ne, true_and, ite_false, add_zero]
    split
    next hc =>
      have hd : (c - Finsupp.single a 1).degree + 1 = c.degree := by
        rw [Finsupp.degree_eq_weight_one]
        exact Finsupp.weight_sub_single_add (Nat.one_le_iff_ne_zero.mp hc)
      rw [← hd, ← add_assoc] at hlen
      rw [Nat.succ.inj hlen, rgwCoeff]
    next => rfl
  · have hn : n' = k - (m + 1) + c.degree := by omega
    rw [rgw_shift_update_eq k m c a h, hn]
    simp [rgwCoeff, rgwShift, h]
  · simp [h.not_ge, h.not_gt, h.ne']

private theorem rgw_sum_ite_eq (k m : ℕ) (F : ℕ) :
    (∑ a : Fin k, (if (a : ℕ) = m then F else 0)) = (if m < k then F else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i = m then F else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_range]

private theorem rgw_coeff_rec (k m : ℕ) (hm : m ≤ k) (c : Fin k →₀ ℕ) :
    rgwCoeff k m c =
      (∑ a : Fin k, (if (a : ℕ) < m ∧ 1 ≤ c a then
        rgwCoeff k m (c - Finsupp.single a (1 : ℕ)) else 0))
      + (if m < k then rgwCoeff k (m + 1) c else (if c = 0 then 1 else 0)) := by
  cases hlen : k - m + c.degree with
  | zero =>
    obtain ⟨hkm, hc⟩ := Nat.add_eq_zero_iff.mp hlen
    have hmk := hm.antisymm (Nat.sub_eq_zero_iff_le.mp hkm)
    have hc0 := (Finsupp.degree_eq_zero_iff c).mp hc
    subst m c
    simp [rgwCoeff, rgw_count_zero, rgwShift, Fin.is_lt]
  | succ n =>
    rw [rgwCoeff, hlen, rgw_count_succ,
      Finset.sum_congr rfl (fun a _ => rgw_count_succ_term k m c n hlen.symm a),
      Finset.sum_add_distrib, rgw_sum_ite_eq]
    split
    next => rfl
    next hmk =>
      have hc : c ≠ 0 := by
        rintro rfl
        simp [Nat.sub_eq_zero_of_le (le_of_not_gt hmk)] at hlen
      rw [ite_eq_right hc]

private noncomputable def rgwSeries (k m : ℕ) : MvPowerSeries (Fin k) ℚ :=
  fun c => ((rgwCoeff k m c : ℕ) : ℚ)

private noncomputable def rgwPartialSum (k m : ℕ) : MvPowerSeries (Fin k) ℚ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => (i : ℕ) < m), MvPowerSeries.X i

private theorem rgw_series_eq (k m : ℕ) (hm : m ≤ k) :
    rgwSeries k m = rgwPartialSum k m * rgwSeries k m +
      (if m < k then rgwSeries k (m + 1) else 1) := by
  apply MvPowerSeries.ext
  intro c
  rw [map_add, rgwPartialSum, Finset.sum_mul, map_sum, Finset.sum_filter,
    apply_ite (MvPowerSeries.coeff c), MvPowerSeries.coeff_one]
  simp only [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, Finsupp.single_le_iff,
    one_mul, ← ite_and]
  have h := congrArg (Nat.cast : ℕ → ℚ) (rgw_coeff_rec k m hm c)
  push_cast at h
  exact h

private theorem rgw_series_eq_mul_inv (k m : ℕ) (hm : m ≤ k) :
    rgwSeries k m = (if m < k then rgwSeries k (m + 1) else 1) *
      (1 - rgwPartialSum k m)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp [rgwPartialSum]), mul_sub, mul_one,
    mul_comm, sub_eq_iff_eq_add']
  exact rgw_series_eq k m hm

private theorem rgw_series_eq_prod (k m : ℕ) (hm : m ≤ k) :
    rgwSeries k m = ∏ j ∈ Finset.Ico m (k + 1), (1 - rgwPartialSum k j)⁻¹ := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [rgw_series_eq_mul_inv k k le_rfl, Finset.prod_eq_prod_Ico_succ_bot (Nat.lt_succ_self k)]
    simp
  | of_succ m h ih =>
    rw [rgw_series_eq_mul_inv k m h.le, ite_eq_left h, ih,
      Finset.prod_eq_prod_Ico_succ_bot (Nat.lt_succ_of_lt h), mul_comm]

private theorem rgw_prod_reindex (k : ℕ) :
    (∏ j ∈ Finset.Ico 0 (k + 1), (1 - rgwPartialSum k j)⁻¹) =
    ∏ j : Fin k, (1 - ∑ i ∈ Finset.Iic j, MvPowerSeries.X i)⁻¹ := by
  have hP0 : rgwPartialSum k 0 = 0 := by simp [rgwPartialSum]
  rw [← Finset.range_eq_Ico, Finset.prod_range_succ' _ k, hP0, sub_zero, inv_one, mul_one,
    ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hfilter : Finset.univ.filter (fun i : Fin k => (i : ℕ) < (j : ℕ) + 1) = Finset.Iic j := by
    ext i
    simp
  rw [rgwPartialSum, hfilter]

private theorem rgw_wanted_lhs_eq (k : ℕ) :
    ((fun d : Fin k →₀ ℕ =>
      (Nat.card {
        u : Fin (k + d.sum fun _ m => m) → Fin k //
          (∀ i, (u i : ℕ) = 0 ∨
            ∃ j, j < i ∧ (u i : ℕ) ≤ (u j : ℕ) + 1) ∧
          ∀ a, Nat.card {i : Fin (k + d.sum fun _ m => m) // u i = a} = d a + 1
      } : ℚ)) : MvPowerSeries (Fin k) ℚ) = rgwSeries k 0 := by
  funext d
  simp only [rgwSeries, rgwCoeff, Nat.sub_zero, rgwCount, rgwFrom, Nat.le_zero,
    rgwShift, Nat.zero_le, ↓reduceIte]
  rfl

/-- **Restricted-growth word generating function.** Fix $k \ge 0$. A word $u_1 u_2 \cdots u_n$
in the letters $1, \dots, k$ is a restricted-growth word if for every $i$, either $u_i = 1$ or
$u_i \le u_j + 1$ for some $j < i$ (so a nonempty such word begins with $1$). For
$d = (d_1, \dots, d_k) \in \mathbb{N}^k$, let $r(d)$ be the number of restricted-growth words in
which each letter $a$ occurs exactly $d_a + 1$ times. Then, in the ring of formal power series
in $x_1, \dots, x_k$ over $\mathbb{Q}$,

$$\sum_{d} r(d)\, x_1^{d_1} \cdots x_k^{d_k} = \prod_{j=1}^{k} (1 - x_1 - \cdots - x_j)^{-1}.$$

Proof: Decompose restricted-growth words by their first letter to obtain a coefficient
recurrence, lift it to multivariate power series, and iterate power-series inverse
cancellation. The combinatorial route follows Ehrenborg, Hedmark, and Hettle, Theorem 1.

Proves `Wanted` entry `restricted_growth_word_monomial_generating_function`.

Source: Richard Ehrenborg, Dustin Hedmark, and Cyrus Hettle, "A Restricted Growth
Word Approach to Partitions with Odd/Even Size Blocks," Journal of Integer Sequences
20 (2017), Article 17.5.5, Theorem 1 (label `theorem_one`), lines 190-200,
<https://cs.uwaterloo.ca/journals/JIS/VOL20/Ehrenborg/ehren4.tex>.
-/
public theorem restricted_growth_word_monomial_generating_function
    (k : ℕ) :
    ((fun d : Fin k →₀ ℕ =>
      (Nat.card {
        u : Fin (k + d.sum fun _ m => m) → Fin k //
          (∀ i, (u i : ℕ) = 0 ∨
            ∃ j, j < i ∧ (u i : ℕ) ≤ (u j : ℕ) + 1) ∧
          ∀ a, Nat.card {i : Fin (k + d.sum fun _ m => m) // u i = a} = d a + 1
      } : ℚ)) : MvPowerSeries (Fin k) ℚ) =
      (∏ j : Fin k,
        (1 - ∑ i ∈ Finset.Iic j, MvPowerSeries.X i)⁻¹ : MvPowerSeries (Fin k) ℚ) := by
  rw [rgw_wanted_lhs_eq k, rgw_series_eq_prod k 0 (Nat.zero_le k)]
  exact rgw_prod_reindex k

end MetaMathlibExt
