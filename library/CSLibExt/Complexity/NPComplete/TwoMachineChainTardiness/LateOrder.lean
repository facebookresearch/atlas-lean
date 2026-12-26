/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoMachineChainTardiness.Budget
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin

/-!
# The order forced by the budget

Rank chains by the start of the first job after the padding. Counting only the
padding of each earlier chain gives a lower bound on this start. At ranks `i ≥ k`,
an earlier chain still unfinished at this start would exceed the combined allowances.
Thus every earlier chain contributes its full length to the bound at these ranks.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

namespace Shop

variable {d : Shop} {s : d.Starts}

private theorem start_bound (h : d.Valid s) (v : Fin d.n) (S : Finset (Fin d.n))
    (hv : v ∉ S) {j b : ℕ} (hj : j < d.len) (hb : b ≤ d.len)
    (he : ∀ w ∈ S, ∀ t < b, s w t < s v j) : S.card * b + j ≤ s v j := by
  let q (w : Fin d.n) := if w = v then j else b
  have hc := h.capacity (insert v S) q (s v j) (by
    intro w _
    unfold q
    split <;> omega) (by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · simp only [q, ↓reduceIte]
        exact fun t ht => h.increasing _ ht hj
      · have hne : w ≠ v := fun e => hv (e ▸ hw)
        simpa [q, hne] using he w hw)
  rw [sum_insert hv, sum_congr (s₂ := S) rfl (g := fun _ => b) (by
    intro w hw
    exact ite_eq_right (show w ≠ v from fun e => hv (e ▸ hw))),
    sum_const, smul_eq_mul] at hc
  simpa [q, add_comm] using hc

private def first {n : ℕ} (p : Equiv.Perm (Fin n)) (i : ℕ) :=
  univ.filter fun v => (p v).val < i

private theorem first_card {n : ℕ} (p : Equiv.Perm (Fin n)) {i : ℕ} (hi : i ≤ n) :
    (first p i).card = i := by
  refine Eq.trans ?_ (card_range i)
  refine card_bij (fun v _ => (p v).val) (fun v hv => mem_range.mpr (mem_filter.mp hv).2)
    (fun _ _ _ _ e => p.injective (Fin.ext e)) ?_
  intro j hj
  have h := mem_range.mp hj
  exact ⟨p.symm ⟨j, h.trans_le hi⟩, by simp [first, h], by simp⟩

variable (p : Equiv.Perm (Fin d.n))

private theorem pad_lt (d : Shop) : d.pad < d.len := by unfold len span; omega

private theorem earlier (h : d.Valid s) (v : Fin d.n) {j b : ℕ}
    (hj : j < d.len) (hb : b ≤ d.len)
    (he : ∀ w, p w < p v → ∀ t < b, s w t < s v j) :
    (p v).val * b + j ≤ s v j := by
  have hc := start_bound h v (first p (p v)) (by simp [first]) hj hb
    (fun w hw => he w (mem_filter.mp hw).2)
  rwa [first_card _ (p v).isLt.le] at hc

private def Ordered (s : d.Starts) (p : Equiv.Perm (Fin d.n)) :=
  ∀ v w, p v ≤ p w → s v d.pad ≤ s w d.pad

private theorem early_bound (h : d.Valid s) (ho : Ordered s p) (v : Fin d.n)
    (j : ℕ) (hj : j < d.len) (hj' : d.pad ≤ j) :
    (p v).val * d.len + j ≤ s v j + d.n * d.span := by
  have hc := earlier p h v hj (pad_lt d).le (by
    intro w hw t ht
    refine (h.increasing w ht (pad_lt d)).trans_le ((ho w v hw.le).trans ?_)
    rcases hj'.eq_or_lt with rfl | hl
    · exact le_rfl
    · exact (h.increasing v hl hj).le)
  rw [len, Nat.mul_add]
  have := Nat.mul_le_mul_right d.span (p v).isLt.le
  omega

private theorem allowed (h : d.Valid s) (ho : Ordered s p) (v : Fin d.n) :
    d.price (p v) ≤ d.cost s v + d.allowance := by
  by_cases hi : (p v).val < d.k
  · simp [price, hi]
  have ht := early_bound p h ho v (d.len - 1) (by have := d.len_pos; omega)
    (by have := pad_lt d; omega)
  have hm (r : ℕ) (hr : r < d.m) := early_bound p h ho v (d.mark v r)
    ((d.mark_lt v hr).trans_le (Nat.sub_le ..)) (by unfold mark; omega)
  exact price_le_cost v (extra := 0) (Nat.le_of_not_gt hi) hm (by omega)

private theorem all_prices (hk : d.k ≤ d.n) :
    ∑ v, d.price (p v) = d.budget := by
  rw [Equiv.sum_comp p (fun i => d.price i.val), Fin.sum_univ_eq_sum_range, d.sum_price hk]

private theorem upper (h : d.Valid s) (ho : Ordered s p) (hk : d.k ≤ d.n)
    (hc : ∑ v, d.cost s v ≤ d.budget) (v : Fin d.n) :
    d.cost s v + d.allowance ≤ d.price (p v) + d.slack := by
  let excess (w : Fin d.n) := d.cost s w + d.allowance - d.price (p w)
  have hsum : ∑ w, excess w ≤ d.slack := by
    unfold excess
    rw [sum_tsub_distrib _ (fun w _ => allowed p h ho w), sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, smul_eq_mul, all_prices p hk]
    unfold slack
    omega
  have ht := (single_le_sum (f := excess) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans hsum
  unfold excess at ht
  omega

private theorem no_inversion (h : d.Valid s) (ho : Ordered s p) (hk : d.k ≤ d.n)
    (hc : ∑ v, d.cost s v ≤ d.budget) (v w : Fin d.n) (hv : d.k ≤ (p v).val)
    (hw : p w < p v) : s w (d.len - 1) < s v d.pad := by
  by_contra! hlate
  let S := first p ((p v).val + 1)
  have hwS : w ∈ S := mem_filter.mpr ⟨mem_univ _, Nat.lt_succ_of_lt hw⟩
  have hcard : (S.erase w).card = (p v).val := by
    rw [card_erase_of_mem hwS, first_card p (p v).isLt]; omega
  have hl := d.len_pos
  have ht := start_bound h w (S.erase w) (by simp)
    (show d.len - 1 < d.len by omega) (pad_lt d).le (by
      intro x hx t ht
      have hxv : p x ≤ p v := Nat.le_of_lt_succ (mem_filter.mp (mem_erase.mp hx).2).2
      exact (h.increasing x ht (pad_lt d)).trans_le ((ho x v hxv).trans hlate))
  rw [hcard] at ht
  have hu := upper p h ho hk hc w
  have hg : d.n * d.span + d.m + d.slack < d.pad := by unfold pad; omega
  have hw' : (p w).val + 1 ≤ (p v).val := hw
  by_cases ha : (p w).val < d.k
  · rw [price, ite_eq_left ha] at hu
    have hlast := single_le_sum (f := fun j => s w j + 1 - d.date w j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show d.len - 1 < d.len by omega))
    rw [date_last] at hlast
    change _ ≤ d.cost s w at hlast
    have hgap : d.k * d.len + d.degree w + d.slack < (p v).val * d.pad + d.len := by
      rw [len, Nat.mul_add]
      have := Nat.mul_le_mul_right d.pad hv
      have := Nat.mul_le_mul_right d.span hk
      have := d.degree_le w
      omega
    omega
  · have hgap : (p w).val * d.len + (d.slack + 1) ≤ (p v).val * d.pad := by
      have hmul := Nat.mul_le_mul_right d.pad hw'
      rw [Nat.succ_mul] at hmul
      rw [len, Nat.mul_add]
      have := Nat.mul_le_mul_right d.span (p w).isLt.le
      omega
    have hm (r : ℕ) (hr : r < d.m) := early_bound p h ho w (d.mark w r)
      ((d.mark_lt w hr).trans_le (Nat.sub_le ..)) (by unfold mark; omega)
    have hp := price_le_cost w (extra := d.slack + 1) (Nat.le_of_not_gt ha) hm (by omega)
    unfold allowance at hu
    omega

private theorem lower (h : d.Valid s) (ho : Ordered s p) (hk : d.k ≤ d.n)
    (hc : ∑ v, d.cost s v ≤ d.budget) (v : Fin d.n) : d.price (p v) ≤ d.cost s v := by
  by_cases ha : (p v).val < d.k
  · simp [price, ha]
  have hi := Nat.le_of_not_gt ha
  have bound (j : ℕ) (hj : j < d.len) (hp : d.pad ≤ j) :
      (p v).val * d.len + j ≤ s v j := by
    apply earlier p h v hj le_rfl
    intro w hw t ht
    have h₁ := no_inversion p h ho hk hc v w hi hw
    have h₂ : s w t ≤ s w (d.len - 1) := by
      rcases (show t ≤ d.len - 1 by omega).eq_or_lt with he | he
      · rw [he]
      · exact (h.increasing w he (by omega)).le
    refine h₂.trans_lt (h₁.trans_le ?_)
    rcases hp.eq_or_lt with rfl | hp
    · exact le_rfl
    · exact (h.increasing v hp hj).le
  have ht := bound (d.len - 1) (by have := d.len_pos; omega) (by have := pad_lt d; omega)
  simpa using price_le_cost v (s := s) (loss := 0) (extra := 0) hi
    (fun r hr => bound _ ((d.mark_lt v hr).trans_le (Nat.sub_le ..)) (by unfold mark; omega))
    (by omega)

/-- If the shop is feasible and `k ≤ n`, there is a set of `k` vertices
containing at most one endpoint per edge. -/
theorem compatible_of_feasible (hk : d.k ≤ d.n)
    (hf : MultiprocessorTaskOpenShopChainsTardinessFeasible d.instanceOf) :
    ∃ S : Finset (Fin d.n), S.card = d.k ∧ d.Compatible S := by
  obtain ⟨s, h, hc⟩ := d.feasible_iff.mp hf
  let f (v : Fin d.n) := s v d.pad
  let p := (Tuple.sort f).symm
  have ho : Ordered s p := by
    intro v w hvw
    simpa [p, Function.comp_def, f] using Tuple.monotone_sort f hvw
  have he := fun v (_ : v ∈ univ) => lower p h ho hk hc v
  have heq := (sum_eq_sum_iff_of_le he).mp
    (le_antisymm (sum_le_sum he) (hc.trans_eq (all_prices p hk).symm))
  have hs := first_card p hk
  refine ⟨first p d.k, hs, ?_⟩
  intro r hr
  have hb (v : Fin d.n) : d.mark v r < d.len := (d.mark_lt v hr).trans_le (Nat.sub_le ..)
  have ht (v : Fin d.n) (hv : v ∈ first p d.k) : s v (d.mark v r) < d.limit r := by
    have hz := heq v (mem_univ v)
    rw [price, ite_eq_left (mem_filter.mp hv).2] at hz
    have hi := single_le_sum (f := fun j => s v j + 1 - d.date v j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (hb v))
    rw [date_mark _ _ hr] at hi
    change _ ≤ d.cost s v at hi
    omega
  have hcap := h.capacity (first p d.k) (fun v => d.mark v r + 1) (d.limit r)
    (fun v _ => hb v) (by
      intro v hv j hj
      rcases (Nat.le_of_lt_succ hj).eq_or_lt with he' | he'
      · rw [he']; exact ht v hv
      · exact (h.increasing v he' (hb v)).trans (ht v hv))
  have hform (v : Fin d.n) : d.mark v r + 1 = d.pad + 2 * r + 1 + d.weight v r := by
    unfold mark; omega
  simp only [hform, limit] at hcap
  rw [sum_add_distrib, sum_const, hs, smul_eq_mul] at hcap
  omega

end Shop

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
