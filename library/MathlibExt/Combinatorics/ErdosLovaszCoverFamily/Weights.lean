/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ErdosLovaszCoverFamily.Incidence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import MathlibExt.Probability.PlaneDirectionCollisionLoads

/-!
# Escaping a small budget in the weighted plane

Call a point blocked if its ordinary cost leaves a deficit strictly below one
ten-thousandth of `P`. Without a bulk escape, every line must meet the blocked set.
Counting along the lines through an affine point then forces a whole blocked line. A point of
maximal deficit on that line gives the second kind of escape.
-/

namespace MathlibExt.Combinatorics.ErdosLovaszCoverFamily

open Finset

open MathlibExt.Probability.PlaneDirectionCollisionLoads in
/-- Distinct affine points have the same intercept in exactly one direction, by
`MathlibExt.Probability.PlaneDirectionCollisionLoads.collision` in the coordinates `(y, -x)`. -/
private theorem unique_direction {x y : Aff} (h : x ≠ y) :
    ∃! m, intercept m x = intercept m y := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  let p : Aff → Aff := fun z ↦ (z.2, -z.1)
  have hne : p x ≠ p y := by simpa [p, Prod.ext_iff, and_comm] using h
  have hiff (m : Dir) : intercept m x = intercept m y ↔ m = direction (p x) (p y) := by
    rw [← collision _ _ hne]
    cases m <;> simp [intercept, p, project, sub_eq_add_neg]
  exact ⟨_, (hiff _).mpr rfl, fun m hm ↦ (hiff m).mp hm⟩

-- In the pencil through x, only x itself is counted more than once.
private theorem pencil (f : Point → ℕ) (x : Aff) :
    ∑ m : Dir, ∑ v ∈ line (m, intercept m x), f v = (∑ v, f v) + 11 * f (.inl x) := by
  have count (y : Aff) :
      (∑ m : Dir, if intercept m y = intercept m x then f (.inl y) else 0) =
        f (.inl y) + if y = x then 11 * f (.inl x) else 0 := by
    by_cases h : y = x
    · subst y
      simp [Dir, ZMod.card]
      omega
    obtain ⟨m, hm, hu⟩ := unique_direction h
    rw [sum_eq_single_of_mem m (mem_univ _) fun n _ hn ↦ ite_eq_right fun e ↦ hn (hu n e)]
    simp [hm, h]
  simp only [line, sum_disjSum, sum_singleton, sum_filter, sum_add_distrib]
  rw [sum_comm, Fintype.sum_sum_type]
  simp only [count, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  omega

private theorem full_line (f : Point → ℕ) (hf : ∀ v, f v ≤ 1) (ht : ∑ v, f v ≤ 13)
    (hd : ∃ m, f (.inr m) = 0) (hb : ∀ l, 1 ≤ ∑ v ∈ line l, f v) :
    ∃ l, ∀ v ∈ line l, f v = 1 := by
  let w (m : Dir) (b : ZMod 11) := ∑ v ∈ line (m, b), f v
  have hpar (m : Dir) (hm : f (.inr m) = 0) : ∑ b, w m b ≤ 13 := by
    rw [Fintype.sum_sum_type] at ht
    simp only [w, line, sum_disjSum, sum_singleton, hm, add_zero, sum_fiberwise]
    omega
  by_contra h
  -- Every line has an unblocked affine point. Otherwise its direction is
  -- unblocked and its parallel class alone contains at least 21 blocked points.
  have gap (m : Dir) (b : ZMod 11) : ∃ x, intercept m x = b ∧ f (.inl x) = 0 := by
    by_contra! ha
    have hm : f (.inr m) = 0 := by
      by_contra hn
      apply h
      refine ⟨(m, b), ?_⟩
      rintro (x | n) hv
      · have := ha x (mem_filter.mp (inl_mem_disjSum.mp hv)).2
        exact le_antisymm (hf _) (by omega)
      · simp only [line, inr_mem_disjSum, mem_singleton] at hv
        subst n
        exact le_antisymm (hf _) (by omega)
    have hw : w m b = 11 := by
      have hc := card_line (m, b)
      simp only [line, card_disjSum, card_singleton] at hc
      unfold w
      rw [line, sum_disjSum, sum_singleton, hm, add_zero]
      rw [sum_const_nat (m := 1) fun x hx ↦ le_antisymm (hf _)
        (Nat.one_le_iff_ne_zero.mpr (ha x (mem_filter.mp hx).2))]
      omega
    have hl := card_nsmul_le_sum (univ.erase b) (w m) 1 fun i _ ↦ hb (m, i)
    simp only [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, smul_eq_mul] at hl
    have hu := hpar m hm
    rw [← sum_erase_add univ (w m) (mem_univ b), hw] at hu
    have : 21 ≤ 13 := (Nat.add_le_add_right hl 11).trans hu
    omega
  -- Each of the other eleven lines through a gap accounts for another blocked point.
  have upper (m : Dir) (b : ZMod 11) : w m b + 11 ≤ ∑ v, f v := by
    obtain ⟨x, rfl, hx⟩ := gap m b
    let g (n : Dir) := w n (intercept n x)
    have hl := card_nsmul_le_sum (univ.erase m) g 1 fun n _ ↦ hb (n, intercept n x)
    have he := sum_erase_add univ g (mem_univ m)
    have hp : ∑ n, g n = ∑ v, f v := by simp only [g, w, pencil, hx, mul_zero, add_zero]
    have hc : #(univ.erase m) = 11 := by simp [Dir, ZMod.card]
    rw [hc, smul_eq_mul] at hl
    rw [← hp, ← he, add_comm (g m)]
    exact Nat.add_le_add_right hl _
  -- A parallel class with unblocked direction has a line with just one hit.
  -- Through that hit, the other eleven lines cannot cover the remaining points.
  obtain ⟨m, hm⟩ := hd
  obtain ⟨b, _, hb'⟩ := exists_lt_of_sum_lt
    (show ∑ b, w m b < ∑ _ : ZMod 11, 2 from (hpar m hm).trans_lt (by simp [ZMod.card]))
  have hpos : 0 < w m b := hb (m, b)
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_sum_lt
    (show ∑ _ ∈ line (m, b), 0 < ∑ v ∈ line (m, b), f v by simpa [w] using hpos)
  obtain x | n := v
  · simp only [line, inl_mem_disjSum, mem_filter, mem_univ, true_and] at hv
    subst b
    let g (n : Dir) := w n (intercept n x)
    have hu := sum_le_card_nsmul (univ.erase m) (fun n ↦ g n + 11) (∑ v, f v)
      fun n _ ↦ upper n _
    have hc : #(univ.erase m) = 11 := by simp [Dir, ZMod.card]
    rw [sum_add_distrib, sum_const, hc, smul_eq_mul, smul_eq_mul] at hu
    have he := sum_erase_add univ g (mem_univ m)
    have hp : ∑ n, g n = (∑ v, f v) + 11 * f (.inl x) := pencil f x
    change g m < 2 at hb'
    omega
  · simp [line] at hv
    subst n
    omega

-- If no marked line gives a bulk escape, each line has a blocked point.
-- Otherwise its eleven expensive marks and one charge per parallel force
-- the affine budget alone past the allowed total.
private theorem forced_hit {P Q : ℕ} (hP : 10000 ≤ P) (hhi : 4 * Q < 11 * P)
    (s : Point → ℕ) (hs : ∑ v, s v < 11 * P + Q)
    (h : ∀ l, (∀ v ∈ line l, P ≤ 10000 * (weight P Q v - s v)) →
      ∀ x : Aff, Sum.inl x ∈ line l → 10000 * (P - 12 - 2 * s (.inl x)) < P)
    (l : Line) : ∃ v ∈ line l, 10000 * (weight P Q v - s v) < P := by
  obtain ⟨m, b⟩ := l
  by_contra! clear
  let cost (c : ZMod 11) := ∑ x with intercept m x = c, 100 * s (.inl x)
  have expensive (c : ZMod 11) (hc : ∀ v ∈ line (m, c), P ≤ 10000 * (weight P Q v - s v)) :
      440 * P ≤ cost c := by
    have hc' := card_line (m, c)
    simp only [line, card_disjSum, card_singleton, Nat.succ.injEq] at hc'
    have hl := card_nsmul_le_sum (univ.filter fun x ↦ intercept m x = c)
      (fun x ↦ 100 * s (.inl x)) (40 * P) fun x hx ↦ by
        have := h (m, c) hc x (inl_mem_disjSum.mpr hx)
        omega
    rw [smul_eq_mul] at hl
    have he : #{x | intercept m x = c} = 11 := by omega
    rw [he] at hl
    exact le_trans (by omega) hl
  have lower (c : ZMod 11) : 99 * P ≤ cost c := by
    by_cases hc : ∀ v ∈ line (m, c), P ≤ 10000 * (weight P Q v - s v)
    · exact le_trans (by omega) (expensive c hc)
    push Not at hc
    obtain ⟨x | n, hx, hx'⟩ := hc
    · have he : 10000 * (P - s (.inl x)) < P := hx'
      exact le_trans (show 99 * P ≤ 100 * s (.inl x) by omega)
        (single_le_sum (f := fun y ↦ 100 * s (.inl y)) (fun _ _ ↦ Nat.zero_le _)
          (inl_mem_disjSum.mp hx))
    · simp only [line, inr_mem_disjSum, mem_singleton] at hx
      subst n
      exact (hx'.not_ge (clear _ (by simp [line]))).elim
  have hl := card_nsmul_le_sum (univ.erase b) (fun c ↦ cost c) (99 * P) fun c _ ↦ lower c
  have he : #(univ.erase b) = 10 := by simp [ZMod.card]
  rw [he, smul_eq_mul] at hl
  have hu : ∑ c, cost c = 100 * ∑ x, s (.inl x) := by
    unfold cost
    rw [sum_fiberwise, ← mul_sum]
  rw [← sum_erase_add univ cost (mem_univ b)] at hu
  rw [Fintype.sum_sum_type] at hs
  have := expensive b clear
  omega

-- Use a different line through the selected point, so the remaining costs
-- all come from outside the blocked line.
private theorem transversal (l : Line) (j : Point) (hj : j ∈ line l) :
    ∃ k : Mark, Sum.inl k.2 ∈ line k.1 ∧ j ∈ line k.1 ∧ j ≠ Sum.inl k.2 ∧
      (line k.1).erase j ⊆ (line l)ᶜ := by
  suffices ∃ r, j ∈ line r ∧ (line r).erase j ⊆ (line l)ᶜ by
    obtain ⟨r, hr, hsub⟩ := this
    have hc := card_line r
    simp only [line, card_disjSum, card_singleton] at hc
    obtain ⟨x, hx, hne⟩ := exists_mem_ne
      (s := univ.filter fun x ↦ intercept r.1 x = r.2) (by omega) (j.elim id fun _ ↦ (0, 0))
    refine ⟨(r, x), inl_mem_disjSum.mpr hx, hr, ?_, hsub⟩
    change j ≠ .inl x
    rintro rfl
    exact hne rfl
  obtain ⟨m, b⟩ := l
  cases j with
  | inl x =>
    simp only [line, inl_mem_disjSum, mem_filter, mem_univ, true_and] at hj
    subst b
    obtain ⟨n, _, hn⟩ := exists_mem_ne (s := univ) (by simp [Dir, ZMod.card]) m
    refine ⟨(n, intercept n x), by simp [line], ?_⟩
    rintro (y | d) hy
    · simp only [mem_erase, ne_eq, Sum.inl.injEq, line, inl_mem_disjSum, mem_filter,
        mem_univ, true_and, mem_compl] at hy ⊢
      obtain ⟨t, _, ht⟩ := unique_direction hy.1
      exact fun h ↦ hn ((ht n hy.2).trans (ht m h).symm)
    · have hd := mem_singleton.mp (inr_mem_disjSum.mp (mem_erase.mp hy).2)
      exact mem_compl.mpr fun h ↦ hn (hd.symm.trans (mem_singleton.mp (inr_mem_disjSum.mp h)))
  | inr d =>
    simp only [line, inr_mem_disjSum, mem_singleton] at hj
    subst d
    obtain ⟨c, _, hc⟩ := exists_mem_ne (s := univ) (by simp [ZMod.card]) b
    refine ⟨(m, c), by simp [line], ?_⟩
    rintro (y | d) hy
    · have he := (mem_filter.mp (inl_mem_disjSum.mp (mem_erase.mp hy).2)).2
      exact mem_compl.mpr fun h ↦ hc (he.symm.trans (mem_filter.mp (inl_mem_disjSum.mp h)).2)
    · simp [line] at hy

private theorem deficit {P Q : ℕ} (s : Point → ℕ) (hs : ∑ v, s v < 11 * P + Q) (l : Line)
    (h : ∀ v ∈ line l, 10000 * (weight P Q v - s v) < P) :
    ∃ j ∈ line l, ∃ d : ℕ, 1 ≤ d ∧ 10000 * d ≤ P ∧ d ≤ weight P Q j - s j ∧
      (∑ v ∈ (line l)ᶜ, s v) ≤ 12 * d := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (line l) (fun v ↦ weight P Q v - s v)
    (card_pos.mp (by rw [card_line]; decide))
  let d := weight P Q j - s j
  have hu : ∑ v ∈ line l, weight P Q v ≤ ∑ v ∈ line l, (s v + d) := by
    apply sum_le_sum
    intro v hv
    have : weight P Q v - s v ≤ d := hmax v hv
    omega
  rw [sum_weight_line, sum_add_distrib, sum_const, card_line, smul_eq_mul] at hu
  rw [← sum_add_sum_compl (line l) s] at hs
  exact ⟨j, hj, d, by omega, (h j hj).le, le_rfl, by omega⟩

/-- Suppose `P ≥ 10000`, `9 * P ≤ 4 * Q < 11 * P`, and the total cost is less than
`11 * P + Q`. On some line with an incident mark, either each point retains at least
one ten-thousandth of `P` labels after costs (doubled at the mark), or an unmarked
point has at least `d` units of weight left, where `1 ≤ d`, `10000 * d ≤ P`, and
the other costs on the line total at most `12 * d`. -/
public theorem budget_escape {P Q : ℕ} (hP : 10000 ≤ P) (hlo : 9 * P ≤ 4 * Q)
    (hhi : 4 * Q < 11 * P) (s : Point → ℕ) (hs : ∑ v, s v < 11 * P + Q) :
    ∃ k : Mark, Sum.inl k.2 ∈ line k.1 ∧
      ((∀ v ∈ line k.1, P ≤ 10000 * (labels P Q k v -
        (if v = Sum.inl k.2 then 2 * s v else s v))) ∨
      ∃ j ∈ line k.1, j ≠ Sum.inl k.2 ∧ ∃ d : ℕ, 1 ≤ d ∧ 10000 * d ≤ P ∧
        d ≤ weight P Q j - s j ∧ (∑ v ∈ (line k.1).erase j, s v) ≤ 12 * d) := by
  by_cases bulk : ∃ l, (∀ v ∈ line l, P ≤ 10000 * (weight P Q v - s v)) ∧
      ∃ x : Aff, Sum.inl x ∈ line l ∧ P ≤ 10000 * (P - 12 - 2 * s (.inl x))
  · obtain ⟨l, hl, x, hx, h⟩ := bulk
    refine ⟨(l, x), hx, .inl ?_⟩
    intro v hv
    by_cases e : v = .inl x
    · subst v
      simpa [labels] using h
    · simpa [labels, e] using hl v hv
  push Not at bulk
  let f (v : Point) := if 10000 * (weight P Q v - s v) < P then 1 else 0
  have hf (v) : f v ≤ 1 := by unfold f; split <;> decide
  have ht : ∑ v, f v ≤ 13 := by
    have hu : ∑ v, 99 * P * f v ≤ ∑ v, 100 * s v := by
      apply sum_le_sum
      intro v _
      have hw : P ≤ weight P Q v := by cases v <;> simp [weight]; omega
      unfold f
      split <;> omega
    rw [← mul_sum, ← mul_sum] at hu
    by_contra! h
    have := (Nat.mul_le_mul_left (99 * P) (show 14 ≤ ∑ v, f v from h)).trans hu
    omega
  have hd : ∃ m, f (.inr m) = 0 := by
    by_contra! h
    have hl := card_nsmul_le_sum univ (fun m ↦ s (.inr m)) (2 * P) fun m _ ↦ by
      have hm : 10000 * (Q - s (.inr m)) < P := by
        by_contra hn
        exact h m (ite_eq_right hn)
      omega
    have hc : #(univ : Finset Dir) = 12 := by simp [Dir, ZMod.card]
    rw [hc, smul_eq_mul] at hl
    rw [Fintype.sum_sum_type] at hs
    omega
  have hb (l : Line) : 1 ≤ ∑ v ∈ line l, f v := by
    obtain ⟨v, hv, h⟩ := forced_hit hP hhi s hs bulk l
    exact le_trans (show 1 ≤ f v by simp [f, h])
      (single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) hv)
  obtain ⟨l, hl⟩ := full_line f hf ht hd hb
  obtain ⟨j, hj, d, hd₁, hd₂, hd₃, hd₄⟩ := deficit s hs l fun v hv ↦ by
    by_contra hn
    exact Nat.zero_ne_one ((show f v = 0 from ite_eq_right hn).symm.trans (hl v hv))
  obtain ⟨k, hk, hj', hne, hsub⟩ := transversal l j hj
  exact ⟨k, hk, .inr ⟨j, hj', hne, d, hd₁, hd₂, hd₃,
    (sum_le_sum_of_subset hsub).trans hd₄⟩⟩

end MathlibExt.Combinatorics.ErdosLovaszCoverFamily
