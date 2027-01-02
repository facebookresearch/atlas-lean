/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.WordSeries.Basic
public import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Order of a series

The difference of two outer products of even vectors is determined by the allowed positions.
Indeed, a nonzero difference supported on an eight-cycle would occupy the entire cycle by
parity. Its four rows would then be distinct and nonzero, impossible for combinations of two
vectors over the binary field. This recovers all products of coefficients at a leading cut.
-/

namespace WordSeries

open Block Finset

theorem bit_one {x : Bit} (h : x ≠ 0) : x = 1 := by
  exact (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) x h

private theorem even_support (f : Idx → Bit) (h : ∑ i, f i = 0) (i : Idx) (hi : f i ≠ 0) :
    ∃ j, j ≠ i ∧ f j ≠ 0 := by
  by_contra! ho
  rw [sum_eq_single i (fun j _ hj => ho j hj) (by simp)] at h
  exact hi h

private theorem outer (s : Bool) (a b c d : Idx → Bit)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0)
    (h : ∀ i j, allows s i j → a i * b j = c i * d j) (r t : Idx) :
    a r * b t = c r * d t := by
  let e (i j : Idx) := a i * b j - c i * d j
  have row (i) : ∑ j, e i j = 0 := by simp [e, sum_sub_distrib, ← mul_sum, hb, hd]
  have col (j) : ∑ i, e i j = 0 := by simp [e, sum_sub_distrib, ← sum_mul, ha, hc]
  have forbidden (i j) (hij : e i j ≠ 0) : ¬allows s i j :=
    fun h' => hij (sub_eq_zero.mpr (h i j h'))
  have fullRow (i j k) (hij : e i j ≠ 0) (hk : ¬allows s i k) : e i k ≠ 0 := by
    obtain ⟨l, hl, hel⟩ := even_support _ (row i) j hij
    have two : ∀ s i j l k, ¬allows s i j → ¬allows s i l → l ≠ j → ¬allows s i k →
        k = j ∨ k = l := by decide
    rcases two s i j l k (forbidden i j hij) (forbidden i l hel) hl hk with rfl | rfl
    · exact hij
    · exact hel
  have step (i j k l) (hij : e i j ≠ 0) (hk : ¬allows s i k) (hl : ¬allows s l k) :
      e l k ≠ 0 := by
    have hik := fullRow i j k hij hk
    obtain ⟨m, hm, hem⟩ := even_support _ (col k) i hik
    have two : ∀ s k i m l, ¬allows s i k → ¬allows s m k → m ≠ i → ¬allows s l k →
        l = i ∨ l = m := by decide
    rcases two s k i m l hk (forbidden m k hem) hm hl with rfl | rfl
    · exact hik
    · exact hem
  by_contra hne
  have hrt : e r t ≠ 0 := sub_ne_zero.mpr hne
  have active (i : Idx) : ∃ j, e i j ≠ 0 := by
    have path : ∀ s r i, ∃ k l j, ¬allows s r k ∧ ¬allows s l k ∧
        ¬allows s l j ∧ ¬allows s i j := by decide
    obtain ⟨k, l, j, hk, hl, hj, hi⟩ := path s r i
    exact ⟨j, step l k j i (step r t k l hrt hk hl) hj hi⟩
  have inj : Function.Injective (fun i => (a i, c i)) := by
    intro i j hij
    by_contra hn
    have sep : ∀ s i j, i ≠ j → ∃ k, ¬allows s i k ∧ allows s j k := by decide
    obtain ⟨k, hi, hj⟩ := sep s i j hn
    obtain ⟨l, hl⟩ := active i
    apply fullRow i l k hl hi
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hij
    exact sub_eq_zero.mpr (by rw [h₁, h₂, h j k hj])
  obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj, by simp [Idx, Bit, ZMod.card]⟩).surjective (0, 0)
  obtain ⟨j, hj⟩ := active i
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hi
  exact hj (by simp [e, h₁, h₂])

public theorem valid_left (p : Word) (i t : Idx) : Valid (p ++ [(left i, t)]) ↔ Valid p := by
  rw [Valid, List.isChain_append]
  refine ⟨And.left, fun hp => ⟨hp, .singleton _, ?_⟩⟩
  rintro ⟨_ | _, _⟩ _ y hy <;> have : (left i, t) = y := by simpa using hy
  all_goals subst y; trivial

public theorem valid_right (s : Word) (j t : Idx) : Valid ((right j, t) :: s) ↔ Valid s := by
  rw [Valid, List.isChain_cons]
  exact ⟨And.right, fun hs => ⟨fun _ _ => trivial, hs⟩⟩

namespace Series

/-- The first `n` layers vanish. -/
@[expose] public def Below (a : Series) (n : ℕ) : Prop := ∀ w : Word, w.length < n → a.coeff w = 0

/-- First nonzero layer, with order zero assigned to the zero series. -/
@[expose] public noncomputable def ord (a : Series) : ℕ := by
  classical
  exact if h : ∃ n, ∃ w : Word, w.length = n ∧ a.coeff w ≠ 0 then Nat.find h else 0

public theorem leading (a : Series) (ha : a ≠ 0) :
    ∃ w : Word, w.length = a.ord ∧ a.coeff w = 1 := by
  classical
  have h : ∃ n, ∃ w : Word, w.length = n ∧ a.coeff w ≠ 0 := by
    by_contra! h
    exact ha (by ext w; exact h w.length w rfl)
  rw [ord, dite_eq_left h]
  obtain ⟨w, hw, he⟩ := Nat.find_spec h
  exact ⟨w, hw, bit_one he⟩

public theorem below_ord (a : Series) : a.Below a.ord := by
  classical
  intro w hw
  by_contra hn
  have h := show ∃ n, ∃ v : Word, v.length = n ∧ a.coeff v ≠ 0 from ⟨_, w, rfl, hn⟩
  rw [ord, dite_eq_left h] at hw
  exact Nat.find_min h hw ⟨w, rfl, hn⟩

variable {a b c d : Series} {m n : ℕ}

public theorem Below.mul (ha : a.Below m) (hb : b.Below n) : (a * b).Below (m + n) := by
  intro w hw
  by_cases hv : Valid w
  · rw [mul_coeff _ _ hv, conv]
    refine sum_eq_zero fun i hiw => ?_
    rw [mem_range] at hiw
    by_cases hi : i < m
    · rw [ha _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hb _ (by rw [List.length_drop]; omega), mul_zero]
  · exact (a * b).support _ hv

public theorem Below.cut (ha : a.Below m) (hb : b.Below n) {p s : Word}
    (hp : p.length = m) (hs : s.length = n) (hv : Valid (p ++ s)) :
    (a * b).coeff (p ++ s) = a.coeff p * b.coeff s := by
  rw [mul_coeff _ _ hv, conv, sum_eq_single p.length]
  · simp
  · intro i hiw hi
    rw [mem_range, List.length_append] at hiw
    rcases lt_or_gt_of_ne hi with h | h
    · rw [ha _ (by rw [List.length_take]; omega), zero_mul]
    · rw [hb _ (by rw [List.length_drop, List.length_append]; omega), mul_zero]
  · simp

-- Undo the restriction to allowed joins at a fixed cut.
public theorem cut_eq (ha : a.Below m) (hb : b.Below n) (hc : c.Below m) (hd : d.Below n)
    (h : ∀ w : Word, w.length = m + n → (a * b).coeff w = (c * d).coeff w)
    (p s : Word) (hp : p.length = m) (hs : s.length = n) :
    a.coeff p * b.coeff s = c.coeff p * d.coeff s := by
  have eq (u v : Word) (hu : u.length = m) (hv : v.length = n) (ok : Valid (u ++ v)) :
      a.coeff u * b.coeff v = c.coeff u * d.coeff v := by
    rw [← ha.cut hb hu hv ok, ← hc.cut hd hu hv ok, h _ (by simp [hu, hv])]
  by_cases h₁ : Valid p
  swap
  · rw [a.support _ h₁, c.support _ h₁, zero_mul, zero_mul]
  by_cases h₂ : Valid s
  swap
  · rw [b.support _ h₂, d.support _ h₂, mul_zero, mul_zero]
  cases p using List.reverseRecOn with
  | nil => exact eq _ _ hp hs h₂
  | append_singleton p x =>
    cases s with
    | nil => exact eq _ _ hp hs (by simpa using h₁)
    | cons y s =>
      obtain ⟨i, r⟩ := x
      obtain ⟨j, t⟩ := y
      have join (e : adjacent (i, r) (j, t)) := eq _ _ hp hs (by
        rw [List.append_assoc, List.singleton_append, Valid, List.isChain_append_cons_cons]
        exact ⟨h₁, e, h₂⟩)
      cases i with
      | right => exact join trivial
      | left i =>
        cases j with
        | left => exact join trivial
        | right j =>
          have hl (u) := (valid_left p i u).mpr ((valid_left p i r).mp h₁)
          have hr (v) := (valid_right s j v).mpr ((valid_right s j t).mp h₂)
          refine outer (decide (i = j)) _ _ _ _ (a.parity p (left i) [] hl)
            (b.parity [] (right j) s hr) (c.parity p (left i) [] hl) (d.parity [] (right j) s hr)
            (fun u v huv => ?_) r t
          apply eq (p ++ [(left i, u)]) ((right j, v) :: s) (by simpa using hp) (by simpa using hs)
          rw [List.append_assoc, List.singleton_append, Valid, List.isChain_append_cons_cons]
          exact ⟨hl u, huv, hr v⟩

public theorem order_product (ha : a ≠ 0) (hb : b ≠ 0) :
    a * b ≠ 0 ∧ (a * b).ord = a.ord + b.ord := by
  obtain ⟨p, hp, hpa⟩ := a.leading ha
  obtain ⟨s, hs, hsb⟩ := b.leading hb
  have exists_coeff : ∃ w : Word, w.length = a.ord + b.ord ∧ (a * b).coeff w ≠ 0 := by
    by_contra! ho
    have hz (k) : Below 0 k := fun _ _ => rfl
    have he := cut_eq a.below_ord b.below_ord (hz _) (hz _)
      (fun v hv => by rw [ho v hv, zero_mul, zero_coeff]) p s hp hs
    simp [hpa, hsb] at he
  obtain ⟨w, hw, hn⟩ := exists_coeff
  have hne : a * b ≠ 0 := fun h => hn (by rw [h, zero_coeff])
  obtain ⟨v, hv, he⟩ := leading _ hne
  refine ⟨hne, le_antisymm (le_of_not_gt fun h => hn ((a * b).below_ord w (hw ▸ h))) ?_⟩
  exact le_of_not_gt fun h => one_ne_zero (he.symm.trans
    (a.below_ord.mul b.below_ord v (by omega)))

public instance instIsDomain : IsDomain Series := by
  let _ : NoZeroDivisors Series := ⟨fun {a b} h => or_iff_not_imp_left.mpr fun ha =>
    by_contra fun hb => (order_product ha hb).1 h⟩
  exact NoZeroDivisors.to_isDomain _

end Series
end WordSeries
