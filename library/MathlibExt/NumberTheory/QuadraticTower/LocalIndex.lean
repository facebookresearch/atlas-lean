/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Local

/-!
# Indices of local square conditions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset
open scoped Pointwise

variable {K : Type} [Field K] [NumberField K]

private theorem field_nonsq_mul {F : Type*} [Field F] [Finite F] {x y : F}
    (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) : IsSquare (x * y) := by
  let _ := Fintype.ofFinite F
  by_cases hc : ringChar F = 2
  · exact FiniteField.isSquare_of_char_two hc _
  have ho := FiniteField.odd_card_of_char_ne_two hc
  have he (z : F) (hz : ¬ IsSquare z) : z ≠ 0 ∧ z ^ (Fintype.card F / 2) = -1 := by
    have hz0 : z ≠ 0 := fun h => hz (by simp [h])
    refine ⟨hz0, ?_⟩
    have h1 : (z ^ (Fintype.card F / 2)) ^ 2 = 1 := by
      rw [← pow_mul, show Fintype.card F / 2 * 2 = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one _ hz0
    exact (sq_eq_one_iff.mp h1).resolve_left (mt (FiniteField.isSquare_iff hc hz0).mpr hz)
  obtain ⟨hx0, hx1⟩ := he x hx
  obtain ⟨hy0, hy1⟩ := he y hy
  rw [FiniteField.isSquare_iff hc (mul_ne_zero hx0 hy0), mul_pow, hx1, hy1, neg_mul_neg, one_mul]

def localUnits (v : PrimeAt K) : Subgroup Kˣ where
  carrier := {x | Ev v (x : K) = 1}
  one_mem' := by simp
  mul_mem' := by intro x y hx hy; change Ev v ((x : K) * y) = 1; rw [map_mul, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    change Ev v (↑(x⁻¹) : K) = 1
    rw [_root_.Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]

theorem local_unit_iff {v : PrimeAt K} {x : Kˣ} : x ∈ localUnits v ↔ Ev v (x : K) = 1 := Iff.rfl

theorem nonsq_mul {v : PrimeAt K} (hv : ¬ Dyadic v) {x y : Kˣ}
    (hx : x ∈ localUnits v) (hy : y ∈ localUnits v) (hxn : x ∉ locSq v) (hyn : y ∉ locSq v) :
    x * y ∈ locSq v := by
  let _ := Ideal.Quotient.field v.asIdeal
  rw [red_sq_iff v hv (local_unit_iff.mp (mul_mem hx hy)), _root_.Units.val_mul,
    red_mul v (local_unit_iff.mp hx) (local_unit_iff.mp hy)]
  exact field_nonsq_mul (mt (red_sq_iff v hv hx).mpr hxn) (mt (red_sq_iff v hv hy).mpr hyn)

theorem unit_index_odd {v : PrimeAt K} (hv : ¬ Dyadic v) {U : Subgroup Kˣ} (h : U ≤ localUnits v) :
    (locSq v).relIndex U ∣ 2 := by
  by_cases he : U ≤ locSq v
  · rw [Subgroup.relIndex_eq_one.mpr he]; exact one_dvd _
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp he
  apply Subgroup.relIndex_dvd_two_iff.mpr
  refine ⟨x, hx, fun y hy => or_iff_not_imp_right.mpr fun hy' => ?_⟩
  exact nonsq_mul hv (h hy) (h hx) hy' hx'

private theorem at_most_two {F : Type*} [Zero F] [One F] [NeZero (1 : F)] (hc : Nat.card F = 2)
    (x : F) : x = 0 ∨ x = 1 := by
  obtain ⟨a, b, hab, he⟩ := Nat.card_eq_two_iff.mp hc
  have h (y : F) : y = a ∨ y = b := by
    simpa using (show y ∈ ({a, b} : Set F) by rw [he]; trivial)
  have h01 : (1 : F) ≠ 0 := NeZero.ne _
  have := h 0
  have := h 1
  have := h x
  grind

private theorem near_bit {v : PrimeAt K} (hv : Dyadic v) (hs : DyadicSplit K) {x : K}
    (hx : Ev v x ≤ 1) : ∃ b : Bool, Ev v (x - if b then 1 else 0) < 1 := by
  let _ := Ideal.Quotient.field v.asIdeal
  have hc := (card_res v).trans (hs v hv).2
  rcases at_most_two hc (red v x) with h | h
  · exact ⟨false, (red_eq_iff v hx (y := 0) (by simp)).mp (h.trans (red_zero v).symm)⟩
  · exact ⟨true, (red_eq_iff v hx (y := 1) (by simp)).mp (h.trans (red_one v).symm)⟩

private theorem div_two_le {v : PrimeAt K} (hv : Dyadic v) (hs : DyadicSplit K) {x : K}
    (hx : Ev v x < 1) : Ev v (x / 2) ≤ 1 := by
  rw [map_div₀, div_le_iff₀ (two_pos v), one_mul, (hs v hv).1]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  let z := _root_.Units.mk0 x hx0
  change Ev v (z : K) < 1 at hx
  change Ev v (z : K) ≤ _
  rw [val_ord, ← WithZero.exp_zero (M := ℤ), WithZero.exp_lt_exp] at hx
  rw [val_ord, WithZero.exp_le_exp]
  omega

private theorem dyadic_approx {v : PrimeAt K} (hv : Dyadic v) (hs : DyadicSplit K)
    (x : Kˣ) (hx : x ∈ localUnits v) :
    ∃ b : Bool × Bool, Ev v ((x : K) - (1 + 2 * (if b.1 then 1 else 0) +
        4 * (if b.2 then 1 else 0))) < Ev v 2 ^ 2 := by
  obtain ⟨t, ht⟩ := near_bit hv hs (local_unit_iff.mp hx).le
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, local_unit_iff.mp hx,
      lt_self_iff_false] at ht
  simp only [↓reduceIte] at ht
  obtain ⟨b, hb⟩ := near_bit hv hs (div_two_le hv hs ht)
  obtain ⟨c, hc⟩ := near_bit hv hs (div_two_le hv hs hb)
  refine ⟨(b, c), ?_⟩
  dsimp only
  let B : K := if b then 1 else 0
  let C : K := if c then 1 else 0
  change Ev v ((x : K) - (1 + 2 * B + 4 * C)) < _
  rw [show (x : K) - (1 + 2 * B + 4 * C) = (((x - 1 : K) / 2 - B) / 2 - C) * 2 ^ 2 by ring,
    map_mul, map_pow]
  simpa only [one_mul] using mul_lt_mul_of_pos_right hc (pow_pos (two_pos v) 2)

private theorem unit_index_two {v : PrimeAt K} (hv : Dyadic v) (hs : DyadicSplit K) :
    (locSq v).relIndex (localUnits v) ≤ 4 ∧ (locSq v).relIndex (localUnits v) ≠ 0 := by
  let Q := (localUnits v) ⧸ (locSq v).subgroupOf (localUnits v)
  let rep (q : Q) : localUnits v := Quotient.out q
  choose f hf using fun q : Q => dyadic_approx hv hs (rep q).val (rep q).prop
  have hi : Function.Injective f := by
    intro q r he
    have hq := hf q
    rw [he] at hq
    have hr := hf r
    have hm : (rep q).val / (rep r).val ∈ principal v := by
      change Ev v (↑((rep q).val / (rep r).val) - 1) < _
      rw [close_div v (local_unit_iff.mp (rep r).prop)]
      exact close_trans v hq (by rw [Valuation.map_sub_swap]; exact hr)
    have he' : (↑(rep q) : Q) = ↑(rep r) := QuotientGroup.eq_iff_div_mem.mpr
      (show (rep q).val / (rep r).val ∈ locSq v from
        (show principal v ≤ locSq v from le_sup_right) hm)
    simpa only [rep, QuotientGroup.out_eq'] using he'
  have hn : Finite Q := Finite.of_injective f hi
  change Nat.card Q ≤ 4 ∧ Nat.card Q ≠ 0
  exact ⟨(Nat.card_le_card_of_injective f hi).trans (by simp), Nat.card_pos.ne'⟩

def evenAt (v : PrimeAt K) : Subgroup Kˣ where
  carrier := {x | 2 ∣ ord v x}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq, ord_mul]
    exact dvd_add hx hy
  inv_mem' := by
    intro x hx
    change 2 ∣ ord v x⁻¹
    rw [← one_div, ord_div, ord_one, zero_sub]
    exact dvd_neg.mpr hx

theorem even_mem {v : PrimeAt K} {x : Kˣ} : x ∈ evenAt v ↔ 2 ∣ ord v x := Iff.rfl

theorem local_unit_ord {v : PrimeAt K} {x : Kˣ} : x ∈ localUnits v ↔ ord v x = 0 :=
  (ord_zero_iff v x).symm

theorem idx_even (v : PrimeAt K) : (evenAt v).index = 2 := by
  obtain ⟨x, hx⟩ := exists_ord_eq v 1
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨x, by simp [even_mem, hx], fun y => ?_⟩
  rw [even_mem, even_mem, ord_mul, hx]
  omega

private theorem square_even (v : PrimeAt K) : locSq v ≤ evenAt v := fun _ hx => ord_even_of_loc hx

theorem even_eq (v : PrimeAt K) : evenAt v = locSq v ⊔ localUnits v := by
  refine le_antisymm ?_ (sup_le (square_even v) fun x hx => ?_)
  · intro x hx
    obtain ⟨n, hn⟩ := even_mem.mp hx
    obtain ⟨y, hy⟩ := exists_ord_eq v n
    refine Subgroup.mem_sup.mpr ⟨_, sq_loc v y, x / y ^ 2, local_unit_ord.mpr ?_,
      mul_div_cancel _ _⟩
    rw [ord_div, ord_pow, hy, hn]; norm_num
  · rw [even_mem, local_unit_ord.mp hx]; exact dvd_zero _

private theorem idx_local (v : PrimeAt K) : (locSq v).index = (locSq v).relIndex
    (localUnits v) * 2 := by
  rw [← Subgroup.relIndex_mul_index (square_even v), idx_even, even_eq, Subgroup.relIndex_sup_left]

theorem idx_bound_odd (v : PrimeAt K) (hv : ¬ Dyadic v) : (locSq v).index ∣ 4 := by
  rw [idx_local]
  exact mul_dvd_mul (unit_index_odd hv le_rfl) (dvd_refl _)

theorem idx_bound_two {v : PrimeAt K} (hv : Dyadic v) (hs : DyadicSplit K) :
    (locSq v).index ≤ 8 ∧ (locSq v).index ≠ 0 := by
  rw [idx_local]
  obtain ⟨h1, h2⟩ := unit_index_two hv hs
  omega

end NumberField.QuadraticTower.Internal
