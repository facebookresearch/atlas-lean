/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TwoClosedSL.Coupling
public import MathlibExt.GroupTheory.TwoClosedSL.CubicRigidity
public import MathlibExt.GroupTheory.TwoClosedSL.OddStabilizer
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.LinearCombination

/-!
# Possible sizes of the remaining blocks

Suppose the first point has stabilizer of order one, three, seven, thirteen, or thirty-nine.
Write `K` for a second point stabilizer and `L` for its coupling with the first orbit. If
`[L : K] > 1`, then `L` is proper. Neither seven nor thirteen can divide this index: otherwise
`L` would contain every Sylow subgroup for that prime. When the index is three, for each of
the thirteen finite slopes there is a Sylow 3-subgroup of `L` fixing that line. Four such
subgroups cannot cover all thirteen slopes. This forces thirteen to divide the orders of
`L` and `K`.
-/

open Matrix MulAction Subgroup
open scoped MatrixGroups

namespace MathlibExt.GroupTheory.TwoClosedSL

local notation "F" => ZMod 13
local notation "S" => SL(2, F)

private theorem proper_order_le {L : Subgroup S} (ht : L ≠ ⊤) : Nat.card L ≤ 156 := by
  by_cases h : 13 ∣ Nat.card L
  · exact Nat.le_of_dvd (by decide) (card_dvd_borel ht h)
  rcases small_order h with hd | hd
  · exact (Nat.le_of_dvd (by decide) hd).trans (by decide)
  · exact (Nat.le_of_dvd (by decide) hd).trans (by decide)

private theorem no_small_odd_index {K : Subgroup S} (h : K.index ≤ 39) (ho : ¬2 ∣ K.index) :
    K = ⊤ := by
  by_contra ht
  have he := K.index_mul_card
  rw [card_sl] at he
  by_cases h13 : 13 ∣ Nat.card K
  · have hd : 14 ∣ K.index := by
      apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 156)).mp
      exact (dvd_of_eq he.symm).trans (Nat.mul_dvd_mul_left _ (card_dvd_borel ht h13))
    exact ho (dvd_trans (by decide : 2 ∣ 14) hd)
  have hk : Nat.card K ≤ 28 := by
    rcases small_order h13 with hd | hd
    · exact (Nat.le_of_dvd (by decide) hd).trans (by decide)
    · exact Nat.le_of_dvd (by decide) hd
  have hm := Nat.mul_le_mul h hk
  omega

private theorem sylow_product_le {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hd : p ∣ Nat.card G) : Nat.card (Sylow p G) * p ≤ Nat.card G := by
  let P : Sylow p G := Classical.arbitrary _
  rw [← (P : Subgroup G).index_mul_card]
  exact Nat.mul_le_mul (Nat.le_of_dvd index_pos P.card_dvd_index)
    (Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card hd))

private theorem large_sylow_count {p : ℕ} (hp : p = 7 ∨ p = 13) :
    156 < Nat.card (Sylow p S) * p := by
  rcases hp with rfl | rfl
  · have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    let P : Sylow 7 S := Classical.arbitrary _
    have hc : Nat.card P = 7 := P.card_eq_multiplicity.trans
      (sylow_order_of_sq_not_dvd Nat.prime_seven
        (by rw [card_sl]; decide) (by rw [card_sl]; decide))
    rw [P.card_eq_index_normalizer]
    change 156 < (normalizer ((P : Subgroup S) : Set S)).index * 7
    rw [(seven_normalizer hc).1]
    decide
  · have hc := sylow_order_of_sq_not_dvd (G := S) (p := 13) (by decide)
      (by rw [card_sl]; decide) (by rw [card_sl]; decide)
    rw [Sylow.card_eq_index_normalizer (Sylow.ofCard upper (card_upper.trans hc.symm))]
    change 156 < borel.index * 13
    have h := borel.index_mul_card
    rw [card_borel, card_sl] at h
    omega

variable {Ω : Type*} [MulAction S Ω] {x : Ω} {L : Subgroup S}

private theorem exclude_large_prime {p : ℕ} (hp : p = 7 ∨ p = 13)
    (hx : Nat.card (stabilizer S x) ≤ 39) (hl : L ≠ ⊤)
    (hd : ∀ g : S, p ∣ Nat.card (L ⊓ stabilizer S (g • x) : Subgroup S)) : False := by
  have prime : p.Prime := by rcases hp with rfl | rfl <;> decide
  have : Fact p.Prime := ⟨prime⟩
  have hs : p ^ (Nat.card S).factorization p = p := by
    apply sylow_order_of_sq_not_dvd prime <;> rw [card_sl] <;> rcases hp with rfl | rfl <;> decide
  have h0 := hd 1
  rw [one_smul] at h0
  obtain ⟨P, hp', hP⟩ := Sylow.exists_subgroup_card_pow_prime_le prime (n := 1) _
    (by simpa only [pow_one] using h0)
  rw [pow_one] at hp'
  let R := Sylow.ofCard P (hp'.trans hs.symm)
  have hall (Q : Sylow p S) : (Q : Subgroup S) ≤ L := by
    obtain ⟨g, rfl⟩ := exists_smul_eq S R Q
    let J := stabilizer S (g • x)
    have hq : ((g • R : Sylow p S) : Subgroup S) ≤ J := by
      rw [show J = _ from stabilizer_smul_eq_stabilizer_map_conj g x]
      exact map_mono (f := (MulAut.conj g).toMonoidHom) (hP.trans inf_le_right)
    obtain ⟨T, ht, hT⟩ := Sylow.exists_subgroup_card_pow_prime_le prime (n := 1) _
      (by simpa only [pow_one] using hd g)
    rw [pow_one] at ht
    let A := Sylow.ofCard T (ht.trans hs.symm)
    have ha : (A : Subgroup S) ≤ J := hT.trans inf_le_right
    have hj : Nat.card J ≤ 39 :=
      (Nat.card_congr (stabilizerEquivStabilizer (g := g) (a := x) rfl).toEquiv).symm.le.trans hx
    have hdj : p ∣ Nat.card J := (hd g).trans (card_dvd_of_le inf_le_right)
    have hlt : Nat.card (Sylow p J) < p := by
      have h := (sylow_product_le hdj).trans hj
      rcases hp with rfl | rfl <;> omega
    have hm := card_sylow_modEq_one p J
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt prime.one_lt] at hm
    have : Subsingleton (Sylow p J) := (Nat.card_eq_one_iff_unique.mp hm).1
    have e : g • R = A := Sylow.subtype_injective
      (Subsingleton.elim ((g • R : Sylow p S).subtype hq) (A.subtype ha))
    rw [e]
    exact hT.trans inf_le_left
  have hle := Nat.card_le_card_of_injective (fun Q : Sylow p S => Q.subtype (hall Q))
    (fun _ _ e => Sylow.subtype_injective e)
  have hdl : p ∣ Nat.card L := h0.trans (card_dvd_of_le inf_le_left)
  exact (large_sylow_count hp).not_ge
    (((Nat.mul_le_mul_right p hle).trans (sylow_product_le hdl)).trans (proper_order_le hl))

private theorem slope_equation {g : S} {t : F} (h : ∃ a : Fˣ, g • slope t = a • slope t) :
    g 0 0 * t + g 0 1 = t * (g 1 0 * t + g 1 1) := by
  obtain ⟨a, ha⟩ := h
  have h0 : g 0 0 * t + g 0 1 = a.val * t := by
    simpa [slope, SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Units.smul_def] using congrFun ha 0
  have h1 : g 1 0 * t + g 1 1 = a.val := by
    simpa [slope, SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Units.smul_def] using congrFun ha 1
  rw [h0, h1, mul_comm]

private theorem no_three_slopes {g : S} (hg : orderOf g = 3) {r s t : F}
    (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t)
    (hr : ∃ a : Fˣ, g • slope r = a • slope r)
    (hs : ∃ a : Fˣ, g • slope s = a • slope s)
    (ht : ∃ a : Fˣ, g • slope t = a • slope t) : False := by
  have h := slope_equation hr
  have diff (u : F) (hne : r ≠ u) (hu : ∃ a : Fˣ, g • slope u = a • slope u) :
      g 0 0 = g 1 0 * (r + u) + g 1 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h - slope_equation hu
  have hc : g 1 0 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination diff t hrt ht - diff s hrs hs
  have ha : g 0 0 = g 1 1 := by simpa only [hc, zero_mul, zero_add] using diff s hrs hs
  have hb : g 0 1 = 0 := by
    simpa only [hc, zero_mul, zero_add, ha, mul_comm r, add_eq_left] using h
  have hd : g 1 1 * g 1 1 = 1 := by
    simpa only [det_fin_two, ha, hc, mul_zero, sub_zero] using g.det_coe
  have he : g ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hc, hd]
  have := orderOf_dvd_of_pow_eq_one he
  rw [hg] at this
  exact (by decide : ¬3 ∣ 2) this

private theorem thirteen_of_all_slopes (h : ∀ t : F, ∃ P : Sylow 3 L, ∀ g ∈ (P : Subgroup L),
    ∃ a : Fˣ, (g : S) • slope t = a • slope t) (hd : 3 ∣ Nat.card L) : 13 ∣ Nat.card L := by
  classical
  by_contra hn
  have hl : Nat.card L ∣ 24 := (small_order hn).resolve_right fun e =>
    (by decide : ¬3 ∣ 28) (hd.trans e)
  have hs : Nat.card (Sylow 3 L) ∣ 24 := by
    let P : Sylow 3 L := Classical.arbitrary _
    exact P.card_dvd_index.trans ((P : Subgroup L).index_dvd_card.trans hl)
  have hcount : Nat.card (Sylow 3 L) ≤ 4 := by
    have small : ∀ n : Fin 25, n.val ∣ 24 → n.val ≡ 1 [MOD 3] → n.val ≤ 4 := by decide
    exact small ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hs)⟩ hs (card_sylow_modEq_one 3 L)
  choose f hf using h
  let _ := Fintype.ofFinite (Sylow 3 L)
  have hlt : Fintype.card (Sylow 3 L) * 2 < Fintype.card F := by
    rw [← Nat.card_eq_fintype_card, ZMod.card]
    omega
  obtain ⟨P, hp⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hlt
  obtain ⟨r, s, t, hr, hs', ht, hrs, hrt, hst⟩ := Finset.two_lt_card_iff.mp hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 (P.dvd_card_of_dvd_card hd)
  have ho : orderOf (g.val.val : S) = 3 := by rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hg]
  have fixes (u : F) (hu : f u = P) : ∃ a : Fˣ, g.val.val • slope u = a • slope u :=
    hf u g.val (by rw [hu]; exact g.property)
  exact no_three_slopes ho hrs hrt hst (fixes r (Finset.mem_filter.mp hr).2)
    (fixes s (Finset.mem_filter.mp hs').2) (fixes t (Finset.mem_filter.mp ht).2)

private theorem align_first_line (hx : Nat.card (stabilizer S x) = 3 ∨
    Nat.card (stabilizer S x) = 39) : ∃ g : S, stabilizer S (g • x) ≤ borel := by
  rcases hx with h | h
  · obtain ⟨P, hp, he⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three (n := 1)
      borel (by rw [card_borel]; decide)
    obtain ⟨g, hg⟩ := conjugate_of_card_prime Nat.prime_three (by rw [card_sl]; decide)
      h (by simpa only [pow_one] using hp)
    exact ⟨g, by rw [stabilizer_smul_eq_stabilizer_map_conj, hg]; exact he⟩
  · obtain ⟨g, hg⟩ := exists_upper_le_conjugate (H := stabilizer S x) (by rw [h]; decide)
    rw [← stabilizer_smul_eq_stabilizer_map_conj] at hg
    refine ⟨g, le_borel_of_upper_le hg ?_⟩
    intro e
    have hc := Nat.card_congr (stabilizerEquivStabilizer (g := g) (a := x) rfl).toEquiv
    rw [h, e, card_top, card_sl] at hc
    omega

private theorem thirteen_of_three (hx : Nat.card (stabilizer S x) = 3 ∨
    Nat.card (stabilizer S x) = 39)
    (hd : ∀ g : S, 3 ∣ Nat.card (L ⊓ stabilizer S (g • x) : Subgroup S)) : 13 ∣ Nat.card L := by
  apply thirteen_of_all_slopes _ ((hd 1).trans (card_dvd_of_le inf_le_left))
  obtain ⟨k, hk⟩ := align_first_line hx
  intro t
  obtain ⟨g, hg⟩ := exists_frame (slope_ne_zero t)
  have h := hd (g * k)
  rw [mul_smul, stabilizer_smul_eq_stabilizer_map_conj] at h
  obtain ⟨P, hp, hP⟩ := Sylow.exists_subgroup_card_pow_prime_le Nat.prime_three (n := 1) _
    (by simpa only [pow_one] using h)
  rw [pow_one] at hp
  have hs := sylow_order_of_sq_not_dvd (G := S) Nat.prime_three
    (by rw [card_sl]; decide) (by rw [card_sl]; decide)
  let Q := Sylow.ofCard P (hp.trans hs.symm)
  refine ⟨Q.subtype (hP.trans inf_le_left), ?_⟩
  intro u hu
  have hum : u.val ∈ (stabilizer S (k • x)).map (MulAut.conj g).toMonoidHom := (hP hu).2
  obtain ⟨v, hv, ev⟩ := mem_map.mp hum
  obtain ⟨a, ha⟩ := scale_axis (hk hv)
  change g * v * g⁻¹ = u.val at ev
  refine ⟨a, ?_⟩
  rw [← ev, ← hg, mul_smul, inv_smul_smul, mul_smul, ha, smul_comm g]

/-- Suppose the first point has stabilizer of order one, three, seven, thirteen, or thirty-nine.
For every second point its coupling index is one, or it is three and the second stabilizer has
order divisible by thirteen, with the coupling subgroup proper in `SL(2, ZMod 13)`. -/
public theorem coupling_cases (hx : Nat.card (stabilizer S x) = 1 ∨
    Nat.card (stabilizer S x) = 3 ∨ Nat.card (stabilizer S x) = 7 ∨
    Nat.card (stabilizer S x) = 13 ∨ Nat.card (stabilizer S x) = 39) (y : Ω) :
    (stabilizer S y).relIndex (coupling S x y) = 1 ∨
    ((stabilizer S y).relIndex (coupling S x y) = 3 ∧
      13 ∣ Nat.card (stabilizer S y) ∧ coupling S x y ≠ ⊤) := by
  let K := stabilizer S y
  let J := coupling S x y
  let m := K.relIndex J
  have hd (g : S) : m ∣ Nat.card (J ⊓ stabilizer S (g • x) : Subgroup S) := coupling_index_dvd x y g
  have hm : m ∣ Nat.card (stabilizer S x) := by
    have h := hd 1
    rw [one_smul] at h
    exact h.trans (card_dvd_of_le inf_le_right)
  by_cases h1 : m = 1
  · exact .inl h1
  right
  have hbound : Nat.card (stabilizer S x) ≤ 39 := by omega
  have hm' := (Nat.le_of_dvd Nat.card_pos hm).trans hbound
  have ht : J ≠ ⊤ := by
    intro e
    have hi : m = K.index := by rw [show m = K.relIndex J from rfl, e, relIndex_top_right]
    have ho : ¬2 ∣ m := fun ha => (show ¬2 ∣ Nat.card (stabilizer S x) by omega) (ha.trans hm)
    exact h1 (hi.trans (index_eq_one.mpr (no_small_odd_index (hi ▸ hm') (hi ▸ ho))))
  have not_dvd {p : ℕ} (hp : p = 7 ∨ p = 13) : ¬p ∣ m := fun h =>
    exclude_large_prime hp hbound ht (fun g => h.trans (hd g))
  have h3 : m = 3 := by
    have small : ∀ n : Fin 40, n.val ≠ 1 → ¬7 ∣ n.val → ¬13 ∣ n.val →
        (n.val ∣ 1 ∨ n.val ∣ 3 ∨ n.val ∣ 7 ∨ n.val ∣ 13 ∨ n.val ∣ 39) → n.val = 3 := by decide
    apply small ⟨m, by omega⟩ h1 (not_dvd (.inl rfl)) (not_dvd (.inr rfl))
    rcases hx with h | h | h | h | h <;> rw [h] at hm <;> tauto
  rw [h3] at hm
  have h13 : 13 ∣ Nat.card J := thirteen_of_three (x := x) (by omega) (fun g => h3 ▸ hd g)
  have he := K.relIndex_mul_card J
  rw [inf_eq_left.mpr (stabilizer_le_coupling S x y), ← show m = K.relIndex J from rfl, h3] at he
  rw [← he] at h13
  exact ⟨h3, (show Nat.Coprime 13 3 by decide).dvd_of_dvd_mul_left h13, ht⟩

end MathlibExt.GroupTheory.TwoClosedSL
