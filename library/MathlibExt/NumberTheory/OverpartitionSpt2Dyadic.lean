/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OverpartitionSpt2
import Mathlib.Algebra.BigOperators.Ring.Nat
import MathlibExt.NumberTheory.DivisorCountParity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic congruences for smallest even parts in overpartitions

Six families of indices for which the count of smallest parts in overpartitions with even,
unoverlined smallest part is divisible by four.
-/

namespace MetaMathlibExt

open Finset Spt2

private lemma two_mul_card_of_even {n : ℕ} (hn : Even n) : (2 : ZMod 4) * n = 0 := by
  obtain ⟨k, hk⟩ := hn
  rw [hk, Nat.cast_add, ← two_mul, ← mul_assoc]
  rw [show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]

private def oddGap (m : ℕ) : Finset Quad :=
  (shapes (2 * m)).filter fun q => Odd q.2.1

private abbrev fixedCoords (q : Quad) : Prop := q.2.2.2 = q.1 ∧ q.2.2.1 = q.2.1

private def oddFixed (m : ℕ) : Finset Quad :=
  (oddGap m).filter fixedCoords

-- Conjugation pairs the nonfixed shapes with odd gap.
private lemma oddGap_remainder_even (m : ℕ) :
    Even ((oddGap m).filter fun q => ¬ fixedCoords q).card := by
  apply even_card_of_involution (f := fun (s, g, u, v) => (v, u, g, s))
  · rintro ⟨s, g, u, v⟩ h
    rw [mem_filter, oddGap, mem_filter, mem_shapes] at h
    obtain ⟨⟨⟨hs, hg, hu, hv, hes, hou, hsum⟩, hog⟩, hne⟩ := h
    have hev : Even v := by
      rw [← Nat.not_odd_iff_even]
      intro hov
      have h := (hes.mul_right u).add_odd ((hes.add_odd hog).mul hov)
      rw [hsum, Nat.odd_iff] at h
      omega
    change (v, u, g, s) ∈ (oddGap m).filter _
    rw [mem_filter, oddGap, mem_filter, mem_shapes]
    refine ⟨⟨⟨hv, hu, hg, hs, hev, hog, by nlinarith only [hsum]⟩, hou⟩, ?_⟩
    exact fun h => hne ⟨h.1.symm, h.2.symm⟩
  · intro q _
    rcases q with ⟨s, g, u, v⟩
    rfl
  · rintro ⟨s, g, u, v⟩ h he
    simp only [Prod.mk.injEq] at he
    exact (mem_filter.mp h).2 ⟨he.1, he.2.1⟩

private lemma oddFixed_data {m s g u v : ℕ} (h : (s, g, u, v) ∈ oddFixed m) :
    ∃ a : ℕ, 0 < a ∧ 0 < g ∧ Odd g ∧ 2 * (a * (a + g)) = m ∧
      (s, g, u, v) = (2 * a, g, g, 2 * a) := by
  rw [oddFixed, mem_filter, oddGap, mem_filter, mem_shapes] at h
  obtain ⟨⟨⟨hs, hg, _, _, ⟨a, ha⟩, _, hn⟩, ho⟩, hv, hu⟩ := h
  change v = s at hv
  change u = g at hu
  subst v
  subst u
  change s = a + a at ha
  subst s
  refine ⟨a, by omega, hg, ho, by nlinarith only [hn], ?_⟩
  simp [two_mul]

private lemma four_dvd_of_oddFixed {m : ℕ} {q : Quad} (h : q ∈ oddFixed m) : 4 ∣ m := by
  rcases q with ⟨s, g, u, v⟩
  obtain ⟨a, _, _, hg, hm, _⟩ := oddFixed_data h
  have he : Even (a * (a + g)) := by
    rw [Nat.even_mul]
    exact (Nat.even_or_odd a).imp_right fun ha => ha.add_odd hg
  rw [← hm, show 4 = 2 * 2 by decide]
  exact mul_dvd_mul_left 2 (even_iff_two_dvd.mp he)

-- Record the two complementary factors in increasing order.
private def fixedShape (a b : ℕ) : Quad :=
  let s := 2 * min a b
  let g := max a b - min a b
  (s, g, g, s)

private lemma fixedShape_mem {m a b : ℕ} (ha : Odd a) (hb : Even b) (hb₀ : 0 < b)
    (hab : 2 * (a * b) = m) : fixedShape a b ∈ oddFixed m := by
  have ha₀ := ha.pos
  rw [Nat.odd_iff] at ha
  rw [Nat.even_iff] at hb
  have hab' : a ≠ b := by omega
  have make (x y : ℕ) (hx : 0 < x) (hxy : x < y) (hodd : Odd (y - x))
      (he : 2 * (x * y) = m) : (2 * x, y - x, y - x, 2 * x) ∈ oddFixed m := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shapes.mpr ?_, hodd⟩, rfl, rfl⟩
    refine ⟨by omega, by omega, by omega, by omega, even_two_mul _, hodd, ?_⟩
    nlinarith only [he, congrArg (x * ·) (Nat.sub_add_cancel hxy.le)]
  rcases lt_or_gt_of_ne hab' with h | h
  · simpa only [fixedShape, min_eq_left h.le, max_eq_right h.le] using
      make a b ha₀ h (Nat.odd_iff.mpr (by omega)) hab
  · simpa only [fixedShape, min_eq_right h.le, max_eq_left h.le] using
      make b a hb₀ h (Nat.odd_iff.mpr (by omega)) (by rwa [mul_comm b a])

private def oddFactor (q : Quad) : ℕ :=
  let a := q.1 / 2
  if Odd a then a else a + q.2.1

private lemma oddFactor_fixedShape {a b : ℕ} (ha : Odd a) (hb : Even b) :
    oddFactor (fixedShape a b) = a := by
  rcases le_total a b with h | h
  · simp [oddFactor, fixedShape, min_eq_left h, max_eq_right h, ha]
  · simp [oddFactor, fixedShape, min_eq_right h, max_eq_left h, Nat.not_odd_iff_even.mpr hb,
      Nat.add_sub_of_le h]

private lemma odd_divisor {r a : ℕ} (hr : Odd r) (ha : a ∈ r.divisors) : Odd a :=
  Nat.not_even_iff_odd.mp fun he =>
    hr.not_two_dvd_nat (he.two_dvd.trans (Nat.dvd_of_mem_divisors ha))

private lemma oddFixed_card {r : ℕ} (hr : Odd r) (k : ℕ) :
    (oddFixed (2 * (2 ^ (k + 1) * r))).card = r.divisors.card := by
  symm
  let t := 2 ^ (k + 1) * r
  have ht : 0 < t := Nat.mul_pos (by positivity) hr.pos
  have hte : Even t := by
    simp only [t, pow_succ', mul_assoc]
    exact even_two_mul _
  have recover (a : ℕ) (ha : a ∈ r.divisors) : a * (t / a) = t :=
    Nat.mul_div_cancel' (dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors ha) _)
  have even_comp (a : ℕ) (ha : a ∈ r.divisors) : Even (t / a) := by
    have he := hte
    rw [← recover a ha, Nat.even_mul] at he
    exact he.resolve_left (Nat.not_even_iff_odd.mpr (odd_divisor hr ha))
  refine card_bij (fun a _ => fixedShape a (t / a)) ?_ ?_ ?_
  · intro a ha
    exact fixedShape_mem (odd_divisor hr ha) (even_comp a ha)
      (Nat.pos_of_ne_zero fun hz => ht.ne' (by simpa [hz] using (recover a ha).symm))
      (by rw [recover a ha])
  · intro a ha b hb hab
    simpa only [oddFactor_fixedShape (odd_divisor hr ha) (even_comp a ha),
      oddFactor_fixedShape (odd_divisor hr hb) (even_comp b hb)] using congrArg oddFactor hab
  · rintro ⟨s, g, u, v⟩ h
    obtain ⟨a, ha, hg, hog, hm, hq⟩ := oddFixed_data h
    change 2 * (a * (a + g)) = 2 * t at hm
    have heq : a * (a + g) = t := by omega
    have mem {d e : ℕ} (hd : Odd d) (hde : d * e = t) : d ∈ r.divisors := by
      have hc := hd.coprime_two_right.pow_right (k + 1)
      exact Nat.mem_divisors.mpr
        ⟨hc.dvd_of_dvd_mul_left ⟨e, hde.symm⟩, hr.pos.ne'⟩
    rw [hq]
    rcases Nat.even_or_odd a with hea | hoa
    · have hoa' := hea.add_odd hog
      have hd := mem hoa' (by simpa only [mul_comm] using heq)
      have hh : t / (a + g) = a := by
        rw [← heq, Nat.mul_div_cancel _ (by omega : 0 < a + g)]
      exact ⟨a + g, hd, by simp [hh, fixedShape]⟩
    · have hd := mem hoa heq
      have hh : t / a = a + g := by rw [← heq, Nat.mul_div_cancel_left _ ha]
      exact ⟨a, hd, by simp [hh, fixedShape]⟩

private lemma oddGap_even {r : ℕ} (hr : Odd r) (hn : ¬ IsSquare r) (j : ℕ) :
    Even (oddGap (2 ^ j * r)).card := by
  rw [← card_filter_add_card_filter_not (s := oddGap (2 ^ j * r)) fixedCoords]
  refine Even.add ?_ (oddGap_remainder_even _)
  change Even (oddFixed (2 ^ j * r)).card
  have small {m : ℕ} (hm : ¬ 4 ∣ m) : Even (oddFixed m).card := by
    have he : oddFixed m = ∅ := eq_empty_iff_forall_notMem.mpr
      fun _ h => hm (four_dvd_of_oddFixed h)
    rw [he, card_empty]
    exact Even.zero
  have hr' := Nat.odd_iff.mp hr
  rcases j with _ | _ | k
  · simpa only [pow_zero, one_mul] using small (m := r) (by omega)
  · exact small (m := 2 * r) (by omega)
  · rw [pow_succ', mul_assoc, oddFixed_card hr]
    exact Nat.even_card_divisors_of_not_isSquare hn

private def evenGap (m : ℕ) : Finset Quad :=
  (shapes (2 * m)).filter fun q => ¬ Odd q.2.1

private def oddRects (m : ℕ) : Finset Quad :=
  (rects 2 m).filter fun q => Odd q.1

-- The taller of the two rectangles sits over the smallest part size.
private def stack (x y u v : ℕ) : Quad :=
  if x < 2 * u then (2 * v, 2 * y, 2 * u - x, x) else (2 * y, 2 * v, x - 2 * u, 2 * u)

private lemma stack_mem {m x y u v : ℕ} (h : (x, y, u, v) ∈ oddRects m) :
    stack x y u v ∈ evenGap m := by
  simp only [oddRects, mem_filter, mem_rects (by decide : 0 < 2)] at h
  obtain ⟨⟨hx, hy, hu, hv, he⟩, ho⟩ := h
  have hox := Nat.odd_iff.mp ho
  unfold stack
  split <;> rename_i hlt <;>
    simp only [evenGap, mem_filter, mem_shapes, even_two_mul, Nat.odd_iff,
      Nat.mul_mod 2 _ 2, Nat.mod_self, zero_mul, Nat.zero_mod, zero_ne_one, not_false_eq_true,
      and_true, true_and]
  · refine ⟨by omega, by omega, by omega, hx, by omega, ?_⟩
    nlinarith only [he, congrArg (v * ·) (Nat.sub_add_cancel hlt.le)]
  · refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    nlinarith only [he, congrArg (y * ·) (Nat.sub_add_cancel (le_of_not_gt hlt))]

private lemma evenGap_card (m : ℕ) : (evenGap m).card = (oddRects m).card := by
  symm
  refine card_bij (fun (x, y, u, v) _ => stack x y u v) ?_ ?_ ?_
  · rintro ⟨x, y, u, v⟩ h
    exact stack_mem h
  · rintro ⟨x, y, u, v⟩ h ⟨x', y', u', v'⟩ h' he
    have hx := Nat.odd_iff.mp (mem_filter.mp h).2
    have hx' := Nat.odd_iff.mp (mem_filter.mp h').2
    change x % 2 = 1 at hx
    change x' % 2 = 1 at hx'
    dsimp only at he
    unfold stack at he
    split at he <;> split at he <;> simp only [Prod.mk.injEq] at he ⊢ <;> omega
  · rintro ⟨s, g, a, b⟩ h
    simp only [evenGap, mem_filter, mem_shapes, Nat.even_iff, Nat.odd_iff] at h
    obtain ⟨⟨hs, hg, ha, hb, hes, hoa, he⟩, heg⟩ := h
    have es : 2 * (s / 2) = s := by omega
    have eg : 2 * (g / 2) = g := by omega
    have area : s / 2 * (a + b) + g / 2 * b = m := by
      nlinarith only [he, congrArg (· * (a + b)) es, congrArg (· * b) eg]
    by_cases hob : Odd b
    · have hh : 2 * ((a + b) / 2) = a + b := by have := Nat.odd_iff.mp hob; omega
      refine ⟨(b, g / 2, (a + b) / 2, s / 2), ?_, ?_⟩
      · refine mem_filter.mpr ⟨(mem_rects (by decide : 0 < 2)).mpr
          ⟨hb, by omega, by omega, by omega, ?_⟩, hob⟩
        nlinarith only [area, congrArg (· * (s / 2)) hh]
      · simp [stack, hh, es, eg, show b < a + b by omega]
    · have hb' := Nat.even_iff.mp (Nat.not_odd_iff_even.mp hob)
      have hh : 2 * (b / 2) = b := by omega
      refine ⟨(a + b, s / 2, b / 2, g / 2), ?_, ?_⟩
      · refine mem_filter.mpr ⟨(mem_rects (by decide : 0 < 2)).mpr
          ⟨by omega, by omega, by omega, by omega, ?_⟩, Nat.odd_iff.mpr (by omega)⟩
        nlinarith only [area, congrArg (· * (g / 2)) hh]
      · simp [stack, hh, es, eg, show ¬a + b < b by omega]

-- Swap each rectangle's sides, except that two squares are swapped with each other.
private lemma unweighted_rects_even {m : ℕ} (hn : ∀ x : ℕ, 2 * (x * x) ≠ m) :
    Even (rects 1 m).card := by
  let f : Quad → Quad := fun (x, y, u, v) =>
    if x = y ∧ u = v then (u, v, x, y) else (y, x, v, u)
  refine even_card_of_involution (f := f) ?_ ?_ ?_
  · rintro ⟨x, y, u, v⟩ h
    obtain ⟨hx, hy, hu, hv, hsum⟩ := (mem_rects (by decide : 0 < 1)).mp h
    dsimp [f]
    split
    · exact (mem_rects (by decide : 0 < 1)).mpr ⟨hu, hv, hx, hy, by simpa [add_comm] using hsum⟩
    · exact (mem_rects (by decide : 0 < 1)).mpr ⟨hy, hx, hv, hu, by simpa [mul_comm] using hsum⟩
  · rintro ⟨x, y, u, v⟩ _
    by_cases h : x = y ∧ u = v
    · obtain ⟨rfl, rfl⟩ := h
      simp [f]
    · have h' : ¬(y = x ∧ v = u) := fun h' => h ⟨h'.1.symm, h'.2.symm⟩
      simp [f, h, h']
  · rintro ⟨x, y, u, v⟩ hm he
    simp only [f] at he
    split at he <;> simp only [Prod.mk.injEq] at he
    · rename_i hs
      obtain ⟨hu, hv, _, _⟩ := he
      subst u
      subst v
      obtain ⟨rfl, _⟩ := hs
      apply hn x
      have h := ((mem_rects (by decide : 0 < 1)).mp hm).2.2.2.2
      simpa [two_mul] using h
    · rename_i hs
      exact hs ⟨he.1.symm, he.2.2.1.symm⟩

private lemma evenRects_even {m : ℕ} (hn : ¬ IsSquare m) :
    Even ((rects 2 m).filter fun q => ¬ Odd q.1).card := by
  by_cases he : Even m
  · obtain ⟨k, hk⟩ := he
    rw [← two_mul] at hk
    subst m
    have hc : ((rects 2 (2 * k)).filter fun q => ¬ Odd q.1).card = (rects 1 k).card := by
      refine card_nbij' (fun (x, y, u, v) => (x / 2, y, u, v))
        (fun (x, y, u, v) => (2 * x, y, u, v)) ?_ ?_ ?_ ?_
      · rintro ⟨x, y, u, v⟩ h
        simp only [mem_coe, mem_filter, mem_rects (by decide : 0 < 2), Nat.not_odd_iff_even,
          Nat.even_iff] at h
        obtain ⟨⟨hx, hy, hu, hv, hsum⟩, hxe⟩ := h
        exact (mem_rects (by decide : 0 < 1)).mpr ⟨by omega, hy, hu, hv,
          by nlinarith only [hsum, congrArg (· * y) (show 2 * (x / 2) = x by omega)]⟩
      · rintro ⟨x, y, u, v⟩ h
        obtain ⟨hx, hy, hu, hv, hsum⟩ := (mem_rects (by decide : 0 < 1)).mp h
        exact mem_filter.mpr ⟨(mem_rects (by decide : 0 < 2)).mpr
          ⟨by omega, hy, hu, hv, by nlinarith only [hsum]⟩,
          Nat.not_odd_iff_even.mpr (even_two_mul _)⟩
      · rintro ⟨x, y, u, v⟩ h
        have hx := Nat.even_iff.mp (Nat.not_odd_iff_even.mp (mem_filter.mp h).2)
        simp only [Prod.mk.injEq, and_true]
        omega
      · rintro ⟨x, y, u, v⟩ _
        simp
    rw [hc]
    apply unweighted_rects_even
    intro x hx
    exact hn ⟨2 * x, by nlinarith only [hx]⟩
  · have h : (rects 2 m).filter (fun q => ¬ Odd q.1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ⟨x, y, u, v⟩ h
      obtain ⟨h, hx⟩ := mem_filter.mp h
      have hsum := ((mem_rects (by decide : 0 < 2)).mp h).2.2.2.2
      exact he (hsum ▸ ((Nat.not_odd_iff_even.mp hx).mul_right y).add (even_two_mul _))
    rw [h, card_empty]
    exact Even.zero

private abbrev evenSides (q : Quad) : Prop := Even q.1 ∧ Even q.2.1

-- At twice the area, rectangles with both first sides even can be halved and exchanged.
-- The remaining first rectangles have one even and one odd side, so transposition pairs them.
private lemma rects_double (m : ℕ) :
    (2 : ZMod 4) * (rects 2 (2 * m)).card = 2 * (rects 2 m).card := by
  let t := rects 2 (2 * m)
  have half {x : ℕ} (hx : Even x) : 2 * (x / 2) = x := by
    rw [Nat.even_iff] at hx
    omega
  have both : (t.filter evenSides).card = (rects 2 m).card := by
    refine card_nbij' (fun (x, y, u, v) => (u, v, x / 2, y / 2))
      (fun (x, y, u, v) => (2 * u, 2 * v, x, y)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, u, v⟩ h
      rw [mem_coe, mem_filter] at h
      change (x, y, u, v) ∈ rects 2 (2 * m) ∧ evenSides (x, y, u, v) at h
      rw [mem_rects (by decide : 0 < 2)] at h
      obtain ⟨⟨hx, hy, hu, hv, hsum⟩, he⟩ := h
      have ex := half (x := x) he.1
      have ey := half (x := y) he.2
      exact (mem_rects (by decide : 0 < 2)).mpr ⟨hu, hv, by omega, by omega,
        by nlinarith only [hsum, congrArg₂ (· * ·) ex ey]⟩
    · rintro ⟨x, y, u, v⟩ h
      obtain ⟨hx, hy, hu, hv, hsum⟩ := (mem_rects (by decide : 0 < 2)).mp h
      exact mem_filter.mpr ⟨(mem_rects (by decide : 0 < 2)).mpr
        ⟨by omega, by omega, hx, hy, by nlinarith only [hsum]⟩,
        even_two_mul _, even_two_mul _⟩
    · rintro ⟨x, y, u, v⟩ h
      have he := (mem_filter.mp h).2
      dsimp only
      rw [half he.1, half he.2]
    · rintro ⟨x, y, u, v⟩ _
      simp
  have rest : Even (t.filter fun q => ¬ evenSides q).card := by
    apply even_card_of_involution (f := fun (x, y, u, v) => (y, x, u, v))
    · rintro ⟨x, y, u, v⟩ h
      obtain ⟨hm, hn⟩ := mem_filter.mp h
      obtain ⟨hx, hy, hu, hv, hsum⟩ := (mem_rects (by decide : 0 < 2)).mp hm
      exact mem_filter.mpr ⟨(mem_rects (by decide : 0 < 2)).mpr
        ⟨hy, hx, hu, hv, by simpa only [mul_comm y x] using hsum⟩,
        fun h => hn ⟨h.2, h.1⟩⟩
    · rintro ⟨x, y, u, v⟩ _
      rfl
    · rintro ⟨x, y, u, v⟩ h heq
      obtain ⟨hm, hn⟩ := mem_filter.mp h
      have hsum := ((mem_rects (by decide : 0 < 2)).mp hm).2.2.2.2
      have he : y = x := congrArg Prod.fst heq
      subst y
      have hs : Even (x * x) := Nat.even_iff.mpr (by omega)
      have hx := (Nat.even_mul.mp hs).elim id id
      exact hn ⟨hx, hx⟩
  change (2 : ZMod 4) * t.card = _
  rw [← card_filter_add_card_filter_not (s := t) evenSides, Nat.cast_add, mul_add,
    two_mul_card_of_even rest, add_zero, both]

private lemma nonsquare_pow_two {r : ℕ} (hr : Odd r) (hn : ¬ IsSquare r) (j : ℕ) :
    ¬ IsSquare (2 ^ j * r) := by
  intro h
  apply hn
  rw [Nat.isSquare_iff_even_factorization] at h ⊢
  intro p hp
  by_cases hp₂ : p = 2
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd (Nat.not_even_iff_odd.mpr hr ∘ even_iff_two_dvd.mpr)]
    exact Even.zero
  · have hpnd : ¬p ∣ 2 ^ j := fun hd =>
      hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
    have hh := h p hp
    rwa [Nat.factorization_mul_apply_of_coprime (hr.coprime_two_left.pow_left j),
      Nat.factorization_eq_zero_of_not_dvd hpnd, zero_add] at hh

private lemma divisor_sum_scale {r : ℕ} (hr : Odd r) (hn : ¬ IsSquare r) (j : ℕ) :
    (↑(∑ d ∈ (2 ^ j * r).divisors, d : ℕ) : ZMod 4) = ↑(∑ d ∈ r.divisors, d : ℕ) := by
  have he : Even (∑ d ∈ r.divisors, d) := by
    rw [Finset.even_sum_iff_even_card_odd, filter_true_of_mem]
    · exact Nat.even_card_divisors_of_not_isSquare hn
    · exact fun _ hd => odd_divisor hr hd
  have ho : Odd (∑ d ∈ (2 ^ j).divisors, d) := by
    rw [Nat.divisors_prime_pow Nat.prime_two, sum_map, sum_range_succ']
    simp only [Function.Embedding.coeFn_mk, pow_zero]
    refine Even.add_odd (Finset.even_sum _ fun i _ => ?_) (by decide : Odd (1 : ℕ))
    rw [pow_succ']
    exact even_two_mul _
  obtain ⟨a, ha⟩ := ho
  obtain ⟨b, hb⟩ := he
  rw [(hr.coprime_two_left.pow_left j).sum_divisors_mul, Nat.cast_mul, ha, hb]
  push_cast
  calc
    _ = (4 : ZMod 4) * ((a : ZMod 4) * b) + (b + b) := by ring
    _ = _ := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]

private lemma spt_rects {m : ℕ} (hn : ¬ IsSquare m) (hg : Even (oddGap m).card) :
    (overpartitionSpt2 (2 * m) : ZMod 4) =
      ↑(∑ d ∈ m.divisors, d : ℕ) + 2 * (rects 2 m).card := by
  have hc := card_filter_add_card_filter_not (s := shapes (2 * m)) (fun q => Odd q.2.1)
  change (oddGap m).card + (evenGap m).card = (shapes (2 * m)).card at hc
  rw [split_count, single_sum, double_card, ← hc, Nat.cast_add, mul_add,
    two_mul_card_of_even hg, zero_add, evenGap_card]
  have h := card_filter_add_card_filter_not (s := rects 2 m) (fun q => Odd q.1)
  change (oddRects m).card + ((rects 2 m).filter fun q => ¬ Odd q.1).card = _ at h
  rw [← h, Nat.cast_add, mul_add, two_mul_card_of_even (evenRects_even hn), add_zero]

private lemma dyadic_invariant {r : ℕ} (hr : Odd r) (hn : ¬ IsSquare r) (j : ℕ) :
    (overpartitionSpt2 (2 * (2 ^ j * r)) : ZMod 4) = overpartitionSpt2 (2 * r) := by
  have hd : (2 : ZMod 4) * (rects 2 (2 ^ j * r)).card = 2 * (rects 2 r).card := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, rects_double, ih]
  have hbase := oddGap_even hr hn 0
  simp only [pow_zero, one_mul] at hbase
  rw [spt_rects (nonsquare_pow_two hr hn j) (oddGap_even hr hn j),
    spt_rects hn hbase, divisor_sum_scale hr hn, hd]

private lemma seven_mod_eight {r : ℕ} (h : r % 8 = 7) (hn : ∀ x : ℕ, x * x ≠ r) :
    overpartitionSpt2 (2 * r) % 4 = 0 := by
  have hr : Odd r := Nat.odd_iff.mpr (by omega)
  have hns : ¬ IsSquare r := fun ⟨x, hx⟩ => hn x hx.symm
  have hbase := oddGap_even hr hns 0
  simp only [pow_zero, one_mul] at hbase
  have hnrep : ∀ x u : ℕ, x * x + 2 * (u * u) ≠ r := by
    intro x u he
    have hxe : (x : ZMod 8) * x + 2 * ((u : ZMod 8) * u) = 7 := by
      rw [← Nat.cast_ofNat (R := ZMod 8) (n := 2), ← Nat.cast_mul, ← Nat.cast_mul,
        ← Nat.cast_mul, ← Nat.cast_add, he, ← ZMod.natCast_mod, h, Nat.cast_ofNat]
    exact (show ∀ x u : ZMod 8, x * x + 2 * (u * u) ≠ 7 by decide) _ _ hxe
  have hz := two_mul_card_of_even (rects_even (by decide : 0 < 2) hnrep)
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, spt_rects hns hbase, hz, add_zero,
    Nat.cast_sum]
  apply cancel_divisors hn
  intro a b hab
  have hm : (a : ZMod 4) * b = 3 := by
    rw [← Nat.cast_mul, hab, ← ZMod.natCast_mod, show r % 4 = 3 by omega, Nat.cast_ofNat]
  exact (show ∀ a b : ZMod 4, a * b = 3 → a + b = 0 by decide) _ _ hm

private lemma dyadic_zero {r : ℕ} (hr : Odd r) (hn : ∀ x : ℕ, x * x ≠ r) (j : ℕ)
    (h : overpartitionSpt2 (2 * r) % 4 = 0) : overpartitionSpt2 (2 * (2 ^ j * r)) % 4 = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff] at h ⊢
  rw [dyadic_invariant hr (fun ⟨x, hx⟩ => hn x hx.symm) j]
  exact h

/--
**Congruences modulo 4 for $\overline{\mathrm{spt2}}$ along powers of 2.** Let
$\overline{\mathrm{spt2}}(N)$ be the number of smallest parts in the overpartitions of $N$ whose
smallest part is even and not overlined. For all natural numbers $j$ and $n$,
$\overline{\mathrm{spt2}}(N)$ is divisible by $4$ for each of the six values
$N = 2^{j+4} n + 7 \cdot 2^{j+1}$, $N = 2^{j+2} \cdot 9 n + 15 \cdot 2^{j+1}$,
$N = 2^{j+4} \cdot 3 n + 17 \cdot 2^{j+1}$, $N = 2^{j+3} \cdot 9 n + 21 \cdot 2^{j+1}$,
$N = 2^{j+4} \cdot 5 n + 17 \cdot 2^{j+1}$ and $N = 2^{j+4} \cdot 5 n + 33 \cdot 2^{j+1}$.

Source: Robson da Silva, *Extending Congruences for the Number of Smallest Parts in
Overpartitions with Smallest Part Even*, INTEGERS 26 (2026), Article A62, Theorem 2.
-/
public theorem overpartitionSpt2_dyadic_congruences (j n : ℕ) :
    overpartitionSpt2 (2 ^ (j + 4) * n + 7 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 2) * 9 * n + 15 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 3 * n + 17 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 3) * 9 * n + 21 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 5 * n + 17 * 2 ^ (j + 1)) % 4 = 0 ∧
      overpartitionSpt2 (2 ^ (j + 4) * 5 * n + 33 * 2 ^ (j + 1)) % 4 = 0 := by
  have h₁ := nonsquare (m := 8 * n + 7) (k := 8) (r := 7) (by omega) (by decide)
  have h₂ := nonsquare (m := 18 * n + 15) (k := 9) (r := 6) (by omega) (by decide)
  have h₃ := nonsquare (m := 24 * n + 17) (k := 3) (r := 2) (by omega) (by decide)
  have h₄ := nonsquare (m := 36 * n + 21) (k := 9) (r := 3) (by omega) (by decide)
  have h₅ := nonsquare (m := 40 * n + 17) (k := 5) (r := 2) (by omega) (by decide)
  have h₆ := nonsquare (m := 40 * n + 33) (k := 5) (r := 3) (by omega) (by decide)
  obtain ⟨hb₂, hb₃, hb₄⟩ := overpartitionSpt2_basic_congruences n
  rw [show 2 ^ (j + 4) * n + 7 * 2 ^ (j + 1) = 2 * (2 ^ j * (8 * n + 7)) by
      simp only [pow_add]; ring,
    show 2 ^ (j + 2) * 9 * n + 15 * 2 ^ (j + 1) = 2 * (2 ^ j * (18 * n + 15)) by
      simp only [pow_add]; ring,
    show 2 ^ (j + 4) * 3 * n + 17 * 2 ^ (j + 1) = 2 * (2 ^ j * (24 * n + 17)) by
      simp only [pow_add]; ring,
    show 2 ^ (j + 3) * 9 * n + 21 * 2 ^ (j + 1) = 2 * (2 ^ j * (36 * n + 21)) by
      simp only [pow_add]; ring,
    show 2 ^ (j + 4) * 5 * n + 17 * 2 ^ (j + 1) = 2 * (2 ^ j * (40 * n + 17)) by
      simp only [pow_add]; ring,
    show 2 ^ (j + 4) * 5 * n + 33 * 2 ^ (j + 1) = 2 * (2 ^ j * (40 * n + 33)) by
      simp only [pow_add]; ring]
  refine ⟨dyadic_zero (Nat.odd_iff.mpr (by omega)) h₁ j (seven_mod_eight (by omega) h₁),
    dyadic_zero (Nat.odd_iff.mpr (by omega)) h₂ j ?_,
    dyadic_zero (Nat.odd_iff.mpr (by omega)) h₃ j ?_,
    dyadic_zero (Nat.odd_iff.mpr (by omega)) h₄ j ?_,
    dyadic_zero (Nat.odd_iff.mpr (by omega)) h₅ j (one_mod_eight (by omega) h₅),
    dyadic_zero (Nat.odd_iff.mpr (by omega)) h₆ j (one_mod_eight (by omega) h₆)⟩
  · rw [show 2 * (18 * n + 15) = 36 * n + 30 by omega]
    exact hb₂
  · rw [show 2 * (24 * n + 17) = 48 * n + 34 by omega]
    exact hb₃
  · rw [show 2 * (36 * n + 21) = 72 * n + 42 by omega]
    exact hb₄

end MetaMathlibExt
