/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.NumberTheory.Digits.CommaNotReachShift
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Counting non-escaping starts in a comma danger interval

The shift from the previous base misses a special terminal value and certain starts with
penultimate digit zero. Along an internal step `(x, y) → (x + y + 1, y - 1)`, the quantity
`x + T(y + 1)` is invariant, where `T` is the triangular number. At a terminal point with
last digit `a`, this invariant equals `b + T(a)`. This gives a triangular-difference count
for the missed starts, following Lemma 16 of the source cited below.
-/

namespace MetaMathlibExt

open Finset Relation

private def num (b m x y : ℕ) : ℕ := b ^ m - b ^ 2 + x * b + y

private def StaysBelow (b m v : ℕ) : Prop :=
  ∀ t, ReflTransGen (IsCommaSucc b) v t → t < b ^ m

private theorem num_ge (b m x y : ℕ) : b ^ m - b ^ 2 ≤ num b m x y := by
  unfold num
  omega

private theorem num_lt {b m x y : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m) (hy : y < b) :
    num b m x y < b ^ m ↔ x < b := by
  have hp : b ^ 2 ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    num b m x y < b ^ m ↔ x * b + y < b ^ 2 := by
      simp only [num]
      omega
    _ ↔ x < b := by
      rw [Nat.pow_two, ← Nat.add_zero (b * b), Nat.mul_add_lt_iff_of_lt hy (by omega : 0 < b)]
      omega

private theorem num_mod {b m x y : ℕ} (hm : 3 ≤ m) (hy : y < b) : num b m x y % b = y := by
  have hd : b ∣ b ^ m - b ^ 2 := Nat.dvd_sub
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow b (show 1 ≤ m by omega))
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow b (show 1 ≤ 2 by decide))
  rw [num, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mul_add_mod_of_lt hy,
    zero_add, Nat.mod_eq_of_lt hy]

private theorem num_inj {b m x y x' y' : ℕ} (hy : y < b) (hy' : y' < b)
    (h : num b m x y = num b m x' y') : x = x' ∧ y = y' := by
  have hh : x * b + y = x' * b + y' := by unfold num at h; omega
  have he : y = y' := by
    simpa only [Nat.mul_add_mod_of_lt hy, Nat.mul_add_mod_of_lt hy'] using congrArg (· % b) hh
  exact ⟨Nat.mul_right_cancel (by omega : 0 < b) (by omega), he⟩

private theorem exists_digits {b m v : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m)
    (hlo : b ^ m - b ^ 2 ≤ v) (hhi : v < b ^ m) :
    ∃ x y, x < b ∧ y < b ∧ v = num b m x y := by
  let u := v - (b ^ m - b ^ 2)
  have hy : u % b < b := Nat.mod_lt _ (by omega)
  have hre : v = num b m (u / b) (u % b) := by
    rw [num, Nat.add_assoc, Nat.div_add_mod']
    exact (Nat.add_sub_of_le hlo).symm
  exact ⟨_, _, (num_lt hb hm hy).1 (hre ▸ hhi), hy, hre⟩

private theorem staysBelow_of_step_iff {b m v w : ℕ} (hv : v < b ^ m)
    (hs : ∀ t, IsCommaSucc b v t ↔ t = w) : StaysBelow b m v ↔ StaysBelow b m w := by
  constructor
  · intro h t ht
    exact h t (.head ((hs w).2 rfl) ht)
  · intro h t ht
    rcases ht.cases_head with rfl | ⟨u, hu, hut⟩
    · exact hv
    · obtain rfl := (hs u).1 hu
      exact h t hut

-- At the last digit `b - 1`, the candidate using leading digit `1` reaches the cutoff.
private theorem not_staysBelow_max {b m x : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m) (hx : x < b) :
    ¬ StaysBelow b m (num b m x (b - 1)) := by
  have hy : b - 1 < b := by omega
  have hge : b ^ m ≤ num b m (x + b) 0 := by
    rw [← not_lt, num_lt hb hm (by omega : 0 < b)]
    omega
  have he : num b m x (b - 1) + b * (b - 1) + 1 = num b m (x + b) 0 := by
    simp only [num, Nat.add_mul, Nat.mul_comm b (b - 1), Nat.sub_one_mul, Nat.add_zero, Nat.pow_two]
    have h : b ≤ b * b := Nat.le_mul_of_pos_right b (by omega)
    omega
  intro h
  apply (not_lt_of_ge hge) (h _ (.single ?_))
  rw [isCommaSucc_iff_near_pow hb hm (num_ge ..) ((num_lt hb hm hy).2 hx), num_mod hm hy]
  exact Or.inr ⟨he.symm, hge⟩

private theorem not_staysBelow_zero {b m x : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m) (hx : x < b) :
    ¬ StaysBelow b m (num b m x 0) := by
  have hstep : IsCommaSucc b (num b m x 0) (num b m x (b - 1)) := by
    have hy : 0 < b := by omega
    rw [isCommaSucc_iff_near_pow hb hm (num_ge ..) ((num_lt hb hm hy).2 hx), num_mod hm hy]
    exact Or.inl ⟨by simp [num], (num_lt hb hm (by omega)).2 hx⟩
  exact fun h => not_staysBelow_max hb hm hx fun t ht => h t (.head hstep ht)

-- Below the maximal last digit, the three possibilities are an internal step, a terminal
-- point on the diagonal `x + y + 1 = b`, and an exit, in that order.
private theorem staysBelow_pos {b m x y : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m)
    (hx : x < b) (hy : 0 < y) (hmax : y + 1 < b) :
    StaysBelow b m (num b m x y) ↔
      if x + y + 1 < b then StaysBelow b m (num b m (x + y + 1) (y - 1))
      else x + y + 1 = b := by
  have hyb : y < b := by omega
  have hv := (num_lt hb hm hyb).2 hx
  have hcarry : num b m x y + b * y + (b - 1) = num b m (x + y + 1) (y - 1) := by
    simp only [num, Nat.add_mul, Nat.one_mul, Nat.mul_comm b y]
    omega
  have hcross : num b m x y + b * y + 1 = num b m (x + y) (y + 1) := by
    simp only [num, Nat.add_mul, Nat.mul_comm b y]
    ac_rfl
  have hsucc (t : ℕ) : IsCommaSucc b (num b m x y) t ↔
      (t = num b m (x + y + 1) (y - 1) ∧ x + y + 1 < b) ∨
      (t = num b m (x + y) (y + 1) ∧ b ≤ x + y) := by
    rw [isCommaSucc_iff_near_pow hb hm (num_ge ..) hv, num_mod hm hyb, hcarry, hcross]
    constructor <;> rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, (num_lt hb hm (by omega)).1 h⟩
    · exact Or.inr ⟨rfl, le_of_not_gt fun hh => h.not_gt ((num_lt hb hm hmax).2 hh)⟩
    · exact Or.inl ⟨rfl, (num_lt hb hm (by omega)).2 h⟩
    · exact Or.inr ⟨rfl, le_of_not_gt fun hh => h.not_gt ((num_lt hb hm hmax).1 hh)⟩
  by_cases hi : x + y + 1 < b
  · rw [ite_eq_left hi]
    refine staysBelow_of_step_iff hv fun t => ?_
    simp [hsucc, hi, show ¬ b ≤ x + y by omega]
  · rw [ite_eq_right hi]
    constructor
    · intro h
      by_contra! he
      have he' : b ≤ x + y := by omega
      exact he'.not_gt ((num_lt hb hm hmax).1 (h _ (.single ((hsucc _).2 (Or.inr ⟨rfl, he'⟩)))))
    · intro he t ht
      rcases ht.cases_head with rfl | ⟨u, hu, _⟩
      · exact hv
      · rcases (hsucc u).1 hu with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private def tri (n : ℕ) : ℕ := n * (n + 1) / 2

private theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  unfold tri
  rw [h]
  omega

private theorem tri_strictMono : StrictMono tri :=
  strictMono_nat_of_lt_succ fun n => by rw [tri_succ]; omega

-- Instead of indexing the entire trajectory, carry its invariant through the recursion
-- on the last digit. In particular, reaching zero cannot be a terminal witness.
private theorem staysBelow_iff_tri {b m x y : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m)
    (hx : x < b) (hy : y + 1 < b) :
    StaysBelow b m (num b m x y) ↔ ∃ a, 0 < a ∧ a ≤ y ∧ x + tri (y + 1) = b + tri a := by
  induction y generalizing x with
  | zero =>
    exact iff_of_false (not_staysBelow_zero hb hm hx) (by rintro ⟨a, ha, ha', _⟩; omega)
  | succ y ih =>
    rw [staysBelow_pos hb hm hx (by omega) hy, tri_succ (y + 1)]
    by_cases hi : x + (y + 1) + 1 < b
    · rw [ite_eq_left hi, Nat.add_sub_cancel, ih hi (by omega)]
      constructor
      · rintro ⟨a, ha, hay, he⟩
        exact ⟨a, ha, by omega, by omega⟩
      · rintro ⟨a, ha, hay, he⟩
        have hne : a ≠ y + 1 := by rintro rfl; omega
        exact ⟨a, ha, by omega, by omega⟩
    · rw [ite_eq_right hi]
      constructor
      · intro he
        exact ⟨y + 1, by omega, le_rfl, by omega⟩
      · rintro ⟨a, _, hay, he⟩
        have hle := tri_strictMono.monotone hay
        omega

open Classical in
private noncomputable def starts (b m : ℕ) : Finset ℕ :=
  (Ico (b ^ m - b ^ 2) (b ^ m)).filter (StaysBelow b m)

private theorem mem_starts {b m v : ℕ} : v ∈ starts b m ↔
    b ^ m - b ^ 2 ≤ v ∧ v < b ^ m ∧ StaysBelow b m v := by
  simp only [starts, mem_filter, mem_Ico, and_assoc]

private theorem num_mem_starts {b m x y : ℕ} (hb : 2 ≤ b) (hm : 3 ≤ m)
    (hx : x < b) (hy : y < b) : num b m x y ∈ starts b m ↔ StaysBelow b m (num b m x y) := by
  rw [mem_starts, and_iff_right (num_ge ..), and_iff_right ((num_lt hb hm hy).2 hx)]

private theorem starts_two (m : ℕ) (hm : 3 ≤ m) : starts 2 m = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro v hv
  obtain ⟨hlo, hhi, hstay⟩ := mem_starts.1 hv
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_digits (by decide : 2 ≤ 2) hm hlo hhi
  have hy' : y = 0 ∨ y = 2 - 1 := by omega
  rcases hy' with rfl | rfl
  · exact not_staysBelow_zero (by decide : 2 ≤ 2) hm hx hstay
  · exact not_staysBelow_max (by decide : 2 ≤ 2) hm hx hstay

private noncomputable def digitStarts (c m : ℕ) : Finset (ℕ × ℕ) :=
  (range c ×ˢ range c).filter fun p => num c m p.1 p.2 ∈ starts c m

private theorem mem_digitStarts {c m : ℕ} {p : ℕ × ℕ} : p ∈ digitStarts c m ↔
    p.1 < c ∧ p.2 < c ∧ num c m p.1 p.2 ∈ starts c m := by
  simp only [digitStarts, mem_filter, mem_product, mem_range, and_assoc]

private theorem card_digitStarts {c m : ℕ} (hc : 2 ≤ c) (hm : 3 ≤ m) :
    (digitStarts c m).card = (starts c m).card := by
  refine card_nbij (fun p => num c m p.1 p.2) (fun p hp => (mem_digitStarts.1 hp).2.2) ?_ ?_
  · intro p hp q hq he
    exact Prod.ext_iff.2 (num_inj (mem_digitStarts.1 hp).2.1 (mem_digitStarts.1 hq).2.1 he)
  · intro v hv
    have hs := mem_starts.1 hv
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_digits hc hm hs.1 hs.2.1
    exact ⟨(x, y), mem_digitStarts.2 ⟨hx, hy, hv⟩, rfl⟩

private noncomputable def shifted (b m : ℕ) : Finset ℕ :=
  (digitStarts (b - 1) m).image fun p => num b m (p.1 + 1) p.2

private theorem mem_shifted {b m w : ℕ} : w ∈ shifted b m ↔
    ∃ x y, x < b - 1 ∧ y < b - 1 ∧ num (b - 1) m x y ∈ starts (b - 1) m ∧
      w = num b m (x + 1) y := by
  constructor
  · intro h
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := mem_image.1 h
    exact ⟨x, y, (mem_digitStarts.1 hp).1, (mem_digitStarts.1 hp).2.1,
      (mem_digitStarts.1 hp).2.2, rfl⟩
  · rintro ⟨x, y, hx, hy, hv, rfl⟩
    exact mem_image.2 ⟨(x, y), mem_digitStarts.2 ⟨hx, hy, hv⟩, rfl⟩

private theorem shifted_subset {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    shifted b m ⊆ starts b m := by
  intro w hw
  obtain ⟨x, y, hx, hy, hv, rfl⟩ := mem_shifted.1 hw
  exact mem_starts.2 ((commaNotReach_shift_injection b m hb hm).1 x y hx hy (mem_starts.1 hv))

private theorem card_shifted {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    (shifted b m).card = (starts (b - 1) m).card := by
  rw [shifted, ← card_digitStarts (by omega : 2 ≤ b - 1) hm]
  apply card_image_of_injOn
  intro p hp q hq he
  have hp' := mem_digitStarts.1 hp
  have hq' := mem_digitStarts.1 hq
  exact Prod.ext_iff.2
    ((commaNotReach_shift_injection b m hb hm).2.1 _ _ _ _ hp'.1 hp'.2.1 hq'.1 hq'.2.1 he)

private theorem mem_uncovered {b m w : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    w ∈ starts b m \ shifted b m ↔
      w = num b m 1 (b - 2) ∨ ∃ y, 0 < y ∧ y + 1 < b ∧ w = num b m 0 y ∧
        ∃ a, 0 < a ∧ a ≤ y ∧ tri (y + 1) = b + tri a := by
  rw [mem_sdiff]
  constructor
  · rintro ⟨hw, hn⟩
    have hmiss := (commaNotReach_shift_injection b m hb hm).2.2 w (mem_starts.1 hw)
    have h := hmiss (by
      rintro ⟨x, y, hx, hy, hv, he⟩
      exact hn (mem_shifted.2 ⟨x, y, hx, hy, mem_starts.2 hv, he⟩))
    rcases h with he | ⟨y, hy, hy', he⟩
    · exact Or.inl (by simpa [num] using he)
    · have hre : w = num b m 0 y := by simpa [num] using he
      exact Or.inr ⟨y, hy, by omega, hre, by
        have ht := (staysBelow_iff_tri (by omega : 2 ≤ b) hm (by omega : 0 < b)
          (by omega : y + 1 < b)).1 (hre ▸ (mem_starts.1 hw).2.2)
        simpa only [zero_add] using ht⟩
  · rintro (rfl | ⟨y, _, hy, rfl, ht⟩)
    · refine ⟨(num_mem_starts (by omega) hm (by omega) (by omega)).2 ?_, ?_⟩
      · rw [staysBelow_pos (by omega) hm (by omega) (by omega) (by omega), ite_eq_right (by omega)]
        omega
      · intro h
        obtain ⟨x, y, _, hy, hv, he⟩ := mem_shifted.1 h
        obtain ⟨hx, hy'⟩ := num_inj (by omega : b - 2 < b) (by omega : y < b) he
        have hx' : x = 0 := by omega
        rw [hx', ← hy'] at hv
        exact not_staysBelow_max (by omega) hm (by omega) (mem_starts.1 hv).2.2
    · refine ⟨(num_mem_starts (by omega) hm (by omega) (by omega)).2 ?_, ?_⟩
      · exact (staysBelow_iff_tri (by omega) hm (by omega) hy).2 (by simpa only [zero_add] using ht)
      · intro h
        obtain ⟨x, s, _, hs, _, he⟩ := mem_shifted.1 h
        have hx := (num_inj (by omega : y < b) (by omega : s < b) he).1
        omega

-- A difference with upper index `b` must be the consecutive pair `(b, b - 1)`.
private def differences (b : ℕ) : Finset (ℕ × ℕ) :=
  (range (b + 1) ×ˢ range (b + 1)).filter fun p =>
    0 < p.2 ∧ p.2 < p.1 ∧ tri p.1 = b + tri p.2

private theorem mem_differences {b : ℕ} {p : ℕ × ℕ} : p ∈ differences b ↔
    p.1 ≤ b ∧ p.2 ≤ b ∧ 0 < p.2 ∧ p.2 < p.1 ∧ tri p.1 = b + tri p.2 := by
  simp only [differences, mem_filter, mem_product, mem_range, Nat.lt_succ_iff, and_assoc]

private def uncoveredValue (b m : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 = b then num b m 1 (b - 2) else num b m 0 (p.1 - 1)

private theorem card_uncovered {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    (differences b).card = (starts b m \ shifted b m).card := by
  refine card_nbij (uncoveredValue b m) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hi, _, ha, hai, he⟩ := mem_differences.1 hp
    apply (mem_uncovered hb hm).2
    by_cases h : p.1 = b
    · exact Or.inl (by simp [uncoveredValue, h])
    · have hi' : p.1 - 1 + 1 = p.1 := by omega
      exact Or.inr ⟨p.1 - 1, by omega, by omega, by simp [uncoveredValue, h],
        p.2, ha, by omega, hi' ▸ he⟩
  · intro p hp q hq he
    obtain ⟨hi, _, ha, hai, htri⟩ := mem_differences.1 hp
    obtain ⟨hj, _, hc, hcj, htrj⟩ := mem_differences.1 hq
    have hij : p.1 = q.1 := by
      by_cases hpb : p.1 = b <;> by_cases hqb : q.1 = b
      · exact hpb.trans hqb.symm
      · simp only [uncoveredValue, ite_eq_left hpb, ite_eq_right hqb] at he
        have h := (num_inj (by omega : b - 2 < b) (by omega : q.1 - 1 < b) he).1
        omega
      · simp only [uncoveredValue, ite_eq_right hpb, ite_eq_left hqb] at he
        have h := (num_inj (by omega : p.1 - 1 < b) (by omega : b - 2 < b) he).1
        omega
      · simp only [uncoveredValue, ite_eq_right hpb, ite_eq_right hqb] at he
        have h := (num_inj (by omega : p.1 - 1 < b) (by omega : q.1 - 1 < b) he).2
        omega
    apply Prod.ext hij (tri_strictMono.injective ?_)
    rw [hij] at htri
    omega
  · intro w hw
    rcases (mem_uncovered hb hm).1 hw with he | ⟨y, _, hy, he, a, ha, hay, ht⟩
    · have h : tri b = b + tri (b - 1) := by
        have h := tri_succ (b - 1)
        rw [show b - 1 + 1 = b by omega] at h
        omega
      exact ⟨(b, b - 1), mem_differences.2 ⟨le_rfl, by omega, by omega, by omega, h⟩,
        by simpa [uncoveredValue] using he.symm⟩
    · exact ⟨(y + 1, a), mem_differences.2 ⟨by omega, by omega, ha, by omega, ht⟩, by
        simpa [uncoveredValue, ne_of_lt hy] using he.symm⟩

private theorem card_starts_step {b m : ℕ} (hb : 3 ≤ b) (hm : 3 ≤ m) :
    (starts b m).card = (differences b).card + (starts (b - 1) m).card := by
  rw [card_uncovered hb hm, ← card_shifted hb hm]
  exact (card_sdiff_add_card_eq_card (shifted_subset hb hm)).symm

private def weight (p : ℕ × ℕ) : ℕ := p.1 * (p.1 + 3) / 2 + p.2 * p.1

private theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ, Nat.mul_add, Nat.mul_add, ih]
    ring

private theorem weight_eq (n j : ℕ) : weight (n, j) = tri n + (j + 1) * n := by
  have h : n * (n + 3) = n * (n + 1) + 2 * n := by ring
  unfold weight
  dsimp only
  rw [h, ← two_mul_tri, Nat.add_mul, Nat.one_mul]
  omega

-- Reindex `i > a ≥ 1` by the gap `n = i - a` and `j = a - 1`.
private theorem tri_add (n a : ℕ) : tri (n + a) = tri a + tri n + a * n := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  rw [Nat.mul_add, Nat.mul_add, two_mul_tri, two_mul_tri, two_mul_tri]
  ring

private theorem index_le_of_difference {i a b : ℕ} (hai : a < i) (he : tri i = b + tri a) :
    i ≤ b := by
  have hit := tri_succ (i - 1)
  rw [show i - 1 + 1 = i by omega] at hit
  have hle := tri_strictMono.monotone (show a ≤ i - 1 by omega)
  omega

private def coeffs (b : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 b ×ˢ range (b + 1)).filter fun p => weight p ≤ b

private theorem mem_coeffs {b : ℕ} {p : ℕ × ℕ} : p ∈ coeffs b ↔
    0 < p.1 ∧ weight p ≤ b := by
  simp only [coeffs, mem_filter, mem_product, mem_Icc, mem_range, Nat.lt_succ_iff, and_assoc]
  constructor
  · exact fun ⟨h, _, _, hp⟩ => ⟨h, hp⟩
  · rintro ⟨hn, he⟩
    have h₁ : p.1 ≤ (p.2 + 1) * p.1 := Nat.le_mul_of_pos_left _ (by omega)
    have h₂ : p.2 + 1 ≤ (p.2 + 1) * p.1 := Nat.le_mul_of_pos_right _ hn
    have h := weight_eq p.1 p.2
    change weight p = _ at h
    exact ⟨hn, by omega, by omega, he⟩

private theorem mem_coeffs_sdiff {b : ℕ} (hb : 0 < b) {p : ℕ × ℕ} :
    p ∈ coeffs b \ coeffs (b - 1) ↔ 0 < p.1 ∧ weight p = b := by
  simp only [mem_sdiff, mem_coeffs]
  omega

private theorem card_coeffs_sdiff {b : ℕ} (hb : 0 < b) :
    (coeffs b \ coeffs (b - 1)).card = (differences b).card := by
  refine card_nbij' (fun p => (p.1 + (p.2 + 1), p.2 + 1)) (fun p => (p.1 - p.2, p.2 - 1))
    ?_ ?_ ?_ ?_
  · rintro ⟨n, j⟩ hp
    obtain ⟨hn, hw⟩ := (mem_coeffs_sdiff hb).1 hp
    change 0 < n at hn
    have he : tri (n + (j + 1)) = b + tri (j + 1) := by
      rw [tri_add, ← hw, weight_eq]
      omega
    have hi := index_le_of_difference (by omega : j + 1 < n + (j + 1)) he
    change (n + (j + 1), j + 1) ∈ differences b
    exact mem_differences.2 ⟨hi, by omega, by omega, by omega, he⟩
  · rintro ⟨i, a⟩ hp
    obtain ⟨_, _, ha, hai, he⟩ := mem_differences.1 hp
    change 0 < a at ha
    change a < i at hai
    change tri i = b + tri a at he
    change (i - a, a - 1) ∈ coeffs b \ coeffs (b - 1)
    refine (mem_coeffs_sdiff hb).2 ⟨show 0 < i - a by omega, ?_⟩
    rw [weight_eq, Nat.sub_add_cancel ha]
    have ht := tri_add (i - a) a
    rw [Nat.sub_add_cancel hai.le] at ht
    omega
  · rintro ⟨n, j⟩ _
    change (n + (j + 1) - (j + 1), j + 1 - 1) = (n, j)
    simp
  · rintro ⟨i, a⟩ hp
    have h := mem_differences.1 hp
    change _ ∧ _ ∧ 0 < a ∧ a < i ∧ _ at h
    change (i - a + (a - 1 + 1), a - 1 + 1) = (i, a)
    rw [Nat.sub_add_cancel h.2.2.1, Nat.sub_add_cancel h.2.2.2.1.le]

private theorem card_coeffs_step {b : ℕ} (hb : 0 < b) :
    (coeffs b).card = (differences b).card + (coeffs (b - 1)).card := by
  rw [← card_coeffs_sdiff hb]
  exact (card_sdiff_add_card_eq_card (fun _ hp =>
    mem_coeffs.2 ⟨(mem_coeffs.1 hp).1, (mem_coeffs.1 hp).2.trans (Nat.sub_le _ _)⟩)).symm

private theorem card_starts_add_one (m : ℕ) (hm : 3 ≤ m) (b : ℕ) (hb : 2 ≤ b) :
    (starts b m).card + 1 = (coeffs b).card := by
  induction b, hb using Nat.le_induction with
  | base => rw [starts_two m hm]; decide
  | succ b hb ih =>
    rw [card_starts_step (by omega) hm, card_coeffs_step (by omega), Nat.add_sub_cancel,
      Nat.add_assoc, ih]

open Classical in
/-- For `b ≥ 2` and `m ≥ 3`, the number `D(b)` of initial values in the danger interval
`[b^m - b², b^m)` whose base-`b` comma sequence never reaches `b^m` is independent of `m` and has
generating function `∑ D(b) t^b = (1 - t)⁻¹ (∑_{n ≥ 1} t^{n(n+3)/2} / (1 - t^n) - t²)`; stated
through the coefficient of `t^b`: `D(b) + 1 = #{(n, j) : n ≥ 1, j ≥ 0, n(n + 3)/2 + j n ≤ b}`. The
source states Theorem 2 for `m ≥ 2`, but it fails at `m = 2`: in base `3` the values `3` and `4` of
`[0, 9)` never reach `9` (from `3` the sequence is `3, 4`, and `4` has no comma successor), while
`D(3) = 1`.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Theorem 2 (`jis-2025-25.5.5-thm-2`). -/
public theorem commaDangerInterval_card_not_reach (b m : ℕ) (hb : 2 ≤ b) (hm : 3 ≤ m) :
    ((Finset.Ico (b ^ m - b ^ 2) (b ^ m)).filter fun v =>
        ∀ t, Relation.ReflTransGen (IsCommaSucc b) v t → t < b ^ m).card + 1 =
      ((Finset.Icc 1 b ×ˢ Finset.range (b + 1)).filter fun p =>
        p.1 * (p.1 + 3) / 2 + p.2 * p.1 ≤ b).card :=
  card_starts_add_one m hm b hb

end MetaMathlibExt
