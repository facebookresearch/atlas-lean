/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

/-!
# Inversion sequences avoiding nine or eight length-3 patterns

Let `B = {000, 010, 100, 101, 102, 110, 120, 201, 210}`. An inversion sequence `e` avoids `B`
exactly when `e_i < e_k` and `e_i ≤ e_j` for all `i < j < k`: its entries before the last one
increase weakly, and `e_i < e_{i+2}` for every `i`. Call an inversion sequence *valid* when all
its entries satisfy these conditions, the last one included. Splitting a valid sequence at its
last position `p` with `e_p = p` gives the Motzkin recurrence for the numbers `M_n` of valid
sequences of length `n`, so `M = 1 + x M + x² M²`. Counting avoiders and valid sequences by
their last two entries gives `|I_{n+1}(B)| + |I_n(B)| = 2 M_{n+1} - M_n` for `n ≥ 1`, that is
`(1 + x) F_B = (2 - x) M - 2`. Since `1 - x - 2x² M` is the square root of `1 - 2x - 3x²` with
constant term `1`, the closed form follows.

Removing one of `110`, `101`, `100` from `B` allows a new triple, but only in the last three
positions. The additional avoiders correspond bijectively to the shorter `B`-avoiders ending
in a descent `a b`: replace that descent by `a a b`, `a b a` or `a b b`, respectively. In
particular the preceding prefix must itself be weakly increasing with no value repeated three
times, and all its entries must be below `b`. The new count in length `n + 1` is therefore
`|I_{n+1}(B)| + |I_n(B)| - M_n = 2 (M_{n+1} - M_n)` for `n ≥ 1`.

Sequences are stored as lists with the newest entry first.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24 (2024),
  Article A76, Theorem 22 (pp. 106–107).
-/

namespace MetaMathlibExt

open Finset PowerSeries

namespace invSeqAvoidGF_nine_patterns

/-! ### Valid prefixes, stored newest entry first -/

/-- The least admissible next entry after the reversed list `r`. -/
private def lo : List ℕ → ℕ
  | [] => 0
  | [b] => b
  | b :: c :: _ => if c = b then b + 1 else b

/-- Reversed weakly increasing inversion sequences in which no value occurs three times. -/
private def ValidR : List ℕ → Prop
  | [] => True
  | a :: r => ValidR r ∧ lo r ≤ a ∧ a ≤ r.length

/-- The reversed valid sequences of length `L`, built by adding admissible newest entries. -/
private def V : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (V L).biUnion fun r => (Ico (lo r) (L + 1)).image (· :: r)

private theorem mem_V {L : ℕ} {r : List ℕ} : r ∈ V L ↔ r.length = L ∧ ValidR r := by
  induction L generalizing r with
  | zero => cases r <;> simp [V, ValidR]
  | succ L ih =>
    cases r with
    | nil => simp [V]
    | cons a r =>
      simp only [V, mem_biUnion, mem_image, mem_Ico, List.cons.injEq, ih, List.length_cons,
        ValidR]
      constructor
      · rintro ⟨r', ⟨hl, hv⟩, x, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨by omega, hv, h1, by omega⟩
      · rintro ⟨hl, hv, h1, h2⟩
        exact ⟨r, ⟨by omega, hv⟩, a, ⟨h1, by omega⟩, rfl, rfl⟩

private theorem lt_length_of_mem {r : List ℕ} (h : ValidR r) : ∀ x ∈ r, x < r.length := by
  induction r with
  | nil => simp
  | cons a r ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · simpa using Nat.lt_succ_of_le h.2.2
    · simpa using Nat.lt_succ_of_lt (ih h.1 x hx)

private theorem lo_le {r : List ℕ} (h : ValidR r) : lo r ≤ r.length := by
  match r, h with
  | [], _ => simp [lo]
  | [b], h => simpa [lo] using Nat.le_succ_of_le h.2.2
  | b :: c :: t, h =>
    simp only [lo, List.length_cons]
    have := h.2.2
    simp only [List.length_cons] at this
    split_ifs <;> omega

/-! ### The Motzkin recurrence for valid prefixes -/

/-- The last position `p` of a reversed sequence whose entry is `p`. -/
private def lastTight : List ℕ → ℕ
  | [] => 0
  | a :: r => if a = r.length then r.length else lastTight r

/-- The reversed valid sequence whose last position `p` with entry `p` is followed by `p`, with
the shorter valid sequences `t` before and `s` (shifted by `p + 1`) after. -/
private def glue (p : ℕ) (s t : List ℕ) : List ℕ := s.map (· + (p + 1)) ++ p :: p :: t

private theorem lo_glue (p : ℕ) (s t : List ℕ) : lo (glue p s t) = lo s + (p + 1) := by
  match s with
  | [] => simp [glue, lo]
  | [b] => simp [glue, lo]; omega
  | b :: c :: s => simp [glue, lo]; split_ifs <;> omega

private theorem glue_cons (p a : ℕ) (s t : List ℕ) :
    glue p (a :: s) t = (a + (p + 1)) :: glue p s t := rfl

private theorem length_glue (p : ℕ) (s t : List ℕ) :
    (glue p s t).length = s.length + t.length + 2 := by
  simp [glue]; omega

private theorem validR_pp {p : ℕ} {t : List ℕ} (ht : t ∈ V p) : ValidR (p :: p :: t) := by
  obtain ⟨hl, hv⟩ := mem_V.mp ht
  have hlo := lo_le hv
  have hlt := lt_length_of_mem hv
  refine ⟨⟨hv, by omega, by omega⟩, ?_, by simp; omega⟩
  match t, hlt with
  | [], _ => simp [lo]
  | c :: t, hlt =>
    have := hlt c (by simp)
    simp only [lo]
    split_ifs <;> omega

private theorem validR_glue {p : ℕ} {s t : List ℕ} (hs : ValidR s) (ht : t ∈ V p) :
    ValidR (glue p s t) := by
  induction s with
  | nil => exact validR_pp ht
  | cons a s ih =>
    have hl := (mem_V.mp ht).1
    rw [glue_cons]
    refine ⟨ih hs.1, ?_, ?_⟩
    · rw [lo_glue]; have := hs.2.1; omega
    · rw [length_glue]; have := hs.2.2; omega

private theorem lastTight_glue {p : ℕ} {s t : List ℕ} (hs : ValidR s) (ht : t.length = p) :
    lastTight (glue p s t) = p := by
  induction s with
  | nil => simp [glue, lastTight, ht]
  | cons a s ih =>
    have h1 := hs.2.2
    have h2 : (glue p s t).length = s.length + p + 2 := by rw [length_glue, ht]
    change (if a + (p + 1) = (glue p s t).length then _ else lastTight (glue p s t)) = p
    split_ifs with h
    · omega
    · exact ih hs.1

private theorem glue_inj {p p' : ℕ} {s s' t t' : List ℕ} (hs : ValidR s) (hs' : ValidR s')
    (ht : t.length = p) (ht' : t'.length = p') (h : glue p s t = glue p' s' t') :
    p = p' ∧ s = s' ∧ t = t' := by
  have hp : p = p' := by rw [← lastTight_glue hs ht, ← lastTight_glue hs' ht', h]
  subst hp
  have hl : s.length = s'.length := by
    have := congrArg List.length h
    rw [length_glue, length_glue] at this
    omega
  obtain ⟨h1, h2⟩ := List.append_inj h (by simpa using hl)
  refine ⟨rfl, List.map_injective_iff.mpr (add_left_injective _) h1, ?_⟩
  simpa using h2

private theorem decompose (m : ℕ) {r : List ℕ} (hr : r ∈ V (m + 2)) :
    (∃ q ∈ V (m + 1), r = (m + 1) :: q) ∨
      ∃ p ≤ m, ∃ s ∈ V (m - p), ∃ t ∈ V p, r = glue p s t := by
  induction m generalizing r with
  | zero =>
    obtain ⟨hl, hv⟩ := mem_V.mp hr
    match r, hl, hv with
    | [a, b], _, hv =>
      obtain ⟨⟨-, -, hb⟩, ha, ha'⟩ := hv
      simp only [List.length_cons, List.length_nil, lo] at hb ha ha'
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
      · right
        refine ⟨0, le_rfl, [], by simp [V], [], by simp [V], ?_⟩
        simp [glue]; omega
      · left
        exact ⟨[b], mem_V.mpr ⟨rfl, ⟨trivial, by simp [lo], by simpa using hb⟩⟩, rfl⟩
  | succ m ih =>
    obtain ⟨hl, hv⟩ := mem_V.mp hr
    match r, hl, hv with
    | a :: r0, hl, ⟨hv0, hlo, ha⟩ =>
      simp only [List.length_cons] at hl ha
      have hr0 : r0 ∈ V (m + 2) := mem_V.mpr ⟨by omega, hv0⟩
      by_cases hat : a = m + 2
      · left; exact ⟨r0, hr0, by rw [hat]⟩
      right
      rcases ih hr0 with ⟨q, hq, rfl⟩ | ⟨p, hp, s, hs, t, ht, rfl⟩
      · obtain ⟨hql, hqv⟩ := mem_V.mp hq
        have hlo' : lo ((m + 1) :: q) = m + 1 := by
          cases q with
          | nil => simp at hql
          | cons c q' =>
            have := hqv.2.2
            simp only [List.length_cons] at hql this
            simp only [lo]; split_ifs <;> omega
        rw [hlo'] at hlo
        refine ⟨m + 1, le_rfl, [], by simp [V], q, hq, ?_⟩
        simp [glue]; omega
      · have hs' := mem_V.mp hs
        have ht' := mem_V.mp ht
        rw [lo_glue] at hlo
        rw [length_glue] at hl ha
        refine ⟨p, by omega, (a - (p + 1)) :: s, ?_, t, ht, ?_⟩
        · refine mem_V.mpr ⟨by simp; omega, hs'.2, by omega, by omega⟩
        · simp [glue]; omega

private theorem card_V_succ_succ (m : ℕ) :
    (V (m + 2)).card = (V (m + 1)).card +
      ∑ p ∈ range (m + 1), (V p).card * (V (m - p)).card := by
  have hset : V (m + 2) = (V (m + 1)).image ((m + 1) :: ·) ∪
      (range (m + 1)).biUnion fun p =>
        (V (m - p) ×ˢ V p).image fun st => glue p st.1 st.2 := by
    ext r
    constructor
    · intro hr
      rcases decompose m hr with ⟨q, hq, rfl⟩ | ⟨p, hp, s, hs, t, ht, rfl⟩
      · exact mem_union_left _ (mem_image_of_mem _ hq)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨p, by simp; omega, ?_⟩)
        exact mem_image.mpr ⟨(s, t), mem_product.mpr ⟨hs, ht⟩, rfl⟩
    · intro hr
      rcases mem_union.mp hr with hr | hr
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
        obtain ⟨hl, hv⟩ := mem_V.mp hq
        exact mem_V.mpr ⟨by simp [hl], hv, by
          have := lo_le hv; omega, by omega⟩
      · obtain ⟨p, hp, hr⟩ := mem_biUnion.mp hr
        obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hr
        obtain ⟨hs, ht⟩ := mem_product.mp hst
        simp only [mem_range] at hp
        have hs' := mem_V.mp hs
        have ht' := mem_V.mp ht
        refine mem_V.mpr ⟨?_, validR_glue hs'.2 ht⟩
        rw [length_glue, hs'.1, ht'.1]; omega
  rw [hset, card_union_of_disjoint, card_image_of_injective _ (fun _ _ h => List.cons_injective h),
    card_biUnion]
  · congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [card_image_of_injOn, card_product, mul_comm]
    rintro ⟨s, t⟩ hst ⟨s', t'⟩ hst' h
    simp only [coe_product, Set.mem_prod, mem_coe] at hst hst'
    obtain ⟨-, rfl, rfl⟩ := glue_inj (mem_V.mp hst.1).2 (mem_V.mp hst'.1).2
      (mem_V.mp hst.2).1 (mem_V.mp hst'.2).1 h
    rfl
  · intro p _ p' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro r hr hr'
    obtain ⟨⟨s, t⟩, hst, rfl⟩ := mem_image.mp hr
    obtain ⟨⟨s', t'⟩, hst', h⟩ := mem_image.mp hr'
    obtain ⟨hs, ht⟩ := mem_product.mp hst
    obtain ⟨hs', ht'⟩ := mem_product.mp hst'
    exact hne (glue_inj (mem_V.mp hs').2 (mem_V.mp hs).2 (mem_V.mp ht').1 (mem_V.mp ht).1 h).1.symm
  · rw [disjoint_left]
    intro r hr hr'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
    obtain ⟨p, hp, hr'⟩ := mem_biUnion.mp hr'
    obtain ⟨⟨s, t⟩, hst, h⟩ := mem_image.mp hr'
    obtain ⟨hs, ht⟩ := mem_product.mp hst
    simp only [mem_range] at hp
    have h1 := lastTight_glue (mem_V.mp hs).2 (mem_V.mp ht).1
    rw [h] at h1
    have h2 : lastTight ((m + 1) :: q) = m + 1 := by
      simp [lastTight, (mem_V.mp hq).1]
    omega


/-! ### Counting by the last entry -/

/-- The least admissible last entry of an avoider whose other entries form `r`. -/
private def lo' : List ℕ → ℕ
  | _ :: c :: _ => c + 1
  | _ => 0

/-- The reversed avoiders of length `L`. -/
private def W : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | L + 1 => (V L).biUnion fun r => (Ico (lo' r) (L + 1)).image (· :: r)

private theorem pairwiseDisjoint_cons (L : ℕ) (f : List ℕ → ℕ) :
    (V L : Set (List ℕ)).PairwiseDisjoint fun r => (Ico (f r) (L + 1)).image (· :: r) := by
  intro r _ r' _ hne
  simp only [Function.onFun]
  rw [disjoint_left]
  intro l hl hl'
  obtain ⟨x, -, rfl⟩ := mem_image.mp hl
  obtain ⟨x', -, h⟩ := mem_image.mp hl'
  exact hne (List.cons.inj h).2.symm

private theorem sum_cons (L : ℕ) (f : List ℕ → ℕ) (φ : List ℕ → ℤ) :
    ∑ l ∈ (V L).biUnion (fun r => (Ico (f r) (L + 1)).image (· :: r)), φ l =
      ∑ r ∈ V L, ∑ x ∈ Ico (f r) (L + 1), φ (x :: r) := by
  rw [sum_biUnion (pairwiseDisjoint_cons L f)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_image fun _ _ _ _ h => (List.cons.inj h).1]

private theorem card_cons (L : ℕ) (f : List ℕ → ℕ) (hf : ∀ r ∈ V L, f r ≤ L + 1) :
    (((V L).biUnion (fun r => (Ico (f r) (L + 1)).image (· :: r))).card : ℤ) =
      ∑ r ∈ V L, ((L : ℤ) + 1 - f r) := by
  rw [card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  rw [sum_cons L f (fun _ => 1)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (hf r hr)]
  push_cast; ring

private theorem card_V_succ (L : ℕ) :
    ((V (L + 1)).card : ℤ) = ∑ r ∈ V L, ((L : ℤ) + 1 - lo r) :=
  card_cons L lo fun r hr => by
    have := lo_le (mem_V.mp hr).2; rw [(mem_V.mp hr).1] at this; omega

private theorem lo'_le {r : List ℕ} (h : ValidR r) : lo' r ≤ r.length := by
  match r, h with
  | [], _ => simp [lo']
  | [_], _ => simp [lo']
  | b :: c :: t, h =>
    have := lt_length_of_mem h.1 c (by simp)
    simp only [lo', List.length_cons] at this ⊢
    omega

private theorem card_W_succ (L : ℕ) :
    ((W (L + 1)).card : ℤ) = ∑ r ∈ V L, ((L : ℤ) + 1 - lo' r) :=
  by
    rw [W]
    exact card_cons L lo' fun r hr => by
      have := lo'_le (mem_V.mp hr).2; rw [(mem_V.mp hr).1] at this; omega

private theorem two_sum_Ico (c t : ℕ) :
    ∑ y ∈ Ico (c + 1) (c + 1 + t), (2 * (y : ℤ)) = t * (2 * c + t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, sum_Ico_succ_top (by omega), ih]
    push_cast; ring

/-- The sum over the children of a reversed prefix ending in `c`, with `L = c + 2 + t`. -/
private theorem sum_children_inner (c t l : ℕ) (hl : l = c ∨ l = c + 1) :
    ∑ y ∈ Ico l (c + 1 + t),
      (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) = 0 := by
  have hmain : ∑ y ∈ Ico (c + 1) (c + 1 + t),
      (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) = 0 := by
    have : ∀ y ∈ Ico (c + 1) (c + 1 + t),
        (-(if c = y then 1 else 2) * ((c : ℤ) + 1 + t - y) + ((c : ℤ) + 1 + t - c)) =
          2 * (y : ℤ) - (2 * c + t + 1) := by
      intro y hy
      rw [ite_eq_right (by simp at hy; omega)]
      ring
    rw [sum_congr rfl this, sum_sub_distrib, two_sum_Ico, sum_const, Nat.card_Ico]
    simp only [nsmul_eq_mul]
    push_cast [show c + 1 + t - (c + 1) = t by omega]
    ring
  rcases hl with rfl | rfl
  · rw [sum_eq_sum_Ico_succ_bot (by omega), hmain]
    simp
  · exact hmain

/-- The sum over the children of a reversed prefix ending in `a`, with `L = a + 2 + t`. -/
private theorem sum_children_outer (a t l : ℕ) (hl : l = a ∨ l = a + 1) :
    ∑ x ∈ Ico l (a + 2 + t),
      (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) =
        -(if l = a then 2 else 1) * ((t : ℤ) + 1) := by
  have hmain : ∑ x ∈ Ico (a + 1) (a + 1 + (t + 1)),
      (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) = -((t : ℤ) + 1) := by
    have : ∀ x ∈ Ico (a + 1) (a + 1 + (t + 1)),
        (2 * ((if a = x then x + 1 else x : ℕ) : ℤ) - (a + 1) - (a + 2 + t)) =
          2 * (x : ℤ) - (2 * a + t + 3) := by
      intro x hx
      rw [ite_eq_right (by simp at hx; omega)]
      ring
    rw [sum_congr rfl this, sum_sub_distrib, two_sum_Ico, sum_const, Nat.card_Ico]
    simp only [nsmul_eq_mul]
    push_cast [show a + 1 + (t + 1) - (a + 1) = t + 1 by omega]
    ring
  rw [show a + 2 + t = a + 1 + (t + 1) by omega]
  rcases hl with rfl | rfl
  · rw [sum_eq_sum_Ico_succ_bot (by omega), hmain, ite_eq_left rfl, ite_eq_left rfl]
    push_cast; ring
  · rw [hmain, ite_eq_right (by omega)]
    ring

private theorem lo_cons_eq {a : ℕ} {r : List ℕ} : lo (a :: r) = a ∨ lo (a :: r) = a + 1 := by
  cases r with
  | nil => simp [lo]
  | cons c r => simp only [lo]; split_ifs <;> simp

private theorem key (m : ℕ) :
    ((W (m + 4)).card : ℤ) + (W (m + 3)).card = 2 * (V (m + 4)).card - (V (m + 3)).card := by
  set L := m + 3 with hL
  have h1 : ((W (L + 1)).card : ℤ) - 2 * (V (L + 1)).card + (V L).card =
      ∑ h ∈ V L, (2 * (lo h : ℤ) - lo' h - L) := by
    rw [card_W_succ, card_V_succ, card_eq_sum_ones (V L), Nat.cast_sum, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun h _ => ?_
    push_cast; ring
  have h2 : ∑ h ∈ V L, (2 * (lo h : ℤ) - lo' h - L) =
      ∑ k ∈ V (m + 2), -(if lo k = k.headD 0 then 2 else 1) * ((L : ℤ) - 1 - k.headD 0) := by
    rw [show V L = (V (m + 2)).biUnion fun r => (Ico (lo r) (m + 2 + 1)).image (· :: r) from rfl,
      sum_cons]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkl, hkv⟩ := mem_V.mp hk
    match k, hkl, hkv with
    | a :: k0, hkl, hkv =>
      have ha := hkv.2.2
      simp only [List.length_cons] at hkl ha
      have := sum_children_outer a (m + 1 - a) (lo (a :: k0)) lo_cons_eq
      rw [show a + 2 + (m + 1 - a) = m + 2 + 1 by omega] at this
      simp only [List.headD_cons]
      convert this using 2 with x
      · simp only [lo, lo', hL]
        split_ifs <;> push_cast <;> omega
      · by_cases h : lo (a :: k0) = a <;> simp [h]
      · rw [hL]; push_cast; omega
  have h3 : ((W L).card : ℤ) = ∑ k ∈ V (m + 2), ((L : ℤ) - lo' k) := by
    rw [hL, card_W_succ]
    push_cast; rfl
  have h4 : ∑ k ∈ V (m + 2),
      (-(if lo k = k.headD 0 then 2 else 1) * ((L : ℤ) - 1 - k.headD 0) + ((L : ℤ) - lo' k)) =
        0 := by
    rw [show V (m + 2) = (V (m + 1)).biUnion fun r => (Ico (lo r) (m + 1 + 1)).image (· :: r)
      from rfl, sum_cons]
    refine sum_eq_zero fun g hg => ?_
    obtain ⟨hgl, hgv⟩ := mem_V.mp hg
    match g, hgl, hgv with
    | c :: g0, hgl, hgv =>
      have hc := hgv.2.2
      simp only [List.length_cons] at hgl hc
      have := sum_children_inner c (m + 1 - c) (lo (c :: g0)) lo_cons_eq
      rw [show c + 1 + (m + 1 - c) = m + 1 + 1 by omega] at this
      rw [← this]
      refine sum_congr rfl fun y _ => ?_
      simp only [List.headD_cons, lo, lo', hL]
      push_cast [show ((m + 1 - c : ℕ) : ℤ) = m + 1 - c by omega]
      by_cases hcy : c = y
      · subst hcy; simp; ring
      · simp [hcy]; ring
  rw [sum_add_distrib] at h4
  rw [show m + 4 = L + 1 from rfl]
  linarith

/-! ### From pattern avoidance to valid prefixes -/

private theorem validR_iff {r : List ℕ} : ValidR r ↔
    (∀ j (h : j < r.length), r[j] + j + 1 ≤ r.length) ∧
      (∀ j (h : j + 1 < r.length), r[j + 1] ≤ r[j]) ∧
      (∀ j (h : j + 2 < r.length), r[j + 2] < r[j]) := by
  induction r with
  | nil => simp [ValidR]
  | cons a r ih =>
    simp only [ValidR, ih, List.length_cons]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, hlo, ha⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · cases j with
        | zero => simp; omega
        | succ j => simp only [List.getElem_cons_succ]; have := h1 j (by omega); omega
      · cases j with
        | zero =>
          match r, hlo with
          | [b], hlo => simpa [lo] using hlo
          | b :: c :: r, hlo => simp only [lo] at hlo; simp; split_ifs at hlo <;> omega
        | succ j => simpa using h2 j (by omega)
      · cases j with
        | zero =>
          match r, hlo, h2 with
          | b :: c :: r, hlo, h2 =>
            have := h2 0 (by simp)
            simp only [lo] at hlo; simp at this ⊢; split_ifs at hlo <;> omega
        | succ j => simpa using h3 j (by omega)
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩, ?_, by simpa using h1 0 (by omega)⟩
      · have := h1 (j + 1) (by omega)
        simp only [List.getElem_cons_succ] at this; omega
      · have := h2 (j + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this
      · have := h3 (j + 1) (by omega)
        simpa only [List.getElem_cons_succ] using this
      match r, h2, h3 with
      | [], _, _ => simp [lo]
      | [b], h2, _ => simpa [lo] using h2 0 (by simp)
      | b :: c :: r, h2, h3 =>
        have e1 := h2 0 (by simp)
        have e2 := h3 0 (by simp)
        simp at e1 e2
        simp only [lo]; split_ifs <;> omega

private theorem mem_W_succ {L : ℕ} {r : List ℕ} : r ∈ W (L + 1) ↔
    ∃ x r0, r = x :: r0 ∧ r0 ∈ V L ∧ lo' r0 ≤ x ∧ x ≤ L := by
  simp only [W, mem_biUnion, mem_image, mem_Ico]
  constructor
  · rintro ⟨r0, hr0, x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x, r0, rfl, hr0, h1, by omega⟩
  · rintro ⟨x, r0, rfl, hr0, h1, h2⟩
    exact ⟨r0, hr0, x, ⟨h1, by omega⟩, rfl⟩

/-- The nine patterns. -/
private abbrev B : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
    ![2, 0, 1], ![2, 1, 0]}

/-- The location of the repeated value in the exceptional triple. -/
private inductive Extra where
  | firstPair | ends | lastPair

private def eight : Extra → Set (Fin 3 → ℕ)
  | .firstPair => {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0],
      ![2, 0, 1], ![2, 1, 0]}
  | .ends => {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
      ![2, 0, 1], ![2, 1, 0]}
  | .lastPair => {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0],
      ![2, 0, 1], ![2, 1, 0]}

private def Ordinary (x y z : ℕ) : Prop := x < z ∧ x ≤ y

private def Allowed (k : Extra) (x y z : ℕ) : Prop :=
  Ordinary x y z ∨ match k with
    | .firstPair => x = y ∧ z < x
    | .ends => x = z ∧ y < x
    | .lastPair => y = z ∧ y < x

private theorem triples (x y z : ℕ) :
    ((∀ p ∈ B, ¬ InvSeqPatternSameOrder x y z p) ↔ x < z ∧ x ≤ y) ∧
      ∀ k, Allowed k x y z ↔ ∀ p ∈ eight k, ¬ InvSeqPatternSameOrder x y z p := by
  have h000 : InvSeqPatternSameOrder x y z ![0, 0, 0] ↔ x = y ∧ y = z := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h010 : InvSeqPatternSameOrder x y z ![0, 1, 0] ↔ x = z ∧ x < y := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h100 : InvSeqPatternSameOrder x y z ![1, 0, 0] ↔ y = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h101 : InvSeqPatternSameOrder x y z ![1, 0, 1] ↔ x = z ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h102 : InvSeqPatternSameOrder x y z ![1, 0, 2] ↔ y < x ∧ x < z := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h110 : InvSeqPatternSameOrder x y z ![1, 1, 0] ↔ x = y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h120 : InvSeqPatternSameOrder x y z ![1, 2, 0] ↔ x < y ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h201 : InvSeqPatternSameOrder x y z ![2, 0, 1] ↔ y < z ∧ z < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  have h210 : InvSeqPatternSameOrder x y z ![2, 1, 0] ↔ z < y ∧ y < x := by
    simp [invSeqPatternSameOrder_iff]; omega
  constructor
  · simp only [Set.forall_mem_insert, Set.forall_mem_singleton, h000, h010, h100, h101, h102,
      h110, h120, h201, h210]
    omega
  · intro k
    cases k <;> simp only [eight, Allowed, Ordinary, Set.forall_mem_insert,
      Set.forall_mem_singleton, h000, h010, h100, h101, h102, h110, h120, h201, h210] <;> omega

private theorem avoid_iff {n : ℕ} (e : Fin n → ℕ) :
    (∀ p ∈ B, ¬ InvSeqContainsPattern e p) ↔
      ∀ i j k : Fin n, i < j → j < k → e i < e k ∧ e i ≤ e j := by
  simp only [invSeqContainsPattern_iff_exists_indices]
  constructor
  · intro h i j k hij hjk
    exact (triples _ _ _).1.mp fun p hp hs => h p hp ⟨i, j, k, hij, hjk, hs⟩
  · rintro h p hp ⟨i, j, k, hij, hjk, hs⟩
    exact (triples _ _ _).1.mpr (h i j k hij hjk) p hp hs

/-- The conditions on an extended sequence `g` of length `L + 1`. -/
private theorem local_iff (L : ℕ) (g : ℕ → ℕ) :
    ((∀ i < L + 1, g i ≤ i) ∧
      ∀ i j k, i < j → j < k → k < L + 1 → g i < g k ∧ g i ≤ g j) ↔
    ((∀ i < L, g i ≤ i) ∧ (∀ i, i + 1 < L → g i ≤ g (i + 1)) ∧
      (∀ i, i + 2 < L → g i < g (i + 2))) ∧ (2 ≤ L → g (L - 2) < g L) ∧ g L ≤ L := by
  constructor
  · rintro ⟨hb, ht⟩
    refine ⟨⟨fun i hi => hb i (by omega), fun i hi => (ht i (i + 1) (i + 2) (by omega) (by omega)
      (by omega)).2, fun i hi => (ht i (i + 1) (i + 2) (by omega) (by omega) (by omega)).1⟩,
      fun hL => ?_, hb L (by omega)⟩
    have := (ht (L - 2) (L - 1) L (by omega) (by omega) (by omega)).1
    exact this
  · rintro ⟨⟨hb, hm, hs⟩, hlast, hL⟩
    have mono : ∀ i j, i ≤ j → j < L → g i ≤ g j := by
      intro i j hij hj
      induction j with
      | zero => rw [show i = 0 by omega]
      | succ j ih =>
        rcases Nat.eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact (ih (by omega) (by omega)).trans (hm j (by omega))
    refine ⟨fun i hi => ?_, fun i j k hij hjk hk => ⟨?_, mono i j hij.le (by omega)⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hb i hi
      · exact hL
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · have := hs (k - 2) (by omega)
        rw [show k - 2 + 2 = k by omega] at this
        exact lt_of_le_of_lt (mono i (k - 2) (by omega) (by omega)) this
      · exact lt_of_le_of_lt (mono i (k - 2) (by omega) (by omega)) (hlast (by omega))

private theorem good_iff {L : ℕ} (e : Fin (L + 1) → ℕ) :
    ((∀ i, e i ≤ i) ∧ ∀ p ∈ B, ¬ InvSeqContainsPattern e p) ↔
      (List.ofFn e).reverse ∈ W (L + 1) := by
  set g : ℕ → ℕ := fun i => if h : i < L + 1 then e ⟨i, h⟩ else 0 with hg
  have hge : ∀ i : Fin (L + 1), e i = g i := fun i => by simp only [hg]; rw [dite_eq_left i.2]
  rw [avoid_iff]
  have hlhs : ((∀ i, e i ≤ i) ∧ ∀ i j k : Fin (L + 1), i < j → j < k → e i < e k ∧ e i ≤ e j) ↔
      ((∀ i < L + 1, g i ≤ i) ∧
        ∀ i j k, i < j → j < k → k < L + 1 → g i < g k ∧ g i ≤ g j) := by
    simp only [hge]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i j k hij hjk hk =>
        h2 ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hk⟩ hij hjk⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 i i.2, fun i j k hij hjk => h2 i j k hij hjk k.2⟩
  rw [hlhs, local_iff, mem_W_succ]
  have hrev : (List.ofFn e).reverse = g L :: (List.ofFn fun i : Fin L => e i.castSucc).reverse := by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    simp [hge]
  rw [hrev]
  set r0 := (List.ofFn fun i : Fin L => e i.castSucc).reverse with hr0
  have hlen : r0.length = L := by simp [hr0]
  have hget : ∀ j (h : j < r0.length), r0[j] = g (L - 1 - j) := by
    intro j h
    simp only [hr0, List.getElem_reverse, List.getElem_ofFn, List.length_ofFn]
    rw [hge]
    simp
  have hV : r0 ∈ V L ↔ (∀ i < L, g i ≤ i) ∧ (∀ i, i + 1 < L → g i ≤ g (i + 1)) ∧
      (∀ i, i + 2 < L → g i < g (i + 2)) := by
    simp only [mem_V, validR_iff, hlen, true_and, hget]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · have := h1 (L - 1 - i) (by omega)
        rw [show L - 1 - (L - 1 - i) = i by omega] at this; omega
      · have := h2 (L - 2 - i) (by omega)
        rwa [show L - 1 - (L - 2 - i + 1) = i by omega,
          show L - 1 - (L - 2 - i) = i + 1 by omega] at this
      · have := h3 (L - 3 - i) (by omega)
        rwa [show L - 1 - (L - 3 - i + 2) = i by omega,
          show L - 1 - (L - 3 - i) = i + 2 by omega] at this
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have := h1 (L - 1 - j) (by omega); omega
      · have := h2 (L - 1 - (j + 1)) (by omega)
        rwa [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at this
      · have := h3 (L - 1 - (j + 2)) (by omega)
        rwa [show L - 1 - (j + 2) + 2 = L - 1 - j by omega] at this
  have hlo' : lo' r0 ≤ g L ↔ (2 ≤ L → g (L - 2) < g L) := by
    match r0, hlen, hget with
    | [], hlen, _ => simp only [List.length_nil] at hlen; simp [lo']; omega
    | [_], hlen, _ => simp [lo']; simp at hlen; omega
    | b :: c :: t, hlen, hget =>
      have := hget 1 (by simp)
      simp only [List.length_cons] at hlen
      simp only [lo', List.getElem_cons_succ, List.getElem_cons_zero] at this ⊢
      rw [this, show L - 1 - 1 = L - 2 by omega]
      constructor
      · intro h _; omega
      · intro h; have := h (by omega); omega
  constructor
  · rintro ⟨hv, hl, hb⟩
    exact ⟨g L, r0, rfl, hV.mpr hv, hlo'.mpr hl, hb⟩
  · rintro ⟨x, r1, he, hv, hl, hb⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj he
    exact ⟨hV.mp hv, hlo'.mp hl, hb⟩

private theorem exists_reverse_ofFn {l : List ℕ} {n : ℕ} (hl : l.length = n) :
    ∃ e : Fin n → ℕ, (List.ofFn e).reverse = l := by
  have hlen : l.reverse.length = n := by simp [hl]
  let e : Fin n → ℕ := fun i => l.reverse[i.val]
  have he : List.ofFn e = l.reverse := by
    apply List.ext_getElem (by simp [hlen]); intro i h₁ h₂; rw [List.getElem_ofFn]
  exact ⟨e, by rw [he, List.reverse_reverse]⟩

private theorem count_lists {n : ℕ} {S : Set (Fin 3 → ℕ)} {F : Finset (List ℕ)}
    (hlen : ∀ l ∈ F, l.length = n) (good : ∀ e : Fin n → ℕ,
      ((∀ i, e i ≤ i) ∧ ∀ p ∈ S, ¬ InvSeqContainsPattern e p) ↔ (List.ofFn e).reverse ∈ F) :
    invSeqAvoidCount S n = F.card := by
  rw [invSeqAvoidCount, ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.ofBijective (fun e => ⟨(List.ofFn e.1).reverse,
    (good e.1).mp e.2⟩) ⟨fun e e' h => ?_, fun l => ?_⟩)
  · exact Subtype.ext (List.ofFn_injective (List.reverse_injective (congrArg Subtype.val h)))
  · obtain ⟨l, hl⟩ := l
    obtain ⟨e, he⟩ := exists_reverse_ofFn (hlen l hl)
    exact ⟨⟨e, (good e).mpr (by rw [he]; exact hl)⟩, Subtype.ext he⟩

private theorem length_W {n : ℕ} {l : List ℕ} (h : l ∈ W (n + 1)) : l.length = n + 1 := by
  obtain ⟨x, t, rfl, ht, -, -⟩ := mem_W_succ.mp h
  simp [(mem_V.mp ht).1]

private theorem count_eq (L : ℕ) : invSeqAvoidCount B (L + 1) = (W (L + 1)).card :=
  count_lists (fun _ => length_W) good_iff

/-! ### Generating functions -/

private theorem card_V_small : (V 0).card = 1 ∧ (V 1).card = 1 ∧ (V 2).card = 2 ∧
    (V 3).card = 4 := by decide

private theorem card_W_small : (W 1).card = 1 ∧ (W 2).card = 2 ∧ (W 3).card = 4 := by decide

/-- The generating function of the valid sequences. -/
private noncomputable def P : ℚ⟦X⟧ := PowerSeries.mk fun n => ((V n).card : ℚ)

private theorem P_eq : P = 1 + X * P + X ^ 2 * P ^ 2 := by
  ext n
  rcases n with _ | _ | m
  · simp [P, card_V_small.1]
  · rw [map_add, map_add, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_X_pow_mul',
      ite_eq_right (by omega)]
    simp [P, card_V_small.1, card_V_small.2.1]
  · rw [map_add, map_add, show m + 1 + 1 = m + 2 by ring, coeff_X_pow_mul', ite_eq_left (by omega),
      Nat.add_sub_cancel, show m + 2 = (m + 1) + 1 by ring, coeff_succ_X_mul, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [P, coeff_mk, coeff_one, show m + 1 + 1 ≠ 0 by omega, ite_false, zero_add]
    rw [card_V_succ_succ m]
    push_cast
    rfl

private theorem G_eq : (1 + X) * invSeqAvoidGF B = (2 - X) * P - 2 := by
  ext n
  rcases n with _ | n
  · have h0 := (coeff_invSeqAvoidGF B 0).1
    simp only [coeff_zero_eq_constantCoeff] at h0
    simp [P, card_V_small.1, h0]
  · have hG (k : ℕ) : coeff (k + 1) (invSeqAvoidGF B) = ((W (k + 1)).card : ℚ) := by
      rw [(coeff_invSeqAvoidGF B k).2, count_eq]
    simp only [add_mul, one_mul, sub_mul, map_add, map_sub, coeff_succ_X_mul, hG, P, coeff_mk]
    rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul, coeff_C,
      ite_eq_right (by omega), coeff_mk]
    rcases n with _ | _ | _ | m
    · have h0 := (coeff_invSeqAvoidGF B 0).1
      rw [h0]
      norm_num [card_W_small, card_V_small]
    · rw [hG 0]; norm_num [card_W_small, card_V_small]
    · rw [hG 1]; norm_num [card_W_small, card_V_small]
    · rw [hG (m + 2)]
      have h := key m
      rw [sub_zero]
      exact_mod_cast h

private theorem sqrt_eq {s : ℚ⟦X⟧} (hs0 : constantCoeff s = 1)
    (hs2 : s ^ 2 = 1 - 2 * X - 3 * X ^ 2) : s = 1 - X - 2 * X ^ 2 * P := by
  set s' : ℚ⟦X⟧ := 1 - X - 2 * X ^ 2 * P with hs'
  have hs'2 : s' ^ 2 = 1 - 2 * X - 3 * X ^ 2 := by
    rw [hs']
    linear_combination (-4 * X ^ 2) * P_eq
  have hne : s + s' ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hs', hs0] at this
  have h : (s - s') * (s + s') = 0 := by linear_combination hs2 - hs'2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

end invSeqAvoidGF_nine_patterns

open invSeqAvoidGF_nine_patterns in
/-- **Inversion sequences avoiding nine patterns.** Let
$B = \{000, 010, 100, 101, 102, 110, 120, 201, 210\}$, where a pattern is written as a digit
string ($101$ is the triple $(1, 0, 1)$), and let
$F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $B$. For every power series $s \in \mathbb{Q}[[x]]$
with constant term $1$ and $s^2 = 1 - 2x - 3x^2$,
$$2x^2(1 + x) F_B(x) = 2 - 3x - 3x^2 + (x - 2) s.$$

This is the closed form
$F_B(x) = (2 - 3x - 3x^2 + (x - 2)\sqrt{1 - 2x - 3x^2}) / (2x^2(1 + x))$ with the denominator
cleared, $s$ standing for $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 22 (`integers-2024-A76-thm-22`). -/
public theorem invSeqAvoidGF_nine_patterns :
    ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
      2 * X ^ 2 * (1 + X) *
          invSeqAvoidGF ({![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0],
            ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]} : Set (Fin 3 → ℕ)) =
        2 - 3 * X - 3 * X ^ 2 + (X - 2) * s := by
  intro s hs0 hs2
  rw [sqrt_eq hs0 hs2]
  linear_combination (2 * X ^ 2) * G_eq

namespace invSeqAvoidGF_nine_patterns

/-! ### Allowing one extra triple -/

/-- If all triples of four entries are allowed, those using the first entry are ordinary. -/
private theorem four {k : Extra} {a b c d : ℕ} (habc : Allowed k a b c)
    (habd : Allowed k a b d) (hacd : Allowed k a c d) (hbcd : Allowed k b c d) :
    Ordinary a b c ∧ Ordinary a b d ∧ Ordinary a c d := by
  cases k <;> simp only [Allowed, Ordinary] at * <;> omega

private theorem prepend_iff {k : Extra} {a : ℕ} {l : List ℕ} (hl : 3 ≤ l.length) :
    (a :: l).Triplewise (Allowed k) ↔ l.Pairwise (Ordinary a) ∧ l.Triplewise (Allowed k) := by
  rw [List.triplewise_cons]
  refine ⟨fun ⟨hp, ht⟩ => ⟨?_, ht⟩, fun ⟨hp, ht⟩ => ⟨hp.imp fun h => Or.inl h, ht⟩⟩
  rw [List.pairwise_iff_getElem] at hp ⊢
  rw [List.triplewise_iff_getElem] at ht
  have aux (i j m : ℕ) (hij : i < j) (hjm : j < m) (hm : m < l.length) :=
    four (hp i j (by omega) (by omega) hij) (hp i m (by omega) hm (by omega))
      (hp j m (by omega) hm hjm) (ht i j m hij hjm hm)
  intro i j hi hj hij
  by_cases h : 0 < i
  · exact (aux 0 i j h hij hj).2.2
  by_cases h' : 1 < j
  · exact (aux i 1 j (by omega) h' hj).2.1
  exact (aux i j 2 hij (by omega) hl).1

private theorem ordinary_suffix {k : Extra} {x y z : ℕ} (h : Ordinary x y z) (p : List ℕ) :
    (p ++ [x, y, z]).Triplewise (Allowed k) ↔ (p ++ [x, y, z]).Triplewise Ordinary := by
  induction p with
  | nil => simp [Allowed, h]
  | cons a p ih =>
    rw [List.cons_append, prepend_iff (by simp), List.triplewise_cons, ih]

private def middle (k : Extra) (a b : ℕ) := match k with
  | .firstPair => a
  | _ => b

private def finalEntry (k : Extra) (a b : ℕ) := match k with
  | .ends => a
  | _ => b

private theorem exceptional_iff (k : Extra) (a y z : ℕ) :
    Allowed k a y z ∧ ¬ Ordinary a y z ↔
      ∃ b < a, y = middle k a b ∧ z = finalEntry k a b := by
  constructor
  · intro h
    refine ⟨min y z, ?_⟩
    cases k <;> simp only [Allowed, Ordinary, middle, finalEntry] at * <;> omega
  · rintro ⟨b, hb, rfl, rfl⟩
    refine ⟨Or.inr ?_, ?_⟩ <;> cases k <;> simp [Ordinary, middle, finalEntry, hb]
    omega

/-- Repeating an entry of a final descent does not change the tests on earlier entries. -/
private theorem descent_suffix (k : Extra) {a b : ℕ} (hb : b < a) (p : List ℕ) :
    (p ++ [a, middle k a b, finalEntry k a b]).Triplewise (Allowed k) ↔
      (p ++ [a, b]).Triplewise Ordinary := by
  induction p with
  | nil =>
    simp only [List.nil_append, List.triplewise_triple, List.triplewise_pair, iff_true]
    exact ((exceptional_iff ..).mpr ⟨b, hb, rfl, rfl⟩).1
  | cons x p ih =>
    rw [List.cons_append, List.cons_append, prepend_iff (by simp), List.triplewise_cons, ih]
    suffices h : (p ++ [a, middle k a b, finalEntry k a b]).Pairwise (Ordinary x) ↔
        (p ++ [a, b]).Pairwise (Ordinary x) by rw [h]
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, forall_const,
      true_and, and_congr_right_iff]
    intro _
    apply and_congr
    · cases k <;> simp [middle, finalEntry, Ordinary] <;> omega
    · refine forall_congr' fun u => forall_congr' fun _ => ?_
      cases k <;> simp [middle, finalEntry, Ordinary]
      omega

open invSeq_wilf_000_010_100_120_101_110 (IsInversion)

private theorem inversion_suffix {p t : List ℕ} {a : ℕ} (h : ∀ u ∈ t, u ≤ a) :
    IsInversion (p ++ a :: t) ↔ IsInversion p ∧ a ≤ p.length := by
  constructor
  · intro hi
    refine ⟨fun i h' => ?_, ?_⟩
    · have hi' := hi i (by simp; omega)
      rwa [List.getElem_append_left h'] at hi'
    · simpa [List.getElem_append_right le_rfl] using hi p.length (by simp)
  · rintro ⟨hp, ha⟩ i hi
    by_cases h' : i < p.length
    · rw [List.getElem_append_left h']; exact hp i h'
    rw [List.getElem_append_right (by omega)]
    have hu : ∀ u ∈ a :: t, u ≤ a := by simpa using h
    exact (hu _ (List.getElem_mem _)).trans (by omega)

private theorem mem_W_list {n : ℕ} {r : List ℕ} : r ∈ W (n + 1) ↔
    r.length = n + 1 ∧ IsInversion r.reverse ∧ r.reverse.Triplewise Ordinary := by
  by_cases hl : r.length = n + 1
  · obtain ⟨e, rfl⟩ := exists_reverse_ofFn hl
    rw [and_iff_right hl, List.reverse_reverse, ← good_iff,
      triplewise_ofFn_iff_forall_not_invSeqContainsPattern
        (R := Ordinary) (S := B) (fun x y z => (triples x y z).1.symm)]
    simp only [IsInversion, Fin.forall_iff, List.length_ofFn, List.getElem_ofFn]
  · exact iff_of_false (fun h => hl (length_W h)) (fun h => hl h.1)

private theorem V_subset_W (n : ℕ) : V (n + 1) ⊆ W (n + 1) := by
  intro r hr
  obtain ⟨hl, hv⟩ := mem_V.mp hr
  match r, hl, hv with
  | b :: t, hl, ⟨ht, hlo, hb⟩ =>
    simp only [List.length_cons, Nat.succ.injEq] at hl
    refine mem_W_succ.mpr ⟨b, t, rfl, mem_V.mpr ⟨hl, ht⟩, ?_, by omega⟩
    match t, ht, hlo with
    | [], _, _ | [_], _, _ => simp [lo']
    | a :: c :: u, ht, hlo =>
      have hac := ht.2.1
      have := lo_cons_eq (a := c) (r := u)
      simp only [lo, lo'] at hlo ⊢
      split_ifs at hlo <;> omega

/-- Exactly the nine-pattern avoiders with a final descent fail to be valid. -/
private theorem descent_iff {n : ℕ} {r : List ℕ} (hr : r ∈ W (n + 1)) :
    r ∉ V (n + 1) ↔ ∃ a b t, r = b :: a :: t ∧ b < a := by
  obtain ⟨b, t, rfl, ht, hlo, hb⟩ := mem_W_succ.mp hr
  obtain ⟨hl, hv⟩ := mem_V.mp ht
  rw [mem_V, List.length_cons, ValidR, and_iff_right (congrArg Nat.succ hl),
    and_iff_right hv, and_iff_left (by omega : b ≤ t.length)]
  cases t with
  | nil => simp [lo]
  | cons a u =>
    have he : (∃ x y t, b :: a :: u = y :: x :: t ∧ y < x) ↔ b < a := by
      refine ⟨?_, fun h => ⟨a, b, u, rfl, h⟩⟩
      rintro ⟨x, y, t, h, hxy⟩
      obtain ⟨rfl, rfl, rfl⟩ := (by simpa using h : b = y ∧ a = x ∧ u = t)
      exact hxy
    rw [he]
    cases u with
    | nil => simp [lo]
    | cons c u =>
      simp only [List.length_cons, lo, lo'] at hl hlo ⊢
      split_ifs <;> omega

/-- Expand a descent, with the newest entries at the front of the list. -/
private def expandDescent (k : Extra) : List ℕ → List ℕ
  | b :: a :: t => finalEntry k a b :: middle k a b :: a :: t
  | r => r

private theorem expand_iff (k : Extra) {a b : ℕ} (hb : b < a) (t : List ℕ) (n : ℕ) :
    let r := expandDescent k (b :: a :: t)
    (r.length = n + 2 ∧ IsInversion r.reverse ∧ r.reverse.Triplewise (Allowed k)) ↔
      b :: a :: t ∈ W (n + 1) := by
  simp only [expandDescent, mem_W_list, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append, List.length_cons, Nat.succ.injEq]
  rw [descent_suffix k hb, inversion_suffix (by cases k <;> simp [middle, finalEntry, hb.le]),
    inversion_suffix (by simp [hb.le])]

private def eightLists (k : Extra) (n : ℕ) :=
  W (n + 2) ∪ (W (n + 1) \ V (n + 1)).image (expandDescent k)

private theorem mem_eightLists {k : Extra} {n : ℕ} {r : List ℕ} :
    r ∈ eightLists k n ↔
      r.length = n + 2 ∧ IsInversion r.reverse ∧ r.reverse.Triplewise (Allowed k) := by
  rw [eightLists, mem_union]
  constructor
  · rintro (hw | he)
    · obtain ⟨hl, hi, ht⟩ := mem_W_list.mp hw
      exact ⟨hl, hi, ht.imp fun h => Or.inl h⟩
    · obtain ⟨s, hs, rfl⟩ := mem_image.mp he
      obtain ⟨hw, hv⟩ := mem_sdiff.mp hs
      obtain ⟨a, b, t, rfl, hb⟩ := (descent_iff hw).mp hv
      exact (expand_iff k hb t n).mpr hw
  · rintro ⟨hl, hi, ht⟩
    match r, hl, hi, ht with
    | [z, y], hl, hi, _ => exact Or.inl (mem_W_list.mpr ⟨hl, hi, by simp⟩)
    | z :: y :: a :: t, hl, hi, ht =>
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append] at ht
      by_cases ho : Ordinary a y z
      · left
        refine mem_W_list.mpr ⟨hl, hi, ?_⟩
        simpa only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
          using (ordinary_suffix ho t.reverse).mp ht
      have ha : Allowed k a y z := by simpa using (List.triplewise_append.mp ht).2.1
      obtain ⟨b, hb, rfl, rfl⟩ := (exceptional_iff k a y z).mp ⟨ha, ho⟩
      have hw := (expand_iff k hb t n).mp ⟨hl, hi, by
        simpa only [expandDescent, List.reverse_cons, List.append_assoc, List.cons_append,
          List.nil_append] using ht⟩
      exact Or.inr (mem_image.mpr ⟨b :: a :: t, mem_sdiff.mpr
        ⟨hw, (descent_iff hw).mpr ⟨a, b, t, rfl, hb⟩⟩, rfl⟩)

private theorem card_eightLists (k : Extra) (n : ℕ) :
    (eightLists k n).card = (W (n + 2)).card + ((W (n + 1)).card - (V (n + 1)).card) := by
  rw [eightLists, card_union_of_disjoint, card_image_of_injOn, card_sdiff_of_subset (V_subset_W n)]
  · intro r hr s hs he
    obtain ⟨hw, hv⟩ := mem_sdiff.mp hr
    obtain ⟨hw', hv'⟩ := mem_sdiff.mp hs
    obtain ⟨a, b, t, rfl, -⟩ := (descent_iff hw).mp hv
    obtain ⟨x, y, u, rfl, -⟩ := (descent_iff hw').mp hv'
    cases k <;> simp [expandDescent, middle, finalEntry] at he ⊢ <;> grind
  · rw [disjoint_left]
    intro r hr hs
    obtain ⟨s, hmem, rfl⟩ := mem_image.mp hs
    obtain ⟨hw, hv⟩ := mem_sdiff.mp hmem
    obtain ⟨a, b, t, rfl, hb⟩ := (descent_iff hw).mp hv
    have ht := (mem_W_list.mp hr).2.2
    simp only [expandDescent, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at ht
    apply ((exceptional_iff k a (middle k a b) (finalEntry k a b)).mpr ⟨b, hb, rfl, rfl⟩).2
    simpa using (List.triplewise_append.mp ht).2.1

private theorem count_eight (k : Extra) (n : ℕ) :
    invSeqAvoidCount (eight k) (n + 2) = (eightLists k n).card := by
  have good (e : Fin (n + 2) → ℕ) : (List.ofFn e).reverse ∈ eightLists k n ↔
      (∀ i, e i ≤ i) ∧ ∀ p ∈ eight k, ¬ InvSeqContainsPattern e p := by
    rw [mem_eightLists, List.reverse_reverse, List.length_reverse, List.length_ofFn,
      and_iff_right rfl, triplewise_ofFn_iff_forall_not_invSeqContainsPattern
        (R := Allowed k) (S := eight k) (fun x y z => (triples x y z).2 k)]
    simp only [IsInversion, List.length_ofFn, List.getElem_ofFn, Fin.forall_iff]
  exact count_lists (fun _ h => (mem_eightLists.mp h).1) (fun e => (good e).symm)

private theorem count_eight_eq (k : Extra) (n : ℕ) :
    (invSeqAvoidCount (eight k) (n + 2) : ℤ) =
      2 * ((V (n + 2)).card - ((V (n + 1)).card : ℤ)) := by
  rw [count_eight, card_eightLists, Nat.cast_add,
    Nat.cast_sub (card_le_card (V_subset_W n))]
  rcases n with _ | _ | m
  · norm_num [card_W_small, card_V_small]
  · norm_num [card_W_small, card_V_small]
  · linarith [key m]

private theorem eight_GF (k : Extra) : invSeqAvoidGF (eight k) = 2 * (P - X * P - 1) + X := by
  ext n
  rw [map_add, show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat C 2).symm, coeff_C_mul,
    map_sub, map_sub]
  rcases n with _ | _ | m
  · rw [(coeff_invSeqAvoidGF _ 0).1]
    simp [P, card_V_small.1]
  · rw [(coeff_invSeqAvoidGF _ 0).2, coeff_succ_X_mul, invSeqAvoidCount_one]
    norm_num [P, card_V_small]
  · rw [(coeff_invSeqAvoidGF _ (m + 1)).2, coeff_succ_X_mul]
    simp only [P, coeff_mk, coeff_one, coeff_X, show m + 1 + 1 ≠ 0 by omega,
      show m + 1 + 1 ≠ 1 by omega, ite_false, sub_zero, add_zero]
    exact_mod_cast count_eight_eq k m

end invSeqAvoidGF_nine_patterns

open invSeqAvoidGF_nine_patterns in
/-- **A common generating function for three sets of eight patterns.** Let
$B_1 = \{000, 010, 100, 101, 102, 120, 201, 210\}$,
$B_2 = \{000, 010, 100, 102, 110, 120, 201, 210\}$ and
$B_3 = \{000, 010, 101, 102, 110, 120, 201, 210\}$, where a pattern is written as a digit string
($101$ is the triple $(1, 0, 1)$). For a set $B$ of patterns let
$F_B(x) = \sum_{n \ge 1} |I_n(B)| x^n \in \mathbb{Q}[[x]]$ be the generating function of the
inversion sequences avoiding every pattern in $B$. For each $j \in \{1, 2, 3\}$ and every power
series $s \in \mathbb{Q}[[x]]$ with constant term $1$ and $s^2 = 1 - 2x - 3x^2$,
$$x^2 F_{B_j}(x) = 1 - 2x - x^2 + x^3 - (1 - x) s.$$

This is the closed form $F_{B_j}(x) = (1 - 2x - x^2 + x^3 - (1 - x)\sqrt{1 - 2x - 3x^2}) / x^2$
with the denominator cleared, $s$ standing for $\sqrt{1 - 2x - 3x^2}$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 18 (`integers-2024-A76-thm-18`) (not read; unverified). -/
public theorem invSeqAvoidGF_eight_radical_three :
    ∀ B : Set (Fin 3 → ℕ),
      (B = {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1],
          ![2, 1, 0]} ∨
        B = {![0, 0, 0], ![0, 1, 0], ![1, 0, 0], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1],
          ![2, 1, 0]} ∨
        B = {![0, 0, 0], ![0, 1, 0], ![1, 0, 1], ![1, 0, 2], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1],
          ![2, 1, 0]}) →
      ∀ s : ℚ⟦X⟧, constantCoeff s = 1 → s ^ 2 = 1 - 2 * X - 3 * X ^ 2 →
        X ^ 2 * invSeqAvoidGF B = 1 - 2 * X - X ^ 2 + X ^ 3 - (1 - X) * s := by
  intro B hB s hs0 hs2
  obtain ⟨k, rfl⟩ : ∃ k, B = eight k := by
    rcases hB with h | h | h
    · exact ⟨.firstPair, h⟩
    · exact ⟨.ends, h⟩
    · exact ⟨.lastPair, h⟩
  rw [eight_GF, sqrt_eq hs0 hs2]
  ring

end MetaMathlibExt
