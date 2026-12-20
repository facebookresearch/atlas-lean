/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Ring

/-!
# Reflection-closed subsets of an interval are arithmetic progressions

A finite set `S ⊆ {0, …, r}` is closed under the reflections `z = 2x - y` and `z = 2y - x` (whenever the
result lies in `{0, …, r}`) if and only if `S` is empty or is the trace on `{0, …, r}` of a full arithmetic
progression `{c + q d : q ∈ ℤ}` with `c < d ≤ r + 1`.

## Main declarations

* `Finset.reflection_closed_iff_eq_empty_or_arithmeticProgression`
-/

@[expose] public section

private theorem ordered_periodic_aux
    (r k : ℕ) (a : ℕ → ℕ)
    (hbound : ∀ i, i ≤ k → a i ≤ r)
    (hstrict : ∀ i j, i < j → j ≤ k → a i < a j)
    (hperiodic : ∀ i j z, i ≤ k → j ≤ k → z ≤ r →
      ((z : ℤ) = 2 * (a i : ℤ) - (a j : ℤ) ∨
       (z : ℤ) = 2 * (a j : ℤ) - (a i : ℤ)) →
      ∃ t, t ≤ k ∧ a t = z) :
    ∃ c d : ℕ, c ≤ r ∧ 0 < d ∧ d ≤ r + 1 ∧ c < d ∧
      ∀ z, z ≤ r →
        ((∃ i, i ≤ k ∧ a i = z) ↔ ∃ q : ℕ, z = c + q * d) := by
  have hmono : ∀ {i j : ℕ}, i ≤ j → j ≤ k → a i ≤ a j := by
    intro i j hij hj
    rcases hij.eq_or_lt with h | h
    · subst j
      exact le_rfl
    · exact (hstrict i j h hj).le
  by_cases hk : k = 0
  · subst k
    refine ⟨a 0, r + 1, hbound 0 (by omega), by omega, le_rfl, ?_, ?_⟩
    · have := hbound 0 (by omega)
      omega
    · intro z hz
      constructor
      · rintro ⟨i, hi, hai⟩
        have : i = 0 := by omega
        subst i
        exact ⟨0, by simpa using hai.symm⟩
      · rintro ⟨q, hq⟩
        have hq0 : q = 0 := by
          by_contra hn
          have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hn
          have hmul : 1 * (r + 1) ≤ q * (r + 1) :=
            Nat.mul_le_mul_right (r + 1) hq1
          simp only [one_mul] at hmul
          omega
        subst q
        exact ⟨0, by omega, by simpa using hq.symm⟩
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let d := a 1 - a 0
    have ha01 : a 0 < a 1 := hstrict 0 1 (by omega) (by omega)
    have hdpos : 0 < d := by
      dsimp [d]
      omega
    have hadj : ∀ i, i + 2 ≤ k →
        a (i + 1) - a i = a (i + 2) - a (i + 1) := by
      intro i hi
      have hi0 : i ≤ k := by omega
      have hi1 : i + 1 ≤ k := by omega
      have hi2 : i + 2 ≤ k := hi
      have h01 : a i < a (i + 1) := hstrict i (i + 1) (by omega) hi1
      have h12 : a (i + 1) < a (i + 2) :=
        hstrict (i + 1) (i + 2) (by omega) hi2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · let z := a (i + 1) + (a (i + 1) - a i)
        have hzil : a (i + 1) < z := by
          dsimp [z]
          omega
        have hziu : z < a (i + 2) := by
          dsimp [z]
          omega
        have hzbound : z ≤ r := by
          have := hbound (i + 2) hi2
          omega
        have hreflect :
            (z : ℤ) = 2 * (a (i + 1) : ℤ) - (a i : ℤ) := by
          dsimp [z]
          omega
        rcases hperiodic i (i + 1) z hi0 hi1 hzbound
            (Or.inr hreflect) with ⟨t, ht, hat⟩
        by_cases hti : t ≤ i + 1
        · have hatle := hmono hti hi1
          omega
        · have hit : i + 2 ≤ t := by omega
          have hale := hmono hit ht
          omega
      · let z := a (i + 1) - (a (i + 2) - a (i + 1))
        have hzlo : a i < z := by
          dsimp [z]
          omega
        have hzhi : z < a (i + 1) := by
          dsimp [z]
          omega
        have hzbound : z ≤ r := by
          have := hbound (i + 1) hi1
          omega
        have hreflect :
            (z : ℤ) = 2 * (a (i + 1) : ℤ) - (a (i + 2) : ℤ) := by
          dsimp [z]
          omega
        rcases hperiodic (i + 1) (i + 2) z hi1 hi2 hzbound
            (Or.inl hreflect) with ⟨t, ht, hat⟩
        by_cases hti : t ≤ i
        · have hatle := hmono hti hi0
          omega
        · have hit : i + 1 ≤ t := by omega
          have hale := hmono hit ht
          omega
    have hgap : ∀ i, i < k → a (i + 1) - a i = d := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
          have hiprev : i < k := by omega
          have hiadj := hadj i (by omega)
          have hih := ih hiprev
          change a (i + 2) - a (i + 1) = d
          change a (i + 1) - a i = a (i + 2) - a (i + 1) at hiadj
          omega
    have hform : ∀ i, i ≤ k → a i = a 0 + i * d := by
      intro i hi
      induction i with
      | zero => simp
      | succ i ih =>
          have hiprev : i ≤ k := by omega
          have hik : i < k := by omega
          have hih := ih hiprev
          have hg := hgap i hik
          have hs := hstrict i (i + 1) (by omega) (by omega)
          simp only [Nat.add_mul, one_mul]
          omega
    have hc_lt_d : a 0 < d := by
      by_contra hn
      have hdle : d ≤ a 0 := by omega
      let z := a 0 - d
      have hzbound : z ≤ r := by
        have := hbound 0 (by omega)
        dsimp [z]
        omega
      have hreflect : (z : ℤ) = 2 * (a 0 : ℤ) - (a 1 : ℤ) := by
        dsimp [z, d]
        omega
      rcases hperiodic 0 1 z (by omega) (by omega) hzbound
          (Or.inl hreflect) with ⟨t, ht, hat⟩
      have hmin := hmono (Nat.zero_le t) ht
      dsimp [z] at hat
      omega
    have hlastgap : a k = a (k - 1) + d := by
      have hg := hgap (k - 1) (by omega)
      have hs := hstrict (k - 1) k (by omega) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      rw [hidx] at hg
      omega
    have hmax : r < a k + d := by
      by_contra hn
      have hle : a k + d ≤ r := by omega
      let z := a k + d
      have hreflect :
          (z : ℤ) = 2 * (a k : ℤ) - (a (k - 1) : ℤ) := by
        dsimp [z]
        omega
      rcases hperiodic (k - 1) k z (by omega) (by omega) hle
          (Or.inr hreflect) with ⟨t, ht, hat⟩
      have htop := hmono ht (le_refl k)
      dsimp [z] at hat
      omega
    have hdle : d ≤ r + 1 := by
      have ha1r := hbound 1 (by omega)
      dsimp [d]
      omega
    refine ⟨a 0, d, hbound 0 (by omega), hdpos, hdle, hc_lt_d, ?_⟩
    intro z hz
    constructor
    · rintro ⟨i, hi, hai⟩
      exact ⟨i, by rw [← hai, hform i hi]⟩
    · rintro ⟨q, hq⟩
      have hqle : q ≤ k := by
        by_contra hn
        have hkq : k + 1 ≤ q := by omega
        have hmul : (k + 1) * d ≤ q * d :=
          Nat.mul_le_mul_right d hkq
        rw [Nat.add_mul, one_mul] at hmul
        have hkform := hform k (le_refl k)
        omega
      exact ⟨q, hqle, by rw [hform q hqle]; exact hq.symm⟩

namespace Finset

/-- For `S ⊆ {0, …, r}`: closure under `z = 2x - y`, `z = 2y - x` (within `{0, …, r}`) holds iff `S = ∅` or
`S = {z ≤ r | z ≡ c mod d}` for some `c < d ≤ r + 1`. -/
theorem reflection_closed_iff_eq_empty_or_arithmeticProgression
    (r : ℕ) (S : Finset ℕ)
    (hbound : ∀ z, z ∈ S → z ≤ r) :
    ((∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ≤ r →
        ((z : ℤ) = 2 * (x : ℤ) - (y : ℤ) ∨
         (z : ℤ) = 2 * (y : ℤ) - (x : ℤ)) → z ∈ S) ↔
      S = ∅ ∨
        ∃ c d : ℕ, c ≤ r ∧ 0 < d ∧ d ≤ r + 1 ∧ c < d ∧
          ∀ z, z ≤ r →
            (z ∈ S ↔ ∃ q : ℤ, (z : ℤ) = (c : ℤ) + q * (d : ℤ))) := by
  constructor
  · intro hperiodic
    by_cases hS : S = ∅
    · exact Or.inl hS
    · right
      have hcardpos : 0 < S.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      let k := S.card - 1
      let a : ℕ → ℕ := fun i =>
        S.orderEmbOfFin rfl ⟨i % S.card, Nat.mod_lt i hcardpos⟩
      have ha_mem : ∀ i, a i ∈ S := by
        intro i
        exact Finset.orderEmbOfFin_mem S rfl _
      have ha_eq_of_lt : ∀ (i : ℕ) (hi : i < S.card),
          a i = S.orderEmbOfFin rfl ⟨i, hi⟩ := by
        intro i hi
        simp [a, Nat.mod_eq_of_lt hi]
      have ha_bound : ∀ i, i ≤ k → a i ≤ r := by
        intro i hi
        exact hbound (a i) (ha_mem i)
      have ha_strict : ∀ i j, i < j → j ≤ k → a i < a j := by
        intro i j hij hj
        have hi_card : i < S.card := by
          dsimp [k] at hj
          omega
        have hj_card : j < S.card := by
          dsimp [k] at hj
          omega
        rw [ha_eq_of_lt i hi_card, ha_eq_of_lt j hj_card]
        exact (S.orderEmbOfFin rfl).strictMono hij
      have ha_periodic : ∀ i j z, i ≤ k → j ≤ k → z ≤ r →
          ((z : ℤ) = 2 * (a i : ℤ) - (a j : ℤ) ∨
           (z : ℤ) = 2 * (a j : ℤ) - (a i : ℤ)) →
          ∃ t, t ≤ k ∧ a t = z := by
        intro i j z hi hj hz hreflect
        have hzmem := hperiodic (a i) (ha_mem i) (a j) (ha_mem j) z hz hreflect
        let u : S := ⟨z, hzmem⟩
        let t : Fin S.card := (S.orderIsoOfFin rfl).symm u
        have htcard : (t : ℕ) < S.card := t.isLt
        refine ⟨t, ?_, ?_⟩
        · dsimp [k]
          omega
        · rw [ha_eq_of_lt t htcard]
          change ((S.orderIsoOfFin rfl) t : S).val = z
          exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply u)
      rcases ordered_periodic_aux r k a ha_bound ha_strict ha_periodic with
        ⟨c, d, hc, hdpos, hdr, hcd, henum⟩
      refine ⟨c, d, hc, hdpos, hdr, hcd, ?_⟩
      intro z hz
      have hz_enum : z ∈ S ↔ ∃ i, i ≤ k ∧ a i = z := by
        constructor
        · intro hzmem
          let u : S := ⟨z, hzmem⟩
          let i : Fin S.card := (S.orderIsoOfFin rfl).symm u
          have hicard : (i : ℕ) < S.card := i.isLt
          refine ⟨i, ?_, ?_⟩
          · dsimp [k]
            omega
          · rw [ha_eq_of_lt i hicard]
            change ((S.orderIsoOfFin rfl) i : S).val = z
            exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply u)
        · rintro ⟨i, hi, rfl⟩
          exact ha_mem i
      rw [hz_enum, henum z hz]
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q, by push_cast; ring⟩
      · rintro ⟨q, hq⟩
        have hqnonneg : 0 ≤ q := by
          by_contra hn
          have hqle : q ≤ -1 := by omega
          have hdint : (1 : ℤ) ≤ d := by exact_mod_cast hdpos
          have hcdint : (c : ℤ) < d := by exact_mod_cast hcd
          have hprod : q * (d : ℤ) ≤ -1 * (d : ℤ) :=
            mul_le_mul_of_nonneg_right hqle (by omega)
          have hznonneg : (0 : ℤ) ≤ z := by omega
          omega
        obtain ⟨qnat, rfl⟩ := Int.eq_ofNat_of_zero_le hqnonneg
        refine ⟨qnat, ?_⟩
        exact_mod_cast hq
  · rintro (rfl | ⟨c, d, hc, hdpos, hdr, hcd, hprogression⟩)
    · simp
    · intro x hx y hy z hz hreflect
      have hxrep := (hprogression x (hbound x hx)).mp hx
      have hyrep := (hprogression y (hbound y hy)).mp hy
      rcases hxrep with ⟨qx, hx⟩
      rcases hyrep with ⟨qy, hy⟩
      apply (hprogression z hz).mpr
      rcases hreflect with hreflect | hreflect
      · refine ⟨2 * qx - qy, ?_⟩
        rw [hreflect, hx, hy]
        ring
      · refine ⟨2 * qy - qx, ?_⟩
        rw [hreflect, hx, hy]
        ring

end Finset
