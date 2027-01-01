/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Action
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The boundary product in the planar order

The powers of the boundary product lie at the two ends of the planar order. All other elements of
the free group are called essential.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup hiding map_one map_mul map_inv

/-- The word of the last `min m n` generators. -/
private def sw (n : ℕ) : ℕ → List (Ltr n)
  | 0 => []
  | m + 1 => if h : m + 1 ≤ n then (⟨n - (m + 1), by omega⟩, true) :: sw n m else sw n m

private theorem sw_succ {n m : ℕ} (h : m + 1 ≤ n) :
    sw n (m + 1) = (⟨n - (m + 1), by omega⟩, true) :: sw n m := by rw [sw, dite_eq_left h]

private theorem sw_reduced {n m : ℕ} (h : m ≤ n) : IsReduced (sw n m) := by
  induction m with
  | zero => exact IsReduced.nil
  | succ m ih =>
    rw [sw_succ h]
    apply red_cons (ih (by omega))
    cases m with
    | zero => simp [sw, hd, bar, cd]
    | succ m =>
      rw [sw_succ (by omega)]
      simp only [hd, bar, cd, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      omega

private theorem pp_mul_sw {n m : ℕ} (h : m ≤ n) : pp n (n - m) * FreeGroup.mk (sw n m) = bd n := by
  induction m with
  | zero => rw [sw, ← FreeGroup.one_eq_mk, mul_one, Nat.sub_zero]
  | succ m ih =>
    rw [sw_succ h, ← el_mul_mk, el_true, ← gx_of (show n - (m + 1) < n by omega), ← mul_assoc]
    have : pp n (n - (m + 1)) * gx n (n - (m + 1)) = pp n (n - m) := by
      rw [show n - m = n - (m + 1) + 1 by omega, pp]
    rw [this, ih (by omega)]

private theorem bd_word (n : ℕ) : (bd n).toWord = sw n n := by
  have := pp_mul_sw (le_refl n)
  rw [Nat.sub_self, pp, one_mul] at this
  rw [← this, toWord_mk_red (sw_reduced le_rfl)]

private theorem key_sw_le {n m : ℕ} (hm : m ≤ n) (w : List (Ltr n)) (hr : IsReduced w)
    (h : hd w ≠ 2 * (n - m)) :
    key (2 * (n - m)) (sw n m) ≤ key (2 * (n - m)) w := by
  induction m generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons c w =>
      simp only [sw, key]
      rw [cons_le_cons_iff']
      have h₁ := cd_lt c
      have h₂ := cd_pos c
      simp only [hd] at h
      by_cases h₃ : rk n (2 * (n - 0)) 0 = rk n (2 * (n - 0)) (cd c)
      · have := rk_inj (by omega) (by omega) h₁ h₃; omega
      · left
        unfold rk at h₃ ⊢
        split_ifs at h₃ ⊢ <;> omega
  | succ m ih =>
    rw [sw_succ hm]
    have hc₀ : cd ((⟨n - (m + 1), by omega⟩, true) : Ltr n) = 2 * (n - (m + 1)) + 1 := by simp [cd]
    have hb₀ : cd (bar ((⟨n - (m + 1), by omega⟩, true) : Ltr n)) = 2 * (n - m) := by
      simp [cd, bar]; omega
    cases w with
    | nil =>
      simp only [key]
      rw [cons_le_cons_iff', hc₀]
      left
      simp only [hd] at h
      unfold rk; split_ifs <;> omega
    | cons c w =>
      simp only [hd] at h
      have h₁ := cd_lt c
      by_cases hcc : c = (⟨n - (m + 1), by omega⟩, true)
      · rw [hcc] at hr ⊢
        simp only [key]
        rw [cons_le_cons_iff']
        right
        refine ⟨rfl, ?_⟩
        have hw := (red_cons_ne hr).2
        rw [hb₀] at hw ⊢
        exact ih (by omega) w (red_cons_ne hr).1 hw
      · have h₂ : cd c ≠ 2 * (n - (m + 1)) + 1 := fun e => hcc (cd_inj (by rw [e, hc₀]))
        simp only [key]
        rw [cons_le_cons_iff', hc₀]
        left
        unfold rk; split_ifs <;> omega

/-- Every nonidentity element lies at or above the boundary product. -/
theorem bd_le {n : ℕ} {a : Fr n} (h : a ≠ 1) : bd n ≤ a := by
  have := key_sw_le (le_refl n) a.toWord isReduced_toWord
    (by rw [Nat.sub_self, Nat.mul_zero]; exact mt hc_eq_zero.mp h)
  rw [Nat.sub_self, Nat.mul_zero, ← bd_word] at this
  exact this

/-- With at least one strand, the boundary product is not trivial. -/
theorem bd_ne_one {n : ℕ} (hn : 0 < n) : bd n ≠ 1 := by
  intro h
  have := bd_word n
  rw [h, toWord_one] at this
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sw_succ le_rfl] at this
  exact absurd this (by simp)

/-- The elements that are not powers of the boundary product. -/
def Ess {n : ℕ} (a : Fr n) : Prop := a ∉ Subgroup.zpowers (bd n)

/-- Multiplication by powers of the boundary product keeps elements essential. -/
theorem ess_mul {n : ℕ} (k : ℤ) {a : Fr n} : Ess (bd n ^ k * a) ↔ Ess a := by
  unfold Ess
  rw [Subgroup.mul_mem_cancel_left _ (Subgroup.zpow_mem_zpowers _ k)]

/-- Essential elements are not trivial. -/
theorem Ess.ne_one {n : ℕ} {a : Fr n} (h : Ess a) : a ≠ 1 := by
  rintro rfl; exact h (Subgroup.one_mem _)

/-- Essential elements exist only with at least one strand. -/
theorem Ess.pos {n : ℕ} {a : Fr n} (h : Ess a) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h'
  · exfalso
    apply h.ne_one
    have : Subsingleton (Fr 0) := by
      constructor; intro x y
      exact toWord_injective (by
        cases hx : x.toWord with
        | nil => cases hy : y.toWord with
          | nil => rfl
          | cons c l => exact c.1.elim0
        | cons c l => exact c.1.elim0)
    exact Subsingleton.elim _ _
  · exact h'

private theorem cyc_bd {n : ℕ} {a : Fr n} (h : Ess a) (k : ℤ) :
    sbtw (bd n ^ k) (bd n ^ (k + 1)) a := by
  have h' : Ess (bd n ^ (-k) * a) := (ess_mul _).mpr h
  have h₁ : sbtw 1 (bd n) (bd n ^ (-k) * a) := by
    rw [cyc_one (bd_ne_one h.pos)]
    refine lt_of_le_of_ne (bd_le h'.ne_one) ?_
    intro e
    exact h' (e ▸ Subgroup.mem_zpowers _)
  rw [← cyc_mul_iff (bd n ^ k), mul_one, ← mul_assoc, ← zpow_add, ← zpow_add_one] at h₁
  simpa using h₁

/-- Nonnegative powers of the boundary product lie below every essential element. -/
theorem bd_pow_lt {n : ℕ} {a : Fr n} (h : Ess a) (k : ℕ) : bd n ^ (k : ℤ) < a := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zpow_zero]
    exact lt_of_le_of_ne (one_le' a) h.ne_one.symm
  | succ k ih =>
    have := cyc_bd h k
    push_cast
    rcases this with p | p | p
    · exact p.2
    · exact absurd p.2 (not_lt.mpr ih.le)
    · exact absurd p.1 (not_lt.mpr ih.le)

/-- Negative powers of the boundary product lie above every essential element. -/
theorem lt_bd_pow {n : ℕ} {a : Fr n} (h : Ess a) (k : ℕ) : a < bd n ^ (-(k : ℤ) - 1) := by
  induction k with
  | zero =>
    have := cyc_bd h (-1)
    rw [neg_add_cancel, zpow_zero] at this
    have h₁ := one_le' a
    have h₂ := one_le' (bd n ^ (-1 : ℤ))
    simp only [Nat.cast_zero, neg_zero, zero_sub]
    rcases this with p | p | p
    · exact absurd p.1 (not_lt.mpr h₂)
    · exact p.2
    · exact absurd p.2 (not_lt.mpr h₂)
  | succ k ih =>
    have := cyc_bd h (-((k + 1 : ℕ) : ℤ) - 1)
    have e : -((k + 1 : ℕ) : ℤ) - 1 + 1 = -(k : ℤ) - 1 := by push_cast; ring
    rw [e] at this
    rcases this with p | p | p
    · exact absurd p.2 (not_lt.mpr ih.le)
    · exact absurd p.1 (not_lt.mpr ih.le)
    · exact p.1

/-- Finitely many boundary powers move an essential element between two essential bounds. -/
theorem finite_translates {n : ℕ} {a l g : Fr n} (ha : Ess a) (hl : Ess l) (hg : Ess g) :
    {k : ℤ | l < bd n ^ k * a ∧ bd n ^ k * a < g}.Finite := by
  have hinj : Function.Injective fun k : ℤ => bd n ^ k :=
    IsMulTorsionFree.zpow_right_injective (bd_ne_one ha.pos)
  have f₁ := (finite_crossing l a).preimage (hinj.injOn (s := (fun k : ℤ => bd n ^ k) ⁻¹' _))
  have f₂ := (finite_crossing g a).preimage (hinj.injOn (s := (fun k : ℤ => bd n ^ k) ⁻¹' _))
  refine ((f₁.union f₂).union (Set.finite_singleton 0)).subset ?_
  rintro k ⟨h₁, h₂⟩
  rcases lt_or_ge k 0 with hk | hk
  · left; right
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
    have h₃ := lt_bd_pow hg m
    have h₄ : Ess (bd n ^ (-(m : ℤ) - 1) * a) := (ess_mul _).mpr ha
    refine crosses_iff_sbtw.mpr (Or.inr ⟨(cyc_one h₄.ne_one).mpr h₂, (cyc_one hg.ne_one).mpr h₃⟩)
  · by_cases h0 : k = 0
    · right; exact h0
    left; left
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) := ⟨k.toNat, by omega⟩
    have h₃ := bd_pow_lt hl m
    refine crosses_iff_sbtw.mpr (Or.inl ⟨(cyc_one ?_).mpr h₃, (cyc_one hl.ne_one).mpr h₁⟩)
    intro e
    exact h0 (hinj (e.trans (zpow_zero _).symm))

end MathlibExt.GroupTheory.BraidRoots.Internal
