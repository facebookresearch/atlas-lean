/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Twist
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bounded cancellation and monotonicity

Bounded cancellation means that the images of elements with different head codes have a uniform
bound on the number of common initial letters. Here we use this to control images of prefixes and
prove that the automorphisms of adjacent braid generators are increasing for the planar order.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal

open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted renaming invLetter → bar

attribute [local instance] LinearOrder.toCircularOrder

open FreeGroup hiding map_one map_mul map_inv
open FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted (exists_tripod)

/-- The word of a product: a common part is cancelled. -/
theorem mul_word {n : ℕ} (x y : Fr n) : ∃ s p t : List (Ltr n),
    x.toWord = s ++ invRev p ∧ y.toWord = p ++ t ∧ (x * y).toWord = s ++ t := by
  obtain ⟨s, p, t, hx, hy, hxy⟩ := exists_tripod x y
  exact ⟨s, invRev p, t, by rw [invRev_invRev, hx], hy, hxy⟩

/-- The length of an element is the length of its reduced word. -/
theorem norm_def' {n : ℕ} (x : Fr n) : x.norm = x.toWord.length := rfl

private theorem hc_inv_append {n : ℕ} {u s : List (Ltr n)} (h : IsReduced (u ++ s)) (hu : u ≠ []) :
    hc (FreeGroup.mk u)⁻¹ ≠ hd s := by
  induction u using List.reverseRecOn with
  | nil => exact absurd rfl hu
  | append_singleton u c _ =>
    have h₁ : IsReduced (u ++ [c]) := h.infix ⟨[], s, by simp⟩
    have h₂ : IsReduced (c :: s) := h.infix ⟨u, [], by simp⟩
    rw [hc, toWord_inv, toWord_mk_red h₁]
    have : invRev (u ++ [c]) = bar c :: invRev u := by simp [invRev, bar]
    rw [this]
    exact (red_cons_ne h₂).2.symm

/-- Splitting two different elements at the place where their words part. -/
private theorem part {n : ℕ} {x y : Fr n} (h : x ≠ y) : ∃ m x' y' : Fr n, x = m * x' ∧ y = m * y' ∧
    hc x' ≠ hc y' ∧ x.norm = m.norm + x'.norm ∧ y.norm = m.norm + y'.norm ∧
    (m ≠ 1 → hc m⁻¹ ≠ hc x' ∧ hc m⁻¹ ≠ hc y') := by
  have H : ∀ l r : List (Ltr n), l ≠ r → ∃ u s t, l = u ++ s ∧ r = u ++ t ∧ hd s ≠ hd t := by
    intro l
    induction l with
    | nil =>
      intro r hr
      refine ⟨[], [], r, rfl, rfl, ?_⟩
      cases r with
      | nil => exact absurd rfl hr
      | cons d r => have := cd_pos d; simp only [hd]; omega
    | cons c l ih =>
      intro r hr
      cases r with
      | nil => refine ⟨[], c :: l, [], rfl, rfl, ?_⟩; have := cd_pos c; simp only [hd]; omega
      | cons d r =>
        by_cases hcd : c = d
        · subst hcd
          obtain ⟨u, s, t, rfl, rfl, h₃⟩ := ih r (fun e => hr (by rw [e]))
          exact ⟨c :: u, s, t, rfl, rfl, h₃⟩
        · exact ⟨[], c :: l, d :: r, rfl, rfl, fun e => hcd (cd_inj e)⟩
  obtain ⟨u, s, t, h₁, h₂, h₃⟩ := H x.toWord y.toWord (fun e => h (toWord_injective e))
  have r₁ : IsReduced (u ++ s) := h₁ ▸ isReduced_toWord
  have r₂ : IsReduced (u ++ t) := h₂ ▸ isReduced_toWord
  have ru : IsReduced u := r₁.infix ⟨[], s, by simp⟩
  have rs : IsReduced s := r₁.infix ⟨u, [], by simp⟩
  have rt : IsReduced t := r₂.infix ⟨u, [], by simp⟩
  refine ⟨FreeGroup.mk u, FreeGroup.mk s, FreeGroup.mk t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [FreeGroup.mul_mk, ← h₁, mk_toWord]
  · rw [FreeGroup.mul_mk, ← h₂, mk_toWord]
  · rwa [hc, hc, toWord_mk_red rs, toWord_mk_red rt]
  · simp only [norm_def', h₁, toWord_mk_red ru, toWord_mk_red rs, List.length_append]
  · simp only [norm_def', h₂, toWord_mk_red ru, toWord_mk_red rt, List.length_append]
  · intro hu
    have hu' : u ≠ [] := by rintro rfl; exact hu rfl
    constructor
    · rw [show hc (FreeGroup.mk s) = hd s by rw [hc, toWord_mk_red rs]]; exact hc_inv_append r₁ hu'
    · rw [show hc (FreeGroup.mk t) = hd t by rw [hc, toWord_mk_red rt]]; exact hc_inv_append r₂ hu'

/-- When head codes differ, the length of `x⁻¹ * y` is the sum of the lengths. -/
theorem norm_of_hc_ne {n : ℕ} {x y : Fr n} (h : hc x ≠ hc y) :
    (x⁻¹ * y).norm = x.norm + y.norm := by
  obtain ⟨s, p, t, h₁, h₂, h₃⟩ := mul_word x⁻¹ y
  have hx : x.toWord = p ++ invRev s := by
    have : x⁻¹⁻¹.toWord = invRev (x⁻¹).toWord := toWord_inv _
    rw [inv_inv, h₁, invRev_append, invRev_invRev] at this
    exact this
  have hp : p = [] := by
    cases p with
    | nil => rfl
    | cons c p =>
      exfalso; apply h
      rw [hc, hc, hx, h₂]; rfl
  subst hp
  rw [norm_def', h₃, norm_def', norm_def', hx, h₂]
  simp

/-- The images of elements with different head codes have at most `C` common initial letters. -/
def BC {n : ℕ} (C : ℕ) (f : Fr n ≃* Fr n) : Prop :=
  ∀ u v, hc u ≠ hc v → (f u).norm + (f v).norm ≤ (f (u⁻¹ * v)).norm + 2 * C

/-- Under `BC C f`, the image of a prefix, less its last `C` letters, prefixes the image of the
word. -/
theorem BC.pre {n : ℕ} {C : ℕ} {f : Fr n ≃* Fr n} (hf : BC C f) {u r : Fr n}
    (h : pre u.toWord r) : Internal.pre ((f u).toWord.take ((f u).norm - C)) (f r) := by
  obtain ⟨s, hs⟩ := h
  have hr : IsReduced (u.toWord ++ s) := hs ▸ isReduced_toWord
  have rs : IsReduced s := hr.infix ⟨u.toWord, [], by simp⟩
  have e : r = u * FreeGroup.mk s := by
    rw [← mk_toWord (x := r), ← hs, ← FreeGroup.mul_mk, mk_toWord]
  by_cases hu : u = 1
  · subst hu
    rw [map_one]
    simp [Internal.pre]
  have hne : hc u⁻¹ ≠ hc (FreeGroup.mk s) := by
    rw [show hc (FreeGroup.mk s) = hd s by rw [hc, toWord_mk_red rs]]
    have := hc_inv_append hr (by rwa [Ne, toWord_eq_nil_iff])
    rwa [mk_toWord] at this
  have b := hf _ _ hne
  rw [inv_inv, ← e, map_inv, norm_inv_eq] at b
  obtain ⟨a, p, t, h₁, h₂, h₃⟩ := mul_word (f u) (f (FreeGroup.mk s))
  rw [← map_mul, ← e] at h₃
  rw [norm_def', norm_def', norm_def', h₁, h₂, h₃] at b
  simp only [List.length_append, invRev_length] at b
  rw [Internal.pre, norm_def', h₁, h₃, List.take_append_of_le_length (by simp; omega)]
  exact (List.take_prefix _ _).trans (List.prefix_append _ _)

/-- For `j = i + 1` and `hc u < hc v`, the twist at `i, j` sends `u` below `v`. -/
private theorem tw_lt_of_hc {n : ℕ} {i j : Fin n} (h : i ≠ j) (hij : i.val + 1 = j.val) {u v : Fr n}
    (huv : hc u < hc v) : tw h u < tw h v := by
  obtain ⟨I₁, I₂, I₃, I₄, I₅⟩ := tw_table h u
  obtain ⟨J₁, J₂, J₃, J₄, J₅⟩ := tw_table h v
  have codes : cd (i, true) = 2 * i.val + 1 ∧ cd (i, false) = 2 * i.val + 2 ∧
      cd (j, true) = 2 * i.val + 3 ∧ cd (j, false) = 2 * i.val + 4 := by simp [cd]; omega
  obtain ⟨c₁, c₂, c₃, c₄⟩ := codes
  simp only [c₁, c₂, c₃, c₄] at I₁ I₂ I₃ I₄ I₅ J₁ J₂ J₃ J₄ J₅
  rcases lt_trichotomy (hc (tw h u)) (hc (tw h v)) with hl | he | hl
  · exact lt_of_hc_lt hl
  · -- both images begin with `x_i`
    have hX : hc (tw h u) = 2 * i.val + 1 := by omega
    have hX' : hc (tw h v) = 2 * i.val + 1 := by omega
    rcases split_at (i, true) (tw h u) with h' | ⟨a, ha, ha'⟩
    · rw [c₁] at h'; exact absurd hX h'
    rcases split_at (i, true) (tw h v) with h' | ⟨b, hb, hb'⟩
    · rw [c₁] at h'; exact absurd hX' h'
    have ea : el (i, false) * tw h u = a := by rw [ha]; exact el_bar_mul (i, false) a
    have eb : el (i, false) * tw h v = b := by rw [hb]; exact el_bar_mul (i, false) b
    rw [ea] at I₁ I₂ I₃
    rw [eb] at J₁ J₂ J₃
    rw [ha, hb, el_mul_lt ha' hb', key_change (cd_lt _) ha' hb']
    simp only [bar, Bool.not_true, c₂] at ha' hb' ⊢
    have hh : (2 * i.val + 2 < hc a ∧ 2 * i.val + 2 < hc b ∧ hc a < hc b) ∨
        (2 * i.val + 2 < hc a ∧ hc b < 2 * i.val + 2) := by omega
    rcases hh with ⟨p, q, r⟩ | ⟨p, q⟩
    · exact Or.inl ⟨p, q, lt_of_hc_lt r⟩
    · exact Or.inr (Or.inr ⟨p, q⟩)
  · omega

/-- For `j = i + 1`, the twist at `i, j` is increasing. -/
theorem tw_mono {n : ℕ} {i j : Fin n} (h : i ≠ j) (hij : i.val + 1 = j.val) :
    StrictMono (tw h) := by
  intro a b hab
  by_cases ha : a = 1
  · subst ha
    rw [map_one]
    refine lt_of_le_of_ne (one_le' _) (fun e => hab.ne ?_)
    rw [← map_one (tw h)] at e
    exact (tw h).injective e
  have h₁ : sbtw 1 a b := (cyc_one ha).mpr hab
  obtain ⟨m, x, y, rfl, rfl, hxy, -, -, hm⟩ := part hab.ne
  rw [← cyc_one (by intro e; apply ha; exact (tw h).injective (by rw [e, map_one]))]
  rw [← cyc_mul_iff m⁻¹, inv_mul_cancel_left, inv_mul_cancel_left, mul_one] at h₁
  rw [← cyc_mul_iff (tw h m)⁻¹, map_mul, map_mul, inv_mul_cancel_left, inv_mul_cancel_left, mul_one,
    ← map_inv]
  have hm' : hc m⁻¹ ≠ hc x ∧ hc m⁻¹ ≠ hc y := by
    by_cases hm1 : m = 1
    · subst hm1
      rw [inv_one, hc_one]
      rw [one_mul] at ha
      have h₂ := mt hc_eq_zero.mp ha
      have h₃ : hc y ≠ 0 := by
        rw [Ne, hc_eq_zero]; rintro rfl
        rw [one_mul, one_mul] at hab
        exact absurd hab (not_lt.mpr (one_le' x))
      omega
    · exact hm hm1
  have key : ∀ {u v : Fr n}, hc u ≠ hc v → (u < v → tw h u < tw h v) := by
    intro u v huv hlt
    exact tw_lt_of_hc h hij ((lt_of_hc huv).mp hlt)
  rcases h₁ with ⟨p, q⟩ | ⟨p, q⟩ | ⟨p, q⟩
  · exact Or.inl ⟨key hm'.1 p, key hxy q⟩
  · exact Or.inr (Or.inl ⟨key hxy p, key hm'.2.symm q⟩)
  · exact Or.inr (Or.inr ⟨key hm'.2.symm p, key hm'.1 q⟩)

/-- The inverse of an increasing automorphism is increasing. -/
theorem strictMono_symm {n : ℕ} {f : Fr n ≃* Fr n} (hf : StrictMono f) : StrictMono f.symm := by
  intro a b h
  rw [← hf.lt_iff_lt]; simpa using h

end MathlibExt.GroupTheory.BraidRoots.Internal
