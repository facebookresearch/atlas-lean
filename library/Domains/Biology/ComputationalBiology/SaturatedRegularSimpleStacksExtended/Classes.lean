/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Count

/-!
# Classes of saturated stacks on an interval

The classes of internally saturated stacks on $[a, b)$ used by the decomposition of saturated
extended stacks, by their visible vertices:

* `IsS`: no two visible vertices at distance at least `2` (a saturated stack);
* `IsN`: no visible vertex;
* `IsNlast`: at most the last vertex $b - 1$ is visible;
* `IsSfirst`: the first vertex `a` is visible, and every visible vertex is `a` or $a + 1$;
* `IsArc`: the arc $(a, b-1)$ is present.

All of them, and all classes built from them by `Concat` and the wrappings, are shift-invariant.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

/-- **Saturated stacks: no two visible vertices at distance at least `2`.**

Source: derived here. -/
def IsS : Cls := fun a b D =>
  Base a b D ∧ ∀ u v, Vis a b D u → Vis a b D v → u + 2 ≤ v → False

/-- **Saturated stacks without visible vertices.**

Source: derived here. -/
def IsN : Cls := fun a b D => Base a b D ∧ ∀ v, ¬ Vis a b D v

/-- **Saturated stacks in which only the last vertex may be visible.**

Source: derived here. -/
def IsNlast : Cls := fun a b D => Base a b D ∧ ∀ v, Vis a b D v → v + 1 = b

/-- Saturated stacks in which the first vertex is visible and only the first two may be. -/
private def IsSfirst : Cls := fun a b D => Base a b D ∧ Vis a b D a ∧ ∀ v, Vis a b D v → v ≤ a + 1

/-- Internally saturated stacks containing the arc $(a, b-1)$. -/
private def IsArc : Cls := fun a b D => Base a b D ∧ (a, b - 1) ∈ D

/-! ### Shift invariance of the primitive notions -/

section Shift

variable {c : ℕ} {D : Finset (ℕ × ℕ)}

private theorem free_shift {v : ℕ} : Free (shift c D) (v + c) ↔ Free D v := by
  constructor
  · intro h q hq
    have := h _ (shift_mem_shift.mpr hq)
    simp only at this
    omega
  · intro h p hp
    obtain ⟨q, hq, rfl⟩ := mem_shift.mp hp
    have := h q hq
    simp only
    omega

private theorem cov_shift {v : ℕ} : Cov (shift c D) (v + c) ↔ Cov D v := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, rfl⟩ := mem_shift.mp hp
    exact ⟨q, hq, by simp only at h; omega⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨_, shift_mem_shift.mpr hq, by simp only; omega⟩

private theorem crosses_shift_iff {D : Finset (ℕ × ℕ)} {u v : ℕ} :
    (∃ p ∈ shift c D, Cross (u + c) (v + c) p) ↔ ∃ p ∈ D, Cross u v p := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, rfl⟩ := mem_shift.mp hp
    exact ⟨q, hq, by unfold Cross at h ⊢; simp only at h; omega⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨_, shift_mem_shift.mpr hq, by unfold Cross at h ⊢; simp only; omega⟩

private theorem noCross_shift : IsNoncrossing (shift c D) ↔ IsNoncrossing D := by
  constructor
  · intro h p hp q hq
    have := h _ (shift_mem_shift.mpr hp) _ (shift_mem_shift.mpr hq)
    simp only at this
    omega
  · intro h p hp q hq
    obtain ⟨p', hp', rfl⟩ := mem_shift.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_shift.mp hq
    have := h p' hp' q' hq'
    simp only
    omega

private theorem simple_shift : Simple (shift c D) ↔ Simple D := by
  constructor
  · intro h p hp q hq hpq
    have := h _ (shift_mem_shift.mpr hp) _ (shift_mem_shift.mpr hq) (by
      intro e
      apply hpq
      simp only [Prod.mk.injEq] at e
      exact Prod.ext (by omega) (by omega))
    simp only at this
    omega
  · intro h p hp q hq hpq
    obtain ⟨p', hp', rfl⟩ := mem_shift.mp hp
    obtain ⟨q', hq', rfl⟩ := mem_shift.mp hq
    have := h p' hp' q' hq' (fun e => hpq (by rw [e]))
    simp only
    omega

private theorem vis_shift {a b v : ℕ} : Vis (a + c) (b + c) (shift c D) (v + c) ↔ Vis a b D v := by
  unfold Vis
  rw [free_shift, cov_shift]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, h3, h4⟩

private theorem vis_shift' {a b w : ℕ} :
    Vis (a + c) (b + c) (shift c D) w ↔ ∃ v, w = v + c ∧ Vis a b D v := by
  constructor
  · intro h
    obtain ⟨v, rfl⟩ : ∃ v, w = v + c := ⟨w - c, by have := h.1; omega⟩
    exact ⟨v, rfl, vis_shift.mp h⟩
  · rintro ⟨v, rfl, h⟩
    exact vis_shift.mpr h

private theorem intSat_shift {a b : ℕ} : IntSat (a + c) (b + c) (shift c D) ↔ IntSat a b D := by
  constructor
  · intro h u v hu hv huv fu fv
    have := h (u + c) (v + c) (by omega) (by omega) (by omega) (free_shift.mpr fu)
      (free_shift.mpr fv)
    rwa [crosses_shift_iff, cov_shift, cov_shift] at this
  · intro h u v hu hv huv fu fv
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + c := ⟨u - c, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + c := ⟨v - c, by omega⟩
    rw [crosses_shift_iff, cov_shift, cov_shift]
    exact h u' v' (by omega) (by omega) (by omega) (free_shift.mp fu) (free_shift.mp fv)

private theorem base_shift {a b : ℕ} (hD : D ⊆ box a b) :
    Base (a + c) (b + c) (shift c D) ↔ Base a b D := by
  unfold Base
  rw [noCross_shift, simple_shift, intSat_shift]
  constructor
  · rintro ⟨-, h⟩
    exact ⟨hD, h⟩
  · rintro ⟨-, h⟩
    exact ⟨shift_subset_box.mpr hD, h⟩

end Shift

/-! ### Shift invariance of the classes -/

theorem shiftInv_isS : ShiftInv IsS := by
  intro a b c D hD
  unfold IsS
  rw [base_shift hD]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun u v hu hv huv => h (u + c) (v + c) (vis_shift.mpr hu) (vis_shift.mpr hv)
      (by omega)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun u v hu hv huv => ?_⟩
    obtain ⟨u', rfl, hu'⟩ := vis_shift'.mp hu
    obtain ⟨v', rfl, hv'⟩ := vis_shift'.mp hv
    exact h u' v' hu' hv' (by omega)

theorem shiftInv_isN : ShiftInv IsN := by
  intro a b c D hD
  unfold IsN
  rw [base_shift hD]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun v hv => h (v + c) (vis_shift.mpr hv)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun w hw => ?_⟩
    obtain ⟨v, rfl, hv⟩ := vis_shift'.mp hw
    exact h v hv

theorem shiftInv_isNlast : ShiftInv IsNlast := by
  intro a b c D hD
  unfold IsNlast
  rw [base_shift hD]
  constructor
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun v hv => by have := h (v + c) (vis_shift.mpr hv); omega⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun w hw => ?_⟩
    obtain ⟨v, rfl, hv⟩ := vis_shift'.mp hw
    have := h v hv
    omega

private theorem shiftInv_isSfirst : ShiftInv IsSfirst := by
  intro a b c D hD
  unfold IsSfirst
  rw [base_shift hD, vis_shift]
  constructor
  · rintro ⟨hb, ha, h⟩
    exact ⟨hb, ha, fun v hv => by have := h (v + c) (vis_shift.mpr hv); omega⟩
  · rintro ⟨hb, ha, h⟩
    refine ⟨hb, ha, fun w hw => ?_⟩
    obtain ⟨v, rfl, hv⟩ := vis_shift'.mp hw
    have := h v hv
    omega

private theorem shiftInv_isArc : ShiftInv IsArc := by
  intro a b c D hD
  unfold IsArc
  rw [base_shift hD]
  have hb : a + 3 ≤ b ∨ (a, b - 1) ∉ D := by
    by_cases h : (a, b - 1) ∈ D
    · have := mem_box.mp (hD h)
      left
      simp only at this
      omega
    · exact Or.inr h
  have e : (a + c, b + c - 1) ∈ shift c D ↔ (a, b - 1) ∈ D := by
    rcases hb with hb | hb
    · rw [show b + c - 1 = (b - 1) + c by omega]
      exact shift_mem_shift (q := (a, b - 1))
    · refine ⟨fun h => ?_, fun h => absurd h hb⟩
      obtain ⟨q, hq, e⟩ := mem_shift.mp h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have := mem_box.mp (hD hq)
      have hq' : q = (a, b - 1) := Prod.ext (by simp only; omega) (by simp only; omega)
      exact absurd (hq' ▸ hq) hb
  rw [e]

private theorem shiftInv_emp : ShiftInv Emp := by
  intro a b c D hD
  simp only [Emp]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [← shift_empty c] at h2
    exact shift_injective c h2
  · rintro ⟨h1, rfl⟩
    exact ⟨by omega, shift_empty c⟩

theorem shiftInv_pt1 : ShiftInv Pt1 := by
  intro a b c D hD
  simp only [Pt1]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [← shift_empty c] at h2
    exact shift_injective c h2
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, shift_empty c⟩

theorem shiftInv_pt2 : ShiftInv Pt2 := by
  intro a b c D hD
  simp only [Pt2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    rw [← shift_empty c] at h2
    exact shift_injective c h2
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, shift_empty c⟩

theorem ShiftInv.or {P Q : Cls} (hP : ShiftInv P) (hQ : ShiftInv Q) : ShiftInv (Or P Q) := by
  intro a b c D hD
  simp only [Or]
  rw [hP a b c D hD, hQ a b c D hD]

theorem ShiftInv.concat {P Q : Cls} (hP : ShiftInv P) (hQ : ShiftInv Q) :
    ShiftInv (Concat P Q) := by
  intro a b c D hD
  constructor
  · rintro ⟨m, E₁, E₂, ham, hmb, h₁, h₂, hE, hP', hQ'⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + c := ⟨m - c, by omega⟩
    obtain ⟨D₁, hD₁, rfl⟩ := exists_eq_shift h₁
    obtain ⟨D₂, hD₂, rfl⟩ := exists_eq_shift h₂
    rw [← shift_union] at hE
    have := shift_injective c hE
    subst this
    exact ⟨m', D₁, D₂, by omega, by omega, hD₁, hD₂, rfl, (hP _ _ _ _ hD₁).mp hP',
      (hQ _ _ _ _ hD₂).mp hQ'⟩
  · rintro ⟨m, D₁, D₂, ham, hmb, h₁, h₂, rfl, hP', hQ'⟩
    exact ⟨m + c, shift c D₁, shift c D₂, by omega, by omega, shift_subset_box.mpr h₁,
      shift_subset_box.mpr h₂, shift_union c D₁ D₂, (hP _ _ _ _ h₁).mpr hP',
      (hQ _ _ _ _ h₂).mpr hQ'⟩

/-- The shifted wrapping arc. -/
private theorem shift_insert_arc (c a b : ℕ) (hab : a + 3 ≤ b) (D : Finset (ℕ × ℕ)) :
    shift c (insert (a, b - 1) D) = insert (a + c, b + c - 1) (shift c D) := by
  rw [shift_insert]
  congr 2
  simp only
  omega

theorem ShiftInv.wrap {P : Cls} (hP : ShiftInv P) : ShiftInv (Wrap P) := by
  intro a b c D hD
  constructor
  · rintro ⟨E, hab, hE, he, hP'⟩
    rw [show a + c + 1 = (a + 1) + c by omega, show b + c - 1 = (b - 1) + c by omega] at hE hP'
    obtain ⟨D', hD', rfl⟩ := exists_eq_shift hE
    refine ⟨D', by omega, hD', ?_, (hP _ _ _ _ hD').mp hP'⟩
    apply shift_injective c
    rw [he, shift_insert_arc c a b (by omega)]
  · rintro ⟨D', hab, hD', rfl, hP'⟩
    refine ⟨shift c D', by omega, ?_, shift_insert_arc c a b hab D', ?_⟩
    · rw [show a + c + 1 = (a + 1) + c by omega, show b + c - 1 = (b - 1) + c by omega]
      exact shift_subset_box.mpr hD'
    · rw [show a + c + 1 = (a + 1) + c by omega, show b + c - 1 = (b - 1) + c by omega]
      exact (hP _ _ _ _ hD').mpr hP'

theorem ShiftInv.wrapL {P : Cls} (hP : ShiftInv P) : ShiftInv (WrapL P) := by
  intro a b c D hD
  constructor
  · rintro ⟨E, hab, hE, he, hP'⟩
    rw [show b + c - 1 = (b - 1) + c by omega] at hE hP'
    obtain ⟨D', hD', rfl⟩ := exists_eq_shift hE
    refine ⟨D', by omega, hD', ?_, (hP _ _ _ _ hD').mp hP'⟩
    apply shift_injective c
    rw [he, shift_insert_arc c a b (by omega)]
  · rintro ⟨D', hab, hD', rfl, hP'⟩
    refine ⟨shift c D', by omega, ?_, shift_insert_arc c a b hab D', ?_⟩
    · rw [show b + c - 1 = (b - 1) + c by omega]
      exact shift_subset_box.mpr hD'
    · rw [show b + c - 1 = (b - 1) + c by omega]
      exact (hP _ _ _ _ hD').mpr hP'

theorem ShiftInv.wrapR {P : Cls} (hP : ShiftInv P) : ShiftInv (WrapR P) := by
  intro a b c D hD
  constructor
  · rintro ⟨E, hab, hE, he, hP'⟩
    rw [show a + c + 1 = (a + 1) + c by omega] at hE hP'
    obtain ⟨D', hD', rfl⟩ := exists_eq_shift hE
    refine ⟨D', by omega, hD', ?_, (hP _ _ _ _ hD').mp hP'⟩
    apply shift_injective c
    rw [he, shift_insert_arc c a b (by omega)]
  · rintro ⟨D', hab, hD', rfl, hP'⟩
    refine ⟨shift c D', by omega, ?_, shift_insert_arc c a b hab D', ?_⟩
    · rw [show a + c + 1 = (a + 1) + c by omega]
      exact shift_subset_box.mpr hD'
    · rw [show a + c + 1 = (a + 1) + c by omega]
      exact (hP _ _ _ _ hD').mpr hP'

theorem ShiftInv.wrapLR {P : Cls} (hP : ShiftInv P) : ShiftInv (WrapLR P) := by
  intro a b c D hD
  constructor
  · rintro ⟨E, hab, hE, hnot, he, hP'⟩
    obtain ⟨D', hD', rfl⟩ := exists_eq_shift hE
    refine ⟨D', by omega, hD', fun h => hnot ?_, ?_, (hP _ _ _ _ hD').mp hP'⟩
    · rw [show b + c - 1 = (b - 1) + c by omega]
      exact shift_mem_shift (q := (a, b - 1)) |>.mpr h
    · apply shift_injective c
      rw [he, shift_insert_arc c a b (by omega)]
  · rintro ⟨D', hab, hD', hnot, rfl, hP'⟩
    refine ⟨shift c D', by omega, shift_subset_box.mpr hD', fun h => hnot ?_,
      shift_insert_arc c a b hab D', (hP _ _ _ _ hD').mpr hP'⟩
    rw [show b + c - 1 = (b - 1) + c by omega] at h
    exact shift_mem_shift (q := (a, b - 1)) |>.mp h

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
