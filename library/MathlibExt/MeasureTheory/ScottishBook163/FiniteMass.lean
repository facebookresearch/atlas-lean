/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Small complements of coordinate unions exclude a control measure

Let `m` be a nonnegative finitely additive real measure on a Boolean algebra with `m ⊥ = 0`.
Given `t > 0` rows of `2 * t` pairwise disjoint cells each, some choice of one cell per row
leaves a complement of mass at least `m ⊤ / 2`. If for every `δ > 0` such rows exist with
`φ ≤ δ` on the complement of every choice, absolute continuity of `m` with respect to `φ`
implies `m ⊤ = 0`.

## References

* [M. Talagrand, *Maharam's problem*
  (§3, Proposition 3.2, pathology assertion)][talagrand2006maharam]
-/

@[expose] public section

open Finset

namespace MathlibExt.MeasureTheory.BooleanSubmeasure

/-- In `t` rows of `2 * t` disjoint cells each, one can select a cell per row so that the
complement of their join retains at least half the total mass. -/
theorem exists_large_compl {A : Type*} [BooleanAlgebra A] (m : A → ℝ)
    (h0 : m ⊥ = 0) (hn : ∀ x, 0 ≤ m x)
    (hadd : ∀ x y, Disjoint x y → m (x ⊔ y) = m x + m y) {t : ℕ} (ht : 0 < t)
    (p : Fin t → Fin (2 * t) → A) (hp : ∀ i, Pairwise (fun j k ↦ Disjoint (p i j) (p i k))) :
    ∃ f : Fin t → Fin (2 * t), m ⊤ / 2 ≤ m (univ.sup (fun i ↦ p i (f i)))ᶜ := by
  have mono : Monotone m := by
    intro x y h
    simpa only [sup_sdiff_cancel_right h, ← hadd _ _ disjoint_sdiff_self_right] using
      (le_add_of_nonneg_right (hn (y \ x)) : m x ≤ m x + m (y \ x))
  have hfin (i : Fin t) (s : Finset (Fin (2 * t))) : m (s.sup (p i)) = ∑ j ∈ s, m (p i j) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert j s hj ih =>
      rw [sup_insert, sum_insert hj, ← ih]
      exact hadd _ _ (Finset.disjoint_sup_right.mpr fun k hk ↦
        hp i (ne_of_mem_of_not_mem hk hj).symm)
  have hcount : 0 < 2 * t := by omega
  have hrow (i : Fin t) : ∃ j, m (p i j) ≤ m ⊤ / (2 * t) := by
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (s := univ)
      (show (univ : Finset (Fin (2 * t))).Nonempty from ⟨⟨0, hcount⟩, mem_univ _⟩) (fun j _ ↦ h j)
    have heq : (∑ _j : Fin (2 * t), m ⊤ / (2 * t)) = m ⊤ := by
      simp [nsmul_eq_mul]
      field_simp
    rw [heq, ← hfin] at hlt
    exact hlt.not_ge (mono le_top)
  choose f hf using hrow
  let x (i : Fin t) := p i (f i)
  have hsup (a b : A) : m (a ⊔ b) ≤ m a + m b := calc
    _ = m (a ⊔ b \ a) := congrArg m (sup_sdiff_eq_sup (c := a) le_rfl).symm
    _ = _ := hadd _ _ disjoint_sdiff_self_right
    _ ≤ _ := add_le_add le_rfl (mono sdiff_le)
  have htotal (s : Finset (Fin t)) : m (s.sup x) ≤ ∑ i ∈ s, m (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | @insert i s hi ih =>
      rw [sup_insert, sum_insert hi]
      exact (hsup _ _).trans (add_le_add le_rfl ih)
  have hu : m (univ.sup x) ≤ m ⊤ / 2 := calc
    _ ≤ _ := htotal univ
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hf i
    _ = _ := by simp [nsmul_eq_mul]; field_simp
  refine ⟨f, ?_⟩
  have he := hadd _ _ (disjoint_compl_right (a := univ.sup x))
  rw [sup_compl_eq_top] at he
  change m ⊤ / 2 ≤ m (univ.sup x)ᶜ
  linarith

/-- If all such complements can be made arbitrarily cheap for `φ`, every nonnegative finitely
additive measure absolutely continuous with respect to `φ` vanishes on the top element. -/
theorem zero_of_small_complements {A : Type*} [BooleanAlgebra A] (φ : A → ℝ)
    (hcheap : ∀ δ > 0, ∃ (t : ℕ) (_ : 0 < t) (p : Fin t → Fin (2 * t) → A),
      (∀ i, Pairwise (fun j k ↦ Disjoint (p i j) (p i k))) ∧
      ∀ f : Fin t → Fin (2 * t), φ (univ.sup (fun i ↦ p i (f i)))ᶜ ≤ δ)
    (m : A → ℝ) (h0 : m ⊥ = 0) (hn : ∀ x, 0 ≤ m x)
    (hadd : ∀ x y, Disjoint x y → m (x ⊔ y) = m x + m y)
    (hac : ∀ ε > 0, ∃ δ > 0, ∀ x, φ x ≤ δ → m x ≤ ε) : m ⊤ = 0 := by
  by_contra hz
  have htop := lt_of_le_of_ne (hn ⊤) (Ne.symm hz)
  obtain ⟨δ, hδ, hsmall⟩ := hac (m ⊤ / 4) (by positivity)
  obtain ⟨t, ht, p, hp, hboxes⟩ := hcheap δ hδ
  obtain ⟨f, hf⟩ := exists_large_compl m h0 hn hadd ht p hp
  linarith [hf.trans (hsmall _ (hboxes f))]

end MathlibExt.MeasureTheory.BooleanSubmeasure
