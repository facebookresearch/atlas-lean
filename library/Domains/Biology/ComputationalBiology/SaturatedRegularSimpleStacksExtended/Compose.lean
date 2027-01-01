/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Pieces

/-!
# Composing stacks

Two properties compose well along the two constructions used to build saturated extended
stacks, concatenation and adding an arc that spans the interval: `Strong`, that two free
vertices two or more apart are separated by an arc, and `ExtZ`, that no free vertex lies outside
every arc, so that every free vertex is covered (`extZ_iff_cov`). This file proves the composition
rules for them and for the crossing, degree and saturation conditions.

## Main results

* `strong_union_left`, `strong_union_right`, `strong_insert_span`, `closed_union`,
  `closed_insert_span`.
* `noCross_union`, `intSat_union`, `intSat_insert_span`, `degree_union`.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **Two free vertices two or more apart are separated by an arc.**

Source: derived here. -/
def Strong (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ u v, a ≤ u → u + 2 ≤ v → v < b → Free D u → Free D v → ∃ p ∈ D, Cross u v p

/-- **`ExtZ` says that every free vertex is covered.**

Source: derived here. -/
theorem extZ_iff_cov {a b : ℕ} {D : Finset (ℕ × ℕ)} :
    ExtZ a b D ↔ ∀ v, a ≤ v → v < b → Free D v → Cov D v := by
  constructor
  · intro h v h1 h2 h3
    by_contra hc
    exact h v h2 h1 ⟨h3, fun p hp hpv => hc ⟨p, hp, hpv⟩⟩
  · rintro h v h2 h1 ⟨h3, h4⟩
    obtain ⟨p, hp, hpv⟩ := h v h1 h2 h3
    exact h4 p hp hpv

theorem strong_of_isS {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsS a b D) : Strong a b D :=
  fun _ _ hu huv hv fu fv => isS_strong h hu hv huv fu fv

theorem strong_of_isN {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsN a b D) : Strong a b D :=
  strong_of_isS (isN_imp_isS h)

theorem strong_of_isNlast {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsNlast a b D) : Strong a b D :=
  fun _ _ hu huv hv fu fv => isNlast_strong h hu hv huv fu fv

theorem closed_of_isN {a b : ℕ} {D : Finset (ℕ × ℕ)} (h : IsN a b D) : ExtZ a b D := by
  refine extZ_iff_cov.mpr fun v h1 h2 h3 => ?_
  by_contra hc
  exact h.2 v ⟨h1, h2, h3, hc⟩

/-- **Concatenation and freeness.** -/
private theorem free_union_left {c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₂ : D₂ ⊆ box c b) {v : ℕ}
    (hv : v < c) (h : Free D₁ v) : Free (D₁ ∪ D₂) v := by
  rw [free_union]
  exact ⟨h, free_of_subset_box_of_lt h₂ (_root_.Or.inl hv)⟩

private theorem free_union_right {a c : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c) {v : ℕ}
    (hv : c ≤ v) (h : Free D₂ v) : Free (D₁ ∪ D₂) v := by
  rw [free_union]
  exact ⟨free_of_subset_box_of_lt h₁ (_root_.Or.inr hv), h⟩

/-- **Arcs of a concatenation do not cross.**

Source: derived here. -/
theorem noCross_union {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c)
    (h₂ : D₂ ⊆ box c b) (n₁ : IsNoncrossing D₁) (n₂ : IsNoncrossing D₂) :
    IsNoncrossing (D₁ ∪ D₂) := by
  intro p hp q hq
  rcases Finset.mem_union.mp hp with hp' | hp' <;> rcases Finset.mem_union.mp hq with hq' | hq'
  · exact n₁ p hp' q hq'
  · have := mem_box.mp (h₁ hp')
    have := mem_box.mp (h₂ hq')
    omega
  · have := mem_box.mp (h₂ hp')
    have := mem_box.mp (h₁ hq')
    omega
  · exact n₂ p hp' q hq'

/-- **Internal saturation of a concatenation.**

Source: derived here. -/
theorem intSat_union {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)}
    (h₁ : D₁ ⊆ box a c) (h₂ : D₂ ⊆ box c b) (i₁ : IntSat a c D₁) (i₂ : IntSat c b D₂) :
    IntSat a b (D₁ ∪ D₂) := by
  intro u v hu hv huv fu fv
  obtain ⟨fu₁, fu₂⟩ := free_union.mp fu
  obtain ⟨fv₁, fv₂⟩ := free_union.mp fv
  by_cases hvc : v < c
  · rcases i₁ u v hu hvc huv fu₁ fv₁ with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
    · exact _root_.Or.inl ⟨p, Finset.mem_union_left _ hp, hc⟩
    · refine _root_.Or.inr ⟨fun h => ?_, fun h => ?_⟩
      · rcases cov_union.mp h with h | h
        · exact cu h
        · exact not_cov_of_subset_box h₂ (_root_.Or.inl (by omega)) h
      · rcases cov_union.mp h with h | h
        · exact cv h
        · exact not_cov_of_subset_box h₂ (_root_.Or.inl (by omega)) h
  by_cases huc : c ≤ u
  · rcases i₂ u v huc hv huv fu₂ fv₂ with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
    · exact _root_.Or.inl ⟨p, Finset.mem_union_right _ hp, hc⟩
    · refine _root_.Or.inr ⟨fun h => ?_, fun h => ?_⟩
      · rcases cov_union.mp h with h | h
        · exact not_cov_of_subset_box h₁ (_root_.Or.inr (by omega)) h
        · exact cu h
      · rcases cov_union.mp h with h | h
        · exact not_cov_of_subset_box h₁ (_root_.Or.inr (by omega)) h
        · exact cv h
  by_cases cu : Cov D₁ u
  · obtain ⟨p, hp, hpu⟩ := cu
    have := mem_box.mp (h₁ hp)
    exact _root_.Or.inl ⟨p, Finset.mem_union_left _ hp, _root_.Or.inr ⟨hpu.1, hpu.2, by omega⟩⟩
  by_cases cv : Cov D₂ v
  · obtain ⟨p, hp, hpv⟩ := cv
    have := mem_box.mp (h₂ hp)
    exact _root_.Or.inl ⟨p, Finset.mem_union_right _ hp, _root_.Or.inl ⟨by omega, hpv.1, hpv.2⟩⟩
  refine _root_.Or.inr ⟨fun h => ?_, fun h => ?_⟩
  · rcases cov_union.mp h with h | h
    · exact cu h
    · exact not_cov_of_subset_box h₂ (_root_.Or.inl (by omega)) h
  · rcases cov_union.mp h with h | h
    · exact not_cov_of_subset_box h₁ (_root_.Or.inr (by omega)) h
    · exact cv h

/-- **Strong saturation of a concatenation whose left part is closed.**

Source: derived here. -/
theorem strong_union_left {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c)
    (_h₂ : D₂ ⊆ box c b) (s₁ : Strong a c D₁) (s₂ : Strong c b D₂) (cl : ExtZ a c D₁) :
    Strong a b (D₁ ∪ D₂) := by
  intro u v hu huv hv fu fv
  obtain ⟨fu₁, fu₂⟩ := free_union.mp fu
  obtain ⟨fv₁, fv₂⟩ := free_union.mp fv
  by_cases hvc : v < c
  · obtain ⟨p, hp, hc⟩ := s₁ u v hu huv hvc fu₁ fv₁
    exact ⟨p, Finset.mem_union_left _ hp, hc⟩
  by_cases huc : c ≤ u
  · obtain ⟨p, hp, hc⟩ := s₂ u v huc huv hv fu₂ fv₂
    exact ⟨p, Finset.mem_union_right _ hp, hc⟩
  · obtain ⟨p, hp, h1, h2⟩ := extZ_iff_cov.mp cl u hu (by omega) fu₁
    have := mem_box.mp (h₁ hp)
    exact ⟨p, Finset.mem_union_left _ hp, _root_.Or.inr ⟨h1, h2, by omega⟩⟩

/-- **Strong saturation of a concatenation whose right part is closed.**

Source: derived here. -/
theorem strong_union_right {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (_h₁ : D₁ ⊆ box a c)
    (h₂ : D₂ ⊆ box c b) (s₁ : Strong a c D₁) (s₂ : Strong c b D₂) (cl : ExtZ c b D₂) :
    Strong a b (D₁ ∪ D₂) := by
  intro u v hu huv hv fu fv
  obtain ⟨fu₁, fu₂⟩ := free_union.mp fu
  obtain ⟨fv₁, fv₂⟩ := free_union.mp fv
  by_cases hvc : v < c
  · obtain ⟨p, hp, hc⟩ := s₁ u v hu huv hvc fu₁ fv₁
    exact ⟨p, Finset.mem_union_left _ hp, hc⟩
  by_cases huc : c ≤ u
  · obtain ⟨p, hp, hc⟩ := s₂ u v huc huv hv fu₂ fv₂
    exact ⟨p, Finset.mem_union_right _ hp, hc⟩
  · obtain ⟨p, hp, h1, h2⟩ := extZ_iff_cov.mp cl v (by omega) hv fv₂
    have := mem_box.mp (h₂ hp)
    exact ⟨p, Finset.mem_union_right _ hp, _root_.Or.inl ⟨by omega, h1, h2⟩⟩

/-- **A concatenation of closed stacks is closed.** -/
private theorem closed_union {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (c₁ : ExtZ a c D₁)
    (c₂ : ExtZ c b D₂) : ExtZ a b (D₁ ∪ D₂) := by
  refine extZ_iff_cov.mpr fun v h1 h2 h3 => ?_
  obtain ⟨f₁, f₂⟩ := free_union.mp h3
  by_cases hvc : v < c
  · obtain ⟨p, hp, h⟩ := extZ_iff_cov.mp c₁ v h1 hvc f₁
    exact ⟨p, Finset.mem_union_left _ hp, h⟩
  · obtain ⟨p, hp, h⟩ := extZ_iff_cov.mp c₂ v (by omega) h2 f₂
    exact ⟨p, Finset.mem_union_right _ hp, h⟩

/-! ### Adding the arc that spans the interval -/

variable {a b : ℕ} {X : Finset (ℕ × ℕ)}

private theorem free_insert_span {v : ℕ} (hv : a < v) (hvb : v + 1 < b)
    (h : Free X v) : Free (insert (a, b - 1) X) v := by
  rw [free_insert_iff]
  exact ⟨by simp only; omega, by simp only; omega, h⟩

theorem free_of_free_insert_span {v : ℕ} (h : Free (insert (a, b - 1) X) v) : Free X v :=
  fun p hp => h p (Finset.mem_insert_of_mem hp)

private theorem not_free_insert_span_ends :
    ¬ Free (insert (a, b - 1) X) a ∧ ¬ Free (insert (a, b - 1) X) (b - 1) := by
  constructor <;> intro h
  · exact (h _ (Finset.mem_insert_self _ _)).1 rfl
  · exact (h _ (Finset.mem_insert_self _ _)).2 rfl

/-- **The arc spanning the interval closes the stack.**

Source: derived here. -/
theorem closed_insert_span (hab : a + 2 ≤ b) : ExtZ a b (insert (a, b - 1) X) := by
  refine extZ_iff_cov.mpr fun v h1 h2 h3 => ?_
  obtain ⟨hne1, hne2, -⟩ := free_insert_iff.mp h3
  simp only at hne1 hne2
  exact ⟨(a, b - 1), Finset.mem_insert_self _ _, by simp only; omega, by simp only; omega⟩

/-- **Strong saturation after adding the spanning arc.**

Source: derived here. -/
theorem strong_insert_span {a' b' : ℕ} (hs : Strong a' b' X)
    (hin : ∀ v, a < v → v + 1 < b → Free X v → a' ≤ v ∧ v < b') :
    Strong a b (insert (a, b - 1) X) := by
  intro u v hu huv hv fu fv
  obtain ⟨hu1, hu2, fu'⟩ := free_insert_iff.mp fu
  obtain ⟨hv1, hv2, fv'⟩ := free_insert_iff.mp fv
  simp only at hu1 hu2 hv1 hv2
  obtain ⟨hua, hub⟩ := hin u (by omega) (by omega) fu'
  obtain ⟨hva, hvb⟩ := hin v (by omega) (by omega) fv'
  obtain ⟨p, hp, hc⟩ := hs u v hua huv hvb fu' fv'
  exact ⟨p, Finset.mem_insert_of_mem hp, hc⟩

/-- **Internal saturation after adding the spanning arc.**

Source: derived here. -/
theorem intSat_insert_span (hs : Strong a b (insert (a, b - 1) X)) :
    IntSat a b (insert (a, b - 1) X) :=
  fun u v hu hv huv fu fv => _root_.Or.inl (hs u v hu huv hv fu fv)

/-- **No vertex is visible after adding the spanning arc.**

Source: derived here. -/
theorem not_vis_insert_span (hab : a + 2 ≤ b) (v : ℕ) : ¬ Vis a b (insert (a, b - 1) X) v := by
  rintro ⟨h1, h2, h3, h4⟩
  exact h4 (extZ_iff_cov.mp (closed_insert_span hab) v h1 h2 h3)

/-! ### Degrees -/

open Classical in
/-- **Degrees in a concatenation.**

Source: derived here. -/
theorem degree_union {a c b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} (h₁ : D₁ ⊆ box a c)
    (h₂ : D₂ ⊆ box c b) (v : ℕ) : degree (D₁ ∪ D₂) v = degree D₁ v + degree D₂ v := by
  unfold degree
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro p hp hp'
  have := mem_box.mp (h₁ (Finset.mem_filter.mp hp).1)
  have := mem_box.mp (h₂ (Finset.mem_filter.mp hp').1)
  omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
