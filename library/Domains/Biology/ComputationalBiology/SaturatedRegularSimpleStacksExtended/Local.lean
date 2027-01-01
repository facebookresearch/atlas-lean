/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Extended

/-!
# The local form of saturation for extended stacks

On an interval with at least three vertices, an arc $(u, v)$ of length at least `2` that is not yet
present can be added to an extended stack exactly when both endpoints have spare capacity and no
arc crosses it. For two free vertices this is the saturation condition `IntSat`
of ordinary stacks together with the condition that two visible vertices are never two apart.
For the terminal vertex `a` with spare capacity, the arcs that cross $(a, v)$ are those that
cover `v` and do not start at `a`; this gives the notion `VisL` of a vertex visible from the
left terminal, and the condition that such a vertex is `a` or `a + 1`. The right terminal is
symmetric, and if both terminals have spare capacity the arc $(a, b-1)$ itself must be present.
The last condition needs three vertices: on two vertices the empty stack is saturated, and there is
no arc of length at least `2` between the terminals.

## Main results

* `esatC_iff_local`: on intervals of length at least `3`, `ESatC` is the conjunction of these local
  conditions.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **`v` is covered by an arc of `D` that does not start at `a`.**

Source: derived here. -/
def CovL (a : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∃ p ∈ D, a < p.1 ∧ p.1 < v ∧ v < p.2

/-- **`v` is covered by an arc of `D` that does not end at `b - 1`.**

Source: derived here. -/
def CovR (b : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop := ∃ p ∈ D, p.1 < v ∧ v < p.2 ∧ p.2 + 1 < b

/-- **`v` is visible from the left terminal: free, and covered by no arc that starts after `a`.**

Source: derived here. -/
def VisL (a b : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop :=
  a ≤ v ∧ v < b ∧ Free D v ∧ ¬ CovL a D v

/-- **`v` is visible from the right terminal.**

Source: derived here. -/
def VisR (a b : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ) : Prop :=
  a ≤ v ∧ v < b ∧ Free D v ∧ ¬ CovR b D v

/-- **No two visible vertices are two or more apart.**

Source: derived here. -/
def SatVis (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ u v, Vis a b D u → Vis a b D v → u + 2 ≤ v → False

/-- **The local form of saturation.**

Source: derived here. -/
def ESatLocal (a b : ℕ) (D : Finset (ℕ × ℕ)) : Prop :=
  D ⊆ box a b ∧ IsNoncrossing D ∧ (∀ v, degree D v ≤ capE a b v) ∧
    IntSat a b D ∧ SatVis a b D ∧
    (degree D a ≤ 1 → ∀ v, VisL a b D v → v ≤ a + 1) ∧
    (degree D (b - 1) ≤ 1 → ∀ v, VisR a b D v → b ≤ v + 2) ∧
    (degree D a ≤ 1 → degree D (b - 1) ≤ 1 → (a, b - 1) ∈ D)

private theorem vis_imp_visL {a b : ℕ} {D : Finset (ℕ × ℕ)} {v : ℕ} (h : Vis a b D v) :
    VisL a b D v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun hc => ?_⟩
  obtain ⟨p, hp, -, h5, h6⟩ := hc
  exact h4 ⟨p, hp, h5, h6⟩

theorem vis_imp_visR {a b : ℕ} {D : Finset (ℕ × ℕ)} {v : ℕ} (h : Vis a b D v) :
    VisR a b D v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, fun hc => ?_⟩
  obtain ⟨p, hp, h5, h6, -⟩ := hc
  exact h4 ⟨p, hp, h5, h6⟩

private theorem capE_pos (a b v : ℕ) : 0 < capE a b v := by
  unfold capE
  split_ifs <;> omega

theorem capE_left (a b : ℕ) : capE a b a = 2 := by
  unfold capE
  rw [ite_eq_left (_root_.Or.inl rfl)]

theorem capE_right {a b : ℕ} (hb : 1 ≤ b) : capE a b (b - 1) = 2 := by
  unfold capE
  rw [ite_eq_left (_root_.Or.inr (by omega))]

/-- **On intervals of length at least `3`, saturation is the local condition.**

Source: derived here. -/
theorem esatC_iff_local {a b : ℕ} (hab : a + 3 ≤ b) (D : Finset (ℕ × ℕ)) :
    ESatC a b D ↔ ESatLocal a b D := by
  constructor
  · rintro ⟨hsub, hnc, hdeg, hadd⟩
    have hfree_cap : ∀ v, Free D v → degree D v < capE a b v := by
      intro v hv
      rw [← degree_eq_zero_iff] at hv
      rw [hv]
      exact capE_pos a b v
    have hcross : ∀ u v, a ≤ u → u + 2 ≤ v → v < b → Free D u → Free D v →
        ∃ p ∈ D, Cross u v p := by
      intro u v hu huv hvb fu fv
      refine hadd u v hu huv hvb ?_ (hfree_cap u fu) (hfree_cap v fv)
      intro hmem
      exact (fu _ hmem).1 rfl
    refine ⟨hsub, hnc, hdeg, fun u v hu hvb huv fu fv => ?_, fun u v hvu hvv huv => ?_,
      fun hda v hv => ?_, fun hdb v hv => ?_, fun hda hdb => ?_⟩
    · exact _root_.Or.inl (hcross u v hu huv hvb fu fv)
    · obtain ⟨p, hp, hc⟩ := hcross u v hvu.1 huv hvv.2.1 hvu.2.2.1 hvv.2.2.1
      rcases hc.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact hvu.2.2.2 ⟨p, hp, h1, h2⟩
      · exact hvv.2.2.2 ⟨p, hp, h2, h3⟩
    · by_contra hcon
      have hnotmem : (a, v) ∉ D := fun hmem => (hv.2.2.1 _ hmem).2 rfl
      obtain ⟨p, hp, hc⟩ := hadd a v le_rfl (by omega) hv.2.1 hnotmem
        (by rw [capE_left]; omega) (hfree_cap v hv.2.2.1)
      have hb := mem_box.mp (hsub hp)
      rcases hc.symm with ⟨h1, -, -⟩ | ⟨h1, h2, h3⟩
      · omega
      · exact hv.2.2.2 ⟨p, hp, h1, h2, h3⟩
    · by_contra hcon
      have hnotmem : (v, b - 1) ∉ D := fun hmem => (hv.2.2.1 _ hmem).1 rfl
      obtain ⟨p, hp, hc⟩ := hadd v (b - 1) hv.1 (by omega) (by omega) hnotmem
        (hfree_cap v hv.2.2.1) (by rw [capE_right (by omega)]; omega)
      have hb := mem_box.mp (hsub hp)
      rcases hc.symm with ⟨h1, h2, h3⟩ | ⟨-, -, h3⟩
      · exact hv.2.2.2 ⟨p, hp, h1, h2, by omega⟩
      · omega
    · by_contra hcon
      obtain ⟨p, hp, hc⟩ := hadd a (b - 1) le_rfl (by omega) (by omega) hcon
        (by rw [capE_left]; omega) (by rw [capE_right (by omega)]; omega)
      have hb := mem_box.mp (hsub hp)
      rcases hc.symm with ⟨h1, -, -⟩ | ⟨-, -, h3⟩ <;> omega
  · rintro ⟨hsub, hnc, hdeg, hint, hsat, hL, hR, hB⟩
    refine ⟨hsub, hnc, hdeg, fun u v hu huv hvb hnotmem hdu hdv => ?_⟩
    by_contra hcon
    push Not at hcon
    -- `u` and `v` are free or terminal with spare capacity
    have hfu : Free D u ∨ (u = a ∧ degree D u = 1) := by
      rcases Nat.eq_zero_or_pos (degree D u) with h | h
      · exact _root_.Or.inl (degree_eq_zero_iff.mp h)
      · right
        unfold capE at hdu
        split_ifs at hdu with hc
        · rcases hc with hc | hc
          · exact ⟨hc, by omega⟩
          · -- `u` is the right terminal, impossible since `u + 2 ≤ v < b`
            omega
        · omega
    have hfv : Free D v ∨ (v + 1 = b ∧ degree D v = 1) := by
      rcases Nat.eq_zero_or_pos (degree D v) with h | h
      · exact _root_.Or.inl (degree_eq_zero_iff.mp h)
      · right
        unfold capE at hdv
        split_ifs at hdv with hc
        · rcases hc with hc | hc
          · omega
          · exact ⟨hc, by omega⟩
        · omega
    rcases hfu with hfu | ⟨rfl, hda⟩
    · rcases hfv with hfv | ⟨hvb', hdb⟩
      · -- two free vertices
        rcases hint u v hu hvb huv hfu hfv with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
        · exact hcon p hp hc
        · exact hsat u v ⟨hu, by omega, hfu, cu⟩ ⟨by omega, hvb, hfv, cv⟩ huv
      · -- `v` is the right terminal with one arc
        have hvisR : VisR a b D u := by
          refine ⟨hu, by omega, hfu, ?_⟩
          rintro ⟨p, hp, h1, h2, h3⟩
          exact hcon p hp (_root_.Or.inr ⟨h1, h2, by omega⟩)
        have hbm : b - 1 = v := by omega
        rw [hbm] at hR
        have := hR (by omega) u hvisR
        omega
    · rcases hfv with hfv | ⟨hvb', hdb⟩
      · have hvisL : VisL u b D v := by
          refine ⟨by omega, hvb, hfv, ?_⟩
          rintro ⟨p, hp, h1, h2, h3⟩
          exact hcon p hp (_root_.Or.inl ⟨h1, h2, h3⟩)
        have := hL (by omega) v hvisL
        omega
      · have hbm : b - 1 = v := by omega
        rw [hbm] at hB
        exact hnotmem (hB (by omega) (by omega))

/-! ### Transfer lemmas for composite structures -/

/-- **Adding the arc spanning the interval leaves no vertex visible.**

Source: derived here. -/
theorem not_vis_of_span {a b : ℕ} {D : Finset (ℕ × ℕ)} (hspan : (a, b - 1) ∈ D) (hab : a + 3 ≤ b)
    (v : ℕ) : ¬ Vis a b D v := by
  rintro ⟨h1, h2, h3, h4⟩
  have hf := h3 _ hspan
  simp only at hf
  exact h4 ⟨(a, b - 1), hspan, by simp only; omega, by simp only; omega⟩

/-- **The arc spanning the interval crosses nothing.**

Source: derived here. -/
theorem noCross_insert_span {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    IsNoncrossing (insert (a, b - 1) D) ↔ IsNoncrossing D := by
  constructor
  · exact fun h => isNoncrossing_mono h (Finset.subset_insert _ _)
  · intro h p hp q hq
    rcases Finset.mem_insert.mp hp with rfl | hp <;> rcases Finset.mem_insert.mp hq with rfl | hq
    · simp
    · have := mem_box.mp (hD hq)
      simp only
      omega
    · have := mem_box.mp (hD hp)
      simp only
      omega
    · exact h p hp q hq

/-- Covering by the spanning arc. -/
private theorem covL_insert_span {a b : ℕ} {D : Finset (ℕ × ℕ)} {v : ℕ} :
    CovL a (insert (a, b - 1) D) v ↔ CovL a D v := by
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only at h1
      omega
    · exact ⟨p, hp, h1, h2, h3⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, Finset.mem_insert_of_mem hp, h⟩

/-- Covering from the right by the spanning arc. -/
private theorem covR_insert_span {a b : ℕ} {D : Finset (ℕ × ℕ)} {v : ℕ} (hab : 1 ≤ b) :
    CovR b (insert (a, b - 1) D) v ↔ CovR b D v := by
  constructor
  · rintro ⟨p, hp, h1, h2, h3⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · simp only at h3
      omega
    · exact ⟨p, hp, h1, h2, h3⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨p, Finset.mem_insert_of_mem hp, h⟩

/-- Covering in a union. -/
private theorem covL_union {a : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} {v : ℕ} :
    CovL a (D₁ ∪ D₂) v ↔ CovL a D₁ v ∨ CovL a D₂ v := by
  simp only [CovL, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact _root_.Or.inl ⟨p, hp, h⟩
    · exact _root_.Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, _root_.Or.inl hp, h⟩
    · exact ⟨p, _root_.Or.inr hp, h⟩

private theorem covR_union {b : ℕ} {D₁ D₂ : Finset (ℕ × ℕ)} {v : ℕ} :
    CovR b (D₁ ∪ D₂) v ↔ CovR b D₁ v ∨ CovR b D₂ v := by
  simp only [CovR, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact _root_.Or.inl ⟨p, hp, h⟩
    · exact _root_.Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, _root_.Or.inl hp, h⟩
    · exact ⟨p, _root_.Or.inr hp, h⟩

/-- Degrees of the set obtained by adding the spanning arc. -/
private theorem degree_insert_span {a b : ℕ} {D : Finset (ℕ × ℕ)} (hnot : (a, b - 1) ∉ D) :
    degree (insert (a, b - 1) D) a = degree D a + 1 ∧
      degree (insert (a, b - 1) D) (b - 1) = degree D (b - 1) + 1 ∧
      ∀ v, a < v → v + 1 < b → degree (insert (a, b - 1) D) v = degree D v := by
  refine ⟨degree_insert_self hnot (_root_.Or.inl rfl),
    degree_insert_self hnot (_root_.Or.inr rfl), fun v h1 h2 => ?_⟩
  refine degree_insert_other ?_
  simp only
  omega

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
