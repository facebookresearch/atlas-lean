/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.RightTail

/-!
# The two arcs at the left terminal

A saturated extended stack whose left terminal carries two arcs and whose terminals are not
joined splits at the right end of the outer arc into the two arcs with their interiors
(`LeftTwo`) and a stack whose last vertex has capacity two (`RSatC`), which is one of the
three shapes of `rsatC_iff`. This gives the primary component types $A_1$, $A_3$ and $A_6$.

## Main results

* `leftTwo_props`: a `LeftTwo` structure is closed, has no visible vertex and has degree `2`
  at its first vertex.
* `esatC_of_leftTwo_rtail`, `leftTwo_rtail_of_esatC`: the two directions.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-- **Concatenation distributes over a union of classes.**

Source: derived here. -/
theorem concat_or {P Q R : Cls} (a b : ℕ) (D : Finset (ℕ × ℕ)) :
    Concat P (Or Q R) a b D ↔ Or (Concat P Q) (Concat P R) a b D := by
  constructor
  · rintro ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, h6 | h6⟩
    · exact _root_.Or.inl ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, h6⟩
    · exact _root_.Or.inr ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, h6⟩
  · rintro (⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, h6⟩ | ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, h6⟩)
    · exact ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, _root_.Or.inl h6⟩
    · exact ⟨c, D₁, D₂, h1, h2, h3, h4, rfl, h5, _root_.Or.inr h6⟩

/-! ### The structure at the left terminal -/

/-- **The two arcs at the left terminal with their interiors.**

Source: derived here. -/
theorem leftTwo_props {a c : ℕ} {D : Finset (ℕ × ℕ)} (h : LeftTwo a c D) :
    a + 3 ≤ c ∧ D ⊆ box a c ∧ IsNoncrossing D ∧ Strong a c D ∧ ExtZ a c D ∧
      (∀ v, ¬ Vis a c D v) ∧ degree D a = 2 ∧ (∀ v, a < v → degree D v ≤ 1) ∧
      (a, c - 1) ∈ D := by
  obtain ⟨Y, hac, hY, rfl, hcon⟩ := h
  obtain ⟨d, Y₁, Y₂, h1, h2, h₁, h₂, rfl, hBlk, hS⟩ := hcon
  obtain ⟨hd3, hdmem, hdb⟩ := blk_bounds hBlk
  have hN₁ : IsN a d Y₁ := blk_isN hBlk
  have hb₁ : ∀ p ∈ Y₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < d := fun p hp => mem_box.mp (h₁ hp)
  have hb₂ : ∀ p ∈ Y₂, d ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c - 1 := fun p hp => mem_box.mp (h₂ hp)
  have hYsub : Y₁ ∪ Y₂ ⊆ box a (c - 1) := hY
  have hYsubc : Y₁ ∪ Y₂ ⊆ box a c := fun p hp => box_mono le_rfl (by omega) (hY hp)
  have hnot : (a, c - 1) ∉ Y₁ ∪ Y₂ := by
    intro hm
    have := mem_box.mp (hY hm)
    simp only at this
    omega
  have hsub : insert (a, c - 1) (Y₁ ∪ Y₂) ⊆ box a c := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · exact box_mono le_rfl (by omega) (hY hp)
  have hstrongY : Strong a (c - 1) (Y₁ ∪ Y₂) :=
    strong_union_left h₁ h₂ (strong_of_isN hN₁) (strong_of_isS hS) (closed_of_isN hN₁)
  refine ⟨hac, hsub, (noCross_insert_span hYsubc).mpr (noCross_union h₁ h₂ hN₁.1.2.1 hS.1.2.1),
    strong_insert_span (a' := a) (b' := c - 1) hstrongY (fun v h3 h4 h5 => ⟨by omega, by omega⟩),
    closed_insert_span (by omega), not_vis_insert_span (by omega), ?_, ?_,
    Finset.mem_insert_self _ _⟩
  · have hd2 : degree Y₂ a = 0 := by
      rw [degree_eq_zero_iff]
      intro p hp
      have := hb₂ p hp
      constructor <;> omega
    have hd1 : degree Y₁ a = 1 := by
      have hle : degree Y₁ a ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 a
      have hpos : 0 < degree Y₁ a :=
        degree_pos_of_mem (D := Y₁) (p := (a, d - 1)) hdmem (_root_.Or.inl rfl)
      omega
    rw [degree_insert_self hnot (_root_.Or.inl rfl), degree_union h₁ h₂, hd1, hd2]
  · intro v hv
    have hd1 : degree Y₁ v ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 v
    have hd2 : degree Y₂ v ≤ 1 := simple_iff_degree_le_one.mp hS.1.2.2.1 v
    have hz : degree Y₁ v = 0 ∨ degree Y₂ v = 0 := by
      by_cases hvd : v < d
      · right
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₂ p hp
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₁ p hp
        constructor <;> omega
    by_cases hvc : v + 1 = c
    · have hv1 : v = c - 1 := by omega
      subst hv1
      have hzz : degree (Y₁ ∪ Y₂) (c - 1) = 0 := by
        rw [degree_eq_zero_iff]
        intro p hp
        have := mem_box.mp (hY hp)
        constructor <;> omega
      rw [degree_insert_self hnot (_root_.Or.inr rfl)]
      simp only
      omega
    · rw [degree_insert_other (by simp only; omega), degree_union h₁ h₂]
      rcases hz with hz | hz <;> omega

/-! ### From the shape to saturation -/

/-- A right tail lives on a nonempty interval. -/
private theorem rtail_lt {c b : ℕ} {E : Finset (ℕ × ℕ)} (h : RTail c b E) : c < b := by
  have h' : Concat IsN (Or Pt1 Pt2) c b E ∨ Concat IsN (Wrap IsNlast) c b E ∨
      Concat IsS RightTwo c b E := h
  rcases h' with h | h | h
  · obtain ⟨w, E₁, E₂, h1, h2, h3, h4, heq, hN, hPt⟩ := h
    have hPt' : Pt1 w b E₂ ∨ Pt2 w b E₂ := hPt
    rcases hPt' with ⟨he, -⟩ | ⟨he, -⟩ <;> omega
  · obtain ⟨r, E₁, E₂, h1, h2, h3, h4, heq, hN, hW⟩ := h
    obtain ⟨Z, h5, h6, h7, h8⟩ := hW
    omega
  · obtain ⟨r, E₁, E₂, h1, h2, h3, h4, heq, hS, hW⟩ := h
    obtain ⟨Z, h5, h6, h7, h8⟩ := hW
    omega

/-- **A left terminal with two arcs followed by a right tail is saturated.**

Source: derived here. -/
theorem esatC_of_leftTwo_rtail {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)}
    (h : Concat LeftTwo RTail a b D) : ESatC a b D := by
  obtain ⟨c, D₁, D₂, hac, hcb, h₁, h₂, rfl, hL, hRt⟩ := h
  have hcb' : c < b := rtail_lt hRt
  have hR : RSatC c b D₂ := (rsatC_iff hcb' D₂).mpr hRt
  obtain ⟨hac3, hsub₁, hnc₁, hs₁, hcl₁, hvis₁, hdega, hdeg₁, hmem₁⟩ := leftTwo_props hL
  obtain ⟨hsub₂, hnc₂, hdeg₂, hint₂, hsat₂, hR₂⟩ := hR
  have hb₁ : ∀ p ∈ D₁, a ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < c := fun p hp => mem_box.mp (h₁ hp)
  have hb₂ : ∀ p ∈ D₂, c ≤ p.1 ∧ p.1 + 2 ≤ p.2 ∧ p.2 < b := fun p hp => mem_box.mp (h₂ hp)
  have hsub : D₁ ∪ D₂ ⊆ box a b := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp' | hp'
    · exact box_mono le_rfl (by omega) (h₁ hp')
    · exact box_mono (by omega) le_rfl (h₂ hp')
  rw [esatC_iff_local (by omega)]
  refine ⟨hsub, noCross_union h₁ h₂ hnc₁ hnc₂, fun v => ?_,
    intSat_union h₁ h₂ (fun u v hu hv huv fu fv => _root_.Or.inl (hs₁ u v hu huv hv fu fv))
      hint₂, fun u v hu hv huv => ?_, fun hd v hv => ?_, fun hd v hv => ?_, fun hd _ => ?_⟩
  · -- degrees
    rw [degree_union h₁ h₂, capE]
    have hz : degree D₁ v = 0 ∨ degree D₂ v = 0 := by
      by_cases hvc : v < c
      · right
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₂ p hp
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro p hp
        have := hb₁ p hp
        constructor <;> omega
    have e2 : degree D₂ v ≤ capR b v := hdeg₂ v
    by_cases hv : v = a ∨ v + 1 = b
    · rw [ite_eq_left hv]
      rcases hv with rfl | hv
      · have hz2 : degree D₂ v = 0 := by
          rw [degree_eq_zero_iff]
          intro p hp
          have := hb₂ p hp
          constructor <;> omega
        omega
      · have hz1 : degree D₁ v = 0 := by
          rw [degree_eq_zero_iff]
          intro p hp
          have := hb₁ p hp
          constructor <;> omega
        rw [capR, ite_eq_left hv] at e2
        omega
    · push Not at hv
      have hcapr : capR b v = 1 := by
        rw [capR, ite_eq_right hv.2]
      rw [ite_eq_right (by push Not; exact hv)]
      rw [hcapr] at e2
      have e1 : degree D₁ v ≤ 1 := by
        rcases Nat.lt_or_ge a v with hlt | hge
        · exact hdeg₁ v hlt
        · have hzz : degree D₁ v = 0 := by
            rw [degree_eq_zero_iff]
            intro p hp
            have := hb₁ p hp
            have := hv.1
            constructor <;> omega
          omega
      rcases hz with hz | hz <;> omega
  · -- visible vertices all lie in the tail
    rcases (vis_union_iff hac hcb h₁ h₂ u).mp hu with hu' | hu'
    · exact hvis₁ u hu'
    rcases (vis_union_iff hac hcb h₁ h₂ v).mp hv with hv' | hv'
    · exact hvis₁ v hv'
    · exact hsat₂ u v hu' hv' huv
  · -- the left terminal has two arcs
    exfalso
    have hdu : degree (D₁ ∪ D₂) a = degree D₁ a + degree D₂ a := degree_union h₁ h₂ a
    omega
  · -- a vertex visible from the right lies in the tail
    have hfree := hv.2.2.1
    obtain ⟨f₁, f₂⟩ := free_union.mp hfree
    by_cases hvc : v < c
    · exfalso
      obtain ⟨p, hp, hp1, hp2⟩ := extZ_iff_cov.mp hcl₁ v (by have := hv.1; omega) hvc f₁
      have := hb₁ p hp
      exact hv.2.2.2 ⟨p, Finset.mem_union_left _ hp, hp1, hp2, by omega⟩
    · have hdb : degree D₂ (b - 1) ≤ 1 := by
        have hdu : degree (D₁ ∪ D₂) (b - 1) = degree D₁ (b - 1) + degree D₂ (b - 1) :=
          degree_union h₁ h₂ (b - 1)
        omega
      refine hR₂ hdb v ⟨by omega, by have := hv.2.1; omega, f₂, ?_⟩
      rintro ⟨p, hp, hp1, hp2, hp3⟩
      exact hv.2.2.2 ⟨p, Finset.mem_union_right _ hp, hp1, hp2, hp3⟩
  · -- the left terminal has two arcs
    exfalso
    have hdu : degree (D₁ ∪ D₂) a = degree D₁ a + degree D₂ a := degree_union h₁ h₂ a
    omega

/-! ### From saturation to the shape -/

/-- **A saturated extended stack with two arcs at the left terminal whose terminals are not
joined splits into the two arcs and a right tail.**

Source: derived here. -/
theorem leftTwo_rtail_of_esatC {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)}
    (h : ESatC a b D) (hda : degree D a = 2) (hspan : (a, b - 1) ∉ D) :
    Concat LeftTwo RTail a b D := by
  classical
  rw [esatC_iff_local (by omega)] at h
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hL, hR, hB⟩ := h
  obtain ⟨p, q, hpq, hp, hq, hap, hqb, hu⟩ := arcs_left_two hsub hda
  have hqb' : q < b - 1 := by
    rcases Nat.lt_or_ge q (b - 1) with hlt | hge
    · exact hlt
    · exact absurd (show (a, b - 1) ∈ D by rw [show b - 1 = q by omega]; exact hq) hspan
  have hcapone : ∀ v, a < v → v + 1 < b → degree D v ≤ 1 := by
    intro v h1 h2
    have := hdeg v
    rw [capE, ite_eq_right (by omega)] at this
    exact this
  -- every arc lies in one of the five parts
  have hclass : ∀ r ∈ D, r = (a, p) ∨ r = (a, q) ∨ (a + 1 ≤ r.1 ∧ r.2 < p) ∨
      (p + 1 ≤ r.1 ∧ r.2 < q) ∨ (q + 1 ≤ r.1 ∧ r.2 < b) := by
    intro r hr
    by_cases hrp : r = (a, p)
    · exact _root_.Or.inl hrp
    by_cases hrq : r = (a, q)
    · exact _root_.Or.inr (_root_.Or.inl hrq)
    have hb := mem_box.mp (hsub hr)
    have hra : a < r.1 := by
      rcases Nat.eq_or_lt_of_le hb.1 with he | he
      · rcases hu r.2 (by
          have hre : (a, r.2) = r := Prod.ext he rfl
          rw [hre]
          exact hr) with h | h
        · exact absurd (Prod.ext he.symm h) hrp
        · exact absurd (Prod.ext he.symm h) hrq
      · exact he
    have hnep := arc_unique_at hp hr (fun he => hrp he.symm) (_root_.Or.inr rfl)
      (hcapone p (by omega) (by omega))
    have hneq := arc_unique_at hq hr (fun he => hrq he.symm) (_root_.Or.inr rfl)
      (hcapone q (by omega) (by omega))
    push Not at hnep hneq
    rcases Nat.lt_or_ge r.1 p with h1 | h1
    · have := hnc _ hp r hr
      simp only at this
      exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inl ⟨by omega, by omega⟩))
    rcases Nat.lt_or_ge r.1 q with h2 | h2
    · have := hnc _ hq r hr
      simp only at this
      exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inl ⟨by omega, by omega⟩)))
    · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr ⟨by omega, by omega⟩)))
  -- split at the right end of the outer arc
  have hsep : ∀ r ∈ D, r.2 < q + 1 ∨ q + 1 ≤ r.1 := by
    intro r hr
    rcases hclass r hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first
        | (left; simp only; omega)
        | (left; omega)
        | (right; omega)
  obtain ⟨D₁, D₂, h₁, h₂, rfl, hmem₁, hmem₂⟩ := split_at hsub hsep
  have hqD₁ : (a, q) ∈ D₁ := (hmem₁ _).mpr ⟨hq, by simp only; omega⟩
  have hpD₁ : (a, p) ∈ D₁ := (hmem₁ _).mpr ⟨hp, by simp only; omega⟩
  have hmemD : ∀ r ∈ D₁, r ∈ D₁ ∪ D₂ := fun r hr => Finset.mem_union_left _ hr
  have hmemD' : ∀ r ∈ D₂, r ∈ D₁ ∪ D₂ := fun r hr => Finset.mem_union_right _ hr
  refine ⟨q + 1, D₁, D₂, by omega, by omega, h₁, h₂, rfl, ?_, ?_⟩
  · -- the two arcs at the left terminal with their interiors
    set Y := D₁.erase (a, q) with hY
    have hYmem : ∀ r ∈ Y, r ∈ D₁ ∪ D₂ ∧ r ≠ (a, q) := by
      intro r hr
      rw [hY, Finset.mem_erase] at hr
      exact ⟨hmemD r hr.2, hr.1⟩
    have hYsub : Y ⊆ box a q := by
      intro r hr
      obtain ⟨hrD, hrne⟩ := hYmem r hr
      have hrD₁ : r ∈ D₁ := Finset.mem_of_mem_erase hr
      have hrbox := mem_box.mp (h₁ hrD₁)
      have hr2 : r.2 < q + 1 := ((hmem₁ r).mp hrD₁).2
      rcases hclass r hrD with rfl | he | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
      · exact absurd he hrne
      · exact mem_box.mpr ⟨by omega, by omega, by omega⟩
      · exact mem_box.mpr ⟨by omega, by omega, by omega⟩
      · omega
    refine ⟨Y, by omega, hYsub, (Finset.insert_erase hqD₁).symm, ?_⟩
    have hpY : (a, p) ∈ Y := by
      rw [hY, Finset.mem_erase]
      exact ⟨by intro he; simp only [Prod.mk.injEq] at he; omega, hpD₁⟩
    -- split the inside of the outer arc at the right end of the inner arc
    have hsepY : ∀ r ∈ Y, r.2 < p + 1 ∨ p + 1 ≤ r.1 := by
      intro r hr
      obtain ⟨hrD, hrne⟩ := hYmem r hr
      rcases hclass r hrD with rfl | he | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left
        simp only
        omega
      · exact absurd he hrne
      · left
        omega
      · right
        omega
      · right
        omega
    obtain ⟨Y₁, Y₂, g₁, g₂, hYeq, hmemY₁, hmemY₂⟩ := split_at hYsub hsepY
    have hpY₁ : (a, p) ∈ Y₁ := (hmemY₁ _).mpr ⟨hpY, by simp only; omega⟩
    refine ⟨p + 1, Y₁, Y₂, by omega, by omega, g₁, g₂, hYeq, ?_, ?_⟩
    · -- the inner arc with its interior
      set Z := Y₁.erase (a, p) with hZ
      have hZmem : ∀ r ∈ Z, r ∈ D₁ ∪ D₂ ∧ r ≠ (a, p) ∧ r ≠ (a, q) := by
        intro r hr
        rw [hZ, Finset.mem_erase] at hr
        obtain ⟨hrD, hrne⟩ := hYmem r ((hmemY₁ r).mp hr.2).1
        exact ⟨hrD, hr.1, hrne⟩
      have hZsub : Z ⊆ box (a + 1) p := by
        intro r hr
        obtain ⟨hrD, hrp, hrq⟩ := hZmem r hr
        have hrY₁ : r ∈ Y₁ := Finset.mem_of_mem_erase hr
        have hr2 : r.2 < p + 1 := ((hmemY₁ r).mp hrY₁).2
        have hbb := mem_box.mp (hsub hrD)
        rcases hclass r hrD with he | he | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd he hrp
        · exact absurd he hrq
        · exact mem_box.mpr ⟨h1, by omega, h2⟩
        · omega
        · omega
      refine ⟨Z, by omega, hZsub, (Finset.insert_erase hpY₁).symm, ?_⟩
      refine piece_isS hZsub (fun r hr => (hZmem r hr).1) hnc hdeg hint (by omega) (by omega)
        ?_ ?_ (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
      · intro v hv1 hv2 hf r hr
        rcases hclass r hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · refine hf r ?_
          have hrY : r ∈ Y := by
            rw [hY, Finset.mem_erase]
            refine ⟨?_, (hmem₁ r).mpr ⟨hr, by omega⟩⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          rw [hZ, Finset.mem_erase]
          refine ⟨?_, (hmemY₁ r).mpr ⟨hrY, by omega⟩⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        · have := mem_box.mp (hsub hr)
          constructor <;> omega
        · have := mem_box.mp (hsub hr)
          constructor <;> omega
      · intro r hr u v hu huv hv hc
        unfold Cross at hc
        rcases hclass r hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at hc
          omega
        · simp only at hc
          omega
        · have hrY : r ∈ Y := by
            rw [hY, Finset.mem_erase]
            refine ⟨?_, (hmem₁ r).mpr ⟨hr, by omega⟩⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          rw [hZ, Finset.mem_erase]
          refine ⟨?_, (hmemY₁ r).mpr ⟨hrY, by omega⟩⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        · omega
        · omega
      · intro v hv1 hv2 hf
        exact ⟨(a, p), hp, by simp only; omega, by simp only; omega⟩
    · -- the interval between the two arcs
      have hY₂sub : ∀ r ∈ Y₂, p + 1 ≤ r.1 ∧ r.2 < q := fun r hr => by
        have := mem_box.mp (g₂ hr)
        exact ⟨this.1, this.2.2⟩
      have hY₂mem : ∀ r ∈ Y₂, r ∈ D₁ ∪ D₂ := by
        intro r hr
        exact (hYmem r ((hmemY₂ r).mp hr).1).1
      refine piece_isS g₂ hY₂mem hnc hdeg hint (by omega) (by omega) ?_ ?_
        (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
      · intro v hv1 hv2 hf r hr
        rcases hclass r hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · have := mem_box.mp (hsub hr)
          constructor <;> omega
        · have hrY : r ∈ Y := by
            rw [hY, Finset.mem_erase]
            refine ⟨?_, (hmem₁ r).mpr ⟨hr, by omega⟩⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          exact hf r ((hmemY₂ r).mpr ⟨hrY, by omega⟩)
        · have := mem_box.mp (hsub hr)
          constructor <;> omega
      · intro r hr u v hu huv hv hc
        unfold Cross at hc
        rcases hclass r hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at hc
          omega
        · simp only at hc
          omega
        · omega
        · have hrY : r ∈ Y := by
            rw [hY, Finset.mem_erase]
            refine ⟨?_, (hmem₁ r).mpr ⟨hr, by omega⟩⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          exact (hmemY₂ r).mpr ⟨hrY, by omega⟩
        · omega
      · intro v hv1 hv2 hf
        exact ⟨(a, q), hq, by simp only; omega, by simp only; omega⟩
  · -- the right tail
    refine (rsatC_iff (by omega) D₂).mp ⟨h₂,
      isNoncrossing_mono hnc (fun r hr => hmemD' r hr), fun v => ?_, ?_, ?_, ?_⟩
    · -- degrees
      have hle : degree D₂ v ≤ degree (D₁ ∪ D₂) v :=
        degree_le_of_subset (fun r hr => hmemD' r hr) v
      by_cases hv : v + 1 = b
      · rw [capR, ite_eq_left hv]
        have := hdeg v
        rw [capE, ite_eq_left (_root_.Or.inr hv)] at this
        omega
      · rw [capR, ite_eq_right hv]
        by_cases hva : a < v ∧ v < b
        · have := hcapone v hva.1 (by omega)
          omega
        · have hz : degree D₂ v = 0 := by
            rw [degree_eq_zero_iff]
            intro r hr
            have := mem_box.mp (h₂ hr)
            push Not at hva
            constructor <;> omega
          omega
    · -- internal saturation
      refine fun u v hu hv huv fu fv => ?_
      have fu' : Free (D₁ ∪ D₂) u := by
        intro r hr
        rcases Finset.mem_union.mp hr with hr' | hr'
        · have := mem_box.mp (h₁ hr')
          constructor <;> omega
        · exact fu r hr'
      have fv' : Free (D₁ ∪ D₂) v := by
        intro r hr
        rcases Finset.mem_union.mp hr with hr' | hr'
        · have := mem_box.mp (h₁ hr')
          constructor <;> omega
        · exact fv r hr'
      rcases hint u v (by omega) (by omega) huv fu' fv' with ⟨r, hr, hc⟩ | ⟨cu, cv⟩
      · refine _root_.Or.inl ⟨r, ?_, hc⟩
        rcases Finset.mem_union.mp hr with hr' | hr'
        · have := mem_box.mp (h₁ hr')
          unfold Cross at hc
          omega
        · exact hr'
      · refine _root_.Or.inr ⟨fun hcc => ?_, fun hcc => ?_⟩
        · obtain ⟨r, hr, h3, h4⟩ := hcc
          exact cu ⟨r, hmemD' r hr, h3, h4⟩
        · obtain ⟨r, hr, h3, h4⟩ := hcc
          exact cv ⟨r, hmemD' r hr, h3, h4⟩
    · -- visible vertices
      intro u v hu hv huv
      have hvisu : Vis a b (D₁ ∪ D₂) u :=
        (vis_union_iff (by omega) (by omega) h₁ h₂ u).mpr (_root_.Or.inr hu)
      have hvisv : Vis a b (D₁ ∪ D₂) v :=
        (vis_union_iff (by omega) (by omega) h₁ h₂ v).mpr (_root_.Or.inr hv)
      exact hsat u v hvisu hvisv huv
    · -- the right terminal
      intro hd v hv
      have hdb : degree (D₁ ∪ D₂) (b - 1) ≤ 1 := by
        have hz : degree D₁ (b - 1) = 0 := by
          rw [degree_eq_zero_iff]
          intro r hr
          have := mem_box.mp (h₁ hr)
          constructor <;> omega
        have := degree_union h₁ h₂ (b - 1)
        omega
      refine hR hdb v ⟨by have := hv.1; omega, hv.2.1, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_union.mp hr with hr' | hr'
        · have := mem_box.mp (h₁ hr')
          have := hv.1
          constructor <;> omega
        · exact hv.2.2.1 r hr'
      · rintro ⟨r, hr, h3, h4, h5⟩
        rcases Finset.mem_union.mp hr with hr' | hr'
        · have := mem_box.mp (h₁ hr')
          have := hv.1
          omega
        · exact hv.2.2.2 ⟨r, hr', h3, h4, h5⟩

/-! ### Type `A₅` -/

/-- **The structures of type $A_5$ are saturated extended stacks.**

Source: derived here. -/
theorem famA5_esatC {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : FamA5 a b D) :
    ESatC a b D := by
  obtain ⟨Y, hab3, hY, hnotY, rfl, hcon⟩ := h
  obtain ⟨c, Y₁, R, h1c, hcb, g₁, gR, rfl, hBlk₁, hconR⟩ := hcon
  obtain ⟨d, Y₂, Y₃, hcd, hdb, g₂, g₃, rfl, hS₂, hBlk₃⟩ := hconR
  obtain ⟨hc3, hcmem, -⟩ := blk_bounds hBlk₁
  obtain ⟨hd3, hdmem, -⟩ := blk_bounds hBlk₃
  have hN₁ : IsN a c Y₁ := blk_isN hBlk₁
  have hN₃ : IsN d b Y₃ := blk_isN hBlk₃
  have hb₁ : ∀ r ∈ Y₁, a ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < c := fun r hr => mem_box.mp (g₁ hr)
  have hb₂ : ∀ r ∈ Y₂, c ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < d := fun r hr => mem_box.mp (g₂ hr)
  have hb₃ : ∀ r ∈ Y₃, d ≤ r.1 ∧ r.1 + 2 ≤ r.2 ∧ r.2 < b := fun r hr => mem_box.mp (g₃ hr)
  have hstrongR : Strong c b (Y₂ ∪ Y₃) :=
    strong_union_right g₂ g₃ (strong_of_isS hS₂) (strong_of_isN hN₃) (closed_of_isN hN₃)
  have hstrongY : Strong a b (Y₁ ∪ (Y₂ ∪ Y₃)) :=
    strong_union_left g₁ gR (strong_of_isN hN₁) hstrongR (closed_of_isN hN₁)
  have hncR : IsNoncrossing (Y₂ ∪ Y₃) := noCross_union g₂ g₃ hS₂.1.2.1 hN₃.1.2.1
  have hncY : IsNoncrossing (Y₁ ∪ (Y₂ ∪ Y₃)) := noCross_union g₁ gR hN₁.1.2.1 hncR
  have hsub : insert (a, b - 1) (Y₁ ∪ (Y₂ ∪ Y₃)) ⊆ box a b := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact mem_box.mpr ⟨le_rfl, by simp only; omega, by simp only; omega⟩
    · exact hY hr
  have hstrong : Strong a b (insert (a, b - 1) (Y₁ ∪ (Y₂ ∪ Y₃))) :=
    strong_insert_span (a' := a) (b' := b) hstrongY (fun v h3 h4 h5 => ⟨by omega, by omega⟩)
  have hdegR : ∀ v, degree (Y₂ ∪ Y₃) v = degree Y₂ v + degree Y₃ v := degree_union g₂ g₃
  have hdegY : ∀ v, degree (Y₁ ∪ (Y₂ ∪ Y₃)) v = degree Y₁ v + degree (Y₂ ∪ Y₃) v :=
    degree_union g₁ gR
  rw [esatC_iff_local (by omega)]
  refine ⟨hsub, (noCross_insert_span hY).mpr hncY, fun v => ?_, intSat_insert_span hstrong,
    fun u v hu hv huv => not_vis_insert_span (by omega) u hu, fun hd v hv => ?_,
    fun hd v hv => ?_, fun hd _ => ?_⟩
  · -- degrees
    have e1 : degree Y₁ v ≤ 1 := simple_iff_degree_le_one.mp hN₁.1.2.2.1 v
    have e2 : degree Y₂ v ≤ 1 := simple_iff_degree_le_one.mp hS₂.1.2.2.1 v
    have e3 : degree Y₃ v ≤ 1 := simple_iff_degree_le_one.mp hN₃.1.2.2.1 v
    have z12 : degree Y₁ v = 0 ∨ degree Y₂ v = 0 := by
      by_cases hvc : v < c
      · right
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₂ r hr
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₁ r hr
        constructor <;> omega
    have z13 : degree Y₁ v = 0 ∨ degree Y₃ v = 0 := by
      by_cases hvc : v < c
      · right
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₃ r hr
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₁ r hr
        constructor <;> omega
    have z23 : degree Y₂ v = 0 ∨ degree Y₃ v = 0 := by
      by_cases hvd : v < d
      · right
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₃ r hr
        constructor <;> omega
      · left
        rw [degree_eq_zero_iff]
        intro r hr
        have := hb₂ r hr
        constructor <;> omega
    rw [capE]
    by_cases hv : v = a ∨ v + 1 = b
    · rw [ite_eq_left hv]
      rcases hv with rfl | hv
      · rw [degree_insert_self hnotY (_root_.Or.inl rfl), hdegY, hdegR]
        simp only
        have z2 : degree Y₂ v = 0 := by
          rw [degree_eq_zero_iff]
          intro r hr
          have := hb₂ r hr
          constructor <;> omega
        have z3 : degree Y₃ v = 0 := by
          rw [degree_eq_zero_iff]
          intro r hr
          have := hb₃ r hr
          constructor <;> omega
        omega
      · have hv1 : v = b - 1 := by omega
        subst hv1
        rw [degree_insert_self hnotY (_root_.Or.inr rfl), hdegY, hdegR]
        simp only
        have z1 : degree Y₁ (b - 1) = 0 := by
          rw [degree_eq_zero_iff]
          intro r hr
          have := hb₁ r hr
          constructor <;> omega
        have z2 : degree Y₂ (b - 1) = 0 := by
          rw [degree_eq_zero_iff]
          intro r hr
          have := hb₂ r hr
          constructor <;> omega
        omega
    · rw [ite_eq_right hv, degree_insert_other (by simp only; omega), hdegY, hdegR]
      rcases z12 with h | h <;> rcases z13 with h' | h' <;> rcases z23 with h'' | h'' <;> omega
  · -- the left terminal has two arcs
    exfalso
    have h1 : 0 < degree Y₁ a :=
      degree_pos_of_mem (D := Y₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
    rw [degree_insert_self hnotY (_root_.Or.inl rfl), hdegY] at hd
    simp only at hd
    omega
  · -- the right terminal has two arcs
    exfalso
    have h1 : 0 < degree Y₃ (b - 1) :=
      degree_pos_of_mem (D := Y₃) (p := (d, b - 1)) hdmem (_root_.Or.inr rfl)
    rw [degree_insert_self hnotY (_root_.Or.inr rfl), hdegY, hdegR] at hd
    simp only at hd
    omega
  · -- the left terminal has two arcs
    exfalso
    have h1 : 0 < degree Y₁ a :=
      degree_pos_of_mem (D := Y₁) (p := (a, c - 1)) hcmem (_root_.Or.inl rfl)
    rw [degree_insert_self hnotY (_root_.Or.inl rfl), hdegY] at hd
    simp only at hd
    omega

/-- **A saturated extended stack with two arcs at each terminal and an arc joining them has
type $A_5$.**

Source: derived here. -/
theorem famA5_of {a b : ℕ} (hab : a + 6 ≤ b) {D : Finset (ℕ × ℕ)} (h : ESatC a b D)
    (hda : degree D a = 2) (hdb : degree D (b - 1) = 2) (hspan : (a, b - 1) ∈ D) :
    FamA5 a b D := by
  classical
  rw [esatC_iff_local (by omega)] at h
  obtain ⟨hsub, hnc, hdeg, hint, hsat, hL, hR, hB⟩ := h
  obtain ⟨p, q, hpq, hp, hq, hap, hqb, hu⟩ := arcs_left_two hsub hda
  obtain ⟨r, s, hrs, hr, hs, hra, hsb, hru⟩ := arcs_right_two hsub (by omega) hdb
  have hqe : q = b - 1 := by
    rcases hu (b - 1) hspan with he | he <;> omega
  subst hqe
  have hre : r = a := by
    rcases hru a hspan with he | he <;> omega
  rw [hre] at hr hrs hru
  have hcapone : ∀ v, a < v → v + 1 < b → degree D v ≤ 1 := by
    intro v h1 h2
    have := hdeg v
    rw [capE, ite_eq_right (by omega)] at this
    exact this
  have hps : p < s := by
    rcases Nat.lt_or_ge p s with h | h
    · exact h
    have hne : p ≠ s := by
      intro he
      refine arc_unique_at hp hs (by intro hc; simp only [Prod.mk.injEq] at hc; omega)
        (_root_.Or.inr rfl) (hcapone p (by omega) (by omega)) ?_
      exact _root_.Or.inl he.symm
    have hcr := hnc _ hp _ hs
    simp only at hcr
    omega
  -- classify the arcs
  have hclass : ∀ t ∈ D, t = (a, p) ∨ t = (a, b - 1) ∨ t = (s, b - 1) ∨
      (a + 1 ≤ t.1 ∧ t.2 < p) ∨ (p + 1 ≤ t.1 ∧ t.2 < s) ∨ (s + 1 ≤ t.1 ∧ t.2 < b - 1) := by
    intro t ht
    by_cases h1 : t = (a, p)
    · exact _root_.Or.inl h1
    by_cases h2 : t = (a, b - 1)
    · exact _root_.Or.inr (_root_.Or.inl h2)
    by_cases h3 : t = (s, b - 1)
    · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inl h3))
    have hb := mem_box.mp (hsub ht)
    have hta : a < t.1 := by
      rcases Nat.eq_or_lt_of_le hb.1 with he | he
      · rcases hu t.2 (by
          have hte : (a, t.2) = t := Prod.ext he rfl
          rw [hte]
          exact ht) with h | h
        · exact absurd (Prod.ext he.symm h) h1
        · exact absurd (Prod.ext he.symm h) h2
      · exact he
    have htb : t.2 < b - 1 := by
      rcases Nat.lt_or_ge t.2 (b - 1) with he | he
      · exact he
      · have ht2 : t.2 = b - 1 := by omega
        rcases hru t.1 (by
          have hte : (t.1, b - 1) = t := Prod.ext rfl ht2.symm
          rw [hte]
          exact ht) with h | h
        · exact absurd (Prod.ext h ht2) h2
        · exact absurd (Prod.ext h ht2) h3
    have hnep := arc_unique_at hp ht (fun he => h1 he.symm) (_root_.Or.inr rfl)
      (hcapone p (by omega) (by omega))
    have hnes := arc_unique_at hs ht (fun he => h3 he.symm) (_root_.Or.inl rfl)
      (hcapone s (by omega) (by omega))
    push Not at hnep hnes
    rcases Nat.lt_or_ge t.1 p with hc1 | hc1
    · have := hnc _ hp t ht
      simp only at this
      exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inl ⟨by omega, by omega⟩)))
    rcases Nat.lt_or_ge t.1 s with hc2 | hc2
    · have := hnc t ht _ hs
      simp only at this
      exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
        (_root_.Or.inl ⟨by omega, by omega⟩))))
    · exact _root_.Or.inr (_root_.Or.inr (_root_.Or.inr (_root_.Or.inr
        (_root_.Or.inr ⟨by omega, by omega⟩))))
  set D'' := D.erase (a, b - 1) with hD''
  have hmem'' : ∀ t ∈ D'', t ∈ D ∧ t ≠ (a, b - 1) := by
    intro t ht
    rw [hD'', Finset.mem_erase] at ht
    exact ⟨ht.2, ht.1⟩
  have hD''sub : D'' ⊆ box a b := fun t ht => hsub (hmem'' t ht).1
  refine ⟨D'', by omega, hD''sub, Finset.notMem_erase _ _, (Finset.insert_erase hspan).symm, ?_⟩
  -- split at the right end of the arc at the left terminal
  have hsep : ∀ t ∈ D'', t.2 < p + 1 ∨ p + 1 ≤ t.1 := by
    intro t ht
    obtain ⟨htD, htne⟩ := hmem'' t ht
    rcases hclass t htD with rfl | he | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      simp only
      omega
    · exact absurd he htne
    · right
      simp only
      omega
    · left
      omega
    · right
      omega
    · right
      omega
  obtain ⟨E₁, R, k₁, kR, hD''eq, hmemE₁, hmemR⟩ := split_at hD''sub hsep
  have hpE₁ : (a, p) ∈ E₁ := (hmemE₁ _).mpr ⟨by
    rw [hD'', Finset.mem_erase]
    exact ⟨by intro he; simp only [Prod.mk.injEq] at he; omega, hp⟩, by simp only; omega⟩
  have hmemE₁D : ∀ t ∈ E₁, t ∈ D := fun t ht => (hmem'' t ((hmemE₁ t).mp ht).1).1
  have hmemRD : ∀ t ∈ R, t ∈ D := fun t ht => (hmem'' t ((hmemR t).mp ht).1).1
  refine ⟨p + 1, E₁, R, by omega, by omega, k₁, kR, hD''eq, ?_, ?_⟩
  · -- the arc at the left terminal with its interior
    set Z := E₁.erase (a, p) with hZ
    have hZmem : ∀ t ∈ Z, t ∈ D ∧ t ≠ (a, p) ∧ t ≠ (a, b - 1) := by
      intro t ht
      rw [hZ, Finset.mem_erase] at ht
      exact ⟨hmemE₁D t ht.2, ht.1, (hmem'' t ((hmemE₁ t).mp ht.2).1).2⟩
    have hZsub : Z ⊆ box (a + 1) p := by
      intro t ht
      obtain ⟨htD, ht1, ht2⟩ := hZmem t ht
      have ht3 : t.2 < p + 1 := ((hmemE₁ t).mp (Finset.mem_of_mem_erase ht)).2
      have hbb := mem_box.mp (hsub htD)
      rcases hclass t htD with he | he | he | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd he ht1
      · exact absurd he ht2
      · rw [he] at ht3
        simp only at ht3
        omega
      · exact mem_box.mpr ⟨h1, by omega, h2⟩
      · omega
      · omega
    refine ⟨Z, by omega, hZsub, (Finset.insert_erase hpE₁).symm, ?_⟩
    refine piece_isS hZsub (fun t ht => (hZmem t ht).1) hnc hdeg hint (by omega) (by omega)
      ?_ ?_ (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
    · intro v hv1 hv2 hf t ht
      rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · constructor <;> (simp only; omega)
      · constructor <;> (simp only; omega)
      · constructor <;> (simp only; omega)
      · refine hf t ?_
        have htD'' : t ∈ D'' := by
          rw [hD'', Finset.mem_erase]
          refine ⟨?_, ht⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        rw [hZ, Finset.mem_erase]
        refine ⟨?_, (hmemE₁ t).mpr ⟨htD'', by omega⟩⟩
        intro he
        rw [he] at h1
        simp only at h1
        omega
      · have := mem_box.mp (hsub ht)
        constructor <;> omega
      · have := mem_box.mp (hsub ht)
        constructor <;> omega
    · intro t ht u v hu huv hv hc
      unfold Cross at hc
      rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at hc
        omega
      · simp only at hc
        omega
      · simp only at hc
        omega
      · have htD'' : t ∈ D'' := by
          rw [hD'', Finset.mem_erase]
          refine ⟨?_, ht⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        rw [hZ, Finset.mem_erase]
        refine ⟨?_, (hmemE₁ t).mpr ⟨htD'', by omega⟩⟩
        intro he
        rw [he] at h1
        simp only at h1
        omega
      · omega
      · omega
    · intro v hv1 hv2 hf
      exact ⟨(a, p), hp, by simp only; omega, by simp only; omega⟩
  · -- the middle interval and the arc at the right terminal
    have hsepR : ∀ t ∈ R, t.2 < s ∨ s ≤ t.1 := by
      intro t ht
      have htD := hmemRD t ht
      have htne : t ≠ (a, b - 1) := (hmem'' t ((hmemR t).mp ht).1).2
      have ht1 : p + 1 ≤ t.1 := ((hmemR t).mp ht).2
      rcases hclass t htD with rfl | he | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only at ht1
        omega
      · exact absurd he htne
      · right
        simp only
        omega
      · omega
      · left
        omega
      · right
        omega
    obtain ⟨E₂, E₃, k₂, k₃, hReq, hmemE₂, hmemE₃⟩ := split_at kR hsepR
    have hsD'' : (s, b - 1) ∈ D'' := by
      rw [hD'', Finset.mem_erase]
      refine ⟨?_, hs⟩
      intro he
      simp only [Prod.mk.injEq] at he
      omega
    have hsE₃ : (s, b - 1) ∈ E₃ :=
      (hmemE₃ _).mpr ⟨(hmemR _).mpr ⟨hsD'', by simp only; omega⟩, by simp only; omega⟩
    have hmemE₂D : ∀ t ∈ E₂, t ∈ D := fun t ht => hmemRD t ((hmemE₂ t).mp ht).1
    have hmemE₃D : ∀ t ∈ E₃, t ∈ D := fun t ht => hmemRD t ((hmemE₃ t).mp ht).1
    refine ⟨s, E₂, E₃, by omega, by omega, k₂, k₃, hReq, ?_, ?_⟩
    · -- the middle interval
      refine piece_isS k₂ hmemE₂D hnc hdeg hint (by omega) (by omega) ?_ ?_
        (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
      · intro v hv1 hv2 hf t ht
        rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · have := mem_box.mp (hsub ht)
          constructor <;> omega
        · refine hf t ((hmemE₂ t).mpr ⟨(hmemR t).mpr ⟨?_, by omega⟩, by omega⟩)
          rw [hD'', Finset.mem_erase]
          refine ⟨?_, ht⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        · have := mem_box.mp (hsub ht)
          constructor <;> omega
      · intro t ht u v hu huv hv hc
        unfold Cross at hc
        rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at hc
          omega
        · simp only at hc
          omega
        · simp only at hc
          omega
        · omega
        · refine (hmemE₂ t).mpr ⟨(hmemR t).mpr ⟨?_, by omega⟩, by omega⟩
          rw [hD'', Finset.mem_erase]
          refine ⟨?_, ht⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
        · omega
      · intro v hv1 hv2 hf
        exact ⟨(a, b - 1), hspan, by simp only; omega, by simp only; omega⟩
    · -- the arc at the right terminal with its interior
      set W := E₃.erase (s, b - 1) with hW
      have hWmem : ∀ t ∈ W, t ∈ D ∧ t ≠ (s, b - 1) ∧ t ≠ (a, b - 1) := by
        intro t ht
        rw [hW, Finset.mem_erase] at ht
        exact ⟨hmemE₃D t ht.2, ht.1, (hmem'' t ((hmemR t).mp ((hmemE₃ t).mp ht.2).1).1).2⟩
      have hWsub : W ⊆ box (s + 1) (b - 1) := by
        intro t ht
        obtain ⟨htD, ht1, ht2⟩ := hWmem t ht
        have ht3 : s ≤ t.1 := ((hmemE₃ t).mp (Finset.mem_of_mem_erase ht)).2
        have hbb := mem_box.mp (hsub htD)
        rcases hclass t htD with he | he | he | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [he] at ht3
          simp only at ht3
          omega
        · exact absurd he ht2
        · exact absurd he ht1
        · omega
        · omega
        · exact mem_box.mpr ⟨h1, by omega, h2⟩
      refine ⟨W, by omega, hWsub, (Finset.insert_erase hsE₃).symm, ?_⟩
      refine piece_isS hWsub (fun t ht => (hWmem t ht).1) hnc hdeg hint (by omega) (by omega)
        ?_ ?_ (fun v h1 h2 => by rw [capE, ite_eq_right (by omega)]) ?_
      · intro v hv1 hv2 hf t ht
        rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · constructor <;> (simp only; omega)
        · have := mem_box.mp (hsub ht)
          constructor <;> omega
        · have := mem_box.mp (hsub ht)
          constructor <;> omega
        · refine hf t ?_
          have htD'' : t ∈ D'' := by
            rw [hD'', Finset.mem_erase]
            refine ⟨?_, ht⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          rw [hW, Finset.mem_erase]
          refine ⟨?_, (hmemE₃ t).mpr ⟨(hmemR t).mpr ⟨htD'', by omega⟩, by omega⟩⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
      · intro t ht u v hu huv hv hc
        unfold Cross at hc
        rcases hclass t ht with rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at hc
          omega
        · simp only at hc
          omega
        · simp only at hc
          omega
        · omega
        · omega
        · have htD'' : t ∈ D'' := by
            rw [hD'', Finset.mem_erase]
            refine ⟨?_, ht⟩
            intro he
            rw [he] at h1
            simp only at h1
            omega
          rw [hW, Finset.mem_erase]
          refine ⟨?_, (hmemE₃ t).mpr ⟨(hmemR t).mpr ⟨htD'', by omega⟩, by omega⟩⟩
          intro he
          rw [he] at h1
          simp only at h1
          omega
      · intro v hv1 hv2 hf
        exact ⟨(s, b - 1), hs, by simp only; omega, by simp only; omega⟩

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
