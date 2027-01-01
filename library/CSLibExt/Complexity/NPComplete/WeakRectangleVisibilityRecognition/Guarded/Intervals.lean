/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwo.Spine
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

/-!
# Interval models of caterpillar forests

An interval model of a graph (`IntervalModel`) consists of intervals with natural endpoints, one
for each vertex, that are disjoint for vertices that are not adjacent, while the intervals of two
adjacent vertices share a segment that no third interval enters. A finite graph with a certificate
`SpineRanks` has such a model, in which every vertex of positive rank also has a segment of its own
(`exists_intervalModel`). In a finite caterpillar forest the ranks can be chosen positive on a set
of pairwise nonadjacent vertices outside which all degrees are at most two
(`exists_spineRanks_pos`).

For the model, place the vertices on a line so that an edge passes only over neighbours of rank
zero of its first end. The interval of a vertex starts at its own place and ends just behind the
place of its last neighbour, or just behind its own place if no neighbour comes later.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

variable {W : Type*} {H : SimpleGraph W} {r : W → ℕ}

/-- An interval representation with shared edge segments and private segments for `P`. -/
structure IntervalModel (H : SimpleGraph W) (P : W → Prop) (a b : W → ℕ) : Prop where
  /-- The intervals are nondegenerate. -/
  lt : ∀ v, a v < b v
  /-- The intervals of nonadjacent vertices are disjoint. -/
  apart : ∀ ⦃u v⦄, u ≠ v → ¬ H.Adj u v → b u < a v ∨ b v < a u
  /-- The intervals of adjacent vertices share a segment that no third interval enters. -/
  shared : ∀ ⦃u v⦄, H.Adj u v → ∃ s t, s < t ∧ a u ≤ s ∧ t ≤ b u ∧ a v ≤ s ∧ t ≤ b v ∧
    ∀ w, w ≠ u → w ≠ v → b w ≤ s ∨ t ≤ a w
  /-- The interval of a vertex with `P` contains a segment that no other interval enters. -/
  own : ∀ ⦃v⦄, P v → ∃ s t, s < t ∧ a v ≤ s ∧ t ≤ b v ∧ ∀ w, w ≠ v → b w ≤ s ∨ t ≤ a w

/-- Order a finite ranked forest so edges skip only rank-zero neighbours of their first end. -/
private theorem exists_places [Finite W] (h : SpineRanks H r) : ∃ p : W → ℕ,
    Function.Injective p ∧
    (∀ u v w, H.Adj u w → p u < p v → p v < p w → H.Adj u v ∧ r v = 0) ∧
    ∀ u v, H.Adj u v → p u < p v → 0 < r u ∧ (r v = 0 ∨ r u < r v) := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, r v ≤ M :=
    ⟨Finset.univ.sup r, fun v => Finset.le_sup (Finset.mem_univ v)⟩
  suffices key : ∀ S : Finset W, ∃ p : W → ℕ, (∀ u ∈ S, ∀ v ∈ S, p u = p v → u = v) ∧
      (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, H.Adj u w → p u < p v → p v < p w → H.Adj u v ∧ r v = 0) ∧
      ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → p u < p v → 0 < r u ∧ (r v = 0 ∨ r u < r v) by
    obtain ⟨p, h₀, h₁, h₂⟩ := key Finset.univ
    have hu := fun v : W => Finset.mem_univ v
    exact ⟨p, fun u v => h₀ u (hu u) v (hu v), fun u v w => h₁ u (hu u) v (hu v) w (hu w),
      fun u v => h₂ u (hu u) v (hu v)⟩
  intro S
  -- Insert the vertices of positive rank by increasing rank, then those of rank zero.
  induction S using Finset.induction_on_max_value fun v => if r v = 0 then M + 1 else r v with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x S hx hmax ih =>
    obtain ⟨p, h₀, h₁, h₂⟩ := ih
    have low (s : W) (hs : s ∈ S) (hsx : H.Adj s x) : 0 < r s ∧ (r x = 0 ∨ r s < r x) := by
      have h₃ := hmax s hs
      have h₄ := h.ne hsx
      have h₅ := hM x
      split_ifs at h₃ <;> omega
    have uniq (s : W) (hs : s ∈ S) (hsx : H.Adj s x) (t : W) (ht : t ∈ S) (htx : H.Adj t x) :
        s = t := by
      obtain ⟨hs₁, hs₂⟩ := low s hs hsx
      obtain ⟨ht₁, ht₂⟩ := low t ht htx
      by_cases h₃ : r x = 0
      · exact h.up hsx.symm htx.symm (by omega) (by omega)
      · exact h.down hsx.symm htx.symm hs₁ ht₁ (by omega) (by omega)
    -- The new vertex goes right behind its neighbour, or to the front if it has none.
    obtain ⟨c, hc₁, hc₂, hc₃⟩ : ∃ c, (∀ u ∈ S, H.Adj u x → p u < c) ∧
        (∀ u ∈ S, ∀ v ∈ S, H.Adj u x → p u < p v → c ≤ p v) ∧
        ∀ u ∈ S, ∀ w ∈ S, H.Adj u w → p u < c → c ≤ p w → H.Adj u x ∧ r x = 0 := by
      by_cases hex : ∃ s ∈ S, H.Adj s x
      · obtain ⟨s, hs, hsx⟩ := hex
        refine ⟨p s + 1, fun u hu hux => ?_, fun u hu v hv hux huv => ?_,
          fun u hu w hw huw h₃ h₄ => ?_⟩
        · rw [uniq u hu hux s hs hsx]
          omega
        · rw [uniq u hu hux s hs hsx] at huv
          omega
        · by_cases hus : u = s
          · rw [hus] at huw h₃ ⊢
            refine ⟨hsx, ?_⟩
            by_contra hrx
            have h₅ := hmax w hw
            have h₆ := hM x
            have h₇ := (h₂ s hs w hw huw (by omega)).2
            have h₈ := (low s hs hsx).2
            have h₉ : r w ≠ 0 := fun h₀ => by
              simp only [h₀, hrx, ite_true, ite_false] at h₅
              omega
            exact hx (h.up huw hsx (by omega) (by omega) ▸ hw)
          · have h₅ : p u ≠ p s := fun e => hus (h₀ u hu s hs e)
            have h₆ := (h₁ u hu s hs w hw huw (by omega) (by omega)).2
            have h₇ := (low s hs hsx).1
            omega
      · exact ⟨0, fun u hu hux => (hex ⟨u, hu, hux⟩).elim,
          fun u hu v hv hux => (hex ⟨u, hu, hux⟩).elim, fun u hu w hw huw h₃ => by omega⟩
    let q (v : W) : ℕ := if v = x then c else if p v < c then p v else p v + 1
    have qx : q x = c := by simp [q]
    have qS (v : W) (hv : v ∈ S) : (p v < c ∧ q v = p v) ∨ (c ≤ p v ∧ q v = p v + 1) := by
      have hvx : v ≠ x := fun e => hx (e ▸ hv)
      by_cases h₃ : p v < c
      · exact .inl ⟨h₃, by simp [q, hvx, h₃]⟩
      · exact .inr ⟨not_lt.mp h₃, by simp [q, hvx, h₃]⟩
    clear_value q
    refine ⟨q, fun u hu v hv huv => ?_, fun u hu v hv w hw huw h₃ h₄ => ?_,
      fun u hu v hv huv h₃ => ?_⟩
    · have hu' := qS u
      have hv' := qS v
      have hinj := h₀ u
      rw [Finset.mem_insert] at hu hv
      grind
    · have hu' := qS u
      have hv' := qS v
      have hw' := qS w
      have before := hc₁ w
      have after := hc₂ u
      have across := hc₃ u
      have old := h₁ u
      have hwu := huw.symm
      have hne := huw.ne
      rw [Finset.mem_insert] at hu hv hw
      grind
    · have hu' := qS u
      have hv' := qS v
      have hvu := huv.symm
      have hne := huv.ne
      rw [Finset.mem_insert] at hu hv
      grind

/-- For finite `H`, spine ranks give an interval model private on any positive-rank set `P`. -/
theorem exists_intervalModel [Finite W] (h : SpineRanks H r) {P : W → Prop}
    (hP : ∀ v, P v → 0 < r v) : ∃ a b : W → ℕ, IntervalModel H P a b := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨p, hinj, hover, hedge⟩ := exists_places h
  -- A vertex has at most one neighbour before it.
  have before (u v w : W) (huv : H.Adj u v) (hwv : H.Adj w v) (hu : p u < p v) (hw : p w < p v) :
      w = u := by
    obtain ⟨hu₁, hu₂⟩ := hedge u v huv hu
    obtain ⟨hw₁, hw₂⟩ := hedge w v hwv hw
    by_cases h₀ : r v = 0
    · exact h.up hwv.symm huv.symm (by omega) (by omega)
    · exact h.down hwv.symm huv.symm hw₁ hu₁ (by omega) (by omega)
  have hend (v : W) : ∃ m, 4 * p v + 3 ≤ m ∧ (∀ w, H.Adj v w → 4 * p w + 2 ≤ m) ∧
      (m = 4 * p v + 3 ∨ ∃ w, H.Adj v w ∧ m = 4 * p w + 2) := by
    by_cases hv : ∃ w, H.Adj v w ∧ p v < p w
    · obtain ⟨w₀, hw₀, hlt⟩ := hv
      obtain ⟨w, hw, hmax⟩ := (Finset.univ.filter (H.Adj v)).exists_max_image p
        ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
      have h₁ := hmax w₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩)
      refine ⟨4 * p w + 2, by omega, fun z hz => ?_, .inr ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩⟩
      have := hmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
      omega
    · refine ⟨4 * p v + 3, le_rfl, fun w hw => ?_, .inl rfl⟩
      have : ¬ p v < p w := fun hlt => hv ⟨w, hw, hlt⟩
      omega
  choose b hb₁ hb₂ hb₃ using hend
  -- An interval reaches a later place only if the vertex there is a neighbour.
  have far (w z : W) (hwz : p w < p z) : b w < 4 * p z ∨ H.Adj w z := by
    rcases hb₃ w with hw | ⟨y, hy, hw⟩
    · exact .inl (by omega)
    · rcases lt_trichotomy (p y) (p z) with hlt | heq | hgt
      · exact .inl (by omega)
      · exact .inr (hinj heq ▸ hy)
      · exact .inr (hover w z y hy hwz hgt).1
  have shared (u v : W) (huv : H.Adj u v) (hlt : p u < p v) (w : W) (hwu : w ≠ u) (hwv : w ≠ v) :
      b w ≤ 4 * p v ∨ 4 * p v + 2 ≤ 4 * p w := by
    rcases lt_or_gt_of_ne (hinj.ne hwv) with hw | hw
    · rcases far w v hw with h₁ | h₁
      · exact .inl h₁.le
      · exact (hwu (before u v w huv h₁ hlt hw)).elim
    · exact .inr (by omega)
  refine ⟨fun v => 4 * p v, b, fun v => by have := hb₁ v; omega, fun u v huv hadj => ?_,
    fun u v huv => ?_, fun v hv => ?_⟩
  · rcases lt_or_gt_of_ne (hinj.ne huv) with hlt | hlt
    · exact .inl ((far u v hlt).resolve_right hadj)
    · exact .inr ((far v u hlt).resolve_right fun h₁ => hadj h₁.symm)
  · rcases lt_or_gt_of_ne (hinj.ne huv.ne) with hlt | hlt
    · have h₁ := hb₂ u v huv
      have h₂ := hb₁ v
      exact ⟨4 * p v, 4 * p v + 2, by omega, by omega, by omega, by omega, by omega,
        fun w hwu hwv => shared u v huv hlt w hwu hwv⟩
    · have h₁ := hb₂ v u huv.symm
      have h₂ := hb₁ u
      exact ⟨4 * p u, 4 * p u + 2, by omega, by omega, by omega, by omega, by omega,
        fun w hwu hwv => shared v u huv.symm hlt w hwv hwu⟩
  · have h₁ := hb₁ v
    refine ⟨4 * p v + 2, 4 * p v + 3, by omega, by omega, by omega, fun w hwv => ?_⟩
    rcases lt_or_gt_of_ne (hinj.ne hwv) with hw | hw
    · refine .inl ?_
      rcases hb₃ w with h₂ | ⟨y, hy, h₂⟩
      · omega
      · by_contra hlt
        have h₃ := (hover w v y hy hw (by omega)).2
        have h₄ := hP v hv
        omega
    · exact .inr (by omega)

/-- Raise a zero rank in a finite forest when all its neighbours have degree at most two. -/
private theorem exists_raise [Finite W] (h : SpineRanks H r) {g : W} (hg : r g = 0)
    (hdeg : ∀ u x y, H.Adj g u → H.Adj u x → H.Adj u y → x ≠ g → y ≠ g → x = y) :
    ∃ r' : W → ℕ, SpineRanks H r' ∧ 0 < r' g ∧ ∀ v, 0 < r v → 0 < r' v := by
  classical
  have hn (u : W) (hu : H.Adj g u) : 0 < r u := by
    have := h.ne hu
    omega
  have uniq (u v : W) (hu : H.Adj g u) (hv : H.Adj g v) : u = v := by
    have h₁ := hn u hu
    have h₂ := hn v hv
    exact h.up hu hv (by omega) (by omega)
  by_cases hup : ∃ u x, H.Adj g u ∧ H.Adj u x ∧ r u < r x
  · -- The neighbour has a higher neighbour, so `g` can become the lower end of the spine.
    obtain ⟨u, x, hgu, hux, hlt⟩ := hup
    have hxg : x ≠ g := fun e => by
      rw [e] at hlt
      omega
    have hsnd (y z : W) (hgy : H.Adj g y) (hyz : H.Adj y z) (hzg : z ≠ g) : r y < r z := by
      rw [uniq y u hgy hgu] at hyz ⊢
      rwa [hdeg u z x hgu hyz hux hzg hxg]
    let s (v : W) : ℕ := if v = g then 1 else if r v = 0 then 0 else r v + 1
    refine ⟨s, ⟨fun y z hyz => ?_, fun y z w hyz hyw h₁ h₂ => ?_,
      fun y z w hyz hyw h₁ h₂ h₃ h₄ => ?_⟩, by simp [s], fun v hv => ?_⟩
    · have := h.ne hyz
      simp only [s]
      grind
    · have := @h.up y z w hyz hyw
      have := h.ne hyz
      have := h.ne hyw
      simp only [s] at h₁ h₂
      grind
    · have := @h.down y z w hyz hyw
      have := hyz.symm
      have := hyw.symm
      simp only [s] at h₁ h₂ h₃ h₄
      grind
    · simp only [s]
      grind
  · -- Otherwise `g` can become the upper end of the spine.
    have := Fintype.ofFinite W
    obtain ⟨M, hM⟩ : ∃ M, ∀ v, r v < M :=
      ⟨Finset.univ.sup r + 1, fun v => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))⟩
    let s (v : W) : ℕ := if v = g then M else r v
    have hMg := hM g
    refine ⟨s, ⟨fun y z hyz => ?_, fun y z w hyz hyw h₁ h₂ => ?_,
      fun y z w hyz hyw h₁ h₂ h₃ h₄ => ?_⟩, by simpa [s, hg] using hMg, fun v hv => ?_⟩
    · have := h.ne hyz
      have := hM y
      have := hM z
      simp only [s]
      grind
    · have := @h.up y z w hyz hyw
      have := hyz.symm
      have := hyw.symm
      simp only [s] at h₁ h₂
      grind
    · have := @h.down y z w hyz hyw
      have := hM y
      simp only [s] at h₁ h₂ h₃ h₄
      grind
    · simp only [s]
      grind

/-- In finite caterpillar forests, independent `P` can rank positive if degrees off `P` are ≤ 2. -/
theorem exists_spineRanks_pos [Finite W] (hH : IsCaterpillarForest H) {P : W → Prop}
    (hP : ∀ v w, P v → P w → ¬ H.Adj v w)
    (hdeg : ∀ u, ¬ P u → ∀ s : Finset W, (∀ w ∈ s, H.Adj u w) → s.card ≤ 2) :
    ∃ r : W → ℕ, SpineRanks H r ∧ ∀ v, P v → 0 < r v := by
  classical
  have := Fintype.ofFinite W
  suffices key : ∀ S : Finset W, (∀ v ∈ S, P v) → ∃ r : W → ℕ, SpineRanks H r ∧
      ∀ v ∈ S, 0 < r v by
    obtain ⟨r, hr, hpos⟩ := key (Finset.univ.filter P) fun v hv => (Finset.mem_filter.mp hv).2
    exact ⟨r, hr, fun v hv => hpos v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨r, hr, -⟩ := hH.exists_spineRanks
    exact ⟨r, hr, by simp⟩
  | insert g S _ ih =>
    intro hS
    obtain ⟨r, hr, hpos⟩ := ih fun v hv => hS v (Finset.mem_insert_of_mem hv)
    have hPg := hS g (Finset.mem_insert_self g S)
    rcases Nat.eq_zero_or_pos (r g) with hg | hg
    · obtain ⟨r', hr', hg', hle⟩ := exists_raise hr hg fun u x y hgu hux huy hxg hyg => by
        by_contra hxy
        have h₁ := hdeg u (fun hu => hP g u hPg hu hgu) {g, x, y} (by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro w (rfl | rfl | rfl)
          exacts [hgu.symm, hux, huy])
        rw [Finset.card_eq_three.mpr ⟨g, x, y, hxg.symm, hyg.symm, hxy, rfl⟩] at h₁
        omega
      refine ⟨r', hr', fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hv | hv
      · rwa [hv]
      · exact hle v (hpos v hv)
    · refine ⟨r, hr, fun v hv => ?_⟩
      rcases Finset.mem_insert.mp hv with hv | hv
      · rwa [hv]
      · exact hpos v hv

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
