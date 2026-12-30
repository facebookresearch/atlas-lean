/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadgets
import CSLibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.GridCheck
import Mathlib.Tactic.Linarith

/-!
# Lower bounds for the length of a network inside a gadget

`Gadget.localLength_le_netLength`: let a gadget be placed with a scale `σ ≥ 4`, and let `v` give a
value to each of its strips. A network of axis-parallel segments that, together with the free
segments of the gadget for `v`, joins all its `internalPairs` by shortest routes has length at least
`σ * localLength s v - 4`, where `Gadget.localLength` is a table.

DUMMY and the two TURN gadgets have one grey point, and are bounded by following the routes from it
to the first free segment. For the five gadgets with two grey points, the kernel checks the bound of
`GridCheck` for all values of the strips.
-/

/-!
## Lower bounds for the gadgets with one grey point

The lower bounds for DUMMY and the two TURN gadgets. The routes from the grey point to the two black
points reach the free segments of the gadget only after a length that depends on the values of its
strips. The parts of the network before these first contacts lie on different sides of the grey
point, so their lengths add up. The last lemmas list the five grey pairs of the other gadgets.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open Set
open ThreeColorabilityB0CPG (gridPoint)

-- Two routes from one point `g`, one to a point `z` down and to the left of `g` and one to a point
-- `z'` up and to the right of `g`, need network length at least the sum of the two `L₁` distances.
theorem l1Dist_add_l1Dist_le_netLength {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {g z z' : ℝ × ℝ}
    (h₁ : ShortestRoute (netUnion N) g z) (h₂ : ShortestRoute (netUnion N) g z')
    (hz : z.1 ≤ g.1 ∧ z.2 ≤ g.2) (hz' : g.1 ≤ z'.1 ∧ g.2 ≤ z'.2) :
    l1Dist g z + l1Dist g z' ≤ netLength N := by
  have hmain := sum_cells_le_netLength N
    [((z.1, g.1), uIcc g.2 z.2), ((g.1, z'.1), uIcc g.2 z'.2)]
    [((z.2, g.2), uIcc g.1 z.1), ((g.2, z'.2), uIcc g.1 z'.1)]
    (List.pairwise_pair.mpr (Or.inl (Set.disjoint_left.mpr fun (t : ℝ) ht₁ ht₂ =>
        lt_asymm (Set.mem_Ioo.mp ht₁).2 (Set.mem_Ioo.mp ht₂).1)))
    (List.pairwise_pair.mpr (Or.inl (Set.disjoint_left.mpr fun (t : ℝ) ht₁ ht₂ =>
        lt_asymm (Set.mem_Ioo.mp ht₁).2 (Set.mem_Ioo.mp ht₂).1)))
    (by
      intro c hc x hx hxv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h₁.stab_horizontal hN (by rwa [min_eq_right hz.1, max_eq_left hz.1]) hxv
      · exact h₂.stab_horizontal hN (by rwa [min_eq_left hz'.1, max_eq_right hz'.1]) hxv)
    (by
      intro c hc y hy hyh
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact h₁.stab_vertical hN (by rwa [min_eq_right hz.2, max_eq_left hz.2]) hyh
      · exact h₂.stab_vertical hN (by rwa [min_eq_left hz'.2, max_eq_right hz'.2]) hyh)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hmain
  unfold l1Dist
  rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hz.2),
    abs_of_nonpos (sub_nonpos.mpr hz'.1), abs_of_nonpos (sub_nonpos.mpr hz'.2)]
  linarith

/-! ### DUMMY -/

theorem mem_internalPairs_dummy_b₁ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ dummy σ x y, b₁ dummy σ x y) ∈ internalPairs dummy σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [dummy, b₁, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem mem_internalPairs_dummy_b₂ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ dummy σ x y, b₂ dummy σ x y) ∈ internalPairs dummy σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [dummy, b₂, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem localLength_dummy_le {σ : ℕ} (hσ : 4 ≤ σ) (x y : ℤ) (b : Bool)
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ internalPairs dummy σ x y,
      ShortestRoute (netUnion (N ++ freeSegments dummy σ x y [b])) (gridPoint pq.1)
        (gridPoint pq.2)) :
    (σ * localLength dummy [b] : ℝ) ≤ netLength N := by
  have hσ0 : 0 < σ := by omega
  have hσr : (4 : ℝ) ≤ σ := by exact_mod_cast hσ
  set F := freeSegments dummy σ x y [b] with hF
  have hU := isClosed_netUnion N
  have hV := isClosed_netUnion F
  have e : netUnion (N ++ F) = netUnion N ∪ netUnion F := netUnion_append N F
  have hgr : gridPoint (grey₁ dummy σ x y) = ((x : ℝ) + σ * 20, (y : ℝ) + σ * 20) := by
    simp [gridPoint, grey₁, dummy]
  have hb1r : gridPoint (b₁ dummy σ x y) = ((x : ℝ), (y : ℝ)) := rfl
  have hb2r : gridPoint (b₂ dummy σ x y) = ((x : ℝ) + σ * 50, (y : ℝ) + σ * 40) := by
    simp [gridPoint, b₂, dummy]
  have r₁ := hr _ (mem_internalPairs_dummy_b₁ hσ0 x y)
  have r₂ := hr _ (mem_internalPairs_dummy_b₂ hσ0 x y)
  dsimp only at r₁ r₂
  rw [e, hgr, hb1r] at r₁
  rw [e, hgr, hb2r] at r₂
  have hmemF : ∀ t, t ∈ F → ∀ z ∈ segment ℝ t.1 t.2, z ∈ netUnion F :=
    fun t ht z hz => segment_subset_netUnion ht hz
  have hb₁ : ((x : ℝ), (y : ℝ)) ∈ netUnion F :=
    hmemF (((x : ℝ), (y : ℝ)), ((x : ℝ) + σ * 50, (y : ℝ)))
      (by cases b <;> simp [hF, freeSegments, dummy, white₁, white₂, gridPoint])
      _ (left_mem_segment _ _ _)
  have hb₂ : ((x : ℝ) + σ * 50, (y : ℝ) + σ * 40) ∈ netUnion F :=
    hmemF (((x : ℝ), (y : ℝ) + σ * 40), ((x : ℝ) + σ * 50, (y : ℝ) + σ * 40))
      (by cases b <;> simp [hF, freeSegments, dummy, white₁, white₂, gridPoint])
      _ (right_mem_segment _ _ _)
  obtain ⟨z, hzF, hzR, hz⟩ := r₁.first_contact hU hV hb₁
  obtain ⟨z', hzF', hzR', hz'⟩ := r₂.first_contact hU hV hb₂
  have h20 : (0 : ℝ) ≤ σ * 20 := by positivity
  obtain ⟨hz1, hz2⟩ := hzR
  rw [uIcc_of_ge (by linarith), mem_Icc] at hz1 hz2
  obtain ⟨hz1', hz2'⟩ := hzR'
  rw [uIcc_of_le (by linarith), mem_Icc] at hz1' hz2'
  dsimp only at hz1 hz2 hz1' hz2'
  have hFm : ∀ w ∈ netUnion F, ∃ t ∈ F, w ∈ segment ℝ t.1 t.2 := fun w hw => by
    simpa [netUnion] using hw
  have hd₁ : (σ : ℝ) * 20 ≤ l1Dist ((x : ℝ) + σ * 20, (y : ℝ) + σ * 20) z := by
    obtain ⟨t, ht, hzt⟩ := hFm z hzF
    unfold l1Dist
    dsimp only
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    cases b <;>
    simp only [hF, freeSegments, dummy, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq,
      reduceCtorEq, ↓reduceIte, Nat.cast_ofNat, List.cons_append, List.nil_append, BEq.rfl,
      List.append_nil, gridPoint, white₁, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, white₂, List.zip_cons_cons,
      List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hzt <;>
    first
    | (rw [mem_segment_of_snd_eq] at hzt
       on_goal 2 => rfl
       obtain ⟨h₁, h₂⟩ := hzt
       rw [mem_uIcc] at h₂; rcases h₂ with h₂ | h₂ <;> linarith [h₂.1, h₂.2])
    | (rw [mem_segment_of_fst_eq] at hzt
       on_goal 2 => rfl
       obtain ⟨h₁, h₂⟩ := hzt
       rw [mem_uIcc] at h₂; rcases h₂ with h₂ | h₂ <;> linarith [h₂.1, h₂.2])
  have hd₂ : (σ : ℝ) * (if b then 10 else 20) ≤
      l1Dist ((x : ℝ) + σ * 20, (y : ℝ) + σ * 20) z' := by
    obtain ⟨t, ht, hzt⟩ := hFm z' hzF'
    unfold l1Dist
    dsimp only
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    cases b <;>
    simp only [hF, freeSegments, dummy, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq,
      reduceCtorEq, ↓reduceIte, Nat.cast_ofNat, List.cons_append, List.nil_append, BEq.rfl,
      List.append_nil, gridPoint, white₁, Int.cast_sub, Int.cast_add, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat, Int.cast_one, white₂, List.zip_cons_cons,
      List.zip_nil_right, List.flatMap_cons, List.flatMap_nil, List.mem_cons, List.not_mem_nil,
      or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only at hzt <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (rw [mem_segment_of_snd_eq] at hzt
       on_goal 2 => rfl
       obtain ⟨h₁, h₂⟩ := hzt
       rw [mem_uIcc] at h₂; rcases h₂ with h₂ | h₂ <;> linarith [h₂.1, h₂.2])
    | (rw [mem_segment_of_fst_eq] at hzt
       on_goal 2 => rfl
       obtain ⟨h₁, h₂⟩ := hzt
       rw [mem_uIcc] at h₂; rcases h₂ with h₂ | h₂ <;> linarith [h₂.1, h₂.2])
  have hsum := l1Dist_add_l1Dist_le_netLength hN hz hz' ⟨hz1.2, hz2.2⟩ ⟨hz1'.1, hz2'.1⟩
  have hl : localLength dummy [b] = if b then 30 else 40 := by cases b <;> decide
  rw [hl]
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hd₂ ⊢
    push_cast
    linarith
  · simp only [ite_true] at hd₂ ⊢
    push_cast
    linarith

/-! ### Gadgets with one grey point -/

-- Let `N` together with `F` contain shortest routes from a point `g` to a point `b₁` of `F` down
-- and to the left of `g` and to a point `b₂` of `F` up and to the right of `g`. If every point of
-- `F` in the rectangle of `g` and `bᵢ` is at distance at least `dᵢ` from `g`, then `N` has length
-- at least `d₁ + d₂`.
theorem two_routes_le_netLength {N F : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ s ∈ N, s.1.1 = s.2.1 ∨ s.1.2 = s.2.2) {g b₁ b₂ : ℝ × ℝ}
    (hb₁ : b₁ ∈ netUnion F) (hb₂ : b₂ ∈ netUnion F)
    (h₁ : b₁.1 ≤ g.1 ∧ b₁.2 ≤ g.2) (h₂ : g.1 ≤ b₂.1 ∧ g.2 ≤ b₂.2)
    (r₁ : ShortestRoute (netUnion (N ++ F)) g b₁) (r₂ : ShortestRoute (netUnion (N ++ F)) g b₂)
    {d₁ d₂ : ℝ}
    (hd₁ : ∀ z ∈ netUnion F, b₁.1 ≤ z.1 → z.1 ≤ g.1 → b₁.2 ≤ z.2 → z.2 ≤ g.2 →
      d₁ ≤ (g.1 - z.1) + (g.2 - z.2))
    (hd₂ : ∀ z ∈ netUnion F, g.1 ≤ z.1 → z.1 ≤ b₂.1 → g.2 ≤ z.2 → z.2 ≤ b₂.2 →
      d₂ ≤ (z.1 - g.1) + (z.2 - g.2)) :
    d₁ + d₂ ≤ netLength N := by
  rw [netUnion_append] at r₁ r₂
  obtain ⟨z, hzF, hzR, hz⟩ := r₁.first_contact (isClosed_netUnion N) (isClosed_netUnion F) hb₁
  obtain ⟨z', hzF', hzR', hz'⟩ :=
    r₂.first_contact (isClosed_netUnion N) (isClosed_netUnion F) hb₂
  obtain ⟨hz1, hz2⟩ := hzR
  rw [uIcc_of_ge h₁.1, mem_Icc] at hz1
  rw [uIcc_of_ge h₁.2, mem_Icc] at hz2
  obtain ⟨hz1', hz2'⟩ := hzR'
  rw [uIcc_of_le h₂.1, mem_Icc] at hz1'
  rw [uIcc_of_le h₂.2, mem_Icc] at hz2'
  have hsum := l1Dist_add_l1Dist_le_netLength hN hz hz' ⟨hz1.2, hz2.2⟩ ⟨hz1'.1, hz2'.1⟩
  have e₁ := hd₁ z hzF hz1.1 hz1.2 hz2.1 hz2.2
  have e₂ := hd₂ z' hzF' hz1'.1 hz1'.2 hz2'.1 hz2'.2
  unfold l1Dist at hsum
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith)] at hsum
  linarith

theorem mem_internalPairs_turnA_b₁ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ turnA σ x y, b₁ turnA σ x y) ∈ internalPairs turnA σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [turnA, b₁, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem mem_internalPairs_turnA_b₂ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ turnA σ x y, b₂ turnA σ x y) ∈ internalPairs turnA σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [turnA, b₂, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem mem_internalPairs_turnB_b₁ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ turnB σ x y, b₁ turnB σ x y) ∈ internalPairs turnB σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [turnB, b₁, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem mem_internalPairs_turnB_b₂ {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ turnB σ x y, b₂ turnB σ x y) ∈ internalPairs turnB σ x y := by
  unfold internalPairs
  rw [List.mem_filter, List.pair_mem_product]
  refine ⟨⟨by simp [points], by simp [points]⟩, ?_⟩
  simp only [turnB, b₂, grey₁, grey₂, white₁, white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem localLength_turnA_le {σ : ℕ} (hσ : 4 ≤ σ) (x y : ℤ) (b₁' b₂' : Bool)
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ internalPairs turnA σ x y,
      ShortestRoute (netUnion (N ++ freeSegments turnA σ x y [b₁', b₂'])) (gridPoint pq.1)
        (gridPoint pq.2)) :
    (σ * localLength turnA [b₁', b₂'] : ℝ) ≤ netLength N := by
  have hσ0 : 0 < σ := by omega
  have hσr : (4 : ℝ) ≤ σ := by exact_mod_cast hσ
  set F := freeSegments turnA σ x y [b₁', b₂'] with hF
  have hgr : gridPoint (grey₁ turnA σ x y) = ((x : ℝ) + σ * 20, (y : ℝ) + σ * 20) := by
    simp [gridPoint, grey₁, turnA]
  have hb1r : gridPoint (b₁ turnA σ x y) = ((x : ℝ), (y : ℝ)) := rfl
  have hb2r : gridPoint (b₂ turnA σ x y) = ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60) := by
    simp [gridPoint, b₂, turnA]
  have r₁ := hr _ (mem_internalPairs_turnA_b₁ hσ0 x y)
  have r₂ := hr _ (mem_internalPairs_turnA_b₂ hσ0 x y)
  dsimp only at r₁ r₂
  rw [hgr, hb1r] at r₁
  rw [hgr, hb2r] at r₂
  have hFm : ∀ w ∈ netUnion F, ∃ t ∈ F, w ∈ segment ℝ t.1 t.2 := fun w hw => by
    simpa [netUnion] using hw
  -- `b₁` is on the bottom side; `b₂` is the end of both strip paths.
  have hb₁ : ((x : ℝ), (y : ℝ)) ∈ netUnion F :=
    segment_subset_netUnion (s := (((x : ℝ), (y : ℝ)), ((x : ℝ) + σ * 60, (y : ℝ))))
      (by cases b₁' <;> cases b₂' <;> simp [hF, freeSegments, turnA, white₁, white₂, gridPoint])
      (left_mem_segment _ _ _)
  have hb₂ : ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60) ∈ netUnion F := by
    cases b₂'
    · exact segment_subset_netUnion
        (s := (((x : ℝ) + σ * 60, (y : ℝ)), ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60)))
        (by cases b₁' <;> simp [hF, freeSegments, turnA, white₁, white₂, gridPoint])
        (right_mem_segment _ _ _)
    · exact segment_subset_netUnion
        (s := (((x : ℝ) + σ * 60 - σ * 20, (y : ℝ) + σ * 60),
          ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60)))
        (by cases b₁' <;> simp [hF, freeSegments, turnA, white₁, white₂, gridPoint])
        (right_mem_segment _ _ _)
  have h20 : (0 : ℝ) ≤ σ * 20 := by positivity
  have key := two_routes_le_netLength (F := F) (d₁ := σ * 20)
    (d₂ := σ * (if b₁' = true ∧ b₂' = false then 40 else 20)) hN hb₁ hb₂
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩ r₁ r₂
    (fun z hz h₁ h₂ h₃ h₄ => by
      dsimp only at h₁ h₂ h₃ h₄ ⊢
      obtain ⟨t, ht, hzt⟩ := hFm z hz
      cases b₁' <;> cases b₂' <;>
      simp only [hF, freeSegments, turnA, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte, Nat.cast_ofNat,
        List.cons_append, List.nil_append, BEq.rfl, Bool.true_or, List.append_nil, Bool.or_true,
        gridPoint, white₁, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_one, white₂, List.zip_cons_cons, List.zip_nil_right,
        List.flatMap_cons,
        List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hzt <;>
      first
      | (rw [mem_segment_of_snd_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2])
      | (rw [mem_segment_of_fst_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2]))
    (fun z hz h₁ h₂ h₃ h₄ => by
      dsimp only at h₁ h₂ h₃ h₄ ⊢
      obtain ⟨t, ht, hzt⟩ := hFm z hz
      cases b₁' <;> cases b₂' <;>
      simp only [hF, freeSegments, turnA, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_true, beq_iff_eq, reduceCtorEq, or_self, ↓reduceIte, Nat.cast_ofNat,
        List.cons_append, List.nil_append, BEq.rfl, Bool.true_or, List.append_nil, Bool.or_true,
        gridPoint, white₁, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Int.cast_ofNat, Int.cast_one, white₂, List.zip_cons_cons, List.zip_nil_right,
        List.flatMap_cons,
        List.flatMap_nil, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hzt <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ite_true,
        ite_false] <;>
      first
      | (rw [mem_segment_of_snd_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2])
      | (rw [mem_segment_of_fst_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2]))
  have hl : localLength turnA [b₁', b₂'] =
      20 + if b₁' = true ∧ b₂' = false then 40 else 20 := by
    cases b₁' <;> cases b₂' <;> decide
  rw [hl]
  push_cast
  cases b₁' <;> cases b₂' <;> simp at key ⊢ <;> linarith

theorem localLength_turnB_le {σ : ℕ} (hσ : 4 ≤ σ) (x y : ℤ) (b₁' b₂' : Bool)
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ internalPairs turnB σ x y,
      ShortestRoute (netUnion (N ++ freeSegments turnB σ x y [b₁', b₂'])) (gridPoint pq.1)
        (gridPoint pq.2)) :
    (σ * localLength turnB [b₁', b₂'] : ℝ) ≤ netLength N := by
  have hσ0 : 0 < σ := by omega
  have hσr : (4 : ℝ) ≤ σ := by exact_mod_cast hσ
  set F := freeSegments turnB σ x y [b₁', b₂'] with hF
  have hgr : gridPoint (grey₁ turnB σ x y) = ((x : ℝ) + σ * 40, (y : ℝ) + σ * 40) := by
    simp [gridPoint, grey₁, turnB]
  have hb1r : gridPoint (b₁ turnB σ x y) = ((x : ℝ), (y : ℝ)) := rfl
  have hb2r : gridPoint (b₂ turnB σ x y) = ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60) := by
    simp [gridPoint, b₂, turnB]
  have r₁ := hr _ (mem_internalPairs_turnB_b₁ hσ0 x y)
  have r₂ := hr _ (mem_internalPairs_turnB_b₂ hσ0 x y)
  dsimp only at r₁ r₂
  rw [hgr, hb1r] at r₁
  rw [hgr, hb2r] at r₂
  have hFm : ∀ w ∈ netUnion F, ∃ t ∈ F, w ∈ segment ℝ t.1 t.2 := fun w hw => by
    simpa [netUnion] using hw
  -- `b₂` is on the top side; `b₁` is the start of both strip paths.
  have hb₂ : ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60) ∈ netUnion F :=
    segment_subset_netUnion
      (s := (((x : ℝ), (y : ℝ) + σ * 60), ((x : ℝ) + σ * 60, (y : ℝ) + σ * 60)))
      (by cases b₁' <;> cases b₂' <;> simp [hF, freeSegments, turnB, white₁, white₂, gridPoint])
      (right_mem_segment _ _ _)
  have hb₁ : ((x : ℝ), (y : ℝ)) ∈ netUnion F := by
    cases b₁'
    · exact segment_subset_netUnion
        (s := (((x : ℝ), (y : ℝ)), ((x : ℝ) + σ * 60, (y : ℝ))))
        (by cases b₂' <;> simp [hF, freeSegments, turnB, white₁, white₂, gridPoint])
        (left_mem_segment _ _ _)
    · exact segment_subset_netUnion
        (s := (((x : ℝ), (y : ℝ)), ((x : ℝ), (y : ℝ) + σ * 20)))
        (by cases b₂' <;> simp [hF, freeSegments, turnB, white₁, white₂, gridPoint])
        (left_mem_segment _ _ _)
  have h20 : (0 : ℝ) ≤ σ * 20 := by positivity
  have key := two_routes_le_netLength (F := F)
    (d₁ := σ * (if b₁' = false ∧ b₂' = true then 40 else 20)) (d₂ := σ * 20) hN hb₁ hb₂
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩
    ⟨by dsimp only; linarith, by dsimp only; linarith⟩ r₁ r₂
    (fun z hz h₁ h₂ h₃ h₄ => by
      dsimp only at h₁ h₂ h₃ h₄ ⊢
      obtain ⟨t, ht, hzt⟩ := hFm z hz
      cases b₁' <;> cases b₂' <;>
      simp only [hF, freeSegments, turnB, List.any_cons, BEq.rfl, List.any_nil, Bool.or_false,
        Bool.true_or, ↓reduceIte, Bool.or_true, List.append_nil, Bool.or_eq_true, beq_iff_eq,
        reduceCtorEq, or_self, Nat.cast_ofNat, List.nil_append, List.cons_append, gridPoint, white₁,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
        white₂, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hzt <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, ite_true,
        ite_false] <;>
      first
      | (rw [mem_segment_of_snd_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2])
      | (rw [mem_segment_of_fst_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2]))
    (fun z hz h₁ h₂ h₃ h₄ => by
      dsimp only at h₁ h₂ h₃ h₄ ⊢
      obtain ⟨t, ht, hzt⟩ := hFm z hz
      cases b₁' <;> cases b₂' <;>
      simp only [hF, freeSegments, turnB, List.any_cons, BEq.rfl, List.any_nil, Bool.or_false,
        Bool.true_or, ↓reduceIte, Bool.or_true, List.append_nil, Bool.or_eq_true, beq_iff_eq,
        reduceCtorEq, or_self, Nat.cast_ofNat, List.nil_append, List.cons_append, gridPoint, white₁,
        Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
        white₂, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons, List.flatMap_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only at hzt <;>
      first
      | (rw [mem_segment_of_snd_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2])
      | (rw [mem_segment_of_fst_eq] at hzt
         on_goal 2 => rfl
         obtain ⟨e₁, e₂⟩ := hzt
         rw [mem_uIcc] at e₂; rcases e₂ with e₂ | e₂ <;> linarith [e₂.1, e₂.2]))
  have hl : localLength turnB [b₁', b₂'] =
      (if b₁' = false ∧ b₂' = true then 40 else 20) + 20 := by
    cases b₁' <;> cases b₂' <;> decide
  rw [hl]
  push_cast
  cases b₁' <;> cases b₂' <;> simp at key ⊢ <;> linarith

/-! ### Gadgets with two grey points: the five grey routes -/

-- For a gadget with two grey points, the pairs of a grey and a black point and the pair of the two
-- grey points are internal pairs.
theorem mem_internalPairs_greys {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 0 < σ) (x y : ℤ) :
    (grey₁ s σ x y, b₁ s σ x y) ∈ internalPairs s σ x y ∧
    (grey₁ s σ x y, b₂ s σ x y) ∈ internalPairs s σ x y ∧
    (grey₂ s σ x y, b₁ s σ x y) ∈ internalPairs s σ x y ∧
    (grey₂ s σ x y, b₂ s σ x y) ∈ internalPairs s σ x y ∧
    (grey₁ s σ x y, grey₂ s σ x y) ∈ internalPairs s σ x y := by
  simp only [twoGrey, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold internalPairs
    rw [List.mem_filter, List.pair_mem_product]
    refine ⟨⟨by simp [points, negator, splitter, clause, adaptorA, adaptorB],
      by simp [points, negator, splitter, clause, adaptorA, adaptorB]⟩, ?_⟩
    simp only [negator, splitter, clause, adaptorA, adaptorB, b₁, b₂, grey₁, grey₂, white₁,
      white₂, ne_eq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega

theorem greyRoutes_of_internal {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 0 < σ) {x y : ℤ}
    {U : Set (ℝ × ℝ)}
    (hr : ∀ pq ∈ internalPairs s σ x y, ShortestRoute U (gridPoint pq.1) (gridPoint pq.2)) :
    ∀ pq ∈ [(grey₁ s σ x y, b₁ s σ x y), (grey₁ s σ x y, b₂ s σ x y),
        (grey₂ s σ x y, b₁ s σ x y), (grey₂ s σ x y, b₂ s σ x y), (grey₁ s σ x y, grey₂ s σ x y)],
      ShortestRoute U (gridPoint pq.1) (gridPoint pq.2) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := mem_internalPairs_greys hs hσ x y
  intro pq hpq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with rfl | rfl | rfl | rfl | rfl
  · exact hr _ h₁
  · exact hr _ h₂
  · exact hr _ h₃
  · exact hr _ h₄
  · exact hr _ h₅

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

/-!
## The grid data and finite checks of NEGATOR

The coarse grid of NEGATOR (box sides, grey coordinates and strip lines) has abscissae
`0, 20, 40, 60, 80` and ordinates `0, 20, 40, 60, 80`. For every assignment of the
strips, `data_*` records the case data and `check_*` the kernel-checked bound of the five grey
routes at the local length of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.NegatorCase

-- The grid abscissae.
def xs : List ℕ := [0, 20, 40, 60, 80]

-- The grid ordinates.
def ys : List ℕ := [0, 20, 40, 60, 80]

theorem data_00 : CaseData negator [false, false] xs ys 2 1 := by decide +kernel

theorem check_00 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ negator ++ stripSegs₀ negator [false, false]) 2 1
      (xs.length - 1) (ys.length - 1) 100 := by
  unfold GridCheck
  decide +kernel

theorem data_01 : CaseData negator [false, true] xs ys 2 1 := by decide +kernel

theorem check_01 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ negator ++ stripSegs₀ negator [false, true]) 2 1
      (xs.length - 1) (ys.length - 1) 100 := by
  unfold GridCheck
  decide +kernel

theorem data_10 : CaseData negator [true, false] xs ys 2 1 := by decide +kernel

theorem check_10 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ negator ++ stripSegs₀ negator [true, false]) 2 1
      (xs.length - 1) (ys.length - 1) 100 := by
  unfold GridCheck
  decide +kernel

theorem data_11 : CaseData negator [true, true] xs ys 2 1 := by decide +kernel

theorem check_11 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ negator ++ stripSegs₀ negator [true, true]) 2 1
      (xs.length - 1) (ys.length - 1) 120 := by
  unfold GridCheck
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.NegatorCase

/-!
## The grid data and finite checks of SPLITTER

The coarse grid of SPLITTER (box sides, grey coordinates and strip lines) has abscissae
`0, 20, 32, 35, 42, 62` and ordinates `0, 20, 30, 70, 77`. For every assignment of the
strips, `data_*` records the case data and `check_*` the kernel-checked bound of the five grey
routes at the local length of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.SplitterCase

-- The grid abscissae.
def xs : List ℕ := [0, 20, 32, 35, 42, 62]

-- The grid ordinates.
def ys : List ℕ := [0, 20, 30, 70, 77]

theorem data_000 : CaseData splitter [false, false, false] xs ys 2 2 := by decide +kernel

theorem check_000 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [false, false, false]) 2 2
      (xs.length - 1) (ys.length - 1) 77 := by
  unfold GridCheck
  decide +kernel

theorem data_001 : CaseData splitter [false, false, true] xs ys 2 2 := by decide +kernel

theorem check_001 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [false, false, true]) 2 2
      (xs.length - 1) (ys.length - 1) 72 := by
  unfold GridCheck
  decide +kernel

theorem data_010 : CaseData splitter [false, true, false] xs ys 2 2 := by decide +kernel

theorem check_010 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [false, true, false]) 2 2
      (xs.length - 1) (ys.length - 1) 69 := by
  unfold GridCheck
  decide +kernel

theorem data_011 : CaseData splitter [false, true, true] xs ys 2 2 := by decide +kernel

theorem check_011 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [false, true, true]) 2 2
      (xs.length - 1) (ys.length - 1) 67 := by
  unfold GridCheck
  decide +kernel

theorem data_100 : CaseData splitter [true, false, false] xs ys 2 2 := by decide +kernel

theorem check_100 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [true, false, false]) 2 2
      (xs.length - 1) (ys.length - 1) 107 := by
  unfold GridCheck
  decide +kernel

theorem data_101 : CaseData splitter [true, false, true] xs ys 2 2 := by decide +kernel

theorem check_101 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [true, false, true]) 2 2
      (xs.length - 1) (ys.length - 1) 87 := by
  unfold GridCheck
  decide +kernel

theorem data_110 : CaseData splitter [true, true, false] xs ys 2 2 := by decide +kernel

theorem check_110 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [true, true, false]) 2 2
      (xs.length - 1) (ys.length - 1) 87 := by
  unfold GridCheck
  decide +kernel

theorem data_111 : CaseData splitter [true, true, true] xs ys 2 2 := by decide +kernel

theorem check_111 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ splitter ++ stripSegs₀ splitter [true, true, true]) 2 2
      (xs.length - 1) (ys.length - 1) 67 := by
  unfold GridCheck
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.SplitterCase

/-!
## The grid data and finite checks of CLAUSE

The coarse grid of CLAUSE (box sides, grey coordinates and strip lines) has abscissae
`0, 20, 30, 50, 60, 70` and ordinates `0, 10, 30, 40, 50`. For every assignment of the
strips, `data_*` records the case data and `check_*` the kernel-checked bound of the five grey
routes at the local length of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.ClauseCase

-- The grid abscissae.
def xs : List ℕ := [0, 20, 30, 50, 60, 70]

-- The grid ordinates.
def ys : List ℕ := [0, 10, 30, 40, 50]

theorem data_000 : CaseData clause [false, false, false] xs ys 2 1 := by decide +kernel

theorem check_000 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [false, false, false]) 2 1
      (xs.length - 1) (ys.length - 1) 70 := by
  unfold GridCheck
  decide +kernel

theorem data_001 : CaseData clause [false, false, true] xs ys 2 1 := by decide +kernel

theorem check_001 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [false, false, true]) 2 1
      (xs.length - 1) (ys.length - 1) 80 := by
  unfold GridCheck
  decide +kernel

theorem data_010 : CaseData clause [false, true, false] xs ys 2 1 := by decide +kernel

theorem check_010 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [false, true, false]) 2 1
      (xs.length - 1) (ys.length - 1) 70 := by
  unfold GridCheck
  decide +kernel

theorem data_011 : CaseData clause [false, true, true] xs ys 2 1 := by decide +kernel

theorem check_011 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [false, true, true]) 2 1
      (xs.length - 1) (ys.length - 1) 70 := by
  unfold GridCheck
  decide +kernel

theorem data_100 : CaseData clause [true, false, false] xs ys 2 1 := by decide +kernel

theorem check_100 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [true, false, false]) 2 1
      (xs.length - 1) (ys.length - 1) 80 := by
  unfold GridCheck
  decide +kernel

theorem data_101 : CaseData clause [true, false, true] xs ys 2 1 := by decide +kernel

theorem check_101 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [true, false, true]) 2 1
      (xs.length - 1) (ys.length - 1) 90 := by
  unfold GridCheck
  decide +kernel

theorem data_110 : CaseData clause [true, true, false] xs ys 2 1 := by decide +kernel

theorem check_110 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [true, true, false]) 2 1
      (xs.length - 1) (ys.length - 1) 70 := by
  unfold GridCheck
  decide +kernel

theorem data_111 : CaseData clause [true, true, true] xs ys 2 1 := by decide +kernel

theorem check_111 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ clause ++ stripSegs₀ clause [true, true, true]) 2 1
      (xs.length - 1) (ys.length - 1) 80 := by
  unfold GridCheck
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.ClauseCase

/-!
## The grid data and finite checks of the first ADAPTOR

The coarse grid of the first ADAPTOR (box sides, grey coordinates and strip lines) has abscissae
`0, 10, 20, 25, 32, 52` and ordinates `0, 18, 38, 43`. For every assignment of the
strips, `data_*` records the case data and `check_*` the kernel-checked bound of the five grey
routes at the local length of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.AdaptorACase

-- The grid abscissae.
def xs : List ℕ := [0, 10, 20, 25, 32, 52]

-- The grid ordinates.
def ys : List ℕ := [0, 18, 38, 43]

theorem data_00 : CaseData adaptorA [false, false] xs ys 2 1 := by decide +kernel

theorem check_00 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorA ++ stripSegs₀ adaptorA [false, false]) 2 1
      (xs.length - 1) (ys.length - 1) 55 := by
  unfold GridCheck
  decide +kernel

theorem data_01 : CaseData adaptorA [false, true] xs ys 2 1 := by decide +kernel

theorem check_01 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorA ++ stripSegs₀ adaptorA [false, true]) 2 1
      (xs.length - 1) (ys.length - 1) 68 := by
  unfold GridCheck
  decide +kernel

theorem data_10 : CaseData adaptorA [true, false] xs ys 2 1 := by decide +kernel

theorem check_10 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorA ++ stripSegs₀ adaptorA [true, false]) 2 1
      (xs.length - 1) (ys.length - 1) 47 := by
  unfold GridCheck
  decide +kernel

theorem data_11 : CaseData adaptorA [true, true] xs ys 2 1 := by decide +kernel

theorem check_11 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorA ++ stripSegs₀ adaptorA [true, true]) 2 1
      (xs.length - 1) (ys.length - 1) 55 := by
  unfold GridCheck
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.AdaptorACase

/-!
## The grid data and finite checks of the second ADAPTOR

The coarse grid of the second ADAPTOR (box sides, grey coordinates and strip lines) has abscissae
`0, 18, 38, 43` and ordinates `0, 10, 20, 25, 32, 52`. For every assignment of the
strips, `data_*` records the case data and `check_*` the kernel-checked bound of the five grey
routes at the local length of the assignment.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.AdaptorBCase

-- The grid abscissae.
def xs : List ℕ := [0, 18, 38, 43]

-- The grid ordinates.
def ys : List ℕ := [0, 10, 20, 25, 32, 52]

theorem data_00 : CaseData adaptorB [false, false] xs ys 1 2 := by decide +kernel

theorem check_00 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorB ++ stripSegs₀ adaptorB [false, false]) 1 2
      (xs.length - 1) (ys.length - 1) 55 := by
  unfold GridCheck
  decide +kernel

theorem data_01 : CaseData adaptorB [false, true] xs ys 1 2 := by decide +kernel

theorem check_01 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorB ++ stripSegs₀ adaptorB [false, true]) 1 2
      (xs.length - 1) (ys.length - 1) 47 := by
  unfold GridCheck
  decide +kernel

theorem data_10 : CaseData adaptorB [true, false] xs ys 1 2 := by decide +kernel

theorem check_10 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorB ++ stripSegs₀ adaptorB [true, false]) 1 2
      (xs.length - 1) (ys.length - 1) 68 := by
  unfold GridCheck
  decide +kernel

theorem data_11 : CaseData adaptorB [true, true] xs ys 1 2 := by decide +kernel

theorem check_11 :
    GridCheck (extend xs) (extend ys)
      (sideSegs₀ adaptorB ++ stripSegs₀ adaptorB [true, true]) 1 2
      (xs.length - 1) (ys.length - 1) 55 := by
  unfold GridCheck
  decide +kernel

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget.AdaptorBCase

/-!
## The local lower bounds of all gadgets

`localLength_le_netLength`: for every gadget placed with scale `σ ≥ 4` and every assignment of its
strips, a network of axis-parallel segments which, together with the free segments, joins every
internal pair of the gadget by a shortest route has length at least `σ * localLength s v - 4`.
DUMMY and both TURN gadgets are bounded directly, the gadgets with two grey points by the finite
checks above.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget

open ThreeColorabilityB0CPG (gridPoint)

theorem greyPairs_routes {s : Shape} {σ : ℕ} {x y : ℤ} {U : Set (ℝ × ℝ)}
    (hr : ∀ pq ∈ [(grey₁ s σ x y, b₁ s σ x y), (grey₁ s σ x y, b₂ s σ x y),
        (grey₂ s σ x y, b₁ s σ x y), (grey₂ s σ x y, b₂ s σ x y), (grey₁ s σ x y, grey₂ s σ x y)],
      ShortestRoute U (gridPoint pq.1) (gridPoint pq.2)) :
    ∀ pq ∈ greyPairs s σ x y, ShortestRoute U pq.1 pq.2 := by
  intro pq hpq
  simp only [greyPairs, List.mem_cons, List.not_mem_nil, or_false] at hpq
  rcases hpq with rfl | rfl | rfl | rfl | rfl
  · exact hr (grey₁ s σ x y, b₁ s σ x y) (by simp)
  · exact hr (grey₁ s σ x y, b₂ s σ x y) (by simp)
  · exact hr (grey₂ s σ x y, b₁ s σ x y) (by simp)
  · exact hr (grey₂ s σ x y, b₂ s σ x y) (by simp)
  · exact hr (grey₁ s σ x y, grey₂ s σ x y) (by simp)

theorem le_of_check {s : Shape} {v : List Bool} {ℓ : ℕ} (hl : localLength s v = ℓ) {σ : ℕ}
    {N : List ((ℝ × ℝ) × (ℝ × ℝ))} (h : (σ : ℝ) * ℓ ≤ netLength N) :
    (σ * localLength s v : ℝ) - 4 ≤ netLength N := by
  rw [hl]
  linarith

-- The bound for a gadget with two grey points, placed with scale `σ ≥ 4`, from its five grey pairs
-- alone: every network of axis-parallel segments which, together with the free segments for `v`,
-- joins the grey points to the black points and to each other by shortest routes has length at
-- least `σ * localLength s v - 4`.
theorem localLength_twoGrey_le {s : Shape} (hs : s ∈ twoGrey) {σ : ℕ} (hσ : 4 ≤ σ) (x y : ℤ)
    {v : List Bool} (hv : v.length = s.strips.length) {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ [(grey₁ s σ x y, b₁ s σ x y), (grey₁ s σ x y, b₂ s σ x y),
        (grey₂ s σ x y, b₁ s σ x y), (grey₂ s σ x y, b₂ s σ x y), (grey₁ s σ x y, grey₂ s σ x y)],
      ShortestRoute (netUnion (N ++ freeSegments s σ x y v)) (gridPoint pq.1) (gridPoint pq.2)) :
    (σ * localLength s v : ℝ) - 4 ≤ netLength N := by
  have hσ1 : 1 ≤ σ := by omega
  have hr' := greyPairs_routes hr
  simp only [twoGrey, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · -- negator
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [negator] at hv
    cases a <;> cases b
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y NegatorCase.data_00
          NegatorCase.check_00 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y NegatorCase.data_01
          NegatorCase.check_01 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y NegatorCase.data_10
          NegatorCase.check_10 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y NegatorCase.data_11
          NegatorCase.check_11 hN hr')
  · -- splitter
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [splitter] at hv
    cases a <;> cases b <;> cases c
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_000
          SplitterCase.check_000 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_001
          SplitterCase.check_001 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_010
          SplitterCase.check_010 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_011
          SplitterCase.check_011 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_100
          SplitterCase.check_100 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_101
          SplitterCase.check_101 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_110
          SplitterCase.check_110 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y SplitterCase.data_111
          SplitterCase.check_111 hN hr')
  · -- clause
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, v⟩⟩⟩⟩ <;> simp [clause] at hv
    cases a <;> cases b <;> cases c
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_000
          ClauseCase.check_000 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_001
          ClauseCase.check_001 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_010
          ClauseCase.check_010 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_011
          ClauseCase.check_011 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_100
          ClauseCase.check_100 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_101
          ClauseCase.check_101 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_110
          ClauseCase.check_110 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y ClauseCase.data_111
          ClauseCase.check_111 hN hr')
  · -- adaptorA
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorA] at hv
    cases a <;> cases b
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorACase.data_00
          AdaptorACase.check_00 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorACase.data_01
          AdaptorACase.check_01 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorACase.data_10
          AdaptorACase.check_10 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorACase.data_11
          AdaptorACase.check_11 hN hr')
  · -- adaptorB
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [adaptorB] at hv
    cases a <;> cases b
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorBCase.data_00
          AdaptorBCase.check_00 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorBCase.data_01
          AdaptorBCase.check_01 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorBCase.data_10
          AdaptorBCase.check_10 hN hr')
    · exact le_of_check (by decide)
        (twoGrey_le_of_gridCheck (by simp [twoGrey]) hσ1 x y AdaptorBCase.data_11
          AdaptorBCase.check_11 hN hr')

/-! ### All gadgets -/

/-- **The local lower bound of a gadget.** For one of the eight gadgets placed with a scale `σ ≥ 4`
and a list `v` with a value for each of its strips, every network of axis-parallel segments that
together with the free segments for `v` (`freeSegments`) joins every pair of `internalPairs` by a
shortest route has length at least `σ * localLength s v - 4`. -/
public theorem localLength_le_netLength {s : Shape} (hs : s ∈ shapes) {σ : ℕ} (hσ : 4 ≤ σ)
    (x y : ℤ) {v : List Bool} (hv : v.length = s.strips.length) {N : List ((ℝ × ℝ) × (ℝ × ℝ))}
    (hN : ∀ t ∈ N, t.1.1 = t.2.1 ∨ t.1.2 = t.2.2)
    (hr : ∀ pq ∈ internalPairs s σ x y,
      ShortestRoute (netUnion (N ++ freeSegments s σ x y v)) (gridPoint pq.1) (gridPoint pq.2)) :
    (σ * localLength s v : ℝ) - 4 ≤ netLength N := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localLength_twoGrey_le (by simp [twoGrey]) hσ x y hv hN
      (greyRoutes_of_internal (by simp [twoGrey]) (by omega) hr)
  · exact localLength_twoGrey_le (by simp [twoGrey]) hσ x y hv hN
      (greyRoutes_of_internal (by simp [twoGrey]) (by omega) hr)
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnA] at hv
    linarith [localLength_turnA_le hσ x y a b hN hr]
  · rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, v⟩⟩⟩ <;> simp [turnB] at hv
    linarith [localLength_turnB_le hσ x y a b hN hr]
  · exact localLength_twoGrey_le (by simp [twoGrey]) hσ x y hv hN
      (greyRoutes_of_internal (by simp [twoGrey]) (by omega) hr)
  · exact localLength_twoGrey_le (by simp [twoGrey]) hσ x y hv hN
      (greyRoutes_of_internal (by simp [twoGrey]) (by omega) hr)
  · exact localLength_twoGrey_le (by simp [twoGrey]) hσ x y hv hN
      (greyRoutes_of_internal (by simp [twoGrey]) (by omega) hr)
  · rcases v with _ | ⟨a, _ | ⟨b, v⟩⟩ <;> simp [dummy] at hv
    linarith [localLength_dummy_le hσ x y a hN hr]

end MetaMathlibExt.Complexity.NPComplete.MinimumManhattanNetwork.Internal.Gadget
