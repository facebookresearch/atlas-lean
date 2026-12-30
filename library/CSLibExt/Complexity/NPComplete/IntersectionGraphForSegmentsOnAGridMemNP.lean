/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP

This module proves `intersectionGraphForSegmentsOnAGrid_mem_NP`: INTERSECTION GRAPH FOR SEGMENTS
ON A GRID belongs to NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid

private abbrev Inst := IntersectionGraphForSegmentsOnAGridInstance

/-! ### Segments as boxes -/

-- The grid points of the box spanned by the two endpoints of a segment.
private def gridPoints (σ : GridSegment) : Finset (ℕ × ℕ) :=
  Finset.Icc σ.1.1 σ.2.1 ×ˢ Finset.Icc σ.1.2 σ.2.2

-- The boxes spanned by the endpoints of two segments overlap.
private def Overlap (σ τ : GridSegment) : Prop :=
  σ.1.1 ≤ τ.2.1 ∧ τ.1.1 ≤ σ.2.1 ∧ σ.1.2 ≤ τ.2.2 ∧ τ.1.2 ≤ σ.2.2

-- The endpoints are ordered coordinatewise, and the segment is vertical or horizontal.
private def Straight (σ : GridSegment) : Prop :=
  σ.1.1 ≤ σ.2.1 ∧ σ.1.2 ≤ σ.2.2 ∧ (σ.1.1 = σ.2.1 ∨ σ.1.2 = σ.2.2)

private theorem straight_of_onGrid {M N : ℕ} {σ : GridSegment} (h : OnGrid M N σ) :
    Straight σ :=
  ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

-- A straight segment is the real box spanned by its endpoints: `SimpleGraph.Segment` is
-- Mathlib's closed segment, and a vertical or horizontal one is an interval on its line.
private theorem segPoints_eq {σ : GridSegment} (h : Straight σ) :
    segPoints σ =
      {p | (σ.1.1 : ℝ) ≤ p.1 ∧ p.1 ≤ (σ.2.1 : ℝ) ∧ (σ.1.2 : ℝ) ≤ p.2 ∧ p.2 ≤ (σ.2.2 : ℝ)} := by
  obtain ⟨⟨x, y⟩, z, w⟩ := σ
  obtain ⟨hxz, hyw, hax⟩ := h
  dsimp only at hxz hyw hax
  have hseg : segPoints ((x, y), z, w) = segment ℝ ((x : ℝ), (y : ℝ)) ((z : ℝ), (w : ℝ)) := by
    ext ⟨a, b⟩
    simp only [segPoints, SimpleGraph.Segment, segment_eq_image', Set.mem_ofPred_eq,
      Set.mem_image, Set.mem_Icc, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    constructor
    · rintro ⟨t, h₀, h₁, ha, hb⟩
      exact ⟨t, ⟨h₀, h₁⟩, ha.symm, hb.symm⟩
    · rintro ⟨t, ⟨h₀, h₁⟩, ha, hb⟩
      exact ⟨t, h₀, h₁, ha.symm, hb.symm⟩
  rw [hseg]
  rcases hax with rfl | rfl
  · rw [← Prod.image_mk_segment_right, segment_eq_Icc (by exact_mod_cast hyw)]
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Icc, Prod.mk.injEq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, h₁, h₂⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨b, ⟨h₃, h₄⟩, le_antisymm h₁ h₂, rfl⟩
  · rw [← Prod.image_mk_segment_left, segment_eq_Icc (by exact_mod_cast hxz)]
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Icc, Prod.mk.injEq, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, ⟨h₁, h₂⟩, rfl, rfl⟩
      exact ⟨h₁, h₂, le_rfl, le_rfl⟩
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      exact ⟨a, ⟨h₁, h₂⟩, rfl, le_antisymm h₃ h₄⟩

-- Two straight segments meet exactly when their boxes overlap; a common point is the corner
-- with the larger lower coordinates.
private theorem meet_iff {σ τ : GridSegment} (hσ : Straight σ) (hτ : Straight τ) :
    (segPoints σ ∩ segPoints τ).Nonempty ↔ Overlap σ τ := by
  rw [segPoints_eq hσ, segPoints_eq hτ]
  constructor
  · rintro ⟨p, ⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈⟩
    exact ⟨by exact_mod_cast h₁.trans h₆, by exact_mod_cast h₅.trans h₂,
      by exact_mod_cast h₃.trans h₈, by exact_mod_cast h₇.trans h₄⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨(((max σ.1.1 τ.1.1 : ℕ) : ℝ), ((max σ.1.2 τ.1.2 : ℕ) : ℝ)),
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [Nat.cast_le]
    · exact le_max_left _ _
    · exact max_le hσ.1 h₂
    · exact le_max_left _ _
    · exact max_le hσ.2.1 h₄
    · exact le_max_right _ _
    · exact max_le h₁ hτ.1
    · exact le_max_right _ _
    · exact max_le h₃ hτ.2.1

-- A grid point lies on a straight segment exactly when it is one of the segment's grid points.
private theorem mem_segPoints_iff {σ : GridSegment} (h : Straight σ) (a b : ℕ) :
    ((a : ℝ), (b : ℝ)) ∈ segPoints σ ↔ (a, b) ∈ gridPoints σ := by
  rw [segPoints_eq h]
  simp only [Set.mem_ofPred_eq, gridPoints, Finset.mem_product, Finset.mem_Icc, Nat.cast_le,
    and_assoc]

-- The number of grid points of a straight segment, counted along its long side.
private theorem card_gridPoints {σ : GridSegment} (h : Straight σ) :
    (gridPoints σ).card + σ.1.1 + σ.1.2 = σ.2.1 + σ.2.2 + 1 := by
  obtain ⟨hx, hy, hax⟩ := h
  simp only [gridPoints, Finset.card_product, Nat.card_Icc]
  rcases hax with hax | hax
  · rw [hax, show σ.2.1 + 1 - σ.2.1 = 1 by omega, one_mul]
    omega
  · rw [hax, show σ.2.2 + 1 - σ.2.2 = 1 by omega, mul_one]
    omega

-- The segment of a single grid point.
private abbrev dot (p : ℕ × ℕ) : GridSegment := (p, p)

private theorem straight_dot (p : ℕ × ℕ) : Straight (dot p) :=
  ⟨le_rfl, le_rfl, Or.inl rfl⟩

private theorem overlap_dot_iff (p : ℕ × ℕ) (σ : GridSegment) :
    Overlap (dot p) σ ↔ p ∈ gridPoints σ := by
  simp only [Overlap, gridPoints, Finset.mem_product, Finset.mem_Icc]
  tauto

/-! ### Certificates -/

-- A row: a vertex, its segment, the number of grid points of the segment and their list.
private abbrev Row := ℕ × GridSegment × ℕ × List (ℕ × ℕ)

-- The rows and a list meant to cover every grid point on their segments.
private abbrev Cert := List Row × List (ℕ × ℕ)

-- Test point membership by overlap with a dot, without enumerating any grid interval.
private def Valid (i : Inst) (q : Cert) : Prop :=
  (∀ e ∈ i.2.1, (∃ r ∈ q.1, r.1 = e.1) ∧ ∃ r ∈ q.1, r.1 = e.2) ∧
    (q.1.map Prod.fst).Nodup ∧
    (∀ r ∈ q.1, r.1 < i.1 ∧ OnGrid i.2.2.1 i.2.2.2 r.2.1 ∧ r.2.2.2.Nodup ∧
      (∀ p ∈ r.2.2.2, Overlap (dot p) r.2.1) ∧ r.2.2.2.length = r.2.2.1 ∧
      r.2.2.1 + r.2.1.1.1 + r.2.1.1.2 = r.2.1.2.1 + r.2.1.2.2 + 1 ∧ ∀ p ∈ r.2.2.2, p ∈ q.2) ∧
    (∀ r ∈ q.1, ∀ t ∈ q.1, r.1 ≠ t.1 → r.2.1 ≠ t.2.1 ∧
      ((r.1, t.1) ∈ i.2.1 ∨ (t.1, r.1) ∈ i.2.1 ↔ Overlap r.2.1 t.2.1)) ∧
    i.1 + q.2.length ≤ i.2.2.1 * i.2.2.2 + q.1.length

-- The rows give the vertices that edges touch their segments; every other vertex takes its own
-- grid point outside the list of covered points, which the budget leaves room for.
private theorem feasible_of_valid {i : Inst} {q : Cert} (h : Valid i q) :
    IntersectionGraphForSegmentsOnAGridFeasible i := by
  classical
  obtain ⟨n, es, M, N⟩ := i
  obtain ⟨rows, C⟩ := q
  simp only [Valid, overlap_dot_iff] at h
  obtain ⟨hend, hnd, hrow, hpair, hbud⟩ := h
  -- Every grid point of a row's segment is in `C`: the row lists all of them.
  have hcov : ∀ r ∈ rows, ∀ p ∈ gridPoints r.2.1, p ∈ C := by
    intro r hr p hp
    obtain ⟨-, hg, hLnd, hLsub, hLlen, hk, hLC⟩ := hrow r hr
    have hcard := card_gridPoints (straight_of_onGrid hg)
    have heq : r.2.2.2.toFinset = gridPoints r.2.1 :=
      Finset.eq_of_subset_of_card_le (fun p hp => hLsub p (List.mem_toFinset.mp hp))
        (by rw [List.toFinset_card_of_nodup hLnd]; omega)
    exact hLC p (List.mem_toFinset.mp (heq ▸ hp))
  -- The vertices with a row; no edge touches the others.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ r ∈ rows, r.1 = v
  have hS (v : Fin n) : v ∈ S ↔ ∃ r ∈ rows, r.1 = v := by simp [S]
  have hScard : S.card = rows.length := by
    rw [← Finset.card_map Fin.valEmbedding, ← List.length_map (f := Prod.fst),
      ← List.toFinset_card_of_nodup hnd]
    congr 1
    ext a
    simp only [Finset.mem_map, Fin.valEmbedding_apply, hS, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨v, ⟨r, hr, hrv⟩, rfl⟩
      exact ⟨r, hr, hrv⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r.1, (hrow r hr).1⟩, ⟨r, hr, rfl⟩, rfl⟩
  have hiso (v : Fin n) (hv : v ∉ S) (e : ℕ × ℕ) (he : e ∈ es) : e.1 ≠ v ∧ e.2 ≠ v := by
    obtain ⟨⟨r, hr, h₁⟩, t, ht, h₂⟩ := hend e he
    exact ⟨fun h => hv ((hS v).mpr ⟨r, hr, h₁.trans h⟩),
      fun h => hv ((hS v).mpr ⟨t, ht, h₂.trans h⟩)⟩
  -- Free grid points, outside `C`: at least as many as the vertices without a row.
  let F : Finset (ℕ × ℕ) := (Finset.Icc 1 M ×ˢ Finset.Icc 1 N) \ C.toFinset
  have hF : Sᶜ.card ≤ F.card := by
    have h₁ : (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).card = M * N := by simp
    have h₂ : (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).card - C.toFinset.card ≤ F.card :=
      Finset.le_card_sdiff _ _
    have h₃ := List.toFinset_card_le C
    have h₄ : Sᶜ.card = n - rows.length := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    have h₅ : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  obtain ⟨g⟩ : Nonempty ({v // v ∈ Sᶜ} ↪ {p // p ∈ F}) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe] using hF)
  let pt : Fin n → ℕ × ℕ := fun v => if hv : v ∈ Sᶜ then (g ⟨v, hv⟩ : ℕ × ℕ) else (0, 0)
  have hptF (v : Fin n) (hv : v ∉ S) : pt v ∈ F := by
    simp only [pt, Finset.mem_compl, hv, not_false_eq_true, ↓reduceDIte]
    exact (g _).2
  have hptinj (u v : Fin n) (hu : u ∉ S) (hv : v ∉ S) (h : pt u = pt v) : u = v := by
    simp only [pt, Finset.mem_compl, hu, hv, not_false_eq_true, ↓reduceDIte] at h
    exact congrArg Subtype.val (g.injective (Subtype.ext h))
  have hfree (v : Fin n) (hv : v ∉ S) (r : Row) (hr : r ∈ rows) : pt v ∉ gridPoints r.2.1 :=
    fun hp => (Finset.mem_sdiff.mp (hptF v hv)).2 (List.mem_toFinset.mpr (hcov r hr _ hp))
  let f : Fin n → GridSegment := fun v =>
    if hv : ∃ r ∈ rows, r.1 = v then (Classical.choose hv).2.1 else dot (pt v)
  have hfS (v : Fin n) (hv : v ∈ S) : ∃ r ∈ rows, r.1 = v ∧ f v = r.2.1 := by
    have hv' := (hS v).mp hv
    exact ⟨_, (Classical.choose_spec hv').1, (Classical.choose_spec hv').2,
      by simp only [f, hv', ↓reduceDIte]⟩
  have hfT (v : Fin n) (hv : v ∉ S) : f v = dot (pt v) := by
    simp only [f, mt (hS v).mpr hv, ↓reduceDIte]
  refine ⟨f, fun u v huv => ?_, fun v => ?_, fun u v huv => ?_⟩
  · by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · obtain ⟨r, hr, hru, hfu⟩ := hfS u hu
      obtain ⟨t, ht, htv, hfv⟩ := hfS v hv
      by_contra hne
      exact (hpair r hr t ht (by rw [hru, htv]; exact fun h => hne (Fin.ext h))).1
        (hfu ▸ hfv ▸ huv)
    · obtain ⟨r, hr, -, hfu⟩ := hfS u hu
      rw [hfu, hfT v hv] at huv
      exact (hfree v hv r hr (by rw [huv]; simp [gridPoints])).elim
    · obtain ⟨t, ht, -, hfv⟩ := hfS v hv
      rw [hfv, hfT u hu] at huv
      exact (hfree u hu t ht (by rw [← huv]; simp [gridPoints])).elim
    · rw [hfT u hu, hfT v hv] at huv
      exact hptinj u v hu hv (congrArg Prod.fst huv)
  · by_cases hv : v ∈ S
    · obtain ⟨r, hr, -, hfv⟩ := hfS v hv
      rw [hfv]
      exact (hrow r hr).2.1
    · rw [hfT v hv]
      have hp := (Finset.mem_sdiff.mp (hptF v hv)).1
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      exact ⟨hp.1.1, le_rfl, hp.1.2, hp.2.1, le_rfl, hp.2.2, Or.inl rfl⟩
  · simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
      not_false_eq_true, true_and]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · obtain ⟨r, hr, hru, hfu⟩ := hfS u hu
      obtain ⟨t, ht, htv, hfv⟩ := hfS v hv
      rw [hfu, hfv, meet_iff (straight_of_onGrid (hrow r hr).2.1)
        (straight_of_onGrid (hrow t ht).2.1), ← hru, ← htv]
      exact (hpair r hr t ht (by rw [hru, htv]; exact fun h => huv (Fin.ext h))).2
    · obtain ⟨r, hr, -, hfu⟩ := hfS u hu
      rw [hfu, hfT v hv, Set.inter_comm,
        meet_iff (straight_dot _) (straight_of_onGrid (hrow r hr).2.1), overlap_dot_iff]
      constructor
      · rintro (h | h)
        · exact ((hiso v hv _ h).2 rfl).elim
        · exact ((hiso v hv _ h).1 rfl).elim
      · exact fun h => (hfree v hv r hr h).elim
    · obtain ⟨t, ht, -, hfv⟩ := hfS v hv
      rw [hfv, hfT u hu, meet_iff (straight_dot _) (straight_of_onGrid (hrow t ht).2.1),
        overlap_dot_iff]
      constructor
      · rintro (h | h)
        · exact ((hiso u hu _ h).1 rfl).elim
        · exact ((hiso u hu _ h).2 rfl).elim
      · exact fun h => (hfree u hu t ht h).elim
    · rw [hfT u hu, hfT v hv, meet_iff (straight_dot _) (straight_dot _), overlap_dot_iff]
      constructor
      · rintro (h | h)
        · exact ((hiso u hu _ h).1 rfl).elim
        · exact ((hiso u hu _ h).2 rfl).elim
      · intro h
        simp only [gridPoints, Finset.mem_product, Finset.mem_Icc] at h
        exact (huv (hptinj u v hu hv (Prod.ext (by omega) (by omega)))).elim

/-! ### Completeness: compressing a drawing -/

-- The number of elements of `X` up to `a`.
private def rank (X : Finset ℕ) (a : ℕ) : ℕ := (X.filter (· ≤ a)).card

private theorem rank_mono (X : Finset ℕ) {a b : ℕ} (h : a ≤ b) : rank X a ≤ rank X b :=
  Finset.card_le_card fun c hc => by
    simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans h⟩

private theorem rank_succ_le (X : Finset ℕ) (a : ℕ) : rank X (a + 1) ≤ rank X a + 1 := by
  have h : X.filter (· ≤ a + 1) ⊆ insert (a + 1) (X.filter (· ≤ a)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_insert] at hc ⊢
    by_cases hca : c = a + 1
    · exact Or.inl hca
    · exact Or.inr ⟨hc.1, by omega⟩
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _)

private theorem rank_lt_rank (X : Finset ℕ) {a b : ℕ} (hb : b ∈ X) (h : a < b) :
    rank X a < rank X b := by
  refine Finset.card_lt_card ⟨fun c hc => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans h.le⟩
  · have hm := hsub (Finset.mem_filter.mpr ⟨hb, le_rfl⟩)
    simp only [Finset.mem_filter] at hm
    omega

-- On the elements of `X`, the rank preserves and reflects the order.
private theorem rank_le_rank_iff (X : Finset ℕ) {a b : ℕ} (ha : a ∈ X) :
    rank X a ≤ rank X b ↔ a ≤ b :=
  ⟨fun h => not_lt.mp fun hlt => absurd h (not_le.mpr (rank_lt_rank X ha hlt)), rank_mono X⟩

private theorem rank_inj (X : Finset ℕ) {a b : ℕ} (ha : a ∈ X) (hb : b ∈ X)
    (h : rank X a = rank X b) : a = b :=
  le_antisymm ((rank_le_rank_iff X ha).mp h.le) ((rank_le_rank_iff X hb).mp h.ge)

private theorem rank_pos (X : Finset ℕ) {a : ℕ} (ha : a ∈ X) : 1 ≤ rank X a :=
  Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, le_rfl⟩⟩

private theorem rank_le_card (X : Finset ℕ) (a : ℕ) : rank X a ≤ X.card :=
  Finset.card_filter_le _ _

-- Between two arguments the rank takes every intermediate value, as it steps by at most one.
private theorem exists_rank_eq (X : Finset ℕ) {a b r : ℕ} (hab : a ≤ b) (h₁ : rank X a ≤ r)
    (h₂ : r ≤ rank X b) : ∃ c, a ≤ c ∧ c ≤ b ∧ rank X c = r := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, le_rfl, le_antisymm h₁ h₂⟩
  | succ b hab ih =>
    by_cases hr : r ≤ rank X b
    · obtain ⟨c, hac, hcb, hc⟩ := ih hr
      exact ⟨c, hac, hcb.trans b.le_succ, hc⟩
    · exact ⟨b + 1, hab.trans b.le_succ, le_rfl, by have := rank_succ_le X b; omega⟩

-- The segment with each coordinate replaced by its rank among the coordinates in use.
private def squeeze (X Y : Finset ℕ) (σ : GridSegment) : GridSegment :=
  ((rank X σ.1.1, rank Y σ.1.2), (rank X σ.2.1, rank Y σ.2.2))

-- Size bounds on a certificate, for the length of its encoding.
private def Small (i : Inst) (q : Cert) : Prop :=
  q.1.length ≤ 2 * i.2.1.length ∧
    (∀ r ∈ q.1, r.2.1.1.1 ≤ 4 * i.2.1.length ∧ r.2.1.1.2 ≤ 4 * i.2.1.length ∧
      r.2.1.2.1 ≤ 4 * i.2.1.length ∧ r.2.1.2.2 ≤ 4 * i.2.1.length ∧
      r.2.2.1 ≤ 8 * i.2.1.length + 1 ∧
      ∀ p ∈ r.2.2.2, p.1 ≤ 4 * i.2.1.length ∧ p.2 ≤ 4 * i.2.1.length) ∧
    (∀ p ∈ q.2, p.1 ≤ 4 * i.2.1.length ∧ p.2 ≤ 4 * i.2.1.length) ∧
    q.2.length ≤ 2 * i.2.1.length * (8 * i.2.1.length + 1)

-- Keep the segments of the vertices that edges touch, with coordinates compressed to their
-- ranks. Compression keeps the overlaps and covers no more grid points, and each other vertex
-- has an endpoint of its own on no kept segment, so the budget holds.
private theorem valid_of_feasible {i : Inst} (hw : WellFormed i)
    (hf : IntersectionGraphForSegmentsOnAGridFeasible i) : ∃ q, Valid i q ∧ Small i q := by
  classical
  obtain ⟨n, es, M, N⟩ := i
  obtain ⟨f, hinj, hgrid, hadj⟩ := hf
  obtain ⟨⟨-, hes⟩, -, -⟩ := hw
  dsimp only at hinj hgrid hadj hes
  have hst (v : Fin n) : Straight (f v) := straight_of_onGrid (hgrid v)
  have hadj' (u v : Fin n) (huv : u ≠ v) :
      ((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es ↔ Overlap (f u) (f v) := by
    rw [← meet_iff (hst u) (hst v), ← hadj u v huv]
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, ne_eq, huv,
      not_false_eq_true, true_and]
  -- The vertices that edges touch, and the coordinates of their segments.
  let S : Finset (Fin n) := Finset.univ.filter fun v => ∃ e ∈ es, e.1 = v ∨ e.2 = v
  have hS (v : Fin n) : v ∈ S ↔ ∃ e ∈ es, e.1 = v ∨ e.2 = v := by simp [S]
  let X : Finset ℕ := S.biUnion fun v => {(f v).1.1, (f v).2.1}
  let Y : Finset ℕ := S.biUnion fun v => {(f v).1.2, (f v).2.2}
  have hX (v : Fin n) (hv : v ∈ S) : (f v).1.1 ∈ X ∧ (f v).2.1 ∈ X :=
    ⟨Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩, Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩⟩
  have hY (v : Fin n) (hv : v ∈ S) : (f v).1.2 ∈ Y ∧ (f v).2.2 ∈ Y :=
    ⟨Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩, Finset.mem_biUnion.mpr ⟨v, hv, by simp⟩⟩
  have hScard : S.card ≤ 2 * es.length := by
    have hsub : S.image Fin.val ⊆ (es.map Prod.fst ++ es.map Prod.snd).toFinset := by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨e, he, h | h⟩ := (hS v).mp hv
      · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩))
      · exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩))
    have h₁ := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h₁
    have h₂ := List.toFinset_card_le (es.map Prod.fst ++ es.map Prod.snd)
    simp only [List.length_append, List.length_map] at h₂
    omega
  have hXcard : X.card ≤ 2 * S.card :=
    (Finset.card_biUnion_le).trans (by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ => Finset.card_le_two)
  have hYcard : Y.card ≤ 2 * S.card :=
    (Finset.card_biUnion_le).trans (by
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ => Finset.card_le_two)
  have hXM : X.card ≤ M := by
    have hsub : X ⊆ Finset.Icc 1 M := by
      intro a ha
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp ha
      have hg := hgrid v
      unfold OnGrid at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_Icc]
      rcases hv with rfl | rfl <;> exact ⟨by omega, by omega⟩
    simpa using Finset.card_le_card hsub
  have hYN : Y.card ≤ N := by
    have hsub : Y ⊆ Finset.Icc 1 N := by
      intro a ha
      obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp ha
      have hg := hgrid v
      unfold OnGrid at hg
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [Finset.mem_Icc]
      rcases hv with rfl | rfl <;> exact ⟨by omega, by omega⟩
    simpa using Finset.card_le_card hsub
  -- The compressed segments.
  let sq : Fin n → GridSegment := fun v => squeeze X Y (f v)
  have hsqst (v : Fin n) (hv : v ∈ S) : Straight (sq v) := by
    obtain ⟨h₁, h₂, h₃⟩ := hst v
    refine ⟨rank_mono X h₁, rank_mono Y h₂, ?_⟩
    rcases h₃ with h | h
    · exact Or.inl (congrArg (rank X) h)
    · exact Or.inr (congrArg (rank Y) h)
  have hsqgrid (v : Fin n) (hv : v ∈ S) : OnGrid M N (sq v) := by
    obtain ⟨h₁, h₂, h₃⟩ := hsqst v hv
    exact ⟨rank_pos X (hX v hv).1, h₁, (rank_le_card X _).trans hXM, rank_pos Y (hY v hv).1,
      h₂, (rank_le_card Y _).trans hYN, h₃⟩
  have hsqover (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) :
      Overlap (sq u) (sq v) ↔ Overlap (f u) (f v) := by
    simp only [Overlap, sq, squeeze, rank_le_rank_iff X (hX u hu).1, rank_le_rank_iff X (hX v hv).1,
      rank_le_rank_iff Y (hY u hu).1, rank_le_rank_iff Y (hY v hv).1]
  have hsqinj (u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) (h : sq u = sq v) : u = v := by
    simp only [sq, squeeze, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h
    exact hinj (Prod.ext (Prod.ext (rank_inj X (hX u hu).1 (hX v hv).1 h₁)
      (rank_inj Y (hY u hu).1 (hY v hv).1 h₂)) (Prod.ext (rank_inj X (hX u hu).2 (hX v hv).2 h₃)
      (rank_inj Y (hY u hu).2 (hY v hv).2 h₄)))
  have hsqle (v : Fin n) : (sq v).1.1 ≤ 4 * es.length ∧ (sq v).1.2 ≤ 4 * es.length ∧
      (sq v).2.1 ≤ 4 * es.length ∧ (sq v).2.2 ≤ 4 * es.length := by
    have := rank_le_card X (f v).1.1
    have := rank_le_card Y (f v).1.2
    have := rank_le_card X (f v).2.1
    have := rank_le_card Y (f v).2.2
    simp only [sq, squeeze]
    omega
  -- The certificate.
  let row : Fin n → Row := fun v => (v, sq v, (gridPoints (sq v)).card, (gridPoints (sq v)).toList)
  let rows := S.toList.map row
  let Cov' := S.biUnion fun v => gridPoints (sq v)
  have hrows (r : Row) : r ∈ rows ↔ ∃ v ∈ S, row v = r := by simp [rows]
  refine ⟨(rows, Cov'.toList),
    ⟨fun e he => ?_, ?_, fun r hr => ?_, fun r hr t ht hrt => ?_, ?_⟩,
    ?_, fun r hr => ?_, fun p hp => ?_, ?_⟩
  · -- every endpoint has a row
    have h₁ : (⟨e.1, (hes e he).1⟩ : Fin n) ∈ S := (hS _).mpr ⟨e, he, Or.inl rfl⟩
    have h₂ : (⟨e.2, (hes e he).2.1⟩ : Fin n) ∈ S := (hS _).mpr ⟨e, he, Or.inr rfl⟩
    exact ⟨⟨_, (hrows _).mpr ⟨_, h₁, rfl⟩, rfl⟩, _, (hrows _).mpr ⟨_, h₂, rfl⟩, rfl⟩
  · -- the rows' vertices are distinct
    simp only [rows, List.map_map]
    exact S.nodup_toList.map Fin.val_injective
  · obtain ⟨v, hv, rfl⟩ := (hrows r).mp hr
    have hcard := card_gridPoints (hsqst v hv)
    exact ⟨v.isLt, hsqgrid v hv, Finset.nodup_toList _,
      fun p hp => (overlap_dot_iff p _).mpr (Finset.mem_toList.mp hp),
      Finset.length_toList _, hcard, fun p hp => Finset.mem_toList.mpr
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_toList.mp hp⟩)⟩
  · obtain ⟨u, hu, rfl⟩ := (hrows r).mp hr
    obtain ⟨v, hv, rfl⟩ := (hrows t).mp ht
    have huv : u ≠ v := fun h => hrt (congrArg Fin.val h)
    exact ⟨fun h => huv (hsqinj u v hu hv h), (hadj' u v huv).trans (hsqover u v hu hv).symm⟩
  · -- the budget
    simp only [rows, List.length_map, Finset.length_toList]
    let Cov := S.biUnion fun v => gridPoints (f v)
    have hgridM : (Finset.Icc 1 M ×ˢ Finset.Icc 1 N).card = M * N := by simp
    have hCov : Cov ⊆ Finset.Icc 1 M ×ˢ Finset.Icc 1 N := by
      intro p hp
      obtain ⟨v, -, hp⟩ := Finset.mem_biUnion.mp hp
      have hg := hgrid v
      simp only [gridPoints, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      unfold OnGrid at hg
      omega
    -- Compression covers no more grid points.
    have h₁ : Cov'.card ≤ Cov.card := by
      refine Finset.card_le_card_of_surjOn (fun p => (rank X p.1, rank Y p.2)) fun q hq => ?_
      obtain ⟨v, hv, hq⟩ := Finset.mem_biUnion.mp hq
      simp only [gridPoints, sq, squeeze, Finset.mem_product, Finset.mem_Icc] at hq
      obtain ⟨a, ha₁, ha₂, ha⟩ := exists_rank_eq X (hst v).1 hq.1.1 hq.1.2
      obtain ⟨b, hb₁, hb₂, hb⟩ := exists_rank_eq Y (hst v).2.1 hq.2.1 hq.2.2
      exact ⟨(a, b), Finset.mem_biUnion.mpr ⟨v, hv, by
        simp only [gridPoints, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨ha₁, ha₂⟩, hb₁, hb₂⟩⟩, by simp only [ha, hb]⟩
    -- Each vertex that no edge touches has an endpoint of its own on no kept segment.
    have h₂ : Sᶜ.card ≤ ((Finset.Icc 1 M ×ˢ Finset.Icc 1 N) \ Cov).card := by
      have hon (v : Fin n) : (f v).1 ∈ gridPoints (f v) := by
        have := hst v
        simp only [gridPoints, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨le_rfl, this.1⟩, le_rfl, this.2.1⟩
      have hmeet (u v : Fin n) (huv : u ≠ v) (h : (f v).1 ∈ gridPoints (f u)) : u ∈ S ∧ v ∈ S := by
        have hm : (segPoints (f u) ∩ segPoints (f v)).Nonempty :=
          ⟨(((f v).1.1 : ℝ), ((f v).1.2 : ℝ)), (mem_segPoints_iff (hst u) _ _).mpr h,
            (mem_segPoints_iff (hst v) _ _).mpr (hon v)⟩
        rcases (hadj' u v huv).mpr ((meet_iff (hst u) (hst v)).mp hm) with he | he
        · exact ⟨(hS u).mpr ⟨_, he, Or.inl rfl⟩, (hS v).mpr ⟨_, he, Or.inr rfl⟩⟩
        · exact ⟨(hS u).mpr ⟨_, he, Or.inr rfl⟩, (hS v).mpr ⟨_, he, Or.inl rfl⟩⟩
      refine Finset.card_le_card_of_injOn (fun v => (f v).1) (fun v hv => ?_) ?_
      · have hv' := Finset.mem_compl.mp hv
        refine Finset.mem_sdiff.mpr ⟨?_, fun hc => ?_⟩
        · have hg := hgrid v
          simp only [Finset.mem_product, Finset.mem_Icc]
          unfold OnGrid at hg
          omega
        · obtain ⟨u, hu, hp⟩ := Finset.mem_biUnion.mp hc
          exact hv' (hmeet u v (fun h => hv' (h ▸ hu)) hp).2
      · intro u hu v hv huv
        by_contra hne
        have hu' := Finset.mem_compl.mp hu
        exact hu' (hmeet v u (Ne.symm hne) (by
          simp only at huv
          rw [huv]
          exact hon v)).2
    have h₃ := Finset.card_sdiff_of_subset hCov
    have h₄ : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have h₅ : S.card ≤ n := by simpa using Finset.card_le_univ S
    have h₆ := Finset.card_le_card hCov
    omega
  · simpa [rows] using hScard
  · obtain ⟨v, hv, rfl⟩ := (hrows r).mp hr
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsqle v
    have hcard := card_gridPoints (hsqst v hv)
    simp only [row]
    refine ⟨h₁, h₂, h₃, h₄, by omega, fun p hp => ?_⟩
    have hp' := Finset.mem_toList.mp hp
    simp only [gridPoints, Finset.mem_product, Finset.mem_Icc] at hp'
    omega
  · obtain ⟨v, -, hp'⟩ := Finset.mem_biUnion.mp (Finset.mem_toList.mp hp)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hsqle v
    simp only [gridPoints, Finset.mem_product, Finset.mem_Icc] at hp'
    dsimp only
    omega
  · rw [Finset.length_toList]
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ v ∈ S, (gridPoints (sq v)).card ≤ ∑ _v ∈ S, (8 * es.length + 1) :=
          Finset.sum_le_sum fun v hv => by
            have hcard := card_gridPoints (hsqst v hv)
            have := hsqle v
            omega
      _ = S.card * (8 * es.length + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * es.length * (8 * es.length + 1) := Nat.mul_le_mul_right _ hScard

/-! ### Verification on decoded values -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

local instance instDecidableOnGrid (M N : ℕ) (σ : GridSegment) : Decidable (OnGrid M N σ) := by
  unfold OnGrid
  infer_instance

local instance instDecidableOverlap (σ τ : GridSegment) : Decidable (Overlap σ τ) := by
  unfold Overlap
  infer_instance

local instance instDecidableWellFormed (i : Inst) : Decidable (WellFormed i) := by
  unfold WellFormed
  infer_instance

local instance instDecidableValid (i : Inst) (q : Cert) : Decidable (Valid i q) := by
  unfold Valid
  repeat' first | refine @instDecidableAnd _ _ ?_ ?_ | infer_instance

private def check (i : Inst) (q : Cert) : Bool := decide (WellFormed i ∧ Valid i q)

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck : PolyRaw (fun z : Inst × Cert => check z.1 z.2) := by
  have nodup {α : Type} [DecidableEq α] (l : List α) : decide l.Nodup = decide (l.dedup = l) := by
    simp [List.dedup_eq_self]
  classical
  unfold check WellFormed Valid OnGrid Overlap dot
  simp only [ne_eq, Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem,
    Bool.decide_or, Bool.decide_iff_dist, decide_implies, dite_eq_ite, ite_not,
    Bool.beq_eq_decide_eq, decide_not, nodup]
  fun_prop

/-! ### Membership -/

open Cslib.Complexity.PolyTimeKit (size_le_self)

-- Validity bounds each vertex label by the vertex count. The extra bounds in `Small`
-- come from the compressed drawing constructed in `valid_of_feasible`.
private theorem length_cert_le {i : Inst} {q : Cert} (hv : Valid i q) (hq : Small i q) :
    (bitEncode q).length ≤ 3000 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨rows, C⟩ := q
  dsimp only [Valid] at hv
  dsimp only [Small] at hq
  obtain ⟨-, -, hrow, -⟩ := hv
  obtain ⟨hlen, hrb, hCb, hClen⟩ := hq
  have hE : i.2.1.length ≤ (bitEncode i).length :=
    (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hn := PolyRaw.length_encode_fst_le i
  generalize (bitEncode i).length = m at hE hn ⊢
  have hpt (p : ℕ × ℕ) (h₁ : p.1 ≤ 4 * i.2.1.length) (h₂ : p.2 ≤ 4 * i.2.1.length) :
      (bitEncode p).length ≤ 12 * m + 1 := by
    have := size_le_self p.1
    have := size_le_self p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hrowB (r : Row) (hr : r ∈ rows) : (bitEncode r).length ≤ 200 * (m + 1) ^ 2 := by
    obtain ⟨hv, -, -, -, hLlen, -, -⟩ := hrow r hr
    obtain ⟨h₁, h₂, h₃, h₄, hk, hLp⟩ := hrb r hr
    have hσ : (bitEncode r.2.1).length ≤ 36 * m + 4 := by
      have e₁ := hpt r.2.1.1 h₁ h₂
      have e₂ := hpt r.2.1.2 h₃ h₄
      rw [PolyRaw.length_encode_prod]
      omega
    have hL : (bitEncode r.2.2.2).length ≤ (8 * m + 1) * (24 * m + 3) :=
      (PolyRaw.length_encode_list_le r.2.2.2 (12 * m + 1)
        fun p hp => hpt p (hLp p hp).1 (hLp p hp).2).trans
        (Nat.mul_le_mul (by omega) (by omega))
    have hvl := (PolyRaw.length_encode_nat_mono hv.le).trans hn
    have hkl : (bitEncode r.2.2.1).length ≤ 8 * m + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      have := size_le_self r.2.2.1
      omega
    rw [PolyRaw.length_encode_prod r, PolyRaw.length_encode_prod r.2,
      PolyRaw.length_encode_prod r.2.2]
    nlinarith
  have hR : (bitEncode rows).length ≤ 2 * m * (400 * (m + 1) ^ 2 + 1) :=
    (PolyRaw.length_encode_list_le rows _ hrowB).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hCl : C.length ≤ 2 * m * (8 * m + 1) :=
    hClen.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) (by omega))
  have hCe : (bitEncode C).length ≤ 2 * m * (8 * m + 1) * (24 * m + 3) :=
    (PolyRaw.length_encode_list_le C (12 * m + 1)
      fun p hp => hpt p (hCb p hp).1 (hCb p hp).2).trans (Nat.mul_le_mul hCl (by omega))
  rw [PolyRaw.length_encode_prod]
  nlinarith

/-- **INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem intersectionGraphForSegmentsOnAGrid_mem_NP :
    intersectionGraphForSegmentsOnAGridDec ∈ Cslib.Complexity.NP := by
  have pc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have pd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have ic : PolyCanonical Inst :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list pc) pc)
  have idc : PolyDecodable Inst :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list pd) pd)
  have rc : PolyCanonical Row := polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_prod pc pc)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_list pc)))
  have rd : PolyDecodable Row := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_prod pd pd)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_list pd)))
  refine mem_NP_of_polyRaw ic idc
    (polyCanonical_prod (polyCanonical_list rc) (polyCanonical_list pc))
    (polyDecodable_prod (polyDecodable_list rd) (polyDecodable_list pd))
    (P := fun i => WellFormed i ∧ IntersectionGraphForSegmentsOnAGridFeasible i)
    ?_ polyCheck ?_ (Polynomial.C 3000 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := Inst) x <;> simp [intersectionGraphForSegmentsOnAGridDec, hx]
  · intro i q h
    obtain ⟨hw, hv⟩ := of_decide_eq_true h
    exact ⟨hw, feasible_of_valid hv⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
    exact ⟨q, decide_eq_true ⟨hw, hv⟩, by simpa using length_cert_le hv hs⟩

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
