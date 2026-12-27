/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGridDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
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

private theorem overlap_comm {σ τ : GridSegment} : Overlap σ τ ↔ Overlap τ σ := by
  simp only [Overlap]
  tauto

private theorem overlap_dot_iff (p : ℕ × ℕ) (σ : GridSegment) :
    Overlap (dot p) σ ↔ p ∈ gridPoints σ := by
  simp only [Overlap, gridPoints, Finset.mem_product, Finset.mem_Icc]
  tauto

/-! ### Certificates -/

-- A row: a vertex, its segment, the number of grid points of the segment and their list.
private abbrev Row := ℕ × GridSegment × ℕ × List (ℕ × ℕ)

-- A certificate: the rows, a list containing every grid point of the rows' segments, the length
-- of that list, the number of rows and the list of the rows' vertices.
private abbrev Cert := List Row × List (ℕ × ℕ) × ℕ × ℕ × List ℕ

-- The certificate `q` exhibits the graph of `i` as an intersection graph on the grid of `i`.
private def Valid (i : Inst) (q : Cert) : Prop :=
  (∀ e ∈ i.2.1, (∃ r ∈ q.1, r.1 = e.1) ∧ ∃ r ∈ q.1, r.1 = e.2) ∧
    q.2.2.2.2 = q.1.map Prod.fst ∧ q.2.2.2.2.Nodup ∧
    (∀ r ∈ q.1, r.1 < i.1 ∧ OnGrid i.2.2.1 i.2.2.2 r.2.1 ∧ r.2.2.2.Nodup ∧
      (∀ p ∈ r.2.2.2, p ∈ gridPoints r.2.1) ∧ r.2.2.2.length = r.2.2.1 ∧
      r.2.2.1 + r.2.1.1.1 + r.2.1.1.2 = r.2.1.2.1 + r.2.1.2.2 + 1 ∧ ∀ p ∈ r.2.2.2, p ∈ q.2.1) ∧
    (∀ r ∈ q.1, ∀ t ∈ q.1, r.1 ≠ t.1 → r.2.1 ≠ t.2.1 ∧
      ((r.1, t.1) ∈ i.2.1 ∨ (t.1, r.1) ∈ i.2.1 ↔ Overlap r.2.1 t.2.1)) ∧
    q.2.1.length = q.2.2.1 ∧ q.1.length = q.2.2.2.1 ∧
    i.1 + q.2.2.1 ≤ i.2.2.1 * i.2.2.2 + q.2.2.2.1

-- The rows give the vertices that edges touch their segments; every other vertex takes its own
-- grid point outside the list of covered points, which the budget leaves room for.
private theorem feasible_of_valid {i : Inst} {q : Cert} (h : Valid i q) :
    IntersectionGraphForSegmentsOnAGridFeasible i := by
  classical
  obtain ⟨n, es, M, N⟩ := i
  obtain ⟨rows, C, c, s, vs⟩ := q
  dsimp only [Valid] at h
  obtain ⟨hend, rfl, hnd, hrow, hpair, rfl, rfl, hbud⟩ := h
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
    (∀ p ∈ q.2.1, p.1 ≤ 4 * i.2.1.length ∧ p.2 ≤ 4 * i.2.1.length) ∧
    q.2.1.length ≤ 2 * i.2.1.length * (8 * i.2.1.length + 1)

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
  refine ⟨(rows, Cov'.toList, Cov'.toList.length, rows.length, rows.map Prod.fst),
    ⟨fun e he => ?_, rfl, ?_, fun r hr => ?_, fun r hr t ht hrt => ?_, rfl, rfl, ?_⟩,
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
    exact ⟨v.isLt, hsqgrid v hv, Finset.nodup_toList _, fun p hp => Finset.mem_toList.mp hp,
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

/-! ### The check on raw bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open BanksWinner (natEqRaw arcEqRaw arcRaw arcRaw_eq nodupRaw nodupRaw_nat nodupRaw_pair
  polyNodupRaw)

-- A raw segment is `δ(δ(x) y) δ(z) w`, a raw point `δ(a) b`, a raw row `δ(v) δ(σ) δ(k) L`.
-- All coordinates and counts are compared by their decoded values.

-- In the context `δ(M) N`, the raw segment `σ` lies on the grid.
private def onGridRaw (g σ : List Bool) : Bool :=
  let x := decodeNat (firstFrame (firstFrame σ))
  let y := decodeNat (afterFrame (firstFrame σ))
  let z := decodeNat (firstFrame (afterFrame σ))
  let w := decodeNat (afterFrame (afterFrame σ))
  decide (1 ≤ x) && decide (x ≤ z) && decide (z ≤ decodeNat (firstFrame g)) && decide (1 ≤ y) &&
    decide (y ≤ w) && decide (w ≤ decodeNat (afterFrame g)) && (decide (x = z) || decide (y = w))

-- The raw point `p` is a grid point of the box of the raw segment `σ`: each coordinate lies
-- between the segment's two values.
private def inBoxRaw (σ p : List Bool) : Bool :=
  let a := decodeNat (firstFrame p)
  let b := decodeNat (afterFrame p)
  decide (decodeNat (firstFrame (firstFrame σ)) ≤ a ∧ a ≤ decodeNat (firstFrame (afterFrame σ))) &&
    decide (decodeNat (afterFrame (firstFrame σ)) ≤ b ∧ b ≤ decodeNat (afterFrame (afterFrame σ)))

-- The boxes of the raw segments `σ` and `τ` overlap.
private def overlapRaw (σ τ : List Bool) : Bool :=
  decide (decodeNat (firstFrame (firstFrame σ)) ≤ decodeNat (firstFrame (afterFrame τ))) &&
    decide (decodeNat (firstFrame (firstFrame τ)) ≤ decodeNat (firstFrame (afterFrame σ))) &&
    decide (decodeNat (afterFrame (firstFrame σ)) ≤ decodeNat (afterFrame (afterFrame τ))) &&
    decide (decodeNat (afterFrame (firstFrame τ)) ≤ decodeNat (afterFrame (afterFrame σ)))

-- In the context `δ(δ(n) δ(M) N) C`, the raw row `r` is well formed: its vertex is below `n`,
-- its segment `σ` lies on the grid, and its list `L` holds `k` distinct grid points of `σ`, all
-- in `C`, where `k + x + y = z + w + 1`.
private def rowRaw (c r : List Bool) : Bool :=
  let b := firstFrame c
  let σ := firstFrame (afterFrame r)
  let k := firstFrame (afterFrame (afterFrame r))
  let L := afterFrame (afterFrame (afterFrame r))
  decide (decodeNat (firstFrame r) < decodeNat (firstFrame b)) && onGridRaw (afterFrame b) σ &&
    nodupRaw false L && allF inBoxRaw σ L && frameCountEq k L &&
    decide (decodeNat k + decodeNat (firstFrame (firstFrame σ)) +
        decodeNat (afterFrame (firstFrame σ)) =
      decodeNat (firstFrame (afterFrame σ)) + decodeNat (afterFrame (afterFrame σ)) + 1) &&
    allF (fun C p => arcRaw C (firstFrame p) (afterFrame p)) (afterFrame c) L

-- In the context `δ(E) r`, the raw rows `r` and `t` share their vertex, or they have different
-- segments and an edge of `E` joins their vertices exactly when the boxes of the segments overlap.
private def pairRaw (c t : List Bool) : Bool :=
  let r := afterFrame c
  let σ := firstFrame (afterFrame r)
  let τ := firstFrame (afterFrame t)
  natEqRaw (firstFrame t) (firstFrame r) ||
    !(arcEqRaw (firstFrame τ) (firstFrame σ) && arcEqRaw (afterFrame τ) (afterFrame σ)) &&
      ((arcRaw (firstFrame c) (firstFrame r) (firstFrame t) ||
        arcRaw (firstFrame c) (firstFrame t) (firstFrame r)) == overlapRaw σ τ)

-- In the context `R`, both endpoints of the raw edge `e` are vertices of rows.
private def endsRaw (R e : List Bool) : Bool :=
  anyF (fun a r => natEqRaw a (firstFrame r)) (firstFrame e) R &&
    anyF (fun a r => natEqRaw a (firstFrame r)) (afterFrame e) R

-- In the context `E`, the raw edge `e` is no loop and its reverse is not listed.
private def edgeRaw (E e : List Bool) : Bool :=
  !natEqRaw (firstFrame e) (afterFrame e) && !arcRaw E (afterFrame e) (firstFrame e)

-- The raw instance `x = δ(n) δ(E) δ(M) N` against the raw certificate `w = δ(R) δ(C) δ(c) δ(s) V`.
private def checkRaw (x w : List Bool) : Bool :=
  let E := firstFrame (afterFrame x)
  let M := firstFrame (afterFrame (afterFrame x))
  let N := afterFrame (afterFrame (afterFrame x))
  let R := firstFrame w
  let C := firstFrame (afterFrame w)
  let c := firstFrame (afterFrame (afterFrame w))
  let s := firstFrame (afterFrame (afterFrame (afterFrame w)))
  let V := afterFrame (afterFrame (afterFrame (afterFrame w)))
  nodupRaw false E && allF edgeRaw E E && !M.isEmpty && !N.isEmpty && allF endsRaw R E &&
    all2 (fun _ v r => natEqRaw v (firstFrame r)) [] V R && nodupRaw true V &&
    allF rowRaw (delimit (delimit (firstFrame x) ++ (delimit M ++ N)) ++ C) R &&
    allF (fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c)) (delimit E ++ R)
      R && frameCountEq c C && frameCountEq s R &&
    decide (decodeNat (firstFrame x) + decodeNat c ≤ decodeNat M * decodeNat N + decodeNat s)

-- The instance's well-formedness, apart from the range of the endpoints, which rows give.
private def EdgesOk (i : Inst) : Prop :=
  i.2.1.Nodup ∧ (∀ e ∈ i.2.1, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2

private theorem checkRaw_eq {x w : List Bool} {i : Inst} {q : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some q) : checkRaw x w = true ↔ EdgesOk i ∧ Valid i q := by
  classical
  obtain ⟨n, es, M, N⟩ := i
  obtain ⟨rows, C, c, s, vs⟩ := q
  have nat_of {p : List Bool} {k : ℕ} (h : bitDecode p = some k) : decodeNat p = k :=
    Option.some.inj h
  have pt_of {p : List Bool} {a : ℕ × ℕ} (h : bitDecode p = some a) :
      decodeNat (firstFrame p) = a.1 ∧ decodeNat (afterFrame p) = a.2 :=
    ⟨nat_of (decode_pair_fields h).1, nat_of (decode_pair_fields h).2⟩
  have seg_of {p : List Bool} {σ : GridSegment} (h : bitDecode p = some σ) :
      decodeNat (firstFrame (firstFrame p)) = σ.1.1 ∧
        decodeNat (afterFrame (firstFrame p)) = σ.1.2 ∧
        decodeNat (firstFrame (afterFrame p)) = σ.2.1 ∧
        decodeNat (afterFrame (afterFrame p)) = σ.2.2 :=
    ⟨(pt_of (decode_pair_fields h).1).1, (pt_of (decode_pair_fields h).1).2,
      (pt_of (decode_pair_fields h).2).1, (pt_of (decode_pair_fields h).2).2⟩
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hM, hN⟩ := decode_pair_fields hx₂
  obtain ⟨hR, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hc, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hs, hV⟩ := decode_pair_fields hw₃
  have hedge : allF edgeRaw (firstFrame (afterFrame x)) (firstFrame (afterFrame x)) =
      es.all fun e => decide (e.1 ≠ e.2 ∧ (e.2, e.1) ∉ es) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨h₁, h₂⟩ := pt_of hb
    rw [edgeRaw, natEqRaw, arcRaw_eq hE, h₁, h₂]
    by_cases h₃ : e.1 = e.2 <;> by_cases h₄ : (e.2, e.1) ∈ es <;>
      simp [h₃, h₄, eq_comm (a := e.2)]
  have hends : allF endsRaw (firstFrame w) (firstFrame (afterFrame x)) =
      es.all fun e => decide ((∃ r ∈ rows, r.1 = e.1) ∧ ∃ r ∈ rows, r.1 = e.2) := by
    refine allF_decode hE fun b e hb => ?_
    obtain ⟨h₁, h₂⟩ := pt_of hb
    have hany (a : List Bool) : anyF (fun a r => natEqRaw a (firstFrame r)) a (firstFrame w) =
        rows.any fun r => decide (r.1 = decodeNat a) :=
      anyF_decode hR fun t r ht => by rw [natEqRaw, nat_of (decode_pair_fields ht).1]
    rw [endsRaw, hany, hany, h₁, h₂, Bool.eq_iff_iff]
    simp
  have hrow : allF rowRaw (delimit (delimit (firstFrame x) ++
      (delimit (firstFrame (afterFrame (afterFrame x))) ++ afterFrame (afterFrame (afterFrame x))))
      ++ firstFrame (afterFrame w)) (firstFrame w) =
      rows.all fun r => decide (r.1 < n ∧ OnGrid M N r.2.1 ∧ r.2.2.2.Nodup ∧
        (∀ p ∈ r.2.2.2, p ∈ gridPoints r.2.1) ∧ r.2.2.2.length = r.2.2.1 ∧
        r.2.2.1 + r.2.1.1.1 + r.2.1.1.2 = r.2.1.2.1 + r.2.1.2.2 + 1 ∧ ∀ p ∈ r.2.2.2, p ∈ C) := by
    refine allF_decode hR fun b r hb => ?_
    obtain ⟨v, σ, k, L⟩ := r
    obtain ⟨hv, hb₁⟩ := decode_pair_fields hb
    obtain ⟨hσ, hb₂⟩ := decode_pair_fields hb₁
    obtain ⟨hk, hL⟩ := decode_pair_fields hb₂
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seg_of hσ
    have hbox : allF inBoxRaw (firstFrame (afterFrame b)) (afterFrame (afterFrame (afterFrame b))) =
        L.all fun p => decide (p ∈ gridPoints σ) := by
      refine allF_decode hL fun t p ht => ?_
      obtain ⟨h₅, h₆⟩ := pt_of ht
      rw [inBoxRaw, h₁, h₂, h₃, h₄, h₅, h₆, Bool.eq_iff_iff]
      simp [gridPoints, and_assoc]
    have hin : allF (fun C p => arcRaw C (firstFrame p) (afterFrame p)) (firstFrame (afterFrame w))
        (afterFrame (afterFrame (afterFrame b))) = L.all fun p => decide (p ∈ C) := by
      refine allF_decode hL fun t p ht => ?_
      obtain ⟨h₅, h₆⟩ := pt_of ht
      rw [arcRaw_eq hC, h₅, h₆]
      simp
    simp only [rowRaw, onGridRaw, firstFrame_delimit, afterFrame_delimit, nat_of hv, nat_of hn,
      nat_of hM, nat_of hN, nat_of hk, h₁, h₂, h₃, h₄, nodupRaw_pair hL, hbox,
      frameCountEq_decode hL, hin]
    rw [Bool.eq_iff_iff]
    simp only [OnGrid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
      and_assoc]
  have hpair : allF (fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c))
      (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (firstFrame w) =
      rows.all fun r => rows.all fun t => decide (r.1 ≠ t.1 → r.2.1 ≠ t.2.1 ∧
        ((r.1, t.1) ∈ es ∨ (t.1, r.1) ∈ es ↔ Overlap r.2.1 t.2.1)) := by
    refine allF_decode hR fun b r hb => ?_
    simp only [firstFrame_delimit, afterFrame_delimit]
    refine allF_decode hR fun b' t hb' => ?_
    obtain ⟨hv, hb₁⟩ := decode_pair_fields hb
    obtain ⟨hσ, -⟩ := decode_pair_fields hb₁
    obtain ⟨hv', hb₁'⟩ := decode_pair_fields hb'
    obtain ⟨hτ, -⟩ := decode_pair_fields hb₁'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := seg_of hσ
    obtain ⟨h₅, h₆, h₇, h₈⟩ := seg_of hτ
    simp only [pairRaw, overlapRaw, firstFrame_delimit, afterFrame_delimit, natEqRaw, arcEqRaw,
      arcRaw_eq hE, nat_of hv, nat_of hv', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
    rw [Bool.eq_iff_iff]
    simp only [List.contains_eq_mem, ← Bool.decide_and, ← Bool.decide_or, ← decide_not,
      ← Bool.decide_iff_dist, decide_eq_true_eq, Overlap, Prod.ext_iff, ne_eq, imp_iff_not_or,
      not_not, and_assoc]
  have hzip : vs = rows.map Prod.fst ↔
      vs.length = rows.length ∧ ∀ p ∈ vs.zip rows, p.2.1 = p.1 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_right_iff, List.forall₂_iff_zip]
    simp only [Prod.forall, eq_comm]
  simp only [checkRaw]
  rw [nodupRaw_pair hE, hedge, hends, all2_decode hV hR (Q := fun v r => decide (r.1 = v))
    fun a b v r ha hb => by rw [natEqRaw, nat_of ha, nat_of (decode_pair_fields hb).1],
    nodupRaw_nat hV, hrow, hpair, frameCountEq_decode hC, frameCountEq_decode hR, nat_of hc,
    nat_of hs, nat_of hn, nat_of hM, nat_of hN]
  have hM0 : firstFrame (afterFrame (afterFrame x)) = [] ↔ M = 0 := by
    rw [← nat_of hM, decodeNat_eq_zero_iff]
  have hN0 : afterFrame (afterFrame (afterFrame x)) = [] ↔ N = 0 := by
    rw [← nat_of hN, decodeNat_eq_zero_iff]
  simp only [EdgesOk, Valid, hzip, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    List.all_eq_true, List.isEmpty_eq_false_iff, ne_eq, hM0, hN0, Nat.pos_iff_ne_zero, and_assoc]

/-! ### The raw check takes polynomial time -/

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private theorem polyCheckRaw : IsPolyTime fun s => checkRaw (firstFrame s) (afterFrame s) := by
  have pF {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => firstFrame (a s) :=
    ha.comp polyFirstFrame
  have pA {a : List Bool → List Bool} (ha : IsPolyTime a) : IsPolyTime fun s => afterFrame (a s) :=
    ha.comp polyAfterFrame
  have f1 : IsPolyTime fun s => firstFrame s := polyFirstFrame
  have a1 : IsPolyTime fun s => afterFrame s := polyAfterFrame
  have pLe {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => decide (decodeNat (a s) ≤ decodeNat (b s)) := by
    convert polyNotB (polyNatLt hb ha) using 2 with s
    simp only [← decide_not, Nat.not_lt]
  have pOne {a : List Bool → List Bool} (ha : IsPolyTime a) :
      IsPolyTime fun s => decide (1 ≤ decodeNat (a s)) := by
    convert polyNatLt (polyConst []) ha using 2 with s
    have h0 : decodeNat [] = 0 := rfl
    simp only [h0, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  have pEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => natEqRaw (a s) (b s) :=
    polyNatEq hb ha
  have pArcEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => arcEqRaw (a s) (b s) :=
    combine Bool.and (polyNatEq (pF hb) (pF ha)) (polyNatEq (pA hb) (pA ha))
  have pArc {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
      (hc : IsPolyTime c) : IsPolyTime fun s => arcRaw (a s) (b s) (c s) :=
    polyAnyF (P := arcEqRaw) (pArcEq f1 a1) (polyPack hb hc) ha
  have pGrid {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => onGridRaw (a s) (b s) := by
    have hx := pF (pF hb)
    have hy := pA (pF hb)
    have hz := pF (pA hb)
    have hw := pA (pA hb)
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (pOne hx) (pLe hx hz)) (pLe hz (pF ha))) (pOne hy)) (pLe hy hw))
      (pLe hw (pA ha))) (combine Bool.or (polyNatEq hx hz) (polyNatEq hy hw))
  have pBox {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => inBoxRaw (a s) (b s) := by
    simp only [inBoxRaw, Bool.decide_and]
    exact combine Bool.and (combine Bool.and (pLe (pF (pF ha)) (pF hb))
      (pLe (pF hb) (pF (pA ha)))) (combine Bool.and (pLe (pA (pF ha)) (pA hb))
      (pLe (pA hb) (pA (pA ha))))
  have pOver {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => overlapRaw (a s) (b s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (pLe (pF (pF ha)) (pF (pA hb)))
      (pLe (pF (pF hb)) (pF (pA ha)))) (pLe (pA (pF ha)) (pA (pA hb))))
      (pLe (pA (pF hb)) (pA (pA ha)))
  have pRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) := by
    have hb := pF f1
    have hσ := pF (pA a1)
    have hk := pF (pA (pA a1))
    have hL := pA (pA (pA a1))
    have hsum : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame (afterFrame
        (afterFrame s)))) + decodeNat (firstFrame (firstFrame (firstFrame (afterFrame
        (afterFrame s))))) + decodeNat (afterFrame (firstFrame (firstFrame (afterFrame
        (afterFrame s))))) = decodeNat (firstFrame (afterFrame (firstFrame (afterFrame
        (afterFrame s))))) + decodeNat (afterFrame (afterFrame (firstFrame (afterFrame
        (afterFrame s))))) + 1) := by
      convert polyNatEq (polyEncodeAdd (polyEncodeAdd hk (pF (pF hσ))) (pA (pF hσ)))
        (polyEncodeAdd (polyEncodeAdd (pF (pA hσ)) (pA (pA hσ))) (polyConst (encodeNat 1)))
        using 2 with s
      simp
    have hin : IsPolyTime fun s => arcRaw (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
      pArc f1 (pF a1) (pA a1)
    exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt (pF a1) (pF hb)) (pGrid (pA hb) hσ)) (polyNodupRaw false hL))
      (polyAllF (P := inBoxRaw) (pBox f1 a1) hσ hL)) (polyFrameCountEq hk hL)) hsum)
      (polyAllF (P := fun C p => arcRaw C (firstFrame p) (afterFrame p)) hin (pA f1) hL)
  have pPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) := by
    have hr := pA f1
    have hσ := pF (pA hr)
    have hτ := pF (pA a1)
    exact combine Bool.or (pEq (pF a1) (pF hr)) (combine Bool.and
      (polyNotB (combine Bool.and (pArcEq (pF hτ) (pF hσ)) (pArcEq (pA hτ) (pA hσ))))
      (combine (· == ·) (combine Bool.or (pArc (pF f1) (pF hr) (pF a1))
        (pArc (pF f1) (pF a1) (pF hr))) (pOver hσ hτ)))
  have pPairs : IsPolyTime fun s => allF pairRaw
      (delimit (firstFrame (firstFrame s)) ++ afterFrame s) (afterFrame (firstFrame s)) :=
    polyAllF (P := pairRaw) pPair (polyPack (pF f1) a1) (pA f1)
  have hhead : IsPolyTime fun s => natEqRaw (firstFrame s) (firstFrame (afterFrame s)) :=
    pEq f1 (pF a1)
  have pEnds : IsPolyTime fun s => endsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF (P := fun a r => natEqRaw a (firstFrame r)) hhead (pF a1) f1)
      (polyAnyF (P := fun a r => natEqRaw a (firstFrame r)) hhead (pA a1) f1)
  have pEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNotB (pEq (pF a1) (pA a1))) (polyNotB (pArc f1 (pA a1) (pF a1)))
  have hzip : IsPolyTime fun s => natEqRaw (firstFrame (afterFrame s))
      (firstFrame (afterFrame (afterFrame s))) :=
    pEq (pF a1) (pF (pA a1))
  have hE := pF (pA f1)
  have hM := pF (pA (pA f1))
  have hN := pA (pA (pA f1))
  have hR := pF a1
  have hC := pF (pA a1)
  have hc := pF (pA (pA a1))
  have hs := pF (pA (pA (pA a1)))
  have hV := pA (pA (pA (pA a1)))
  have hbud : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame s)) +
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame s)))) ≤
      decodeNat (firstFrame (afterFrame (afterFrame (firstFrame s)))) *
        decodeNat (afterFrame (afterFrame (afterFrame (firstFrame s)))) +
      decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame s)))))) := by
    convert pLe (polyEncodeAdd (pF f1) hc) (polyEncodeAdd (polyEncodeMul hM hN) hs) using 2 with s
    simp
  simp only [checkRaw]
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyNodupRaw false hE) (polyAllF (P := edgeRaw) pEdge hE hE))
    (polyNotB (hM.comp polyIsEmpty))) (polyNotB (hN.comp polyIsEmpty)))
    (polyAllF (P := endsRaw) pEnds hR hE))
    (polyAll2 (P := fun _ v r => natEqRaw v (firstFrame r)) hzip (polyConst []) hV hR))
    (polyNodupRaw true hV))
    (polyAllF (P := rowRaw) pRow (polyPack (polyPack (pF f1) (polyPack hM hN)) hC) hR))
    (polyAllF (P := fun c r => allF pairRaw (delimit (firstFrame c) ++ r) (afterFrame c)) pPairs
      (polyPack hE hR) hR)) (polyFrameCountEq hc hC))
    (polyFrameCountEq hs hR)) hbud

/-! ### Membership -/

private theorem wellFormed_of {i : Inst} {q : Cert} (h₁ : EdgesOk i) (h₂ : Valid i q) :
    WellFormed i := by
  obtain ⟨hnd, hes, hM, hN⟩ := h₁
  obtain ⟨hend, -, -, hrow, -⟩ := h₂
  refine ⟨⟨hnd, fun e he => ?_⟩, hM, hN⟩
  obtain ⟨⟨r, hr, hr₁⟩, t, ht, ht₁⟩ := hend e he
  exact ⟨hr₁ ▸ (hrow r hr).1, ht₁ ▸ (hrow t ht).1, (hes e he).1, (hes e he).2⟩

private theorem edgesOk_of {i : Inst} (h : WellFormed i) : EdgesOk i :=
  ⟨h.1.1, fun e he => ⟨(h.1.2 e he).2.2.1, (h.1.2 e he).2.2.2⟩, h.2.1, h.2.2⟩

-- A certificate within the bounds of `Small` has an encoding at most cubic in the length of the
-- encoded instance: its numbers are small, except the vertices, which are below `n`.
private theorem length_cert_le {x : List Bool} {i : Inst} {q : Cert} (hx : bitDecode x = some i)
    (hv : Valid i q) (hq : Small i q) : (bitEncode q).length ≤ 3000 * (x.length + 1) ^ 3 := by
  obtain ⟨n, es, M, N⟩ := i
  obtain ⟨rows, C, c, s, vs⟩ := q
  dsimp only [Valid] at hv
  dsimp only [Small] at hq
  obtain ⟨-, rfl, -, hrow, -, rfl, rfl, -⟩ := hv
  obtain ⟨hlen, hrb, hCb, hClen⟩ := hq
  have hE : es.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    have h₁ : decodeNat (firstFrame x) = n := Option.some.inj (decode_pair_fields hx).1
    have h₂ := MinimumEquivalentDigraph.size_decodeNat_le (firstFrame x)
    have h₃ := length_frames x
    rw [h₁] at h₂
    omega
  generalize x.length = m at hE hn ⊢
  have hsz (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self
  have hpt (p : ℕ × ℕ) (h₁ : p.1 ≤ 4 * es.length) (h₂ : p.2 ≤ 4 * es.length) :
      (bitEncode p).length ≤ 12 * m + 1 := by
    have := hsz p.1
    have := hsz p.2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have hrowB (r : Row) (hr : r ∈ rows) : (bitEncode r).length ≤ 200 * (m + 1) ^ 2 := by
    obtain ⟨hv, -, -, -, hLlen, -, -⟩ := hrow r hr
    obtain ⟨h₁, h₂, h₃, h₄, hk, hLp⟩ := hrb r hr
    have hσ : (bitEncode r.2.1).length ≤ 36 * m + 4 := by
      have e₁ := hpt r.2.1.1 h₁ h₂
      have e₂ := hpt r.2.1.2 h₃ h₄
      change (delimit (bitEncode r.2.1.1) ++ bitEncode r.2.1.2).length ≤ _
      rw [List.length_append, length_delimit]
      omega
    have hL : (bitEncode r.2.2.2).length ≤ (8 * m + 1) * (24 * m + 3) :=
      (MinimumEquivalentDigraph.length_encode_list_le r.2.2.2 (12 * m + 1)
        fun p hp => hpt p (hLp p hp).1 (hLp p hp).2).trans
        (Nat.mul_le_mul (by omega) (by omega))
    have hvl : (bitEncode r.1).length ≤ m + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size hv.le).trans hn
    have hkl : (bitEncode r.2.2.1).length ≤ 8 * m + 1 := by
      rw [BinaryNatEncoding.length_bitEncode]
      have := hsz r.2.2.1
      omega
    change (delimit (bitEncode r.1) ++ (delimit (bitEncode r.2.1) ++
      (delimit (bitEncode r.2.2.1) ++ bitEncode r.2.2.2))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  have hR : (bitEncode rows).length ≤ 2 * m * (400 * (m + 1) ^ 2 + 1) :=
    (MinimumEquivalentDigraph.length_encode_list_le rows _ hrowB).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have hCl : C.length ≤ 2 * m * (8 * m + 1) :=
    hClen.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hE) (by omega))
  have hCe : (bitEncode C).length ≤ 2 * m * (8 * m + 1) * (24 * m + 3) :=
    (MinimumEquivalentDigraph.length_encode_list_le C (12 * m + 1)
      fun p hp => hpt p (hCb p hp).1 (hCb p hp).2).trans (Nat.mul_le_mul hCl (by omega))
  have hV : (bitEncode (rows.map Prod.fst)).length ≤ 2 * m * (2 * m + 3) := by
    refine (MinimumEquivalentDigraph.length_encode_list_le _ (m + 1) fun a ha => ?_).trans
      (Nat.mul_le_mul (by simp only [List.length_map]; omega) (by omega))
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (hrow r hr).1.le).trans hn
  have hc := hsz C.length
  have hs := hsz rows.length
  change (delimit (bitEncode rows) ++ (delimit (bitEncode C) ++ (delimit (bitEncode C.length) ++
    (delimit (bitEncode rows.length) ++ bitEncode (rows.map Prod.fst))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

-- The verifier: the instance and the certificate decode, and the raw check passes.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && checkRaw q.1 q.2

/-- **INTERSECTION GRAPH FOR SEGMENTS ON A GRID belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem intersectionGraphForSegmentsOnAGrid_mem_NP :
    intersectionGraphForSegmentsOnAGridDec ∈ Cslib.Complexity.NP := by
  have hver : IsPolyTime verify := by
    have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
    have hp := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have hI : PolyDecodable Inst :=
      polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hp) hp)
    have hQ : PolyDecodable Cert :=
      polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_prod hp hp)
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list hp)))))
        (polyDecodable_prod (polyDecodable_list hp) (polyDecodable_prod polyDecodable_nat
          (polyDecodable_prod polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hc : IsPolyTime fun s =>
        checkRaw (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame s))
          (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (afterFrame s)) := by
      simpa [Function.comp_def] using (polyPack hx hw).comp polyCheckRaw
    refine polyFromRaw (combine Bool.and (combine Bool.and (hI _ hx) (hQ _ hw)) hc) fun q => ?_
    obtain ⟨x, w⟩ := q
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]
  refine ⟨Polynomial.C 3000 * (Polynomial.X + 1) ^ 3, verify, hver, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [intersectionGraphForSegmentsOnAGridDec, hx, verify]
  | some i =>
    simp only [intersectionGraphForSegmentsOnAGridDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨q, hv, hs⟩ := valid_of_feasible hw hf
      refine ⟨bitEncode q, by simpa using length_cert_le hx hv hs, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (checkRaw_eq hx (bitDecode_bitEncode q)).mpr ⟨edgesOk_of hw, hv⟩
    · rintro ⟨w, -, hv⟩
      cases hq : bitDecode (α := Cert) w with
      | none => simp [verify, hq] at hv
      | some q =>
        simp only [verify, hx, hq, Option.isSome_some, Bool.true_and] at hv
        obtain ⟨he, hva⟩ := (checkRaw_eq hx hq).mp hv
        exact ⟨wellFormed_of he hva, feasible_of_valid hva⟩

end MetaMathlibExt.Complexity.NPComplete.IntersectionGraphForSegmentsOnAGrid
