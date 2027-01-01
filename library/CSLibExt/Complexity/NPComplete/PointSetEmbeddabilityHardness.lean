/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# SAT reduces to PLANAR POINT-SET EMBEDDABILITY

This module proves `satDec_polyManyOneRed_pointSetEmbeddability`: there is a polynomial-time
many-one reduction from SAT (`Cslib.CookLevin.satDec`) to PLANAR POINT-SET EMBEDDABILITY
(`pointSetEmbeddabilityDec`). The reduction goes through VERTEX COVER
(`Cslib.Complexity.Karp.vertexCoverDec`) and is derived here. Its point sets contain many collinear
points, and its graphs have a vertex joined to all other vertices.

Source for the underlying NP-hardness result:
S. Cabello, "Planar embeddability of the vertices of a graph using a fixed point set is
NP-hard", Journal of Graph Algorithms and Applications 10 (2006), 353-363,
doi:10.7155/jgaa.00132, Theorem 1 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open SimpleGraph (Segment)

/-! ### Drawings with a vertex joined to all others

The places `0, ..., N - 1` lie on `N` different rays from the hub `(0, 2)`. Place `k` is the dent
`(k, 1)` if `D k` holds, and otherwise the base point `(2 * k, 0)`. -/

/-- Two places see each other when only dents lie strictly between them. -/
private def Sees (D : ℕ → Bool) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∀ k, (i < k ∧ k < j ∨ j < k ∧ k < i) → D k = true

/-- No two dents are consecutive. -/
private def Sparse (D : ℕ → Bool) : Prop := ∀ k, D k = true → D (k + 1) = false

/-- The encoded point of place `k`, and of the hub for `k ≥ N`. -/
private def site (N : ℕ) (D : ℕ → Bool) (k : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if k < N then if D k then ((k, 0), (1, 0)) else ((2 * k, 0), (0, 0)) else ((0, 0), (2, 0))

/-- The instance with the points of the `N` places and the hub, and the graph with edges `F` on
the vertices `0, ..., N - 1` and a last vertex `N` joined to all of them. -/
private def layout (N : ℕ) (D : ℕ → Bool) (F : List (ℕ × ℕ)) : PointSetEmbeddabilityInstance :=
  (F ++ (List.range N).map (fun v => (v, N)), (List.range (N + 1)).map (site N D))

/-- How far place `k` lies below the hub. -/
private noncomputable def depth (D : ℕ → Bool) (k : ℕ) : ℝ := if D k then 1 else 2

/-- The point of place `k`, and the hub for `k ≥ N`. -/
private noncomputable def place (N : ℕ) (D : ℕ → Bool) (k : ℕ) : ℝ × ℝ :=
  if k < N then (k * depth D k, 2 - depth D k) else (0, 2)

section Drawing

variable {N : ℕ} {D : ℕ → Bool}

private theorem Sees.symm {i j : ℕ} (h : Sees D i j) : Sees D j i :=
  ⟨h.1.symm, fun k hk => h.2 k hk.symm⟩

private theorem depth_bounds (D : ℕ → Bool) (k : ℕ) : 1 ≤ depth D k ∧ depth D k ≤ 2 := by
  unfold depth; split <;> norm_num

private theorem depth_base {k : ℕ} (h : D k = false) : depth D k = 2 := by
  simp [depth, h]

private theorem depth_dent {k : ℕ} (h : D k = true) : depth D k = 1 := by
  simp [depth, h]

private theorem length_layout (N : ℕ) (D : ℕ → Bool) (F : List (ℕ × ℕ)) :
    (layout N D F).2.length = N + 1 := by simp [layout]

private theorem point_site (N : ℕ) (D : ℕ → Bool) (k : ℕ) :
    (((GeometricTravelingSalesman.point (site N D k)).1 : ℝ),
      ((GeometricTravelingSalesman.point (site N D k)).2 : ℝ)) = place N D k := by
  unfold site place depth
  split_ifs <;> simp [GeometricTravelingSalesman.point, GeometricTravelingSalesman.toInt] <;> ring

private theorem position_layout {F : List (ℕ × ℕ)}
    (j : Fin (layout N D F).2.length) : position (layout N D F) j = place N D j.val := by
  rw [← point_site]
  have hp : (layout N D F).2.get j = site N D j.val := by
    have hj : j.val < ((List.range (N + 1)).map (site N D)).length := j.isLt
    change ((List.range (N + 1)).map (site N D))[j.val]'hj = _
    rw [List.getElem_map, List.getElem_range]
  rw [position, hp]

private theorem place_eq {k : ℕ} (h : k < N) :
    place N D k = (k * depth D k, 2 - depth D k) := ite_eq_left h

private theorem place_hub (N : ℕ) (D : ℕ → Bool) : place N D N = (0, 2) := by simp [place]

private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  have h (a b : ℝ × ℝ) : Segment a b ⊆ Segment b a := by
    rintro p ⟨t, h₀, h₁, hx, hy⟩
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩
  exact (h a b).antisymm (h b a)

/-- A point of the segment from the hub to place `k` lies on the ray through place `k`. -/
private theorem mem_ray {k : ℕ} (hk : k < N) {p : ℝ × ℝ}
    (hp : p ∈ Segment (place N D N) (place N D k)) :
    p.1 = k * (2 - p.2) ∧ 0 ≤ 2 - p.2 ∧ 2 - p.2 ≤ depth D k ∧
      (2 - p.2 = 0 → p = place N D N) ∧ (2 - p.2 = depth D k → p = place N D k) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hp
  have hd := (depth_bounds D k).1
  rw [place_hub, place_eq hk] at *
  simp only at hx hy
  have hu : 2 - p.2 = t * depth D k := by rw [hy]; ring
  have hx' : p.1 = k * (2 - p.2) := by rw [hu, hx]; ring
  refine ⟨hx', by rw [hu]; positivity, by rw [hu]; nlinarith, fun h => ?_, fun h => ?_⟩
  · exact Prod.ext (by rw [hx', h]; simp) (by simp only; linarith)
  · exact Prod.ext (by rw [hx', h]) (by simp only; linarith)

/-- A point of the segment between places `i < j` lies between the rays through them, on one of the
rays only at the place there, and at depth `2` if both places are base points. -/
private theorem mem_link {i j : ℕ} (hij : i < j) (hj : j < N) {p : ℝ × ℝ}
    (hp : p ∈ Segment (place N D i) (place N D j)) :
    (0 < 2 - p.2 ∧ i * (2 - p.2) ≤ p.1 ∧ p.1 ≤ j * (2 - p.2)) ∧
      (p.1 = i * (2 - p.2) → p = place N D i) ∧ (p.1 = j * (2 - p.2) → p = place N D j) ∧
      (D i = false → 2 - p.2 = 2 ∨ D j = true) ∧ (D j = false → 2 - p.2 = 2 ∨ D i = true) ∧
      (2 - p.2 = 2 → D i = true → p = place N D j) ∧
      (2 - p.2 = 2 → D j = true → p = place N D i) := by
  obtain ⟨t, h₀, h₁, hx, hy⟩ := hp
  have hi := (depth_bounds D i).1
  have hj' := (depth_bounds D j).1
  rw [place_eq (hij.trans hj), place_eq hj] at *
  simp only at hx hy
  have hd : (0 : ℝ) < j - i := sub_pos.mpr (by exact_mod_cast hij)
  have hu : 2 - p.2 = (1 - t) * depth D i + t * depth D j := by rw [hy]; ring
  have hl : p.1 - i * (2 - p.2) = t * (depth D j * (j - i)) := by rw [hu, hx]; ring
  have hr : j * (2 - p.2) - p.1 = (1 - t) * (depth D i * (j - i)) := by rw [hu, hx]; ring
  have hpi : 0 < depth D i * (j - i) := by positivity
  have hpj : 0 < depth D j * (j - i) := by positivity
  have start (h : t = 0) : p = (i * depth D i, 2 - depth D i) := by
    subst h
    exact Prod.ext (by simp [hx]) (by simp [hy])
  have stop (h : t = 1) : p = (j * depth D j, 2 - depth D j) := by
    subst h
    exact Prod.ext (by simp [hx]) (by simp [hy])
  refine ⟨⟨by nlinarith, by nlinarith [mul_nonneg h₀ hpj.le], ?_⟩, fun h => start ?_,
    fun h => stop ?_, fun h => ?_, fun h => ?_, fun h h' => stop ?_, fun h h' => start ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr h₁) hpi.le]
  · rw [h, sub_self] at hl
    exact (mul_eq_zero.mp hl.symm).resolve_right hpj.ne'
  · rw [h, sub_self] at hr
    linarith [(mul_eq_zero.mp hr.symm).resolve_right hpi.ne']
  · cases hb : D j with
    | true => exact .inr rfl
    | false => rw [hu, depth_base h, depth_base hb]; left; ring
  · cases hb : D i with
    | true => exact .inr rfl
    | false => rw [hu, depth_base h, depth_base hb]; left; ring
  · rw [hu, depth_dent h'] at h
    have := (depth_bounds D j).2
    nlinarith
  · rw [hu, depth_dent h'] at h
    have := (depth_bounds D i).2
    nlinarith

/-- Places that see each other are consecutive or the two neighbours of a dent. -/
private theorem Sees.cases (hD : Sparse D) {i j : ℕ}
    (h : Sees D i j) (hij : i < j) :
    j = i + 1 ∨ j = i + 2 ∧ D (i + 1) = true ∧ D i = false ∧ D (i + 2) = false := by
  by_cases hj : j = i + 1
  · exact .inl hj
  have h₁ : D (i + 1) = true := h.2 _ (.inl ⟨by omega, by omega⟩)
  have h₂ : D (i + 2) = false := hD _ h₁
  refine .inr ⟨?_, h₁, ?_, h₂⟩
  · by_contra hj'
    simp [h.2 (i + 2) (.inl ⟨by omega, by omega⟩)] at h₂
  · by_contra h₀
    simp [hD i (by simpa using h₀)] at h₁

/-- The segments of two different pairs of places that see each other meet only at common ends. -/
private theorem links_meet (hD : Sparse D)
    {i j i' j' : ℕ} (hij : i < j) (hj : j < N) (h : Sees D i j) (hij' : i' < j') (hj' : j' < N)
    (h' : Sees D i' j') (hne : ¬(i = i' ∧ j = j')) (hle : i ≤ i') {p : ℝ × ℝ}
    (hp : p ∈ Segment (place N D i) (place N D j))
    (hp' : p ∈ Segment (place N D i') (place N D j')) :
    (p = place N D i ∨ p = place N D j) ∧ (p = place N D i' ∨ p = place N D j') := by
  obtain ⟨⟨hu, hl, hr⟩, hi, hj₁, hb, -, hdi, hdj⟩ := mem_link hij hj hp
  obtain ⟨⟨-, hl', hr'⟩, hi', hj₁', hb', -, hdi', hdj'⟩ := mem_link hij' hj' hp'
  rcases Nat.lt_or_ge i' j with hlt | hge
  · rcases hle.eq_or_lt with rfl | hii
    · rcases h.cases hD hij with rfl | ⟨rfl, h₁, h₀, h₂⟩ <;>
        rcases h'.cases hD hij' with rfl | ⟨rfl, h₁', h₀', h₂'⟩
      · exact (hne ⟨rfl, rfl⟩).elim
      · have := hdj ((hb' h₀').resolve_right (by simp [h₂'])) h₁'
        exact ⟨.inl this, .inl this⟩
      · have := hdj' ((hb h₀).resolve_right (by simp [h₂])) h₁
        exact ⟨.inl this, .inl this⟩
      · exact (hne ⟨rfl, rfl⟩).elim
    · rcases h.cases hD hij with rfl | ⟨rfl, h₁, h₀, h₂⟩
      · omega
      obtain rfl : i' = i + 1 := by omega
      have := hdi' ((hb h₀).resolve_right (by simp [h₂])) h₁
      rcases h'.cases hD hij' with rfl | ⟨rfl, h₁', -⟩
      · exact ⟨.inr this, .inr this⟩
      · simp [h₂] at h₁'
  · have hc : (j : ℝ) * (2 - p.2) ≤ i' * (2 - p.2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hu.le
    exact ⟨.inr (hj₁ (by linarith)), .inl (hi' (by linarith))⟩

/-- A segment from the hub meets the segment of two places that see each other only at a common
end. -/
private theorem ray_meets_link (hD : Sparse D)
    {i j k : ℕ} (hk : k < N) (hij : i < j) (hj : j < N) (h : Sees D i j) {p : ℝ × ℝ}
    (hp : p ∈ Segment (place N D N) (place N D k))
    (hp' : p ∈ Segment (place N D i) (place N D j)) :
    p = place N D k ∧ (p = place N D i ∨ p = place N D j) := by
  obtain ⟨hx, -, hd, -⟩ := mem_ray hk hp
  obtain ⟨⟨hu, hl, hr⟩, hi, hj₁, hb, -⟩ := mem_link hij hj hp'
  rw [hx] at hl hr
  have hik : i ≤ k := by exact_mod_cast le_of_mul_le_mul_right hl hu
  have hkj : k ≤ j := by exact_mod_cast le_of_mul_le_mul_right hr hu
  rcases hik.eq_or_lt with rfl | hik
  · exact ⟨hi hx, .inl (hi hx)⟩
  rcases hkj.eq_or_lt with rfl | hkj
  · exact ⟨hj₁ hx, .inr (hj₁ hx)⟩
  rcases h.cases hD hij with rfl | ⟨rfl, h₁, h₀, h₂⟩
  · omega
  obtain rfl : k = i + 1 := by omega
  rw [depth_dent h₁, (hb h₀).resolve_right (by simp [h₂])] at hd
  norm_num at hd

/-- An edge of the drawing: from the hub to a place, or between places that see each other. -/
private def Drawn (N : ℕ) (D : ℕ → Bool) (i j : ℕ) : Prop :=
  i = N ∧ j < N ∨ i < j ∧ j < N ∧ Sees D i j

/-- Two different edges of the drawing meet only at common ends. -/
private theorem drawn_cross (hD : Sparse D)
    {i j i' j' : ℕ} (h : Drawn N D i j) (h' : Drawn N D i' j') (hne : ¬(i = i' ∧ j = j'))
    {p : ℝ × ℝ} (hp : p ∈ Segment (place N D i) (place N D j))
    (hp' : p ∈ Segment (place N D i') (place N D j')) :
    (p = place N D i ∨ p = place N D j) ∧ (p = place N D i' ∨ p = place N D j') := by
  rcases h with ⟨rfl, hj⟩ | ⟨hij, hj, h⟩ <;> rcases h' with ⟨rfl, hj'⟩ | ⟨hij', hj', h'⟩
  · obtain ⟨hx, -, -, h₀, -⟩ := mem_ray hj hp
    obtain ⟨hx', -⟩ := mem_ray hj' hp'
    have hne' : (j : ℝ) - j' ≠ 0 := sub_ne_zero.mpr fun h => hne ⟨rfl, by exact_mod_cast h⟩
    have hz : ((j : ℝ) - j') * (2 - p.2) = 0 := by linear_combination hx' - hx
    have := h₀ ((mul_eq_zero.mp hz).resolve_left hne')
    exact ⟨.inl this, .inl this⟩
  · have := ray_meets_link hD hj hij' hj' h' hp hp'
    exact ⟨.inr this.1, this.2⟩
  · have := ray_meets_link hD hj' hij hj h hp' hp
    exact ⟨this.2, .inr this.1⟩
  · rcases le_total i i' with hle | hle
    · exact links_meet hD hij hj h hij' hj' h' hne hle hp hp'
    · exact (links_meet hD hij' hj' h' hij hj h (fun h => hne ⟨h.1.symm, h.2.symm⟩) hle hp' hp).symm

/-- An edge of the drawing contains the hub or a place only as an end. -/
private theorem drawn_through (hD : Sparse D)
    {i j k : ℕ} (h : Drawn N D i j) (hk : k ≤ N)
    (hp : place N D k ∈ Segment (place N D i) (place N D j)) : k = i ∨ k = j := by
  have hd := (depth_bounds D k).1
  rcases h with ⟨rfl, hj⟩ | ⟨hij, hj, h⟩
  · rcases hk.eq_or_lt with rfl | hk
    · exact .inl rfl
    obtain ⟨hx, -⟩ := mem_ray hj hp
    rw [place_eq hk] at hx
    simp only [sub_sub_cancel] at hx
    exact .inr (by exact_mod_cast mul_right_cancel₀ (by positivity) hx)
  · obtain ⟨⟨hu, hl, hr⟩, -, -, hb, -⟩ := mem_link hij hj hp
    rcases hk.eq_or_lt with rfl | hk
    · simp [place_hub] at hu
    rw [place_eq hk] at hu hl hr hb
    simp only [sub_sub_cancel] at hu hl hr hb
    have hik : i ≤ k := by exact_mod_cast le_of_mul_le_mul_right hl hu
    have hkj : k ≤ j := by exact_mod_cast le_of_mul_le_mul_right hr hu
    by_contra hne
    push Not at hne
    rcases h.cases hD hij with rfl | ⟨rfl, h₁, h₀, h₂⟩
    · omega
    obtain rfl : k = i + 1 := by omega
    rw [depth_dent h₁] at hb
    simpa [h₂] using hb h₀

private theorem adj_layout {F : List (ℕ × ℕ)}
    {v w : Fin (layout N D F).2.length} : (Graph (layout N D F)).Adj v w ↔
      v ≠ w ∧ (((v.val, w.val) ∈ F ∨ v.val < N ∧ w.val = N) ∨
        ((w.val, v.val) ∈ F ∨ w.val < N ∧ v.val = N)) := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  simp only [layout, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  have h (a b : ℕ) : (∃ c, c < N ∧ c = a ∧ N = b) ↔ a < N ∧ b = N :=
    ⟨by rintro ⟨c, hc, rfl, rfl⟩; exact ⟨hc, rfl⟩, by rintro ⟨h, rfl⟩; exact ⟨a, h, rfl, rfl⟩⟩
  rw [h, h]

/-- An arrangement of the vertices on the line in which every edge of `F` joins places that see
each other gives a straight-line drawing, with the last vertex at the hub. -/
private theorem feasible_of_arrangement (hD : Sparse D) {F : List (ℕ × ℕ)}
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.2 < N) {t : ℕ → ℕ} (ht : ∀ a < N, t a < N)
    (hti : ∀ a < N, ∀ b < N, t a = t b → a = b) (hn : ∀ e ∈ F, Sees D (t e.1) (t e.2)) :
    PointSetEmbeddabilityFeasible (layout N D F) := by
  have hlen := length_layout N D F
  let g (v : ℕ) : ℕ := if v < N then t v else N
  have gt {v : ℕ} (h : v < N) : g v = t v := ite_eq_left h
  have gN : g N = N := by simp [g]
  have hv (v : Fin (layout N D F).2.length) : v.val < N ∨ v.val = N := by
    have := v.isLt
    omega
  have hg (v : Fin (layout N D F).2.length) : g v.val ≤ N := by
    rcases hv v with h | h
    · rw [gt h]; exact (ht _ h).le
    · rw [h, gN]
  have hinj {v w : Fin (layout N D F).2.length} (h : g v.val = g w.val) : v = w := by
    apply Fin.ext
    rcases hv v with h₁ | h₁ <;> rcases hv w with h₂ | h₂
    · rw [gt h₁, gt h₂] at h; exact hti _ h₁ _ h₂ h
    · rw [gt h₁, h₂, gN] at h; have := ht _ h₁; omega
    · rw [gt h₂, h₁, gN] at h; have := ht _ h₂; omega
    · rw [h₁, h₂]
  let f (v : Fin (layout N D F).2.length) : Fin (layout N D F).2.length :=
    ⟨g v.val, by have := hg v; omega⟩
  have hf : Function.Injective f := fun v w h => hinj (congrArg Fin.val h)
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ (v : Fin (layout N D F).2.length) :
      position (layout N D F) (σ v) = place N D (g v.val) := position_layout _
  have edge {v w : Fin (layout N D F).2.length} (h : (Graph (layout N D F)).Adj v w) :
      Drawn N D (g v.val) (g w.val) ∨ Drawn N D (g w.val) (g v.val) := by
    have key {a b : ℕ} (h : (a, b) ∈ F ∨ a < N ∧ b = N) :
        Drawn N D (g a) (g b) ∨ Drawn N D (g b) (g a) := by
      rcases h with h | ⟨h, rfl⟩
      · have hab := hF _ h
        have ha : a < N := hab.1.trans hab.2
        have hs := hn _ h
        rw [gt ha, gt hab.2]
        rcases lt_or_gt_of_ne hs.1 with hlt | hlt
        · exact .inl (.inr ⟨hlt, ht _ hab.2, hs⟩)
        · exact .inr (.inr ⟨hlt, ht _ ha, hs.symm⟩)
      · exact .inr (.inl ⟨gN, by rw [gt h]; exact ht _ h⟩)
    exact (adj_layout.mp h).2.elim key fun h => (key h).symm
  refine ⟨σ, ?_, ?_⟩
  · intro v w x y hvw hxy hne p hp
    rw [hσ, hσ, hσ, hσ] at hp ⊢
    have hset {a b c d : Fin (layout N D F).2.length}
        (h : ({a, b} : Set (Fin (layout N D F).2.length)) ≠ {c, d}) :
        ¬(g a.val = g c.val ∧ g b.val = g d.val) := fun hh =>
      h (by rw [hinj hh.1, hinj hh.2])
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases edge hvw with h | h <;> rcases edge hxy with h' | h'
    · exact drawn_cross hD h h' (hset hne) hp.1 hp.2
    · have := drawn_cross hD h h' (hset (by rwa [Set.pair_comm y x])) hp.1
        (segment_comm _ _ ▸ hp.2)
      exact ⟨this.1, this.2.symm⟩
    · have := drawn_cross hD h h' (hset (by rwa [Set.pair_comm w v]))
        (segment_comm _ _ ▸ hp.1) hp.2
      exact ⟨this.1.symm, this.2⟩
    · have := drawn_cross hD h h' (hset (by rwa [Set.pair_comm w v, Set.pair_comm y x]))
        (segment_comm _ _ ▸ hp.1) (segment_comm _ _ ▸ hp.2)
      exact ⟨this.1.symm, this.2.symm⟩
  · intro v w u hvw hu
    rw [hσ, hσ, hσ] at hu
    rcases edge hvw with h | h
    · exact (drawn_through hD h (hg u) hu).imp hinj hinj
    · exact (drawn_through hD h (hg u) (segment_comm _ _ ▸ hu)).symm.imp hinj hinj

private theorem place_injective {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (h : place N D a = place N D b) : a = b := by
  have hda := (depth_bounds D a).1
  have hdb := (depth_bounds D b).1
  rcases ha.eq_or_lt with rfl | ha <;> rcases hb.eq_or_lt with rfl | hb
  · rfl
  · rw [place_hub, place_eq hb, Prod.mk.injEq] at h
    linarith [h.2]
  · rw [place_hub, place_eq ha, Prod.mk.injEq] at h
    linarith [h.2]
  · rw [place_eq ha, place_eq hb, Prod.mk.injEq] at h
    have hd : depth D a = depth D b := by linarith [h.2]
    rw [hd] at h
    exact_mod_cast mul_right_cancel₀ (by positivity) h.1

/-- Of three places at the same height, the middle one lies between the outer two. -/
private theorem blocked {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < N) (hD : D a = D b)
    (hD' : D c = D b) : place N D b ∈ Segment (place N D a) (place N D c) := by
  have hda : depth D a = depth D b := by simp only [depth, hD]
  have hdc : depth D c = depth D b := by simp only [depth, hD']
  have h₁ : (0 : ℝ) < b - a := sub_pos.mpr (by exact_mod_cast hab)
  have h₂ : (0 : ℝ) < c - b := sub_pos.mpr (by exact_mod_cast hbc)
  have h₃ : (0 : ℝ) < c - a := by linarith
  rw [place_eq (hab.trans (hbc.trans hc)), place_eq (hbc.trans hc), place_eq hc, hda, hdc]
  refine ⟨((b : ℝ) - a) / (c - a), by positivity, (div_le_one h₃).mpr (by linarith), ?_, by simp⟩
  simp only
  field_simp
  ring

/-- A segment between two places crosses the segment from the hub to a base place between them. -/
private theorem crossed {i j k : ℕ} (hik : i < k) (hkj : k < j) (hj : j < N)
    (hk : D k = false) : ∃ p, p ∈ Segment (place N D i) (place N D j) ∧
      p ∈ Segment (place N D N) (place N D k) := by
  obtain ⟨hi₁, hi₂⟩ := depth_bounds D i
  obtain ⟨hj₁, hj₂⟩ := depth_bounds D j
  have h₁ : (0 : ℝ) < k - i := sub_pos.mpr (by exact_mod_cast hik)
  have h₂ : (0 : ℝ) < j - k := sub_pos.mpr (by exact_mod_cast hkj)
  set a := depth D i * ((k : ℝ) - i) with ha
  set b := depth D j * ((j : ℝ) - k) with hb
  have ha₀ : 0 < a := by positivity
  have hb₀ : 0 < b := by positivity
  let t := a / (a + b)
  have ht : t * (a + b) = a := div_mul_cancel₀ _ (by positivity)
  have ht₀ : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let u := (1 - t) * depth D i + t * depth D j
  refine ⟨(k * u, 2 - u), ⟨t, ht₀, ht₁, ?_, ?_⟩, ⟨u / 2, ?_, ?_, ?_, ?_⟩⟩
  · rw [place_eq (hik.trans (hkj.trans hj)), place_eq hj]
    simp only [u]
    linear_combination -ht + (1 - t) * ha - t * hb
  · rw [place_eq (hik.trans (hkj.trans hj)), place_eq hj]
    simp only [u]
    ring
  · have : 0 ≤ 1 - t := by linarith
    positivity
  · simp only [u]
    nlinarith
  · rw [place_hub, place_eq (hkj.trans hj), depth_base hk]
    simp only
    ring
  · rw [place_hub, place_eq (hkj.trans hj), depth_base hk]
    simp only
    ring

/-- Four places at each height force the last vertex, which is joined to all others, onto the hub,
and then no edge of `F` can pass a base place. -/
private theorem arrangement_of_feasible {F : List (ℕ × ℕ)}
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.2 < N)
    (four : ∀ b, ∃ c₁ c₂ c₃ c₄, c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < c₄ ∧ c₄ < N ∧
      D c₁ = b ∧ D c₂ = b ∧ D c₃ = b ∧ D c₄ = b)
    (h : PointSetEmbeddabilityFeasible (layout N D F)) :
    ∃ t : ℕ → ℕ, (∀ a < N, t a < N) ∧ (∀ a < N, ∀ b < N, t a = t b → a = b) ∧
      ∀ e ∈ F, Sees D (t e.1) (t e.2) := by
  obtain ⟨σ, hcross, hthrough⟩ := h
  simp only [position_layout] at hcross hthrough
  have hlen := length_layout N D F
  let v (a : ℕ) (h : a ≤ N) : Fin (layout N D F).2.length := ⟨a, by omega⟩
  have hle (w : Fin (layout N D F).2.length) : w.val ≤ N := by
    have := w.isLt
    omega
  let z := v N le_rfl
  have hz (w : Fin (layout N D F).2.length) (hw : w ≠ z) : w.val < N :=
    lt_of_le_of_ne (hle w) fun h => hw (Fin.ext h)
  have hub (w : Fin (layout N D F).2.length) (hw : w ≠ z) :
      (Graph (layout N D F)).Adj z w :=
    adj_layout.mpr ⟨hw.symm, .inr (.inr ⟨hz w hw, rfl⟩)⟩
  have hpre (c : ℕ) (hc : c ≤ N) : (σ (σ.symm (v c hc))).val = c := by simp [v]
  have htop : (σ z).val = N := by
    by_contra hne
    have hlt : (σ z).val < N := lt_of_le_of_ne (hle _) hne
    obtain ⟨b, c, hb, hc, hbz, hbc, hcz, hs⟩ : ∃ b c, b < N ∧ c < N ∧ b ≠ (σ z).val ∧ b ≠ c ∧
        c ≠ (σ z).val ∧ place N D b ∈ Segment (place N D (σ z).val) (place N D c) := by
      obtain ⟨c₁, c₂, c₃, c₄, h₁₂, h₂₃, h₃₄, h₄, hc₁, hc₂, hc₃, hc₄⟩ := four (D (σ z).val)
      rcases Nat.lt_or_ge (σ z).val c₃ with h | h
      · exact ⟨c₃, c₄, by omega, h₄, by omega, by omega, by omega,
          blocked h h₃₄ h₄ hc₃.symm (hc₄.trans hc₃.symm)⟩
      · exact ⟨c₂, c₁, by omega, by omega, by omega, by omega, by omega, segment_comm _ _ ▸
          blocked h₁₂ (by omega) hlt (hc₁.trans hc₂.symm) hc₂.symm⟩
    have hw : σ.symm (v c hc.le) ≠ z := fun h => by
      have := hpre c hc.le
      rw [h] at this
      omega
    rcases hthrough (σ.symm (v b hb.le)) (hub _ hw)
      (by rwa [hpre b hb.le, hpre c hc.le]) with h | h
    · have := hpre b hb.le
      rw [h] at this
      omega
    · have h₁ := hpre b hb.le
      rw [h, hpre c hc.le] at h₁
      omega
  refine ⟨fun a => if h : a < N then (σ (v a h.le)).val else 0, ?_, ?_, ?_⟩
  · intro a ha
    simp only [dite_eq_left ha]
    refine lt_of_le_of_ne (hle _) fun h => ?_
    have := σ.injective (Fin.ext (h.trans htop.symm))
    exact ha.ne (congrArg Fin.val this)
  · intro a ha b hb hab
    simp only [dite_eq_left ha, dite_eq_left hb] at hab
    exact congrArg Fin.val (σ.injective (Fin.ext hab))
  · rintro ⟨a, b⟩ he
    obtain ⟨hab, hb⟩ := hF _ he
    have ha : a < N := hab.trans hb
    simp only [dite_eq_left ha, dite_eq_left hb]
    have hne : v a ha.le ≠ v b hb.le := fun h => hab.ne (congrArg Fin.val h)
    have hadj : (Graph (layout N D F)).Adj (v a ha.le) (v b hb.le) :=
      adj_layout.mpr ⟨hne, .inl (.inl he)⟩
    have hij : (σ (v a ha.le)).val ≠ (σ (v b hb.le)).val := fun h =>
      hne (σ.injective (Fin.ext h))
    refine ⟨hij, fun k hk => ?_⟩
    by_contra hDk
    rw [Bool.not_eq_true] at hDk
    have hkN : k < N := by
      have := hle (σ (v a ha.le))
      have := hle (σ (v b hb.le))
      omega
    have hw : σ.symm (v k hkN.le) ≠ z := fun h => by
      have := hpre k hkN.le
      rw [h] at this
      omega
    have hlt (w : Fin (layout N D F).2.length) (hw : w ≠ z) : (σ w).val < N :=
      lt_of_le_of_ne (hle _) fun h => hw (σ.injective (Fin.ext (h.trans htop.symm)))
    have haz : v a ha.le ≠ z := fun h => ha.ne (congrArg Fin.val h)
    have hbz : v b hb.le ≠ z := fun h => hb.ne (congrArg Fin.val h)
    obtain ⟨p, hp, hp'⟩ : ∃ p, p ∈ Segment (place N D (σ (v a ha.le)).val)
        (place N D (σ (v b hb.le)).val) ∧ p ∈ Segment (place N D N) (place N D k) := by
      rcases hk with hk | hk
      · exact crossed hk.1 hk.2 (hlt _ hbz) hDk
      · obtain ⟨p, hp, hp'⟩ := crossed hk.1 hk.2 (hlt _ haz) hDk
        exact ⟨p, segment_comm _ _ ▸ hp, hp'⟩
    have hset : ({v a ha.le, v b hb.le} : Set (Fin (layout N D F).2.length)) ≠
        {z, σ.symm (v k hkN.le)} := fun h => by
      have : z ∈ ({v a ha.le, v b hb.le} : Set (Fin (layout N D F).2.length)) := by
        rw [h]; exact Set.mem_insert _ _
      rcases this with h | h
      · exact haz h.symm
      · exact hbz h.symm
    have hm := hcross hadj (hub _ hw) hset ⟨hp, by rwa [hpre k hkN.le, htop]⟩
    rw [hpre k hkN.le, htop] at hm
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have ha' := hlt _ haz
    have hb' := hlt _ hbz
    rcases hm with ⟨h₁ | h₁, h₂ | h₂⟩ <;>
    · have := place_injective (by omega) (by omega) (h₁.symm.trans h₂)
      omega

end Drawing

/-! ### Paths and dumbbells on the line -/

/-- A sequence of places, each seeing the next, takes every base place between two of its terms. -/
private theorem visits {D : ℕ → Bool} {x : ℕ → ℕ} {s u c : ℕ} (hsu : s ≤ u)
    (hx : ∀ i, s ≤ i → i < u → Sees D (x i) (x (i + 1))) (hc : D c = false)
    (h : x s ≤ c ∧ c ≤ x u ∨ x u ≤ c ∧ c ≤ x s) : ∃ i, s ≤ i ∧ i ≤ u ∧ x i = c := by
  by_contra hne
  push Not at hne
  have key : ∀ i, s ≤ i → i ≤ u → (x s < c ↔ x i < c) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => Iff.rfl
    | succ i hi ih =>
      intro hiu
      rw [ih (by omega)]
      have h₁ := hne i hi (by omega)
      have h₂ := hne (i + 1) (by omega) hiu
      have h₃ := (hx i hi (by omega)).2 c
      rw [hc] at h₃
      constructor <;> intro h <;> by_contra h' <;> exact absurd (h₃ (by omega)) (by simp)
  have := key u hsu le_rfl
  have := hne s le_rfl hsu
  have := hne u hsu le_rfl
  omega

/-- Three places that see each other are a dent and its two neighbours. -/
private theorem triangle {D : ℕ → Bool} (hD : Sparse D) {p q r : ℕ} (hpq : Sees D p q)
    (hqr : Sees D q r) (hpr : Sees D p r) :
    ∃ b, 0 < b ∧ D b = true ∧ ∀ c, b ≤ c + 1 ∧ c ≤ b + 1 ↔ c = p ∨ c = q ∨ c = r := by
  have key {i j : ℕ} (h : Sees D i j) : (i = j + 1 ∨ j = i + 1) ∨
      j = i + 2 ∧ D (i + 1) = true ∨ i = j + 2 ∧ D (j + 1) = true := by
    rcases lt_or_gt_of_ne h.1 with hij | hij
    · exact (h.cases hD hij).elim (fun h => .inl (.inr h)) fun h => .inr (.inl ⟨h.1, h.2.1⟩)
    · exact (h.symm.cases hD hij).elim (fun h => .inl (.inl h)) fun h => .inr (.inr ⟨h.1, h.2.1⟩)
  have := hpq.1
  have := hqr.1
  have := hpr.1
  rcases key hpq with h₁ | ⟨h₁, hd⟩ | ⟨h₁, hd⟩ <;>
    rcases key hqr with h₂ | ⟨h₂, hd'⟩ | ⟨h₂, hd'⟩ <;>
    rcases key hpr with h₃ | ⟨h₃, hd''⟩ | ⟨h₃, hd''⟩ <;> first
    | omega
    | exact ⟨_, Nat.succ_pos _, hd, fun c => by omega⟩
    | exact ⟨_, Nat.succ_pos _, hd', fun c => by omega⟩
    | exact ⟨_, Nat.succ_pos _, hd'', fun c => by omega⟩

private theorem div_mod_eq {W q r : ℕ} (h : r < W) : (q * W + r) / W = q ∧ (q * W + r) % W = r :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by ring, h⟩

private theorem split_unique {W q r q' r' : ℕ} (hr : r < W) (hr' : r' < W)
    (h : q * W + r = q' * W + r') : q = q' ∧ r = r' :=
  ⟨(div_mod_eq hr).1.symm.trans (h ▸ (div_mod_eq hr').1),
    (div_mod_eq (q := q) hr).2.symm.trans (h ▸ (div_mod_eq hr').2)⟩

/-- The dents come in pairs, one in each active window of width `2 * m + 10`. The pair of window
`q` is at distance `q % m + 3`. -/
private def Paired (m : ℕ) (act : ℕ → Prop) (D : ℕ → Bool) : Prop :=
  ∀ c, D c = true ↔
    ∃ q, act q ∧ (c = q * (2 * m + 10) + 1 ∨ c = q * (2 * m + 10) + (q % m + 4))

/-- In a window, only the places at offsets `1` and `q % m + 4` can be dents. -/
private theorem Paired.base {m : ℕ} {act : ℕ → Prop} {D : ℕ → Bool} (h : Paired m act D)
    (hm : 0 < m) {q r : ℕ} (hr : r < 2 * m + 10) (h₁ : r ≠ 1) (h₂ : r ≠ q % m + 4) :
    D (q * (2 * m + 10) + r) = false := by
  rw [← Bool.not_eq_true, h]
  rintro ⟨q', -, h' | h'⟩
  · exact h₁ (split_unique hr (by omega) h').2
  · have := Nat.mod_lt q' hm
    obtain ⟨rfl, h'⟩ := split_unique hr (by omega) h'
    exact h₂ h'

private theorem Paired.sparse {m : ℕ} {act : ℕ → Prop} {D : ℕ → Bool} (h : Paired m act D)
    (hm : 0 < m) : Sparse D := fun k hk => by
  obtain ⟨q, -, rfl | rfl⟩ := (h k).mp hk
  · exact h.base hm (q := q) (r := 2) (by omega) (by omega) (by omega)
  · have := Nat.mod_lt q hm
    exact h.base hm (q := q) (r := q % m + 5) (by omega) (by omega) (by omega)

/-- The case of `dumbbell` in which the dent `b` of the first triangle precedes the dent `b'` of the
last one. -/
private theorem dumbbell_sorted {m e : ℕ} (he : e < m) {act : ℕ → Prop} {D : ℕ → Bool}
    (h : Paired m act D) {x : ℕ → ℕ} (hx : ∀ i, i + 1 < e + 6 → Sees D (x i) (x (i + 1)))
    (hinj : ∀ i < e + 6, ∀ j < e + 6, x i = x j → i = j) {b b' : ℕ} (hb₀ : 0 < b)
    (hb : D b = true) (hb' : D b' = true)
    (tb : ∀ c, b ≤ c + 1 ∧ c ≤ b + 1 ↔ c = x 0 ∨ c = x 1 ∨ c = x 2)
    (tb' : ∀ c, b' ≤ c + 1 ∧ c ≤ b' + 1 ↔ c = x (e + 3) ∨ c = x (e + 4) ∨ c = x (e + 5))
    (hlt : b < b') : ∃ q, act q ∧ q % m = e ∧ ∃ i < e + 6, x i = q * (2 * m + 10) := by
  have hm : 0 < m := by omega
  have hD := h.sparse hm
  have first {c : ℕ} (hc : b ≤ c + 1 ∧ c ≤ b + 1) : ∃ i ≤ 2, x i = c := by
    rcases (tb c).mp hc with h | h | h
    exacts [⟨0, by omega, h.symm⟩, ⟨1, by omega, h.symm⟩, ⟨2, by omega, h.symm⟩]
  have last {c : ℕ} (hc : b' ≤ c + 1 ∧ c ≤ b' + 1) : ∃ i, e + 3 ≤ i ∧ i < e + 6 ∧ x i = c := by
    rcases (tb' c).mp hc with h | h | h
    exacts [⟨e + 3, by omega, by omega, h.symm⟩, ⟨e + 4, by omega, by omega, h.symm⟩,
      ⟨e + 5, by omega, by omega, h.symm⟩]
  have x₂ := (tb (x 2)).mpr (.inr (.inr rfl))
  have x₃ := (tb' (x (e + 3))).mpr (.inl rfl)
  have hsep : b + 2 < b' := by
    by_contra hh
    obtain ⟨i, hi, h₁⟩ := first (c := b' - 1) (by omega)
    obtain ⟨j, hj, hj', h₂⟩ := last (c := b' - 1) (by omega)
    have := hinj i (by omega) j hj' (h₁.trans h₂.symm)
    omega
  -- Every base place from `b - 1` to `b' + 1` is taken.
  have taken (c : ℕ) (h₁ : b ≤ c + 1) (h₂ : c ≤ b' + 1) (hc : D c = false) :
      ∃ i < e + 6, x i = c := by
    by_cases h₃ : c ≤ b + 1
    · obtain ⟨i, hi, h⟩ := first ⟨h₁, h₃⟩
      exact ⟨i, by omega, h⟩
    by_cases h₄ : b' ≤ c + 1
    · obtain ⟨i, -, hi, h⟩ := last ⟨h₄, h₂⟩
      exact ⟨i, hi, h⟩
    obtain ⟨i, -, hi, h⟩ := visits (s := 2) (u := e + 3) (by omega)
      (fun i _ hi => hx i (by omega)) hc (.inl ⟨by omega, by omega⟩)
    exact ⟨i, by omega, h⟩
  -- Nothing outside that interval is taken.
  have inside (i : ℕ) (hi : i < e + 6) : b ≤ x i + 1 ∧ x i ≤ b' + 1 := by
    rcases (by omega : i ≤ 2 ∨ e + 3 ≤ i ∨ 2 < i ∧ i < e + 3) with h' | h' | ⟨h₁, h₂⟩
    · have := (tb (x i)).mpr (by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp)
      omega
    · have := (tb' (x i)).mpr (by
        rcases (by omega : i = e + 3 ∨ i = e + 4 ∨ i = e + 5) with rfl | rfl | rfl <;> simp)
      omega
    · constructor
      · by_contra hlo
        have hbase : D (b - 1) = false := by
          by_contra hh
          have := hD (b - 1) (by simpa using hh)
          rw [Nat.sub_add_cancel hb₀, hb] at this
          exact absurd this (by simp)
        obtain ⟨j, hj, hj', hj₁⟩ := visits (s := i) (u := e + 3) (by omega)
          (fun i _ hi => hx i (by omega)) hbase (.inl ⟨by omega, by omega⟩)
        obtain ⟨l, hl, hl'⟩ := first (c := b - 1) (by omega)
        have := hinj j (by omega) l (by omega) (hj₁.trans hl'.symm)
        omega
      · by_contra hhi
        obtain ⟨j, hj, hj', hj₁⟩ := visits (s := 2) (u := i) (by omega)
          (fun i _ hi => hx i (by omega)) (hD b' hb') (.inl ⟨by omega, by omega⟩)
        obtain ⟨l, hl, hl₁, hl'⟩ := last (c := b' + 1) (by omega)
        have := hinj j (by omega) l (by omega) (hj₁.trans hl'.symm)
        omega
  obtain ⟨q, hq, hbq⟩ := (h b).mp hb
  obtain ⟨q', -, hbq'⟩ := (h b').mp hb'
  have hqm := Nat.mod_lt q hm
  have hqm' := Nat.mod_lt q' hm
  have hinj' : Set.InjOn x (Finset.range (e + 6)) := fun i hi j hj hij =>
    hinj i (by simpa using hi) j (by simpa using hj) hij
  rcases lt_trichotomy q q' with hqq | rfl | hqq
  · -- The run of base places at the end of window `q` is longer than the sequence.
    have hw := Nat.mul_le_mul_right (2 * m + 10) hqq
    rw [Nat.succ_mul] at hw
    have hsub : Finset.Ico (q * (2 * m + 10) + (m + 4)) (q * (2 * m + 10) + (2 * m + 10)) ⊆
        (Finset.range (e + 6)).image x := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      have hbase := h.base (q := q) (r := c - q * (2 * m + 10)) hm (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel' (by omega)] at hbase
      obtain ⟨i, hi, hxi⟩ := taken c (by omega) (by omega) hbase
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, hxi⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Ico, Finset.card_image_of_injOn hinj', Finset.card_range] at this
    omega
  · have h₁ : b = q * (2 * m + 10) + 1 := by omega
    have h₂ : b' = q * (2 * m + 10) + (q % m + 4) := by omega
    have heq : (Finset.range (e + 6)).image x =
        Finset.Ico (q * (2 * m + 10)) (q * (2 * m + 10) + (q % m + 6)) := by
      ext c
      rw [Finset.mem_image, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have := inside i (Finset.mem_range.mp hi)
        omega
      · intro hc
        have hex : ∃ i < e + 6, x i = c := by
          by_cases hc₁ : c = b
          · obtain ⟨i, hi, h'⟩ := first (c := c) (by omega)
            exact ⟨i, by omega, h'⟩
          by_cases hc₂ : c = b'
          · obtain ⟨i, -, hi, h'⟩ := last (c := c) (by omega)
            exact ⟨i, hi, h'⟩
          have hbase := h.base (q := q) (r := c - q * (2 * m + 10)) hm (by omega) (by omega)
            (by omega)
          rw [Nat.add_sub_cancel' (by omega)] at hbase
          exact taken c (by omega) (by omega) hbase
        obtain ⟨i, hi, h'⟩ := hex
        exact ⟨i, Finset.mem_range.mpr hi, h'⟩
    have hcard := congrArg Finset.card heq
    rw [Nat.card_Ico, Finset.card_image_of_injOn hinj', Finset.card_range] at hcard
    obtain ⟨i, hi, h'⟩ := first (c := q * (2 * m + 10)) (by omega)
    exact ⟨q, hq, by omega, i, by omega, h'⟩
  · have hw := Nat.mul_le_mul_right (2 * m + 10) hqq
    rw [Nat.succ_mul] at hw
    omega

/-- A dumbbell, a path on `e + 6` vertices whose first three and last three vertices form
triangles, only fits on the two dents of an active window at distance `e + 3`. -/
private theorem dumbbell {m e : ℕ} (he : e < m) {act : ℕ → Prop} {D : ℕ → Bool}
    (h : Paired m act D) {x : ℕ → ℕ} (hx : ∀ i, i + 1 < e + 6 → Sees D (x i) (x (i + 1)))
    (hinj : ∀ i < e + 6, ∀ j < e + 6, x i = x j → i = j) (h₀ : Sees D (x 0) (x 2))
    (h₁ : Sees D (x (e + 3)) (x (e + 5))) :
    ∃ q, act q ∧ q % m = e ∧ ∃ i < e + 6, x i = q * (2 * m + 10) := by
  have hD := h.sparse (by omega : 0 < m)
  obtain ⟨b, hb₀, hb, tb⟩ := triangle hD (hx 0 (by omega)) (hx 1 (by omega)) h₀
  obtain ⟨b', hb₀', hb', tb'⟩ := triangle hD (hx (e + 3) (by omega)) (hx (e + 4) (by omega)) h₁
  rcases lt_trichotomy b b' with hlt | rfl | hlt
  · exact dumbbell_sorted he h hx hinj hb₀ hb hb' tb tb' hlt
  · have h₂ := (tb b).mp (by omega)
    have h₃ := (tb' b).mp (by omega)
    rcases h₂ with h₂ | h₂ | h₂ <;> rcases h₃ with h₃ | h₃ | h₃ <;>
    · have := hinj _ (by omega) _ (by omega) (h₂.symm.trans h₃)
      omega
  · -- Read the dumbbell from its other end.
    have hsub (i : ℕ) (hi : i < e + 6) : e + 5 - i < e + 6 := by omega
    obtain ⟨q, hq, hqe, i, hi, hxi⟩ := dumbbell_sorted he h (x := fun i => x (e + 5 - i))
      (fun i hi => by
        have := (hx (e + 5 - (i + 1)) (by omega)).symm
        rwa [show e + 5 - (i + 1) + 1 = e + 5 - i by omega] at this)
      (fun i hi j hj hij => by
        have := hinj _ (hsub i hi) _ (hsub j hj) hij
        omega)
      hb₀' hb' hb
      (fun c => (tb' c).trans (by
        simp only [Nat.sub_zero, show e + 5 - 1 = e + 4 by omega, show e + 5 - 2 = e + 3 by omega]
        tauto))
      (fun c => (tb c).trans (by
        simp only [show e + 5 - (e + 3) = 2 by omega, show e + 5 - (e + 4) = 1 by omega,
          show e + 5 - (e + 5) = 0 by omega]
        tauto)) hlt
    exact ⟨q, hq, hqe, _, hsub i hi, hxi⟩

/-- A path on `P + C` vertices takes all base places of a block `[a * P, a * P + C)`, `1 ≤ a`. -/
private theorem path_covers {D : ℕ → Bool} {P C n : ℕ} (hP : 0 < P) (hC : 0 < C) {x : ℕ → ℕ}
    (hx : ∀ i, i + 1 < P + C → Sees D (x i) (x (i + 1)))
    (hinj : ∀ i < P + C, ∀ j < P + C, x i = x j → i = j)
    (hN : ∀ i < P + C, x i < (n + 1) * P) :
    ∃ a, 1 ≤ a ∧ a ≤ n ∧
      ∀ c, a * P ≤ c → c < a * P + C → D c = false → ∃ i < P + C, x i = c := by
  let A := (Finset.range (P + C)).image x
  have hA : A.Nonempty := ⟨x 0, Finset.mem_image_of_mem x (Finset.mem_range.mpr (by omega))⟩
  have hcard : A.card = P + C := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj hij => hinj i (by simpa using hi) j (by simpa using hj) hij
  obtain ⟨i₀, hi₀, hlo⟩ := Finset.mem_image.mp (A.min'_mem hA)
  obtain ⟨i₁, hi₁, hhi⟩ := Finset.mem_image.mp (A.max'_mem hA)
  rw [Finset.mem_range] at hi₀ hi₁
  have hsub : A ⊆ Finset.Icc (A.min' hA) (A.max' hA) := fun c hc =>
    Finset.mem_Icc.mpr ⟨A.min'_le c hc, A.le_max' c hc⟩
  have hlen := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at hlen
  rw [← hlo, ← hhi] at hlen
  have hdiv := Nat.div_add_mod (x i₀ - 1) P
  have hmod := Nat.mod_lt (x i₀ - 1) hP
  obtain ⟨a, ha⟩ : ∃ a, (x i₀ - 1) / P = a := ⟨_, rfl⟩
  rw [ha] at hdiv
  have hmul : (a + 1) * P = P * a + P := by ring
  have h₁ : x i₀ ≤ (a + 1) * P := by omega
  have h₂ : (a + 1) * P + C ≤ x i₁ + 1 := by
    rcases Nat.eq_zero_or_pos (x i₀) with h | h
    · have h₀ : a = 0 := by rw [← ha, h]; simp
      rw [h₀] at hmul ⊢
      omega
    · omega
  refine ⟨a + 1, by omega, ?_, fun c hc hc' hD => ?_⟩
  · have := hN i₁ hi₁
    have : (a + 1) * P < (n + 1) * P := by omega
    have := lt_of_mul_lt_mul_right this (Nat.zero_le P)
    omega
  · rcases le_total i₀ i₁ with hle | hle
    · obtain ⟨i, -, hi, h⟩ := visits hle (fun i _ hi => hx i (by omega)) hD
        (.inl ⟨by omega, by omega⟩)
      exact ⟨i, by omega, h⟩
    · obtain ⟨i, -, hi, h⟩ := visits hle (fun i _ hi => hx i (by omega)) hD
        (.inr ⟨by omega, by omega⟩)
      exact ⟨i, by omega, h⟩

/-! ### Set cover as an arrangement of paths and dumbbells -/

/-- The windows of element `e` in the block of set `a`, for the incident pairs `(a, e)`. -/
private def Active (m n : ℕ) (inc : ℕ → ℕ → Prop) (q : ℕ) : Prop :=
  ∃ a e, 1 ≤ a ∧ a ≤ n ∧ e < m ∧ inc a e ∧ q = a * ((n + 1) * m) + e

/-- The length of the block of one set: one window for each of the `m` elements. -/
private def block (m : ℕ) : ℕ := m * (2 * m + 10)

/-- The distance between the starts of consecutive blocks. -/
private def period (m n : ℕ) : ℕ := (n + 1) * block m

/-- The number of vertices of a long path. -/
private def long (m n : ℕ) : ℕ := period m n + block m

/-- Whether `y` and `y + 1` are consecutive on one of the `r` long paths or on a dumbbell. -/
private def link (m n r y : ℕ) : Bool :=
  if y < r * long m n then decide (y % long m n + 1 < long m n)
  else decide ((y - r * long m n) / (2 * m + 10) < m) &&
    decide ((y - r * long m n) % (2 * m + 10) < (y - r * long m n) / (2 * m + 10) + 5)

/-- Whether `y` and `y + 2` are ends of an end triangle of a dumbbell. -/
private def chord (m n r y : ℕ) : Bool :=
  if y < r * long m n then false
  else decide ((y - r * long m n) / (2 * m + 10) < m) &&
    (decide ((y - r * long m n) % (2 * m + 10) = 0) ||
      decide ((y - r * long m n) % (2 * m + 10) = (y - r * long m n) / (2 * m + 10) + 3))

/-- The edges of the `r` long paths and of the `m` dumbbells. -/
private def tokens (m n r : ℕ) : List (ℕ × ℕ) :=
  ((List.range ((n + 1) * period m n)).filter (link m n r)).map (fun y => (y, y + 1)) ++
    ((List.range ((n + 1) * period m n)).filter (chord m n r)).map (fun y => (y, y + 2))

/-- The `r` long paths leave room for the dumbbells. -/
private theorem room {m n r : ℕ} (hr : r ≤ n) :
    r * long m n + block m ≤ (n + 1) * period m n := by
  have h₁ := Nat.mul_le_mul_right (long m n) hr
  have h₂ : (n + 1) * period m n = n * long m n + block m := by
    unfold long period
    ring
  omega

private theorem long_lt {Q r j o : ℕ} (hj : j < r) (ho : o < Q) : j * Q + o < r * Q := by
  have h := Nat.mul_le_mul_right Q hj
  rw [Nat.succ_mul] at h
  omega

private theorem mem_tokens_long {m n r j o : ℕ} (hr : r ≤ n) (hj : j < r) (ho : o + 1 < long m n) :
    (j * long m n + o, j * long m n + o + 1) ∈ tokens m n r := by
  have h₁ := long_lt hj ho
  have h₂ := room (m := m) hr
  refine List.mem_append_left _ (List.mem_map.mpr ⟨j * long m n + o, ?_, rfl⟩)
  rw [List.mem_filter, List.mem_range, link, ite_eq_left (by omega),
    (div_mod_eq (by omega : o < long m n)).2]
  exact ⟨by omega, by simpa using ho⟩

private theorem short_lt {m e o : ℕ} (he : e < m) (ho : o < 2 * m + 10) :
    e * (2 * m + 10) + o < block m := by
  exact long_lt he ho

private theorem mem_tokens_short {m n r e o : ℕ} (hr : r ≤ n) (he : e < m) (ho : o + 1 < e + 6) :
    (r * long m n + (e * (2 * m + 10) + o), r * long m n + (e * (2 * m + 10) + o) + 1) ∈
      tokens m n r := by
  have h₁ := short_lt he (by omega : o < 2 * m + 10)
  have h₂ := room (m := m) hr
  refine List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
  obtain ⟨h₃, h₄⟩ := div_mod_eq (q := e) (by omega : o < 2 * m + 10)
  rw [List.mem_filter, List.mem_range, link, ite_eq_right (by omega), Nat.add_sub_cancel_left,
    h₃, h₄]
  exact ⟨by omega, by simp; omega⟩

private theorem mem_tokens_chord {m n r e o : ℕ} (hr : r ≤ n) (he : e < m)
    (ho : o = 0 ∨ o = e + 3) :
    (r * long m n + (e * (2 * m + 10) + o), r * long m n + (e * (2 * m + 10) + o) + 2) ∈
      tokens m n r := by
  have h₁ := short_lt he (by omega : o < 2 * m + 10)
  have h₂ := room (m := m) hr
  refine List.mem_append_right _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)
  obtain ⟨h₃, h₄⟩ := div_mod_eq (q := e) (by omega : o < 2 * m + 10)
  rw [List.mem_filter, List.mem_range, chord, ite_eq_right (by omega), Nat.add_sub_cancel_left,
    h₃, h₄]
  exact ⟨by omega, by simp; omega⟩

/-- Where the window of element `e` in the block of set `a` starts. -/
private theorem start_eq (m n a e : ℕ) :
    (a * ((n + 1) * m) + e) * (2 * m + 10) = a * period m n + e * (2 * m + 10) := by
  unfold period block
  ring

/-- **From arrangements to covers.** The `r` long paths take the blocks of `r` different sets, and
the dumbbell of an element lies in the block of another set containing it. -/
private theorem cover_of_arrangement {m n r : ℕ} (hm : 0 < m) (hr : r ≤ n) {inc : ℕ → ℕ → Prop}
    {D : ℕ → Bool} (hD : Paired m (Active m n inc) D) {t : ℕ → ℕ}
    (ht : ∀ y < (n + 1) * period m n, t y < (n + 1) * period m n)
    (hinj : ∀ y < (n + 1) * period m n, ∀ z < (n + 1) * period m n, t y = t z → y = z)
    (hn : ∀ e ∈ tokens m n r, Sees D (t e.1) (t e.2)) :
    ∃ S ⊆ Finset.Icc 1 n, S.card = n - r ∧ ∀ e < m, ∃ a ∈ S, inc a e := by
  have hC : 0 < block m := by unfold block; positivity
  have hP : 0 < period m n := by unfold period; positivity
  have hroom := room (m := m) hr
  have hlong {j o : ℕ} (hj : j < r) (ho : o < long m n) : j * long m n + o < r * long m n :=
    long_lt hj ho
  have hstart (a e : ℕ) : D (a * period m n + e * (2 * m + 10)) = false := by
    have := hD.base hm (q := a * ((n + 1) * m) + e) (r := 0) (by omega) (by omega) (by omega)
    rwa [Nat.add_zero, start_eq] at this
  -- Each long path takes a block.
  have hpath (j : ℕ) (hj : j < r) : ∃ a, 1 ≤ a ∧ a ≤ n ∧ ∀ c, a * period m n ≤ c →
      c < a * period m n + block m → D c = false → ∃ i < long m n, t (j * long m n + i) = c :=
    path_covers hP hC (x := fun i => t (j * long m n + i))
      (fun i hi => hn _ (mem_tokens_long hr hj hi))
      (fun i hi i' hi' h => by
        have := hinj _ (by have := hlong hj hi; omega) _ (by have := hlong hj hi'; omega) h
        omega)
      (fun i hi => ht _ (by have := hlong hj hi; omega))
  choose! A hA₁ hAn hA using hpath
  have hAinj : Set.InjOn A (Finset.range r) := by
    intro j hj j' hj' h
    rw [Finset.mem_coe, Finset.mem_range] at hj hj'
    have hs := hstart (A j) 0
    rw [Nat.zero_mul, Nat.add_zero] at hs
    obtain ⟨i, hi, h₁⟩ := hA j hj _ le_rfl (by omega) hs
    obtain ⟨i', hi', h₂⟩ := hA j' hj' (A j * period m n) (by rw [h]) (by rw [h]; omega) hs
    have := hinj _ (by have := hlong hj hi; omega) _ (by have := hlong hj' hi'; omega)
      (h₁.trans h₂.symm)
    exact (split_unique hi hi' this).1
  refine ⟨Finset.Icc 1 n \ (Finset.range r).image A, Finset.sdiff_subset, ?_, fun e he => ?_⟩
  · rw [Finset.card_sdiff_of_subset, Nat.card_Icc, Finset.card_image_of_injOn hAinj,
      Finset.card_range]
    · omega
    · intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_range] at hj
      exact Finset.mem_Icc.mpr ⟨hA₁ j hj, hAn j hj⟩
  · have hshort (i : ℕ) (hi : i < e + 6) : e * (2 * m + 10) + i < block m :=
      short_lt he (by omega)
    obtain ⟨q, ⟨a, e', ha₁, han, he', hinc, rfl⟩, hqe, i, hi, hxi⟩ :=
      dumbbell he hD (x := fun i => t (r * long m n + (e * (2 * m + 10) + i)))
        (fun i hi => hn _ (mem_tokens_short hr he hi))
        (fun i hi i' hi' h => by
          have := hinj _ (by have := hshort i hi; omega) _ (by have := hshort i' hi'; omega) h
          omega)
        (hn _ (mem_tokens_chord hr he (.inl rfl))) (hn _ (mem_tokens_chord hr he (.inr rfl)))
    obtain rfl : e' = e := by
      rwa [show a * ((n + 1) * m) + e' = a * (n + 1) * m + e' by ring, (div_mod_eq he').2] at hqe
    refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁, han⟩, fun h => ?_⟩, hinc⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_range] at hj
    have hlt := short_lt he (by omega : 0 < 2 * m + 10)
    obtain ⟨i', hi', h'⟩ := hA j hj (A j * period m n + e' * (2 * m + 10)) (by omega) (by omega)
      (hstart _ _)
    rw [start_eq] at hxi
    have := hinj _ (by have := hlong hj hi'; omega) _ (by have := hshort i hi; omega)
      (h'.trans hxi.symm)
    have := hlong hj hi'
    omega

/-- Where a vertex of a long path or a dumbbell goes: long path `j` around the block of set `g j`,
and the dumbbell of element `e` onto its window in the block of set `u e`. -/
private def goal (m n r : ℕ) (g u : ℕ → ℕ) (y : ℕ) : ℕ :=
  if y < r * long m n then (g (y / long m n) - 1) * long m n + block m + y % long m n
  else u ((y - r * long m n) / (2 * m + 10)) * period m n + (y - r * long m n)

/-- The vertices of the long paths and of the dumbbells. -/
private def OnToken (m n r y : ℕ) : Prop :=
  y < r * long m n ∨ r * long m n ≤ y ∧ (y - r * long m n) / (2 * m + 10) < m ∧
    (y - r * long m n) % (2 * m + 10) < (y - r * long m n) / (2 * m + 10) + 6

private theorem goal_long {m n r : ℕ} (g u : ℕ → ℕ) {j o : ℕ} (hj : j < r) (ho : o < long m n) :
    goal m n r g u (j * long m n + o) = (g j - 1) * long m n + block m + o := by
  rw [goal, ite_eq_left (long_lt hj ho), (div_mod_eq ho).1, (div_mod_eq ho).2]

private theorem goal_short {m n r : ℕ} (g u : ℕ → ℕ) {e o : ℕ} (ho : o < 2 * m + 10) :
    goal m n r g u (r * long m n + (e * (2 * m + 10) + o)) =
      u e * period m n + (e * (2 * m + 10) + o) := by
  rw [goal, ite_eq_right (by omega), Nat.add_sub_cancel_left, (div_mod_eq ho).1]

private theorem OnToken.cases {m n r y : ℕ} (h : OnToken m n r y) :
    (∃ j o, j < r ∧ o < long m n ∧ y = j * long m n + o) ∨
      ∃ e o, e < m ∧ o < e + 6 ∧ y = r * long m n + (e * (2 * m + 10) + o) := by
  rcases h with h | ⟨h, he, ho⟩
  · have hQ : 0 < long m n := Nat.pos_of_ne_zero fun h₀ => by simp [h₀] at h
    refine .inl ⟨y / long m n, y % long m n, (Nat.div_lt_iff_lt_mul hQ).mpr h, Nat.mod_lt _ hQ, ?_⟩
    rw [Nat.mul_comm, Nat.div_add_mod]
  · refine .inr ⟨_, _, he, ho, ?_⟩
    rw [Nat.mul_comm (_ / _), Nat.div_add_mod]
    omega

private theorem onToken_long {m n r j o : ℕ} (hj : j < r) (ho : o < long m n) :
    OnToken m n r (j * long m n + o) := .inl (long_lt hj ho)

private theorem onToken_short {m n r e o : ℕ} (he : e < m) (ho : o < e + 6) :
    OnToken m n r (r * long m n + (e * (2 * m + 10) + o)) := by
  refine .inr ⟨by omega, ?_⟩
  rw [Nat.add_sub_cancel_left, (div_mod_eq (by omega)).1, (div_mod_eq (by omega)).2]
  exact ⟨he, ho⟩

/-- The two kinds of edges: along a long path or a dumbbell, and across an end triangle. -/
private theorem tokens_cases {m n r : ℕ} {e : ℕ × ℕ} (h : e ∈ tokens m n r) :
    (∃ j o, j < r ∧ o + 1 < long m n ∧ e = (j * long m n + o, j * long m n + (o + 1))) ∨
      (∃ a o, a < m ∧ o + 1 < a + 6 ∧ e = (r * long m n + (a * (2 * m + 10) + o),
        r * long m n + (a * (2 * m + 10) + (o + 1)))) ∨
      ∃ a o, a < m ∧ (o = 0 ∨ o = a + 3) ∧ e = (r * long m n + (a * (2 * m + 10) + o),
        r * long m n + (a * (2 * m + 10) + (o + 2))) := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    have hl := (List.mem_filter.mp hy).2
    by_cases hlt : y < r * long m n
    · rw [link, ite_eq_left hlt, decide_eq_true_eq] at hl
      obtain ⟨j, o, hj, ho, rfl⟩ | ⟨e, o, he, ho, rfl⟩ := OnToken.cases (.inl hlt)
      · rw [(div_mod_eq ho).2] at hl
        exact .inl ⟨j, o, hj, hl, rfl⟩
      · omega
    · rw [link, ite_eq_right hlt, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hl
      obtain ⟨j, o, hj, ho, rfl⟩ | ⟨e, o, he, ho, rfl⟩ :=
        OnToken.cases (m := m) (n := n) (r := r) (y := y) (.inr ⟨by omega, hl.1, by omega⟩)
      · exact (hlt (long_lt hj ho)).elim
      · rw [Nat.add_sub_cancel_left, (div_mod_eq (by omega)).1, (div_mod_eq (by omega)).2] at hl
        exact .inr (.inl ⟨e, o, he, by omega, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    have hl := (List.mem_filter.mp hy).2
    have hlt : ¬y < r * long m n := fun h => by simp [chord, h] at hl
    rw [chord, ite_eq_right hlt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      decide_eq_true_eq, decide_eq_true_eq] at hl
    obtain ⟨he, ho⟩ := hl
    refine .inr (.inr ⟨(y - r * long m n) / (2 * m + 10), (y - r * long m n) % (2 * m + 10), he, ho,
      ?_⟩)
    have := Nat.div_add_mod (y - r * long m n) (2 * m + 10)
    rw [Nat.mul_comm] at this
    exact Prod.ext (by simp only; omega) (by simp only; omega)

/-- **From covers to arrangements.** Put the long paths around the blocks of `r` sets outside the
cover and every dumbbell into the block of a set of the cover, and fill the other places. -/
private theorem arrangement_of_cover {m n r : ℕ} {inc : ℕ → ℕ → Prop} {D : ℕ → Bool}
    (hD : Paired m (Active m n inc) D) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 n)
    (hr : r + S.card ≤ n) (hcov : ∀ e < m, ∃ a ∈ S, inc a e) :
    ∃ t : ℕ → ℕ, (∀ y < (n + 1) * period m n, t y < (n + 1) * period m n) ∧
      (∀ y < (n + 1) * period m n, ∀ z < (n + 1) * period m n, t y = t z → y = z) ∧
      ∀ e ∈ tokens m n r, Sees D (t e.1) (t e.2) := by
  classical
  have hroom := room (m := m) (by omega : r ≤ n)
  obtain ⟨g⟩ : Nonempty (Fin r ↪ (Finset.Icc 1 n \ S : Finset ℕ)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_sdiff_of_subset hS, Nat.card_Icc]
    omega
  choose! u hu hinc using hcov
  let G (j : ℕ) : ℕ := if h : j < r then (g ⟨j, h⟩ : ℕ) else 0
  have hG {j : ℕ} (hj : j < r) : 1 ≤ G j ∧ G j ≤ n ∧ G j ∉ S := by
    have := (g ⟨j, hj⟩).2
    rw [Finset.mem_sdiff, Finset.mem_Icc] at this
    simp only [G, dite_eq_left hj]
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hGi {j j' : ℕ} (hj : j < r) (hj' : j' < r) (h : G j = G j') : j = j' := by
    simp only [G, dite_eq_left hj, dite_eq_left hj'] at h
    exact congrArg Fin.val (g.injective (Subtype.ext h))
  have hu' {e : ℕ} (he : e < m) : 1 ≤ u e ∧ u e ≤ n := Finset.mem_Icc.mp (hS (hu e he))
  -- A long path around block `a` avoids the block of every other set.
  have apart {a b o z : ℕ} (ha : 1 ≤ a ∧ a ≤ n) (ho : o < long m n) (hz : z < block m)
      (h : (a - 1) * long m n + block m + o = b * period m n + z) : a = b := by
    have hsplit : (a - 1) * long m n + long m n = a * long m n := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha.1]
    have hexp (c : ℕ) : c * long m n = c * period m n + c * block m := by unfold long; ring
    rcases lt_trichotomy a b with hlt | h' | hlt
    · have h₁ := Nat.mul_le_mul_right (period m n) hlt
      rw [Nat.succ_mul] at h₁
      have h₂ := Nat.mul_le_mul_right (block m) (Nat.succ_le_succ ha.2)
      rw [Nat.succ_mul] at h₂
      have h₃ := hexp a
      have h₄ : (n + 1) * block m = period m n := rfl
      simp only [Nat.succ_eq_add_one] at h₂
      omega
    · exact h'
    · have h₁ := Nat.mul_le_mul_right (long m n) (Nat.le_sub_one_of_lt hlt)
      have h₂ := hexp b
      omega
  have hinj : Set.InjOn (fun y : Fin ((n + 1) * period m n) => goal m n r G u y)
      (Finset.univ.filter fun y : Fin ((n + 1) * period m n) => OnToken m n r y) := by
    rintro ⟨y, hy⟩ hy' ⟨z, hz⟩ hz' h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy' hz' h
    rw [Fin.mk.injEq]
    rcases hy'.cases with ⟨j, o, hj, ho, rfl⟩ | ⟨e, o, he, ho, rfl⟩ <;>
      rcases hz'.cases with ⟨j', o', hj', ho', rfl⟩ | ⟨e', o', he', ho', rfl⟩
    · rw [goal_long G u hj ho, goal_long G u hj' ho'] at h
      obtain ⟨h₁, rfl⟩ := split_unique ho ho'
        (by omega : (G j - 1) * long m n + o = (G j' - 1) * long m n + o')
      have := hG hj
      have := hG hj'
      rw [hGi hj hj' (by omega)]
    · rw [goal_long G u hj ho, goal_short G u (by omega)] at h
      have := hG hj
      exact absurd (hu e' he') (apart ⟨this.1, this.2.1⟩ ho
        (short_lt he' (by omega)) h ▸ this.2.2)
    · rw [goal_short G u (by omega), goal_long G u hj' ho'] at h
      have := hG hj'
      exact absurd (hu e he) (apart ⟨this.1, this.2.1⟩ ho'
        (short_lt he (by omega)) h.symm ▸ this.2.2)
    · rw [goal_short G u (by omega), goal_short G u (by omega)] at h
      have hz₁ := short_lt he (by omega : o < 2 * m + 10)
      have hz₂ := short_lt he' (by omega : o' < 2 * m + 10)
      have hCP : block m ≤ period m n := Nat.le_mul_of_pos_left _ (by omega)
      rw [(split_unique (hz₁.trans_le hCP) (hz₂.trans_le hCP) h).2]
  have hmaps : (Finset.univ.filter fun y : Fin ((n + 1) * period m n) => OnToken m n r y).image
      (fun y : Fin ((n + 1) * period m n) => goal m n r G u y) ⊆
        Finset.range ((n + 1) * period m n) := by
    intro c hc
    obtain ⟨⟨y, hy⟩, hy', rfl⟩ := Finset.mem_image.mp hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy' ⊢
    rw [Finset.mem_range]
    rcases hy'.cases with ⟨j, o, hj, ho, rfl⟩ | ⟨e, o, he, ho, rfl⟩
    · rw [goal_long G u hj ho]
      have h₁ := hG hj
      have h₂ := long_lt (by omega : G j - 1 < n) ho
      have h₃ := room (m := m) (le_refl n)
      omega
    · rw [goal_short G u (by omega)]
      have h₁ := short_lt he (by omega : o < 2 * m + 10)
      have h₂ := Nat.mul_le_mul_right (period m n) (hu' he).2
      have hCP : block m ≤ period m n := Nat.le_mul_of_pos_left _ (by omega)
      have h₃ : (n + 1) * period m n = n * period m n + period m n := Nat.succ_mul _ _
      omega
  obtain ⟨f, hf⟩ := Finset.exists_equiv_extend_of_card_eq (by simp) hmaps hinj
  let t (y : ℕ) : ℕ := if h : y < (n + 1) * period m n then (f ⟨y, h⟩ : ℕ) else y
  have ht {y : ℕ} (hy : OnToken m n r y) : t y = goal m n r G u y := by
    have hlt : y < (n + 1) * period m n := by
      rcases hy.cases with ⟨j, o, hj, ho, rfl⟩ | ⟨e, o, he, ho, rfl⟩
      · have := long_lt hj ho
        omega
      · have := short_lt he (by omega : o < 2 * m + 10)
        omega
    simp only [t, dite_eq_left hlt]
    exact hf ⟨y, hlt⟩ (by simpa using hy)
  refine ⟨t, fun y hy => ?_, fun y hy z hz h => ?_, fun e he => ?_⟩
  · simp only [t, dite_eq_left hy]
    exact Finset.mem_range.mp (f ⟨y, hy⟩).2
  · simp only [t, dite_eq_left hy, dite_eq_left hz] at h
    exact congrArg Fin.val (f.injective (Subtype.ext h))
  · have next (c : ℕ) : Sees D c (c + 1) := ⟨by omega, fun k hk => by omega⟩
    rcases tokens_cases he with ⟨j, o, hj, ho, rfl⟩ | ⟨a, o, ha, ho, rfl⟩ | ⟨a, o, ha, ho, rfl⟩
    · rw [ht (onToken_long hj (by omega)), ht (onToken_long hj ho), goal_long G u hj (by omega),
        goal_long G u hj ho]
      exact next _
    · rw [ht (onToken_short ha (by omega)), ht (onToken_short ha ho), goal_short G u (by omega),
        goal_short G u (by omega)]
      exact next _
    · rw [ht (onToken_short ha (by omega)), ht (onToken_short ha (by omega)),
        goal_short G u (by omega), goal_short G u (by omega)]
      refine ⟨by omega, fun k hk => ?_⟩
      obtain rfl : k = (u a * ((n + 1) * m) + a) * (2 * m + 10) + (o + 1) := by
        rw [start_eq]
        omega
      refine (hD _).mpr ⟨u a * ((n + 1) * m) + a,
        ⟨u a, a, (hu' ha).1, (hu' ha).2, ha, hinc a ha, rfl⟩, ?_⟩
      rw [show u a * ((n + 1) * m) + a = u a * (n + 1) * m + a by ring, (div_mod_eq ha).2]
      omega

private theorem tokens_lt {m n r : ℕ} (hr : r ≤ n) {e : ℕ × ℕ} (h : e ∈ tokens m n r) :
    e.1 < e.2 ∧ e.2 < (n + 1) * period m n := by
  have hroom := room (m := m) hr
  rcases tokens_cases h with ⟨j, o, hj, ho, rfl⟩ | ⟨a, o, ha, ho, rfl⟩ | ⟨a, o, ha, ho, rfl⟩
  · have := long_lt hj ho
    exact ⟨by simp only; omega, by simp only; omega⟩
  · have := short_lt ha (by omega : o + 1 < 2 * m + 10)
    exact ⟨by simp only; omega, by simp only; omega⟩
  · have := short_lt ha (by omega : o + 2 < 2 * m + 10)
    exact ⟨by simp only; omega, by simp only; omega⟩

private theorem nodup_tokens (m n r : ℕ) : (tokens m n r).Nodup := by
  have hmap (p : ℕ → Bool) (d N : ℕ) :
      (((List.range N).filter p).map fun y => (y, y + d)).Nodup :=
    (List.nodup_range.filter p).map fun a b h => (Prod.mk.injEq .. ▸ h).1
  refine (hmap _ 1 _).append (hmap _ 2 _) fun e h h' => ?_
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp h
  obtain ⟨z, -, hz⟩ := List.mem_map.mp h'
  rw [Prod.mk.injEq] at hz
  omega

private theorem wellFormed_layout {N : ℕ} {D : ℕ → Bool} {F : List (ℕ × ℕ)}
    (hF : ∀ e ∈ F, e.1 < e.2 ∧ e.2 < N) (hnd : F.Nodup) : WellFormed (layout N D F) := by
  have hlt : ∀ e ∈ (layout N D F).1, e.1 < e.2 ∧ e.2 ≤ N := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact ⟨(hF e h).1, (hF e h).2.le⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ⟨List.mem_range.mp hv, le_rfl⟩
  refine ⟨?_, ?_, fun e he => ?_⟩
  · change (((List.range (N + 1)).map (site N D)).map _).Nodup
    rw [List.map_map]
    refine List.Nodup.map_on (fun a ha b hb h => ?_) List.nodup_range
    rw [List.mem_range] at ha hb
    simp only [Function.comp_apply] at h
    exact place_injective (D := D) (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
      (by rw [← point_site, ← point_site, h])
  · refine hnd.append (List.nodup_range.map fun a b h => (Prod.mk.injEq .. ▸ h).1) fun e h h' => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h'
    exact (hF _ h).2.false
  · have h := hlt e he
    rw [length_layout]
    refine ⟨by omega, by omega, by omega, fun h' => ?_⟩
    have := hlt _ h'
    omega

/-! ### Vertex cover -/

/-- The endpoints of the edges, in order. A set of the set cover is a position in this list. -/
private def ends (es : List (ℕ × ℕ)) : List ℕ := es.flatMap fun e => [e.1, e.2]

private theorem length_ends (es : List (ℕ × ℕ)) : (ends es).length = 2 * es.length := by
  simp [ends, List.length_flatMap, Nat.mul_comm]

/-- The endpoint at position `a - 1` is one of the two endpoints of edge `e`. -/
private def Covers (es : List (ℕ × ℕ)) (a e : ℕ) : Prop :=
  ∃ v uv, (ends es)[a - 1]? = some v ∧ es[e]? = some uv ∧ (v = uv.1 ∨ v = uv.2)

/-- The dents: two in the window of edge `e` in the block of position `a`, for each endpoint of
`e` at position `a - 1`. -/
private def dents (es : List (ℕ × ℕ)) : List ℕ :=
  (ends es).zipIdx.flatMap fun v => es.zipIdx.flatMap fun e =>
    if decide (v.1 = e.1.1) || decide (v.1 = e.1.2) then
      [((v.2 + 1) * ((2 * es.length + 1) * es.length) + e.2) * (2 * es.length + 10) + 1,
        ((v.2 + 1) * ((2 * es.length + 1) * es.length) + e.2) * (2 * es.length + 10) + (e.2 + 4)]
    else []

private theorem mem_dents {es : List (ℕ × ℕ)} {c : ℕ} : c ∈ dents es ↔
    ∃ a e, 1 ≤ a ∧ a ≤ 2 * es.length ∧ e < es.length ∧ Covers es a e ∧
      (c = (a * ((2 * es.length + 1) * es.length) + e) * (2 * es.length + 10) + 1 ∨
        c = (a * ((2 * es.length + 1) * es.length) + e) * (2 * es.length + 10) + (e + 4)) := by
  simp only [dents, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨v, p, hv, u, w, e, he, hc⟩
    split_ifs at hc with h
    · have hp := (List.getElem?_eq_some_iff.mp hv).1
      have he' := (List.getElem?_eq_some_iff.mp he).1
      rw [length_ends] at hp
      exact ⟨p + 1, e, by omega, by omega, he', ⟨v, (u, w), by simpa using hv, he,
        by simpa using h⟩, by simpa using hc⟩
    · simp at hc
  · rintro ⟨a, e, ha, ha', he, ⟨v, ⟨u, w⟩, hv, hw, h⟩, hc⟩
    refine ⟨v, a - 1, hv, u, w, e, hw, ?_⟩
    rw [ite_eq_left (by simpa using h), Nat.sub_add_cancel ha]
    simpa using hc

private theorem paired_dents (es : List (ℕ × ℕ)) :
    Paired es.length (Active es.length (2 * es.length) (Covers es))
      (fun c => decide (c ∈ dents es)) := by
  intro c
  rw [decide_eq_true_eq, mem_dents]
  have hmod {a e : ℕ} (he : e < es.length) :
      (a * ((2 * es.length + 1) * es.length) + e) % es.length = e := by
    rw [← Nat.mul_assoc]
    exact (div_mod_eq he).2
  constructor
  · rintro ⟨a, e, ha, ha', he, hinc, h⟩
    exact ⟨_, ⟨a, e, ha, ha', he, hinc, rfl⟩, by rwa [hmod he]⟩
  · rintro ⟨_, ⟨a, e, ha, ha', he, hinc, rfl⟩, h⟩
    exact ⟨a, e, ha, ha', he, hinc, by rwa [hmod he] at h⟩

/-- The instance for the graph with edge list `es` and covers of at most `k` vertices. -/
private def target (es : List (ℕ × ℕ)) (k : ℕ) : PointSetEmbeddabilityInstance :=
  layout ((2 * es.length + 1) * period es.length (2 * es.length))
    (fun c => decide (c ∈ dents es)) (tokens es.length (2 * es.length) (2 * es.length - k))

private theorem target_wellFormed (es : List (ℕ × ℕ)) (k : ℕ) : WellFormed (target es k) :=
  wellFormed_layout (fun _ h => tokens_lt (by omega) h) (nodup_tokens _ _ _)

/-- A vertex cover with at most `k` vertices is a choice of at most `k` positions. -/
private theorem cover_iff {es : List (ℕ × ℕ)} {k : ℕ} :
    (∃ S ⊆ Finset.Icc 1 (2 * es.length), S.card ≤ k ∧ ∀ e < es.length, ∃ a ∈ S, Covers es a e) ↔
      ∃ V : Finset ℕ, V.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ V ∨ e.2 ∈ V := by
  constructor
  · rintro ⟨S, -, hcard, h⟩
    refine ⟨S.image fun a => (ends es).getD (a - 1) 0, Finset.card_image_le.trans hcard, ?_⟩
    intro uv huv
    obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp huv
    obtain ⟨a, ha, v, uv, hv, huv, hinc⟩ := h e he
    rw [List.getElem?_eq_getElem he, Option.some.injEq] at huv
    subst huv
    have hmem : v ∈ S.image fun a => (ends es).getD (a - 1) 0 :=
      Finset.mem_image.mpr ⟨a, ha, by simp [List.getD, hv]⟩
    rcases hinc with h | h
    · exact .inl (h ▸ hmem)
    · exact .inr (h ▸ hmem)
  · rintro ⟨V, hcard, h⟩
    refine ⟨(V.filter (· ∈ ends es)).image fun v => (ends es).idxOf v + 1, ?_,
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcard), ?_⟩
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have := List.idxOf_lt_length_of_mem (Finset.mem_filter.mp hv).2
      rw [length_ends] at this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro e he
      have hmem := List.getElem_mem he
      have key (v : ℕ) (hv : v ∈ V) (h : v = es[e].1 ∨ v = es[e].2) :
          ∃ a ∈ (V.filter (· ∈ ends es)).image fun v => (ends es).idxOf v + 1, Covers es a e := by
        have hv' : v ∈ ends es := List.mem_flatMap.mpr ⟨_, hmem, by simpa using h⟩
        exact ⟨_, Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, hv'⟩, rfl⟩, v, es[e],
          by simpa using List.getElem?_idxOf hv', List.getElem?_eq_getElem he, h⟩
      rcases h _ hmem with h | h
      · exact key _ h (.inl rfl)
      · exact key _ h (.inr rfl)

/-- The first places of the line, before the block of set `1`, hold no dent. -/
private theorem no_dents {es : List (ℕ × ℕ)} {c : ℕ}
    (hc : c < period es.length (2 * es.length)) : decide (c ∈ dents es) = false := by
  rw [decide_eq_false_iff_not, mem_dents]
  rintro ⟨a, e, ha, -, -, -, h⟩
  rw [start_eq] at h
  have := Nat.le_mul_of_pos_left (period es.length (2 * es.length)) ha
  omega

/-- If there is an edge, there are at least four dents and at least four base places. -/
private theorem four_places {es : List (ℕ × ℕ)} (hes : 0 < es.length) (b : Bool) :
    ∃ c₁ c₂ c₃ c₄, c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < c₄ ∧
      c₄ < (2 * es.length + 1) * period es.length (2 * es.length) ∧
      decide (c₁ ∈ dents es) = b ∧ decide (c₂ ∈ dents es) = b ∧ decide (c₃ ∈ dents es) = b ∧
      decide (c₄ ∈ dents es) = b := by
  obtain ⟨P, hP⟩ : ∃ P, period es.length (2 * es.length) = P := ⟨_, rfl⟩
  have h₁ : 4 < P := by
    rw [← hP]
    unfold period block
    nlinarith [Nat.mul_le_mul hes hes]
  have h₂ : 3 * P ≤ (2 * es.length + 1) * P := Nat.mul_le_mul_right P (by omega)
  cases b with
  | false =>
    rw [hP]
    exact ⟨0, 1, 2, 3, by omega, by omega, by omega, by omega, no_dents (by omega),
      no_dents (by omega), no_dents (by omega), no_dents (by omega)⟩
  | true =>
    have key (a : ℕ) (ha : a = 1 ∨ a = 2) (o : ℕ) (ho : o = 1 ∨ o = 4) : a * P + o ∈ dents es := by
      refine mem_dents.mpr ⟨a, 0, by omega, by omega, hes, ?_, ?_⟩
      · obtain ⟨⟨u, w⟩, tl, rfl⟩ := List.exists_cons_of_length_pos hes
        rcases ha with rfl | rfl
        · exact ⟨u, (u, w), rfl, rfl, .inl rfl⟩
        · exact ⟨w, (u, w), rfl, rfl, .inr rfl⟩
      · rw [start_eq, hP]
        omega
    rw [hP]
    exact ⟨1 * P + 1, 1 * P + 4, 2 * P + 1, 2 * P + 4, by omega, by omega, by omega, by omega,
      decide_eq_true (key 1 (.inl rfl) 1 (.inl rfl)),
      decide_eq_true (key 1 (.inl rfl) 4 (.inr rfl)),
      decide_eq_true (key 2 (.inr rfl) 1 (.inl rfl)),
      decide_eq_true (key 2 (.inr rfl) 4 (.inr rfl))⟩

/-- The drawing exists exactly when at most `k` numbers meet every edge. -/
private theorem target_feasible_iff {es : List (ℕ × ℕ)} {k : ℕ} :
    PointSetEmbeddabilityFeasible (target es k) ↔
      ∃ V : Finset ℕ, V.card ≤ k ∧ ∀ e ∈ es, e.1 ∈ V ∨ e.2 ∈ V := by
  have hr : 2 * es.length - k ≤ 2 * es.length := Nat.sub_le _ _
  have hF {e : ℕ × ℕ} (h : e ∈ tokens es.length (2 * es.length) (2 * es.length - k)) :=
    tokens_lt hr h
  rcases Nat.eq_zero_or_pos es.length with hes | hes
  · -- Without edges there is a single point.
    obtain rfl := List.length_eq_zero_iff.mp hes
    refine iff_of_true (feasible_of_arrangement (t := id) ?_ (fun e h => hF h) ?_ ?_ ?_)
      ⟨∅, by simp, by simp⟩
    · simp [Sparse, dents, ends]
    · simp [period, block]
    · simp [period, block]
    · simp [tokens, period, block]
  · have hD := paired_dents es
    rw [← cover_iff]
    constructor
    · intro h
      obtain ⟨t, ht, hinj, hn⟩ := arrangement_of_feasible (fun e h => hF h) (four_places hes) h
      obtain ⟨S, hS, hcard, hcov⟩ := cover_of_arrangement hes hr hD ht hinj hn
      exact ⟨S, hS, by omega, hcov⟩
    · rintro ⟨S, hS, hcard, hcov⟩
      have := Finset.card_le_card hS
      rw [Nat.card_Icc] at this
      obtain ⟨t, ht, hinj, hn⟩ :=
        arrangement_of_cover (r := 2 * es.length - k) hD hS (by omega) hcov
      exact feasible_of_arrangement (hD.sparse hes) (fun e h => hF h) ht hinj hn

/-! ### Polynomial time -/

section PolynomialTime

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem polyMod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a := (hf.pair hg).comp BinaryNatArith.natMod_raw

/-- Selecting the elements of a list that pass a test, and mapping them. -/
private theorem polySelect {l : α → List ℕ} {p : α → ℕ → Bool} {f : α → ℕ → β} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × ℕ => p q.1 q.2) (hf : PolyRaw fun q : α × ℕ => f q.1 q.2) :
    PolyRaw fun a => ((l a).filter (p a)).map (f a) := by
  refine (PolyRaw.listFlatMap (f := fun a y => if p a y then [f a y] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton hf) PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons y l ih =>
    rw [List.flatMap_cons, ih, List.filter_cons]
    cases p a y <;> rfl

private theorem polyMem {l : α → List ℕ} {f : α → ℕ} (hl : PolyRaw l) (hf : PolyRaw f) :
    PolyRaw fun a => decide (f a ∈ l a) := by
  have h := polySelect (p := fun a c => decide (c = f a)) (f := fun _ c => c) hl
    (polyEq PolyRaw.snd (PolyRaw.fst.comp hf)) PolyRaw.snd
  refine (polyLt (PolyRaw.const 0) (h.comp PolyRaw.length)).congr fun a => ?_
  rw [decide_eq_decide, List.length_map, List.length_pos_iff_exists_mem]
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨c, hc, h⟩ => h ▸ hc, fun h => ⟨_, h, rfl⟩⟩

variable {m n r y : α → ℕ}

private theorem polyWidth (hm : PolyRaw m) : PolyRaw fun a => 2 * m a + 10 :=
  ((PolyRaw.const 2).natMul hm).natAdd (PolyRaw.const 10)

private theorem polyPeriod (hm : PolyRaw m) (hn : PolyRaw n) :
    PolyRaw fun a => period (m a) (n a) :=
  (hn.comp PolyRaw.succ).natMul (hm.natMul (polyWidth hm))

private theorem polyLong (hm : PolyRaw m) (hn : PolyRaw n) : PolyRaw fun a => long (m a) (n a) :=
  (polyPeriod hm hn).natAdd (hm.natMul (polyWidth hm))

private theorem polyLink (hm : PolyRaw m) (hn : PolyRaw n) (hr : PolyRaw r) (hy : PolyRaw y) :
    PolyRaw fun a => link (m a) (n a) (r a) (y a) := by
  have hl := polyLong hm hn
  have hz := hy.natSub (hr.natMul hl)
  have he := hz.natDiv (polyWidth hm)
  exact (PolyRaw.ite (polyLt hy (hr.natMul hl)) (polyLt ((polyMod hy hl).comp PolyRaw.succ) hl)
    (PolyRaw.boolOp (· && ·) (polyLt he hm)
      (polyLt (polyMod hz (polyWidth hm)) (he.natAdd (PolyRaw.const 5))))).congr fun a => by
        simp only [link, decide_eq_true_eq]

private theorem polyChord (hm : PolyRaw m) (hn : PolyRaw n) (hr : PolyRaw r) (hy : PolyRaw y) :
    PolyRaw fun a => chord (m a) (n a) (r a) (y a) := by
  have hl := polyLong hm hn
  have hz := hy.natSub (hr.natMul hl)
  have he := hz.natDiv (polyWidth hm)
  have ho := polyMod hz (polyWidth hm)
  exact (PolyRaw.ite (polyLt hy (hr.natMul hl)) (PolyRaw.const false)
    (PolyRaw.boolOp (· && ·) (polyLt he hm) (PolyRaw.boolOp (· || ·) (polyEq ho (PolyRaw.const 0))
      (polyEq ho (he.natAdd (PolyRaw.const 3)))))).congr fun a => by
        simp only [chord, decide_eq_true_eq]

private theorem polyDents : PolyRaw dents := by
  have hends : PolyRaw ends := PolyRaw.listFlatMap (h := fun es : List (ℕ × ℕ) => es)
    (f := fun _ e => [e.1, e.2]) PolyRaw.id
    (PolyRaw.snd_fst.cons (PolyRaw.singleton PolyRaw.snd_snd))
  let C := (List (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × ℕ)
  have hm : PolyRaw fun c : C => c.1.1.length :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  have hv : PolyRaw fun c : C => c.1.2.1 := (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst
  have hp : PolyRaw fun c : C => c.1.2.2 := (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd
  have he : PolyRaw fun c : C => c.2.2 := PolyRaw.snd_snd
  have hu : PolyRaw fun c : C => c.2.1.1 := PolyRaw.snd_fst.comp PolyRaw.fst
  have hw : PolyRaw fun c : C => c.2.1.2 := PolyRaw.snd_fst.comp PolyRaw.snd
  have hq := (((hp.comp PolyRaw.succ).natMul (((((PolyRaw.const 2).natMul hm).comp
    PolyRaw.succ)).natMul hm)).natAdd he).natMul (polyWidth hm)
  exact PolyRaw.listFlatMapIdx hends (PolyRaw.listFlatMapIdx
    (h := fun c : List (ℕ × ℕ) × (ℕ × ℕ) => c.1) PolyRaw.fst
    (PolyRaw.ite (PolyRaw.boolOp (· || ·) (polyEq hv hu) (polyEq hv hw))
      ((hq.comp PolyRaw.succ).cons (PolyRaw.singleton (hq.natAdd (he.natAdd (PolyRaw.const 4)))))
      PolyRaw.nil))

private theorem polyTarget : PolyRaw fun p : List (ℕ × ℕ) × ℕ => target p.1 p.2 := by
  let C := List (ℕ × ℕ) × ℕ
  have hm : PolyRaw fun p : C => p.1.length := PolyRaw.fst.comp PolyRaw.length
  have hn : PolyRaw fun p : C => 2 * p.1.length := (PolyRaw.const 2).natMul hm
  have hr : PolyRaw fun p : C => 2 * p.1.length - p.2 := hn.natSub PolyRaw.snd
  have hN : PolyRaw fun p : C => (2 * p.1.length + 1) * period p.1.length (2 * p.1.length) :=
    (hn.comp PolyRaw.succ).natMul (polyPeriod hm hn)
  let R : Polynomial ℕ := (2 * .X + 1) * ((2 * .X + 1) * (.X * (2 * .X + 10))) + 1
  have hle (p : C) : (2 * p.1.length + 1) * period p.1.length (2 * p.1.length) + 1 ≤
      R.eval (bitEncode p).length := by
    have h : p.1.length ≤ (bitEncode p).length := by
      have := PolyRaw.length_le_encode_list p.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]
      omega
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, period, block]
    gcongr
  have hrange := PolyRaw.range hN R fun p => (Nat.le_succ _).trans (hle p)
  have hrange' := PolyRaw.range (hN.comp PolyRaw.succ) R hle
  have hy : PolyRaw fun q : C × ℕ => q.2 := PolyRaw.snd
  have up {f : C → ℕ} (h : PolyRaw f) : PolyRaw fun q : C × ℕ => f q.1 := PolyRaw.fst.comp h
  have htokens := (polySelect
    (p := fun (p : C) y => link p.1.length (2 * p.1.length) (2 * p.1.length - p.2) y)
    (f := fun _ y => (y, y + 1)) hrange (polyLink (up hm) (up hn) (up hr) hy)
    (hy.pair (hy.comp PolyRaw.succ))).append (polySelect
    (p := fun (p : C) y => chord p.1.length (2 * p.1.length) (2 * p.1.length - p.2) y)
    (f := fun _ y => (y, y + 2)) hrange (polyChord (up hm) (up hn) (up hr) hy)
    (hy.pair (hy.natAdd (PolyRaw.const 2))))
  have hstar := PolyRaw.listMap (f := fun (p : C) (v : ℕ) =>
    (v, (2 * p.1.length + 1) * period p.1.length (2 * p.1.length))) hrange (hy.pair (up hN))
  have hzero : PolyRaw fun _ : C × ℕ => (0 : ℕ) := PolyRaw.const 0
  have hsite : PolyRaw fun q : C × ℕ =>
      site ((2 * q.1.1.length + 1) * period q.1.1.length (2 * q.1.1.length))
        (fun c => decide (c ∈ dents q.1.1)) q.2 :=
    (PolyRaw.ite (polyLt hy (up hN))
      (PolyRaw.ite (polyMem ((PolyRaw.fst.comp PolyRaw.fst).comp polyDents) hy)
        ((hy.pair hzero).pair (PolyRaw.const (1, 0)))
        ((((PolyRaw.const 2).natMul hy).pair hzero).pair (PolyRaw.const (0, 0))))
      (PolyRaw.const ((0, 0), (2, 0)))).congr fun q => by simp only [site, decide_eq_true_eq]
  exact (htokens.append hstar).pair (PolyRaw.listMap hrange' hsite)

end PolynomialTime

/-! ### The reduction from SAT -/

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect in
/-- For `k ≤ n`, a graph on `n` vertices has a vertex cover of exactly `k` vertices if and only if
at most `k` numbers meet every pair of its edge list. -/
private theorem vertexCover_iff {k n : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      ∃ V : Finset ℕ, V.card ≤ k ∧ ∀ e ∈ edgesOfBits n bits, e.1 ∈ V ∨ e.2 ∈ V := by
  constructor
  · rintro ⟨s, hs, hcov⟩
    refine ⟨s.image Fin.val, Finset.card_image_le.trans hs.le, fun e he => ?_⟩
    obtain ⟨hlt, hn⟩ := edge_increasing he
    have hadj : (toGraph n bits).Adj ⟨e.1, hlt.trans hn⟩ ⟨e.2, hn⟩ :=
      ⟨by simpa using hlt.ne, (mem_edges hb hlt hn).mp he⟩
    exact (hcov hadj).imp (Finset.mem_image_of_mem Fin.val) (Finset.mem_image_of_mem Fin.val)
  · rintro ⟨V, hV, hcov⟩
    have hcard : (Finset.univ.filter fun v : Fin n => v.val ∈ V).card ≤ k := by
      refine (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans hV
      intro v hv
      simpa using hv
    obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq hcard (by simpa using hk)
    have hin {v : Fin n} (hv : v.val ∈ V) : v ∈ s := hsub (by simpa using hv)
    refine ⟨s, hs, fun v w hvw => ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hvw.ne) with h | h
    · exact (hcov _ ((mem_edges hb h w.isLt).mpr hvw.2)).imp hin hin
    · exact (hcov _ ((mem_edges hb h v.isLt).mpr hvw.symm.2)).symm.imp hin hin

/-- A malformed instance: its edge has no endpoints among the empty list of points. -/
private def malformed : PointSetEmbeddabilityInstance := ([(0, 1)], [])

/-- The instance for a graph on `p.1` vertices with edge list `p.2.1` and covers of `p.2.2.1`
vertices; a graph has no cover with more vertices than it has. -/
private def convert (p : DensestKSubgraph.DensestKSubgraphInstance) :
    PointSetEmbeddabilityInstance :=
  if p.1 < p.2.2.1 then malformed else target p.2.1 p.2.2.1

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest) in
/-- The reduction from VERTEX COVER on bit strings. -/
private def reduce (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (cliqueToDensest x)).elim malformed convert)

private theorem polyReduce : IsPolyTime reduce := by
  have hk : PolyRaw fun p : DensestKSubgraph.DensestKSubgraphInstance => p.2.2.1 :=
    PolyRaw.snd_snd.comp PolyRaw.fst
  have hconvert : PolyRaw convert :=
    (PolyRaw.ite (polyLt PolyRaw.fst hk) (PolyRaw.const malformed)
      ((PolyRaw.snd_fst.pair hk).comp polyTarget)).congr fun p => by
        simp only [convert, decide_eq_true_eq]
  have hpair := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpair' := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  exact (Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
    (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hpair) hpair))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair') hpair'))
      hconvert malformed)).comp KeyTheorems.PHCollapse.polyEncode

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect in
private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = pointSetEmbeddabilityDec (reduce x) := by
  have hdec (i : PointSetEmbeddabilityInstance) : pointSetEmbeddabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ PointSetEmbeddabilityFeasible i := by
    simp only [pointSetEmbeddabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  have hno : pointSetEmbeddabilityDec (bitEncode malformed) = false := by
    rw [Bool.eq_false_iff, ne_eq, hdec]
    exact fun h => absurd (h.1.2.2 (0, 1) (by simp [malformed])).1 (by simp [malformed])
  have hempty : bitDecode (α := DensestKSubgraph.DensestKSubgraphInstance) [] = none := rfl
  rw [reduce, cliqueToDensest]
  rcases hx : decodeKG x with _ | ⟨k, n, bits⟩
  · rw [vertexCoverDec, kgDec_of_decodeKG_eq_none hx]
    simp only [hempty, Option.elim_none, hno]
  · obtain rfl := decodeKG_eq_some_iff.mp hx
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true, bitDecode_bitEncode, Option.elim_some, convert]
      split_ifs with hk
      · simp only [hno, Bool.false_eq_true, iff_false]
        rintro ⟨s, hs, -⟩
        have := s.card_le_univ
        rw [Fintype.card_fin] at this
        omega
      · rw [vertexCover_iff hb (not_lt.mp hk), ← target_feasible_iff, hdec,
          and_iff_right (target_wellFormed _ _)]
    · simp [hb, hempty, hno]

/-- **SAT reduces to PLANAR POINT-SET EMBEDDABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Cabello (2006), Theorem 1. -/
public theorem satDec_polyManyOneRed_pointSetEmbeddability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pointSetEmbeddabilityDec :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    (Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec.trans
      (Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec.trans
        ⟨reduce, polyReduce, reduce_correct⟩))

end MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
