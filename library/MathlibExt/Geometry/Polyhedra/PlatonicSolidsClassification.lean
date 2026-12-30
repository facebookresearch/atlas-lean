/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import MathlibExt.Geometry.Polytope.Faces

/-!
# Classification of the Platonic solids

This file classifies the Platonic solids up to their count tuple `(p, q, V, E, F)` and proves that
each of the five tuples is realized. Euler's formula and the two incidence-count equations imply
`1 / p + 1 / q > 1 / 2`, leaving only the five classical count tuples; explicit Euclidean
coordinates realize every tuple. Classification up to combinatorial equivalence or Euclidean
congruence is not proved here.
-/

@[expose] public section

namespace MetaMathlibExt

section

/-- Purely arithmetic core of the Platonic solids classification:
from `2 * E = p * F`, `2 * E = q * V` and the Euler relation
`V - E + F = 2` (with `3 ≤ p`, `3 ≤ q` and positivity),
only the five classical `(p, q, V, E, F)` tuples are possible. -/
private theorem platonic_count_classification (V E F p q : ℕ)
    (hE : 0 < E)
    (hp : 3 ≤ p) (hq : 3 ≤ q)
    (h1 : 2 * E = p * F) (h2 : 2 * E = q * V)
    (hEuler : (V : ℤ) - (E : ℤ) + (F : ℤ) = 2) :
    ((p = 3 ∧ q = 3 ∧ V = 4 ∧ E = 6 ∧ F = 4) ∨
     (p = 4 ∧ q = 3 ∧ V = 8 ∧ E = 12 ∧ F = 6) ∨
     (p = 3 ∧ q = 4 ∧ V = 6 ∧ E = 12 ∧ F = 8) ∨
     (p = 5 ∧ q = 3 ∧ V = 20 ∧ E = 30 ∧ F = 12) ∨
     (p = 3 ∧ q = 5 ∧ V = 12 ∧ E = 30 ∧ F = 20)) := by
  have h1z : 2 * (E : ℤ) = (p : ℤ) * (F : ℤ) := by exact_mod_cast h1
  have h2z : 2 * (E : ℤ) = (q : ℤ) * (V : ℤ) := by exact_mod_cast h2
  have hEz : (0 : ℤ) < (E : ℤ) := by exact_mod_cast hE
  have hpz : (3 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hqz : (3 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hppos : (0 : ℤ) < (p : ℤ) := by omega
  have hqpos : (0 : ℤ) < (q : ℤ) := by omega
  -- Key identity: E * (2p + 2q - pq) = 2pq, from Euler scaled by pq.
  have hkey : (E : ℤ) * (2 * (p : ℤ) + 2 * (q : ℤ) - (p : ℤ) * (q : ℤ))
      = 2 * (p : ℤ) * (q : ℤ) := by
    linear_combination (p : ℤ) * (q : ℤ) * hEuler + (p : ℤ) * h2z + (q : ℤ) * h1z
  have h2pq : (0 : ℤ) < 2 * (p : ℤ) * (q : ℤ) := by
    have hmul : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos hppos hqpos
    linarith
  -- Hence 2p + 2q - pq > 0, i.e. (p - 2) * (q - 2) < 4.
  have hpos : (0 : ℤ) < 2 * (p : ℤ) + 2 * (q : ℤ) - (p : ℤ) * (q : ℤ) :=
    pos_of_mul_pos_right (hkey ▸ h2pq) (le_of_lt hEz)
  have hp5 : (p : ℤ) ≤ 5 := by
    by_contra h
    have h6 : (6 : ℤ) ≤ (p : ℤ) := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 6 by omega)
      (show (0 : ℤ) ≤ (q : ℤ) - 3 by omega)]
  have hq5 : (q : ℤ) ≤ 5 := by
    by_contra h
    have h6 : (6 : ℤ) ≤ (q : ℤ) := by omega
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ (p : ℤ) - 3 by omega)
      (show (0 : ℤ) ≤ (q : ℤ) - 6 by omega)]
  have hp5n : p ≤ 5 := by omega
  have hq5n : q ≤ 5 := by omega
  interval_cases p <;> interval_cases q <;> omega

/-- Regular tetrahedron vertices (symmetric `±1` coordinates). -/
private def tetVert : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]

private lemma tet_dist_aux : dist (1 : ℝ) (-1 : ℝ) = 2 := by
  rw [dist_eq_norm]
  norm_num

private lemma tet_dist_aux2 : dist (-1 : ℝ) (1 : ℝ) = 2 := by
  rw [dist_comm]
  exact tet_dist_aux

private lemma sqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- All tetrahedron edges have uniform length `2 * Real.sqrt 2`. -/
private lemma tet_dist (i j : Fin 4) (h : i ≠ j) :
    dist (tetVert i) (tetVert j) = 2 * Real.sqrt 2 := by
  rw [← sqrt8]
  fin_cases i <;> fin_cases j <;> try (exact False.elim (h rfl))
  all_goals
    simp only [tetVert, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.reduceFinMk,
      Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three,
      tet_dist_aux, tet_dist_aux2, dist_self]
  all_goals norm_num

/-- Three vertex differences spanning the tetrahedron. -/
private def tetD : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![tetVert 1 - tetVert 0, tetVert 2 - tetVert 0, tetVert 3 - tetVert 0]

private lemma tet_gram_det : (Matrix.gram ℝ tetD).det = 256 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, tetD, tetVert, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex hull preserves a linear upper bound. -/
private lemma inner_le_of_mem_convexHull {S : Set E} {n : E} {c : ℝ}
    (h : ∀ s ∈ S, inner (𝕜 := ℝ) n s ≤ c) {x : E}
    (hx : x ∈ convexHull ℝ S) : inner (𝕜 := ℝ) n x ≤ c :=
  convexHull_min (fun s hs => h s hs) (convex_halfSpace_le (innerₛₗ ℝ n).isLinear c) hx

/-- If `inner n (w v) ≤ c` for every `v`, then `inner n x ≤ c` for every `x` in the convex hull
of the range of `w`. -/
private lemma inner_le_of_mem_convexHull_range {V : Type*} {w : V → E} {n : E} {c : ℝ}
    (h : ∀ v, inner (𝕜 := ℝ) n (w v) ≤ c) {x : E}
    (hx : x ∈ convexHull ℝ (Set.range w)) : inner (𝕜 := ℝ) n x ≤ c :=
  inner_le_of_mem_convexHull (Set.forall_mem_range.2 h) hx

/-- Convex hull preserves a linear equation. -/
private lemma inner_eq_of_mem_convexHull {S : Set E} {n : E} {c : ℝ}
    (h : ∀ s ∈ S, inner (𝕜 := ℝ) n s = c) {x : E}
    (hx : x ∈ convexHull ℝ S) : inner (𝕜 := ℝ) n x = c :=
  convexHull_min (fun s hs => h s hs) (convex_hyperplane (innerₛₗ ℝ n).isLinear c) hx

/-- A vector `n` with `inner n y = c` for some `y` and some `c ≠ 0` is nonzero. -/
private lemma ne_zero_of_inner_eq {n y : E} {c : ℝ} (h : inner (𝕜 := ℝ) n y = c)
    (hc : c ≠ 0) : n ≠ 0 := by
  rintro rfl
  exact hc (by rw [← h, inner_zero_left])

/-- A point achieving equality in a supporting halfspace is not interior. -/
private lemma not_mem_interior_of_support {B : Set E} {n : E} {c : ℝ} {y : E}
    (hle : ∀ x ∈ B, inner (𝕜 := ℝ) n x ≤ c)
    (heq : inner (𝕜 := ℝ) n y = c) (hn : n ≠ 0) :
    y ∉ interior B := by
  intro hy
  have hne : innerSL ℝ n ≠ 0 := fun h => hn (by simpa using congrArg (· n) h)
  have hmem : inner (𝕜 := ℝ) n y ∈ interior (Set.Iic c) :=
    interior_maximal (by rintro _ ⟨x, hx, rfl⟩; exact hle x (interior_subset hx))
      ((innerSL ℝ n).isOpenMap_of_ne_zero hne _ isOpen_interior) ⟨y, hy, rfl⟩
  rw [interior_Iic, heq] at hmem
  exact lt_irrefl c hmem

/-- Let `inner n (w v) ≤ c` for every `v`, with `n ≠ 0`, and let `S` be a subset of the range of
`w` on which `inner n` equals `c`. Then the convex hull of `S` lies in the frontier of the convex
hull of the range of `w`. -/
private lemma convexHull_subset_frontier_of_support {V : Type*} {w : V → E} {n : E} {c : ℝ}
    {S : Set E} (hS : S ⊆ Set.range w) (hle : ∀ v, inner (𝕜 := ℝ) n (w v) ≤ c)
    (heq : ∀ s ∈ S, inner (𝕜 := ℝ) n s = c) (hn : n ≠ 0) :
    convexHull ℝ S ⊆ frontier (convexHull ℝ (Set.range w)) := by
  intro y hy
  rw [mem_frontier_iff_notMem_interior (convexHull_mono hS hy)]
  exact not_mem_interior_of_support (fun x hx => inner_le_of_mem_convexHull_range hle hx)
    (inner_eq_of_mem_convexHull heq hy) hn

/-- Strict linear separation keeps a point outside a convex hull. -/
private lemma not_mem_convexHull_of_separation {S : Set E} {n : E} {c : ℝ} {y : E}
    (h : ∀ s ∈ S, inner (𝕜 := ℝ) n s ≤ c)
    (hy : c < inner (𝕜 := ℝ) n y) :
    y ∉ convexHull ℝ S := by
  intro hmem
  have hle := inner_le_of_mem_convexHull h hmem
  linarith

/-- If `w v` lies outside the convex hull of the points `w u` with `u ≠ v`, then it lies outside
the convex hull of the points `w u` with `u ∈ s` and `u ≠ v`, for every set `s` of indices. -/
private lemma not_mem_convexHull_image_diff {V : Type*} {w : V → E} {v : V}
    (h : w v ∉ convexHull ℝ (w '' {u : V | u ≠ v})) (s : Set V) :
    w v ∉ convexHull ℝ (w '' (s \ {v})) :=
  fun hmem => h (convexHull_mono (Set.image_mono fun u (hu : u ∈ s \ {v}) => hu.2) hmem)

/-- If two points of `S` have sum zero, then the origin lies in the convex hull of `S`. -/
private lemma zero_mem_convexHull_of_add_eq_zero {S : Set E} {a b : E} (ha : a ∈ S) (hb : b ∈ S)
    (h : a + b = 0) : 0 ∈ convexHull ℝ S := by
  have hmid := (convex_convexHull ℝ S).midpoint_mem (subset_convexHull ℝ S ha)
    (subset_convexHull ℝ S hb)
  rwa [midpoint_eq_smul_add, h, smul_zero] at hmid

/-- A finite H-representation is contained in a convex set when every radial boundary point is. -/
private lemma mem_of_mem_all_halfspaces
    {ι : Type*} [Finite ι] [Nonempty ι]
    (n : ι → E) (c : ℝ) (hc : 0 < c) (K : Set E)
    (hconv : Convex ℝ K) (hzero : 0 ∈ K)
    (hpos : ∀ x : E, x ≠ 0 → ∃ i : ι, 0 < inner (𝕜 := ℝ) (n i) x)
    (hface : ∀ (i : ι) (x : E),
      (∀ j : ι, inner (𝕜 := ℝ) (n j) x ≤ c) →
      inner (𝕜 := ℝ) (n i) x = c → x ∈ K)
    {x : E} (hx : ∀ i : ι, inner (𝕜 := ℝ) (n i) x ≤ c) : x ∈ K := by
  classical
  let _ := Fintype.ofFinite ι
  by_cases hx0 : x = 0
  · simpa only [hx0] using hzero
  let s : Finset ℝ := Finset.univ.image (fun i => inner (𝕜 := ℝ) (n i) x)
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨inner (𝕜 := ℝ) (n i) x,
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let m : ℝ := s.max' hs
  have hm_mem : m ∈ s := Finset.max'_mem s hs
  obtain ⟨f, _, hf⟩ := Finset.mem_image.mp hm_mem
  have hle_m (g : ι) : inner (𝕜 := ℝ) (n g) x ≤ m := by
    apply Finset.le_max' s
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
  have hm_pos : 0 < m := by
    obtain ⟨g, hg⟩ := hpos x hx0
    exact hg.trans_le (hle_m g)
  have hm_le : m ≤ c := by
    apply Finset.max'_le s hs c
    intro y hy
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hy
    exact hx g
  let y : E := (c / m) • x
  have hyall (g : ι) : inner (𝕜 := ℝ) (n g) y ≤ c := by
    simp only [y, inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left (hle_m g) (le_of_lt (div_pos hc hm_pos))
    rwa [div_mul_cancel₀ c hm_pos.ne'] at hmul
  have hyeq : inner (𝕜 := ℝ) (n f) y = c := by
    simp only [y, inner_smul_right, hf, div_mul_cancel₀ c hm_pos.ne']
  have hyK : y ∈ K := hface f y hyall hyeq
  have ht : m / c ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · exact (div_le_one hc).mpr hm_le
  have hline := hconv.lineMap_mem hzero hyK ht
  have hprod : (m / c) * (c / m) = 1 := by
    field_simp
  simpa only [AffineMap.lineMap_apply_module, y, smul_zero, zero_add, smul_smul,
    hprod, one_smul] using hline

/-- A point of a finite convex hull attaining a linear maximum lies in the convex hull of the
generators attaining it: if there are finitely many points `w v`, with `inner n (w v) ≤ c` for
every `v` and strict inequality for every `v` outside the range of `g`, then a point `x` of the
convex hull of the range of `w` with `inner n x = c` lies in the convex hull of the points
`w (g i)`. -/
private lemma mem_convexHull_face_of_inner_eq {V ι : Type*} [Finite V] {w : V → E} {g : ι → V}
    {n : E} {c : ℝ} (hle : ∀ v, inner (𝕜 := ℝ) n (w v) ≤ c)
    (hlt : ∀ v, (¬ ∃ i, g i = v) → inner (𝕜 := ℝ) n (w v) < c)
    {x : E} (hx : x ∈ convexHull ℝ (Set.range w)) (heq : inner (𝕜 := ℝ) n x = c) :
    x ∈ convexHull ℝ (w '' Set.range g) := by
  have hfin := Set.finite_range w
  have hxF : x ∈ (innerSL ℝ n).toExposed (convexHull ℝ (hfin.toFinset : Set E)) := by
    rw [hfin.coe_toFinset]
    exact ⟨hx, fun y hy => (inner_le_of_mem_convexHull_range hle hy).trans_eq heq.symm⟩
  rw [MathlibExt.Geometry.Polytope.eq_convexHull_inter_of_mem_faces
    ContinuousLinearMap.toExposed.isExposed, hfin.coe_toFinset] at hxF
  refine convexHull_mono ?_ hxF
  rintro _ ⟨hy, v, rfl⟩
  exact Set.mem_image_of_mem _
    (not_not.1 fun hnot => (hlt v hnot).not_ge (heq.symm.trans_le (hy.2 x hx)))

/-- If `inner n (w v)` equals `c` for every `v` in the range of `g` and is less than `c` for every
other `v`, then it is at most `c` for every `v`. -/
private lemma inner_le_of_eq_of_lt {V ι : Type*} {w : V → E} {g : ι → V} {n : E} {c : ℝ}
    (heq : ∀ i, inner (𝕜 := ℝ) n (w (g i)) = c)
    (hlt : ∀ v, (¬ ∃ i, g i = v) → inner (𝕜 := ℝ) n (w v) < c) (v : V) :
    inner (𝕜 := ℝ) n (w v) ≤ c := by
  by_cases hv : ∃ i, g i = v
  · obtain ⟨i, rfl⟩ := hv
    exact (heq i).le
  · exact (hlt v hv).le

section Realization

/-! Let `w` be a family of vertices, `ee` a family of edges, `fv` a family of faces given by their
`p` vertex indices, and `n` a family of face normals. -/

variable {V D F : Type*} {p : ℕ} {w : V → E} {ee : D → V × V} {fv : F → Fin p → V}
  {n : F → E} {c : ℝ}

/-- If every edge has length `l` and any two cyclically consecutive vertices of a face are joined by
an edge, in either order, then they are at distance `l`. -/
private lemma face_edge_length {X : Type*} [PseudoMetricSpace X] {w : V → X} {l : ℝ}
    (hlen : ∀ e, dist (w (ee e).1) (w (ee e).2) = l)
    (hedge : ∀ f, ∀ i j : Fin p, j.val = (i.val + 1) % p →
      ∃ e, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))
    (f : F) (i j : Fin p) (h : j.val = (i.val + 1) % p) :
    dist (w (fv f i)) (w (fv f j)) = l := by
  obtain ⟨e, he | he⟩ := hedge f i j h
  · simpa only [he] using hlen e
  · simpa only [he, dist_comm] using hlen e

/-- In triangular faces whose cyclically consecutive vertices are at distance `l`, the two cyclic
neighbours `h` and `j` of a position `i` are also at distance `l`. -/
private lemma triangle_diagonal_length {X : Type*} [PseudoMetricSpace X] {w : V → X}
    {fv : F → Fin 3 → V} {l : ℝ}
    (hl : ∀ f, ∀ i j : Fin 3, j.val = (i.val + 1) % 3 → dist (w (fv f i)) (w (fv f j)) = l)
    (f : F) (h i j : Fin 3) (hh : h.val = (i.val + 3 - 1) % 3) (hj : j.val = (i.val + 1) % 3) :
    dist (w (fv f h)) (w (fv f j)) = l := by
  rw [dist_comm]
  exact hl f j h (by omega)

/-- If every `n f` is nonzero, `inner (n f) (w v) ≤ c` for all `f` and `v`, with equality on the
vertices of face `f`, and `a v` is a face having `v` at position `b v`, then every vertex lies in
the frontier of the convex hull of all vertices. -/
private lemma vertex_mem_frontier (hle : ∀ f v, inner (𝕜 := ℝ) (n f) (w v) ≤ c)
    (heq : ∀ f i, inner (𝕜 := ℝ) (n f) (w (fv f i)) = c) (hn : ∀ f, n f ≠ 0)
    {a : V → F} {b : V → Fin p} (hab : ∀ v, fv (a v) (b v) = v) (v : V) :
    w v ∈ frontier (convexHull ℝ (Set.range w)) := by
  refine convexHull_subset_frontier_of_support (S := {w v})
    (Set.singleton_subset_iff.2 (Set.mem_range_self v)) (hle (a v)) ?_ (hn _)
    (subset_convexHull ℝ _ rfl)
  rintro _ rfl
  simpa only [hab] using heq (a v) (b v)

/-- If every `n f` is nonzero, `inner (n f) (w v) ≤ c` for all `f` and `v`, with equality on the
vertices of face `f`, and every edge joins two cyclically consecutive vertices of some face, then
every edge segment lies in the frontier of the convex hull of all vertices. -/
private lemma edge_subset_frontier (hle : ∀ f v, inner (𝕜 := ℝ) (n f) (w v) ≤ c)
    (heq : ∀ f i, inner (𝕜 := ℝ) (n f) (w (fv f i)) = c) (hn : ∀ f, n f ≠ 0)
    (hedge : ∀ e, ∃ f, ∃ i j : Fin p, j.val = (i.val + 1) % p ∧
      (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) (e : D) :
    convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier (convexHull ℝ (Set.range w)) := by
  obtain ⟨f, i, j, _, he⟩ := hedge e
  refine convexHull_subset_frontier_of_support ?_ (hle f) ?_ (hn f)
  · rintro _ (rfl | rfl) <;> exact Set.mem_range_self _
  · rcases he with he | he <;> rw [he] <;> rintro _ (rfl | rfl) <;> exact heq f _

/-- If every `n f` is nonzero, and `inner (n f) (w v) ≤ c` for all `f` and `v`, with equality on
the vertices of face `f`, then every filled face lies in the frontier of the convex hull of all
vertices. -/
private lemma face_subset_frontier (hle : ∀ f v, inner (𝕜 := ℝ) (n f) (w v) ≤ c)
    (heq : ∀ f i, inner (𝕜 := ℝ) (n f) (w (fv f i)) = c) (hn : ∀ f, n f ≠ 0) (f : F) :
    convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier (convexHull ℝ (Set.range w)) := by
  refine convexHull_subset_frontier_of_support (Set.image_subset_range _ _) (hle f) ?_ (hn f)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  exact heq f i

/-- If every `n f` is nonzero, and `inner (n f) (w v) ≤ c` for all `f` and `v`, with equality on
the vertices of face `f`, then every face has a supporting plane. -/
private lemma exists_supporting_plane (hle : ∀ f v, inner (𝕜 := ℝ) (n f) (w v) ≤ c)
    (heq : ∀ f i, inner (𝕜 := ℝ) (n f) (w (fv f i)) = c) (hn : ∀ f, n f ≠ 0) (f : F) :
    ∃ m : E, ∃ d : ℝ, m ≠ 0 ∧ (∀ x ∈ convexHull ℝ (Set.range w), inner (𝕜 := ℝ) m x ≤ d) ∧
      ∀ i, inner (𝕜 := ℝ) m (w (fv f i)) = d :=
  ⟨n f, c, hn f, fun _ hx => inner_le_of_mem_convexHull_range (hle f) hx, heq f⟩

/-- For finitely many vertices and faces, suppose that `inner (n f) (w v) ≤ c` for all `f` and
`v`, that every point `x` with `inner (n f) x ≤ c` for all `f` lies in the convex hull of all
vertices, and that every point `x` of this hull with `inner (n f) x = c` lies in the filled face
`f`. Then the filled faces cover the frontier of the hull. -/
private lemma exists_face_of_mem_frontier [Finite V] [Finite F]
    (hle : ∀ f v, inner (𝕜 := ℝ) (n f) (w v) ≤ c)
    (hmem : ∀ x, (∀ f, inner (𝕜 := ℝ) (n f) x ≤ c) → x ∈ convexHull ℝ (Set.range w))
    (hface : ∀ f, ∀ x ∈ convexHull ℝ (Set.range w), inner (𝕜 := ℝ) (n f) x = c →
      x ∈ convexHull ℝ (w '' Set.range (fv f)))
    (x : E) (hx : x ∈ frontier (convexHull ℝ (Set.range w))) :
    ∃ f, x ∈ convexHull ℝ (w '' Set.range (fv f)) := by
  have hxK := ((Set.finite_range w).isClosed_convexHull ℝ).frontier_subset hx
  by_contra hcon
  rw [not_exists] at hcon
  have hlt (f : F) : inner (𝕜 := ℝ) (n f) x < c :=
    (inner_le_of_mem_convexHull_range (hle f) hxK).lt_of_ne fun h => hcon f (hface f x hxK h)
  have hopen : IsOpen (⋂ f, {y : E | inner (𝕜 := ℝ) (n f) y < c}) :=
    isOpen_iInter_of_finite fun f =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  exact (mem_frontier_iff_notMem_interior hxK).1 hx (interior_maximal
    (fun y hy => hmem y fun f => le_of_lt (Set.mem_iInter.1 hy f)) hopen (Set.mem_iInter.2 hlt))

/-- If distinct faces have distinct finite sets of vertex indices, then faces with the same set
of vertex indices are equal. -/
private lemma face_eq_of_range_eq [DecidableEq V]
    (hne : ∀ a b, a ≠ b → Finset.univ.image (fv a) ≠ Finset.univ.image (fv b)) (f₁ f₂ : F)
    (h : Set.range (fv f₁) = Set.range (fv f₂)) : f₁ = f₂ := by
  by_contra hf
  exact hne f₁ f₂ hf (Finset.coe_injective (by simpa using h))

end Realization

/-- If the three vectors `u k` have nonzero Gram determinant and each is a difference of two of the
points `w i`, then the differences of the points `w i` span a space of dimension three. -/
private lemma finrank_span_sub_eq_three {V : Type*} {w : V → EuclideanSpace ℝ (Fin 3)}
    {u : Fin 3 → EuclideanSpace ℝ (Fin 3)} (hu : (Matrix.gram ℝ u).det ≠ 0)
    (h : ∀ k, ∃ i j, u k = w i - w j) :
    Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
      ∃ i j, d = w i - w j}) = 3 := by
  have htop : Submodule.span ℝ (Set.range u) = ⊤ :=
    (Matrix.det_gram_ne_zero_iff_linearIndependent.1 hu).span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  rw [top_le_iff.1 (htop.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 h))),
    finrank_top, finrank_euclideanSpace_fin]

/-- If `n ≠ 0` and `inner n (y i) = c` for every `i`, then the differences of the points `y i` of
three-dimensional Euclidean space span a space of dimension at most two. -/
private lemma finrank_span_sub_le_two {ι : Type*} {y : ι → EuclideanSpace ℝ (Fin 3)}
    {n : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hn : n ≠ 0)
    (h : ∀ i, inner (𝕜 := ℝ) n (y i) = c) :
    Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
      ∃ i j, d = y i - y j}) ≤ 2 := by
  have hL : innerₛₗ ℝ n ≠ 0 := fun h0 => hn (by simpa using congrArg (· n) h0)
  have hsub : Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) | ∃ i j, d = y i - y j} ≤
      LinearMap.ker (innerₛₗ ℝ n) := by
    rw [Submodule.span_le]
    rintro d ⟨i, j, rfl⟩
    change inner (𝕜 := ℝ) n (y i - y j) = 0
    rw [inner_sub_right, h i, h j, sub_self]
  have hrank := Module.Dual.finrank_ker_add_one_of_ne_zero hL
  rw [finrank_euclideanSpace_fin] at hrank
  have hle := Submodule.finrank_mono hsub
  omega

end Helpers

section Tetrahedron

/-- Tetrahedron edge endpoints (all six unordered vertex pairs). -/
private def tetEdge : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Tetrahedron faces: face `f` omits vertex `f`. -/
private def tetFace : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]]

/-- Supporting-plane normals (negated vertices). -/
private def tetSuppN : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(-1 : ℝ), -1, -1], !₂[-1, 1, 1], !₂[1, -1, 1], !₂[1, 1, -1]]

/-- For each vertex, a face containing it. -/
private def tetVertFace : Fin 4 → Fin 4 := ![1, 2, 3, 0]

/-- Index witnessing the vertex-face membership above. -/
private def tetVertFaceIdx : Fin 4 → Fin 3 := ![0, 1, 2, 2]

/-- Full-dimensionality for the tetrahedron vertex set. -/
private lemma tet_finrank : Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
    ∃ i j : Fin 4, d = tetVert i - tetVert j}) = 3 :=
  finrank_span_sub_eq_three (u := tetD)
    (by rw [tet_gram_det]; norm_num)
    fun k => by
      fin_cases k
      exacts [⟨1, 0, rfl⟩, ⟨2, 0, rfl⟩, ⟨3, 0, rfl⟩]

/-- Tetrahedron edge lengths. -/
private lemma tet_edge_length (e : Fin 6) :
    dist (tetVert (tetEdge e).1) (tetVert (tetEdge e).2) = 2 * Real.sqrt 2 := by
  fin_cases e <;> exact tet_dist _ _ (by decide)

/-- Tetrahedron faces are injective. -/
private lemma tet_face_inj (f : Fin 4) : Function.Injective (tetFace f) := by
  fin_cases f <;> decide

/-- Every tetrahedron face edge is a graph edge. -/
private lemma tet_face_edge_exists (f : Fin 4) (i j : Fin 3)
    (h : j.val = (i.val + 1) % 3) :
    ∃ e : Fin 6, tetEdge e = (tetFace f i, tetFace f j) ∨
      tetEdge e = (tetFace f j, tetFace f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j
  all_goals try (norm_num at h)
  all_goals decide

/-- Every tetrahedron graph edge is a face edge. -/
private lemma tet_edge_face_exists (e : Fin 6) :
    ∃ f : Fin 4, ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (tetEdge e = (tetFace f i, tetFace f j) ∨
        tetEdge e = (tetFace f j, tetFace f i)) := by
  fin_cases e <;> decide

/-- Tetrahedron edges are duplicate-free. -/
private lemma tet_edge_dup (e₁ e₂ : Fin 6)
    (h : tetEdge e₁ = tetEdge e₂ ∨ tetEdge e₁ = (tetEdge e₂).swap) :
    e₁ = e₂ := by
  revert h
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- Cyclic edge pairs with disjoint endpoints are impossible for triangles. -/
private lemma tet_disjoint_neg :
    ∀ i₁ j₁ i₂ j₂ : Fin 3,
    ¬(j₁.val = (i₁.val + 1) % 3 ∧ j₂.val = (i₂.val + 1) % 3 ∧
      i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂) := by
  decide

/-- The two faces containing each tetrahedron edge. -/
private def tetEdgeFaces : Fin 6 → Fin 4 × Fin 4 :=
  ![(2, 3), (1, 3), (1, 2), (0, 3), (0, 2), (0, 1)]

/-- Each tetrahedron edge lies in exactly two faces. -/
private lemma tet_two_face (e : Fin 6) :
    Set.ncard {f : Fin 4 | ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (tetEdge e = (tetFace f i, tetFace f j) ∨
        tetEdge e = (tetFace f j, tetFace f i))} = 2 := by
  have hne : (tetEdgeFaces e).1 ≠ (tetEdgeFaces e).2 := by
    revert e
    decide
  refine Set.ncard_eq_two.2 ⟨_, _, hne, ?_⟩
  ext f
  fin_cases e <;> fin_cases f <;> decide

/-- The three faces containing each tetrahedron vertex. -/
private def tetVertFaces : Fin 4 → Fin 4 × Fin 4 × Fin 4 :=
  ![(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]

/-- Each tetrahedron vertex lies in exactly three faces. -/
private lemma tet_vert_face_count (v : Fin 4) :
    Set.ncard {f : Fin 4 | ∃ i : Fin 3, tetFace f i = v} = 3 := by
  obtain ⟨h1, h2, h3⟩ : (tetVertFaces v).1 ≠ (tetVertFaces v).2.1 ∧
      (tetVertFaces v).1 ≠ (tetVertFaces v).2.2 ∧
      (tetVertFaces v).2.1 ≠ (tetVertFaces v).2.2 := by
    revert v
    decide
  refine Set.ncard_eq_three.2 ⟨_, _, _, h1, h2, h3, ?_⟩
  ext f
  fin_cases v <;> fin_cases f <;> decide

/-- Tetrahedron vertices are in convex position. -/
private lemma tet_convex_pos (v : Fin 4) :
    tetVert v ∉ convexHull ℝ (tetVert '' {u : Fin 4 | u ≠ v}) := by
  apply not_mem_convexHull_of_separation (n := tetVert v) (c := -1)
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases v <;> fin_cases u
    all_goals try (exact False.elim (hu rfl))
    all_goals
      simp only [tetVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
        Matrix.cons_val_three]
    all_goals norm_num
  · fin_cases v
    all_goals
      simp only [tetVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
        Matrix.cons_val_three]
    all_goals norm_num

/-- Supporting-plane equalities on tetrahedron face vertices. -/
private lemma tet_supp_eq (f : Fin 4) (i : Fin 3) :
    inner (𝕜 := ℝ) (tetSuppN f) (tetVert (tetFace f i)) = (1 : ℝ) := by
  fin_cases f <;> fin_cases i
  all_goals
    simp only [tetVert, tetFace, tetSuppN, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals norm_num

/-- A tetrahedron vertex outside a face lies strictly below its support plane. -/
private lemma tet_supp_lt_of_not_mem (f : Fin 4) (v : Fin 4)
    (hnot : ¬ ∃ i : Fin 3, tetFace f i = v) :
    inner (𝕜 := ℝ) (tetSuppN f) (tetVert v) < 1 := by
  fin_cases f <;> fin_cases v
  all_goals first
    | exact False.elim (hnot (by decide))
    | simp only [tetVert, tetSuppN, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_two,
        Matrix.cons_val_three]
      norm_num

/-- Supporting-plane upper bounds for tetrahedron faces. -/
private lemma tet_supp_le (f : Fin 4) (v : Fin 4) :
    inner (𝕜 := ℝ) (tetSuppN f) (tetVert v) ≤ 1 :=
  inner_le_of_eq_of_lt (tet_supp_eq f) (tet_supp_lt_of_not_mem f) v

/-- Tetrahedron supporting normals are nonzero. -/
private lemma tet_supp_ne (f : Fin 4) : tetSuppN f ≠ 0 :=
  ne_zero_of_inner_eq (tet_supp_eq f 0) one_ne_zero

/-- Each tetrahedron vertex lies in its assigned face. -/
private lemma tet_vert_mem_face :
    ∀ v : Fin 4, tetFace (tetVertFace v) (tetVertFaceIdx v) = v := by decide

/-- Tetrahedron barycentric weights from coordinates. -/
private noncomputable def tetW (x : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![(x 0 + x 1 + x 2 + 1) / 4, (x 0 - x 1 - x 2 + 1) / 4,
    (-x 0 + x 1 - x 2 + 1) / 4, (-x 0 - x 1 + x 2 + 1) / 4]

/-- Barycentric weights are nonnegative on the H-representation. -/
private lemma tet_bary_nonneg (x : EuclideanSpace ℝ (Fin 3))
    (h : ∀ f : Fin 4, inner (𝕜 := ℝ) (tetSuppN f) x ≤ 1) (v : Fin 4) : 0 ≤ tetW x v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [tetSuppN, PiLp.inner_apply, Real.inner_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three] at h0 h1 h2 h3
  fin_cases v
  all_goals
    simp only [tetW, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals linarith

/-- Barycentric weights sum to one. -/
private lemma tet_bary_sum (x : EuclideanSpace ℝ (Fin 3)) : ∑ v, tetW x v = 1 := by
  rw [Fin.sum_univ_four]
  simp only [tetW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- Barycentric combination recovers the point. -/
private lemma tet_bary_center (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ v, tetW x v • tetVert v = x := by
  ext k
  fin_cases k
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      tetW, tetVert, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals ring

/-- A point satisfying all the tetrahedron face inequalities lies in the tetrahedron hull. -/
private lemma tet_mem_hull (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ f : Fin 4, inner (𝕜 := ℝ) (tetSuppN f) x ≤ 1) :
    x ∈ convexHull ℝ (Set.range tetVert) :=
  mem_convexHull_of_exists_fintype (tetW x) tetVert (tet_bary_nonneg x hx) (tet_bary_sum x)
    Set.mem_range_self (tet_bary_center x)

end Tetrahedron

section Cube

/-- Cube vertices (all `±1` corners). -/
private def cubeVert : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1],
    !₂[(-1 : ℝ), 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-1, -1, -1]]

/-- Cube edge endpoints (pairs differing in one coordinate). -/
private def cubeEdge : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 1), (0, 2), (0, 4), (1, 3), (1, 5), (2, 3),
    (2, 6), (3, 7), (4, 5), (4, 6), (5, 7), (6, 7)]

/-- Cube faces as cyclic vertex lists. -/
private def cubeFace : Fin 6 → Fin 4 → Fin 8 :=
  ![![0, 1, 3, 2], ![4, 5, 7, 6], ![0, 1, 5, 4],
    ![2, 3, 7, 6], ![0, 2, 6, 4], ![1, 3, 7, 5]]

/-- Supporting-plane normals (coordinate directions). -/
private def cubeSuppN : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0],
    !₂[(0 : ℝ), -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- For each vertex, a face containing it. -/
private def cubeVertFace : Fin 8 → Fin 6 := ![0, 0, 0, 0, 1, 1, 1, 1]

/-- Index witnessing the vertex-face membership above. -/
private def cubeVertFaceIdx : Fin 8 → Fin 4 := ![0, 1, 3, 2, 0, 1, 3, 2]

/-- The two faces containing each cube edge. -/
private def cubeEdgeFaces : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (2, 4), (0, 5), (2, 5), (0, 3),
    (3, 4), (3, 5), (1, 2), (1, 4), (1, 5), (1, 3)]

/-- The three faces containing each cube vertex. -/
private def cubeVertFaces : Fin 8 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0, 2, 4), (0, 2, 5), (0, 3, 4), (0, 3, 5),
    (1, 2, 4), (1, 2, 5), (1, 3, 4), (1, 3, 5)]

private lemma cube_sqrt4 : Real.sqrt 4 = 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

/-- Cube edge lengths. -/
private lemma cube_edge_length (e : Fin 12) :
    dist (cubeVert (cubeEdge e).1) (cubeVert (cubeEdge e).2) = 2 := by
  fin_cases e
  all_goals
    simp only [cubeVert, cubeEdge, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      dist_self, tet_dist_aux]
  all_goals norm_num
  all_goals exact cube_sqrt4

/-- Cube face diagonals. -/
private lemma cube_face_diag (f : Fin 6) (h0 i j : Fin 4)
    (h1 : h0.val = (i.val + 4 - 1) % 4) (h2 : j.val = (i.val + 1) % 4) :
    dist (cubeVert (cubeFace f h0)) (cubeVert (cubeFace f j)) = 2 * Real.sqrt 2 := by
  rw [← sqrt8]
  fin_cases f <;> fin_cases h0 <;> fin_cases i <;> fin_cases j
  all_goals try (norm_num at h1)
  all_goals try (norm_num at h2)
  all_goals
    simp only [cubeVert, cubeFace, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      dist_self, tet_dist_aux, tet_dist_aux2]
  all_goals norm_num

/-- Cube faces are injective. -/
private lemma cube_face_inj (f : Fin 6) : Function.Injective (cubeFace f) := by
  fin_cases f <;> decide

/-- Every cube face edge is a graph edge. -/
private lemma cube_face_edge_exists (f : Fin 6) (i j : Fin 4)
    (h : j.val = (i.val + 1) % 4) :
    ∃ e : Fin 12, cubeEdge e = (cubeFace f i, cubeFace f j) ∨
      cubeEdge e = (cubeFace f j, cubeFace f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j
  all_goals try (norm_num at h)
  all_goals decide

/-- Every cube graph edge is a face edge. -/
private lemma cube_edge_face_exists (e : Fin 12) :
    ∃ f : Fin 6, ∃ i j : Fin 4, j.val = (i.val + 1) % 4 ∧
      (cubeEdge e = (cubeFace f i, cubeFace f j) ∨
        cubeEdge e = (cubeFace f j, cubeFace f i)) := by
  fin_cases e <;> decide

/-- Cube edges are duplicate-free. -/
private lemma cube_edge_dup (e₁ e₂ : Fin 12)
    (h : cubeEdge e₁ = cubeEdge e₂ ∨ cubeEdge e₁ = (cubeEdge e₂).swap) :
    e₁ = e₂ := by
  revert h
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- Each cube edge lies in exactly two faces. -/
private lemma cube_two_face (e : Fin 12) :
    Set.ncard {f : Fin 6 | ∃ i j : Fin 4, j.val = (i.val + 1) % 4 ∧
      (cubeEdge e = (cubeFace f i, cubeFace f j) ∨
        cubeEdge e = (cubeFace f j, cubeFace f i))} = 2 := by
  have hne : (cubeEdgeFaces e).1 ≠ (cubeEdgeFaces e).2 := by
    revert e
    decide
  refine Set.ncard_eq_two.2 ⟨_, _, hne, ?_⟩
  ext f
  fin_cases e <;> fin_cases f <;> decide

/-- Each cube vertex lies in exactly three faces. -/
private lemma cube_vert_face_count (v : Fin 8) :
    Set.ncard {f : Fin 6 | ∃ i : Fin 4, cubeFace f i = v} = 3 := by
  obtain ⟨h1, h2, h3⟩ : (cubeVertFaces v).1 ≠ (cubeVertFaces v).2.1 ∧
      (cubeVertFaces v).1 ≠ (cubeVertFaces v).2.2 ∧
      (cubeVertFaces v).2.1 ≠ (cubeVertFaces v).2.2 := by
    revert v
    decide
  refine Set.ncard_eq_three.2 ⟨_, _, _, h1, h2, h3, ?_⟩
  ext f
  fin_cases v <;> fin_cases f <;> decide

/-- Each cube vertex lies in its assigned face. -/
private lemma cube_vert_mem_face :
    ∀ v : Fin 8, cubeFace (cubeVertFace v) (cubeVertFaceIdx v) = v := by decide

/-- Cube vertices are in convex position. -/
private lemma cube_convex_pos (v : Fin 8) :
    cubeVert v ∉ convexHull ℝ (cubeVert '' {u : Fin 8 | u ≠ v}) := by
  apply not_mem_convexHull_of_separation (n := cubeVert v) (c := 1)
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases v <;> fin_cases u
    all_goals try (exact False.elim (hu rfl))
    all_goals
      simp only [cubeVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
    all_goals norm_num
  · fin_cases v
    all_goals
      simp only [cubeVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
    all_goals norm_num

/-- Supporting-plane equalities on cube face vertices. -/
private lemma cube_supp_eq (f : Fin 6) (i : Fin 4) :
    inner (𝕜 := ℝ) (cubeSuppN f) (cubeVert (cubeFace f i)) = (1 : ℝ) := by
  fin_cases f <;> fin_cases i
  all_goals
    simp only [cubeVert, cubeFace, cubeSuppN, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals norm_num

/-- A cube vertex outside a face lies strictly below its support plane. -/
private lemma cube_supp_lt_of_not_mem (f : Fin 6) (v : Fin 8)
    (hnot : ¬ ∃ i : Fin 4, cubeFace f i = v) :
    inner (𝕜 := ℝ) (cubeSuppN f) (cubeVert v) < 1 := by
  fin_cases f <;> fin_cases v
  all_goals first
    | exact False.elim (hnot (by decide))
    | simp only [cubeVert, cubeSuppN, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
      norm_num

/-- Supporting-plane upper bounds for cube faces. -/
private lemma cube_supp_le (f : Fin 6) (v : Fin 8) :
    inner (𝕜 := ℝ) (cubeSuppN f) (cubeVert v) ≤ 1 :=
  inner_le_of_eq_of_lt (cube_supp_eq f) (cube_supp_lt_of_not_mem f) v

/-- Cube supporting normals are nonzero. -/
private lemma cube_supp_ne (f : Fin 6) : cubeSuppN f ≠ 0 :=
  ne_zero_of_inner_eq (cube_supp_eq f 0) one_ne_zero

/-- Three vertex differences spanning the cube. -/
private def cubeD : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![cubeVert 1 - cubeVert 0, cubeVert 2 - cubeVert 0, cubeVert 4 - cubeVert 0]

private lemma cube_gram_det : (Matrix.gram ℝ cubeD).det = 64 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, cubeD, cubeVert, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val]
  norm_num

/-- Full-dimensionality for the cube vertex set. -/
private lemma cube_finrank : Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
    ∃ i j : Fin 8, d = cubeVert i - cubeVert j}) = 3 :=
  finrank_span_sub_eq_three (u := cubeD)
    (by rw [cube_gram_det]; norm_num)
    fun k => by
      fin_cases k
      exacts [⟨1, 0, rfl⟩, ⟨2, 0, rfl⟩, ⟨4, 0, rfl⟩]

/-- Segments in distinct parallel hyperplanes are disjoint. -/
private lemma disjoint_of_separated (p₁ q₁ p₂ q₂ n : EuclideanSpace ℝ (Fin 3))
    (h2 : inner (𝕜 := ℝ) n q₁ = inner (𝕜 := ℝ) n p₁)
    (h4 : inner (𝕜 := ℝ) n q₂ = inner (𝕜 := ℝ) n p₂)
    (hne : inner (𝕜 := ℝ) n p₁ ≠ inner (𝕜 := ℝ) n p₂) :
    Disjoint (convexHull ℝ ({p₁, q₁} : Set (EuclideanSpace ℝ (Fin 3))))
      (convexHull ℝ ({p₂, q₂} : Set (EuclideanSpace ℝ (Fin 3)))) := by
  rw [Set.disjoint_left]
  rintro x hx1 hx2
  have e1 : inner (𝕜 := ℝ) n x = inner (𝕜 := ℝ) n p₁ := by
    apply inner_eq_of_mem_convexHull _ hx1
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    cases hs with
    | inl h => rw [h]
    | inr h => rw [h]; exact h2
  have e2 : inner (𝕜 := ℝ) n x = inner (𝕜 := ℝ) n p₂ := by
    apply inner_eq_of_mem_convexHull _ hx2
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    cases hs with
    | inl h => rw [h]
    | inr h => rw [h]; exact h4
  exact hne (e1.symm.trans e2)

/-- Opposite cube face edges are disjoint. -/
private lemma cube_edge_disjoint (f : Fin 6) (i₁ j₁ i₂ j₂ : Fin 4)
    (h1 : j₁.val = (i₁.val + 1) % 4) (h2 : j₂.val = (i₂.val + 1) % 4)
    (d1 : i₁ ≠ i₂) (d2 : i₁ ≠ j₂) (d3 : j₁ ≠ i₂) (d4 : j₁ ≠ j₂) :
    Disjoint (convexHull ℝ {cubeVert (cubeFace f i₁), cubeVert (cubeFace f j₁)})
      (convexHull ℝ {cubeVert (cubeFace f i₂), cubeVert (cubeFace f j₂)}) := by
  have hsep (p₁ q₁ p₂ q₂ : EuclideanSpace ℝ (Fin 3)) :=
    disjoint_of_separated p₁ q₁ p₂ q₂ (p₁ - q₂)
  fin_cases f <;> fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
  all_goals try (norm_num at h1)
  all_goals try (norm_num at h2)
  all_goals try (first
    | exact False.elim (d1 rfl)
    | exact False.elim (d2 rfl)
    | exact False.elim (d3 rfl)
    | exact False.elim (d4 rfl))
  all_goals
    refine hsep _ _ _ _ ?_ ?_ ?_ <;>
      simp only [cubeVert, cubeFace, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        PiLp.sub_apply, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
        Matrix.cons_val] <;> norm_num

/-- Cube barycentric weights (trilinear interpolation). -/
private noncomputable def cubeW (x : EuclideanSpace ℝ (Fin 3)) : Fin 8 → ℝ :=
  ![(1 + x 0) * (1 + x 1) * (1 + x 2) / 8, (1 + x 0) * (1 + x 1) * (1 - x 2) / 8,
    (1 + x 0) * (1 - x 1) * (1 + x 2) / 8, (1 + x 0) * (1 - x 1) * (1 - x 2) / 8,
    (1 - x 0) * (1 + x 1) * (1 + x 2) / 8, (1 - x 0) * (1 + x 1) * (1 - x 2) / 8,
    (1 - x 0) * (1 - x 1) * (1 + x 2) / 8, (1 - x 0) * (1 - x 1) * (1 - x 2) / 8]

/-- Barycentric weights are nonnegative on the H-representation. -/
private lemma cube_bary_nonneg (x : EuclideanSpace ℝ (Fin 3))
    (h : ∀ f : Fin 6, inner (𝕜 := ℝ) (cubeSuppN f) x ≤ 1) (v : Fin 8) : 0 ≤ cubeW x v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [cubeSuppN, PiLp.inner_apply, Real.inner_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  have g0 : 0 ≤ 1 + x 0 := by linarith
  have g1 : 0 ≤ 1 - x 0 := by linarith
  have g2 : 0 ≤ 1 + x 1 := by linarith
  have g3 : 0 ≤ 1 - x 1 := by linarith
  have g4 : 0 ≤ 1 + x 2 := by linarith
  have g5 : 0 ≤ 1 - x 2 := by linarith
  fin_cases v
  all_goals
    simp only [cubeW, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals positivity

/-- Barycentric weights sum to one. -/
private lemma cube_bary_sum (x : EuclideanSpace ℝ (Fin 3)) : ∑ v, cubeW x v = 1 := by
  rw [Fin.sum_univ_eight]
  simp only [cubeW, Fin.isValue, Matrix.cons_val]
  ring

/-- Barycentric combination recovers the point. -/
private lemma cube_bary_center (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ v, cubeW x v • cubeVert v = x := by
  ext k
  fin_cases k
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_eight,
      cubeW, cubeVert, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals ring

/-- A point satisfying all the cube face inequalities lies in the cube hull. -/
private lemma cube_mem_hull (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ f : Fin 6, inner (𝕜 := ℝ) (cubeSuppN f) x ≤ 1) :
    x ∈ convexHull ℝ (Set.range cubeVert) :=
  mem_convexHull_of_exists_fintype (cubeW x) cubeVert (cube_bary_nonneg x hx) (cube_bary_sum x)
    Set.mem_range_self (cube_bary_center x)

end Cube

section Octahedron

/-- Octahedron vertices, the positive and negative coordinate vectors. -/
private def octVert : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0],
    !₂[(0 : ℝ), -1, 0], !₂[0, 0, 1], !₂[0, 0, -1]]

/-- Octahedron edge endpoints, all non-antipodal pairs of vertices. -/
private def octEdge : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3),
    (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)]

/-- Octahedron faces as cyclic vertex lists. -/
private def octFace : Fin 8 → Fin 3 → Fin 6 :=
  ![![0, 2, 4], ![0, 5, 2], ![0, 4, 3], ![0, 3, 5],
    ![1, 4, 2], ![1, 2, 5], ![1, 3, 4], ![1, 5, 3]]

/-- Supporting-plane normals for the octahedron faces. -/
private def octSuppN : Fin 8 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 1, 1], !₂[1, 1, -1], !₂[1, -1, 1], !₂[1, -1, -1],
    !₂[(-1 : ℝ), 1, 1], !₂[-1, 1, -1], !₂[-1, -1, 1], !₂[-1, -1, -1]]

/-- For each octahedron vertex, a face containing it. -/
private def octVertFace : Fin 6 → Fin 8 := ![0, 4, 0, 2, 0, 1]

/-- Index witnessing the assigned octahedron vertex-face membership. -/
private def octVertFaceIdx : Fin 6 → Fin 3 := ![0, 0, 1, 2, 2, 1]

/-- The two faces containing each octahedron edge. -/
private def octEdgeFaces : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 1), (2, 3), (0, 2), (1, 3), (4, 5), (6, 7),
    (4, 6), (5, 7), (0, 4), (1, 5), (2, 6), (3, 7)]

/-- The four faces containing each octahedron vertex. -/
private def octVertFaces : Fin 6 → Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  ![(0, 1, 2, 3), (4, 5, 6, 7), (0, 1, 4, 5),
    (2, 3, 6, 7), (0, 2, 4, 6), (1, 3, 5, 7)]

/-- Octahedron edge lengths. -/
private lemma oct_edge_length (e : Fin 12) :
    dist (octVert (octEdge e).1) (octVert (octEdge e).2) = Real.sqrt 2 := by
  fin_cases e
  all_goals
    simp only [octVert, octEdge, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      Real.dist_eq]
  all_goals norm_num

/-- Octahedron faces are injective. -/
private lemma oct_face_inj (f : Fin 8) : Function.Injective (octFace f) := by
  fin_cases f <;> decide

/-- Every octahedron face edge is a graph edge. -/
private lemma oct_face_edge_exists (f : Fin 8) (i j : Fin 3)
    (h : j.val = (i.val + 1) % 3) :
    ∃ e : Fin 12, octEdge e = (octFace f i, octFace f j) ∨
      octEdge e = (octFace f j, octFace f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j
  all_goals try (norm_num at h)
  all_goals decide

/-- Every octahedron graph edge is a face edge. -/
private lemma oct_edge_face_exists (e : Fin 12) :
    ∃ f : Fin 8, ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (octEdge e = (octFace f i, octFace f j) ∨
        octEdge e = (octFace f j, octFace f i)) := by
  fin_cases e <;> decide

/-- Octahedron edges are duplicate-free. -/
private lemma oct_edge_dup (e₁ e₂ : Fin 12)
    (h : octEdge e₁ = octEdge e₂ ∨ octEdge e₁ = (octEdge e₂).swap) :
    e₁ = e₂ := by
  revert h
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- Each octahedron edge lies in exactly two faces. -/
private lemma oct_two_face (e : Fin 12) :
    Set.ncard {f : Fin 8 | ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (octEdge e = (octFace f i, octFace f j) ∨
        octEdge e = (octFace f j, octFace f i))} = 2 := by
  have hne : (octEdgeFaces e).1 ≠ (octEdgeFaces e).2 := by
    revert e
    decide
  refine Set.ncard_eq_two.2 ⟨_, _, hne, ?_⟩
  ext f
  fin_cases e <;> fin_cases f <;> decide

/-- Each octahedron vertex lies in exactly four faces. -/
private lemma oct_vert_face_count (v : Fin 6) :
    Set.ncard {f : Fin 8 | ∃ i : Fin 3, octFace f i = v} = 4 := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd⟩ :
      (octVertFaces v).1 ≠ (octVertFaces v).2.1 ∧
      (octVertFaces v).1 ≠ (octVertFaces v).2.2.1 ∧
      (octVertFaces v).1 ≠ (octVertFaces v).2.2.2 ∧
      (octVertFaces v).2.1 ≠ (octVertFaces v).2.2.1 ∧
      (octVertFaces v).2.1 ≠ (octVertFaces v).2.2.2 ∧
      (octVertFaces v).2.2.1 ≠ (octVertFaces v).2.2.2 := by
    revert v
    decide
  refine Set.ncard_eq_four.2 ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, ?_⟩
  ext f
  fin_cases v <;> fin_cases f <;> decide

/-- Supporting-plane equalities on octahedron face vertices. -/
private lemma oct_supp_eq (f : Fin 8) (i : Fin 3) :
    inner (𝕜 := ℝ) (octSuppN f) (octVert (octFace f i)) = (1 : ℝ) := by
  fin_cases f <;> fin_cases i
  all_goals
    simp only [octVert, octFace, octSuppN, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals norm_num

/-- An octahedron vertex outside a face lies strictly below its support plane. -/
private lemma oct_supp_lt_of_not_mem (f : Fin 8) (v : Fin 6)
    (hnot : ¬ ∃ i : Fin 3, octFace f i = v) :
    inner (𝕜 := ℝ) (octSuppN f) (octVert v) < 1 := by
  fin_cases f <;> fin_cases v
  all_goals first
    | exact False.elim (hnot (by decide))
    | simp only [octVert, octSuppN, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
      norm_num

/-- Supporting-plane upper bounds for octahedron faces. -/
private lemma oct_supp_le (f : Fin 8) (v : Fin 6) :
    inner (𝕜 := ℝ) (octSuppN f) (octVert v) ≤ 1 :=
  inner_le_of_eq_of_lt (oct_supp_eq f) (oct_supp_lt_of_not_mem f) v

/-- Octahedron supporting normals are nonzero. -/
private lemma oct_supp_ne (f : Fin 8) : octSuppN f ≠ 0 :=
  ne_zero_of_inner_eq (oct_supp_eq f 0) one_ne_zero

/-- Octahedron vertices are in convex position. -/
private lemma oct_convex_pos (v : Fin 6) :
    octVert v ∉ convexHull ℝ (octVert '' {u : Fin 6 | u ≠ v}) := by
  apply not_mem_convexHull_of_separation (n := octVert v) (c := 0)
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases v <;> fin_cases u
    all_goals try (exact False.elim (hu rfl))
    all_goals
      simp only [octVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
    all_goals norm_num
  · fin_cases v
    all_goals
      simp only [octVert, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
        Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
    all_goals norm_num

/-- Three vertex differences spanning the octahedron. -/
private def octD : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![octVert 0 - octVert 1, octVert 2 - octVert 3, octVert 4 - octVert 5]

private lemma oct_gram_det : (Matrix.gram ℝ octD).det = 64 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, octD, octVert, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val]
  norm_num

/-- Full-dimensionality for the octahedron vertex set. -/
private lemma oct_finrank : Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
    ∃ i j : Fin 6, d = octVert i - octVert j}) = 3 :=
  finrank_span_sub_eq_three (u := octD)
    (by rw [oct_gram_det]; norm_num)
    fun k => by
      fin_cases k
      exacts [⟨0, 1, rfl⟩, ⟨2, 3, rfl⟩, ⟨4, 5, rfl⟩]

/-- Each octahedron vertex lies in its assigned face. -/
private lemma oct_vert_mem_face :
    ∀ v : Fin 6, octFace (octVertFace v) (octVertFaceIdx v) = v := by
  decide

/-- Barycentric weights for the cross-polytope H-representation. -/
private noncomputable def octW (x : EuclideanSpace ℝ (Fin 3)) : Fin 6 → ℝ :=
  ![(1 + x 0 - |x 1| - |x 2|) / 2,
    (1 - x 0 - |x 1| - |x 2|) / 2,
    (x 1 + |x 1|) / 2, (-x 1 + |x 1|) / 2,
    (x 2 + |x 2|) / 2, (-x 2 + |x 2|) / 2]

/-- Octahedron barycentric weights are nonnegative on the H-representation. -/
private lemma oct_bary_nonneg (x : EuclideanSpace ℝ (Fin 3))
    (h : ∀ f : Fin 8, inner (𝕜 := ℝ) (octSuppN f) x ≤ 1) (v : Fin 6) : 0 ≤ octW x v := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  have h6 := h 6
  have h7 := h 7
  simp only [octSuppN, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  fin_cases v
  all_goals
    simp only [octW, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals
    rcases le_total 0 (x 1) with hy | hy <;>
      rcases le_total 0 (x 2) with hz | hz
  all_goals simp_all only [abs_of_nonneg, abs_of_nonpos]
  all_goals linarith

/-- Octahedron barycentric weights sum to one. -/
private lemma oct_bary_sum (x : EuclideanSpace ℝ (Fin 3)) : ∑ v, octW x v = 1 := by
  rw [Fin.sum_univ_six]
  simp only [octW, Fin.isValue, Matrix.cons_val]
  ring

/-- The octahedron barycentric combination recovers the point. -/
private lemma oct_bary_center (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ v, octW x v • octVert v = x := by
  ext k
  fin_cases k
  all_goals
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_six,
      octW, octVert, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals ring

/-- A point satisfying all the octahedron face inequalities lies in the octahedron hull. -/
private lemma oct_mem_hull (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ f : Fin 8, inner (𝕜 := ℝ) (octSuppN f) x ≤ 1) :
    x ∈ convexHull ℝ (Set.range octVert) :=
  mem_convexHull_of_exists_fintype (octW x) octVert (oct_bary_nonneg x hx) (oct_bary_sum x)
    Set.mem_range_self (oct_bary_center x)

end Octahedron

section GoldenSolids

private noncomputable def gold : ℝ := Real.goldenRatio

local notation "φ" => gold

/-- Icosahedron vertices in the standard golden-ratio coordinates. -/
private noncomputable def icoVert : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(0 : ℝ), 1, φ], !₂[0, 1, -φ], !₂[0, -1, φ], !₂[0, -1, -φ],
    !₂[(1 : ℝ), φ, 0], !₂[1, -φ, 0], !₂[-1, φ, 0], !₂[-1, -φ, 0],
    !₂[(φ : ℝ), 0, 1], !₂[φ, 0, -1], !₂[-φ, 0, 1], !₂[-φ, 0, -1]]

/-- Icosahedron edge endpoints. -/
private def icoEdge : Fin 30 → Fin 12 × Fin 12 :=
  ![(0, 2), (0, 4), (0, 6), (0, 8), (0, 10),
    (1, 3), (1, 4), (1, 6), (1, 9), (1, 11),
    (2, 5), (2, 7), (2, 8), (2, 10),
    (3, 5), (3, 7), (3, 9), (3, 11),
    (4, 6), (4, 8), (4, 9), (5, 7), (5, 8), (5, 9),
    (6, 10), (6, 11), (7, 10), (7, 11), (8, 9), (10, 11)]

/-- Icosahedron faces as cyclic vertex lists. -/
private def icoFace : Fin 20 → Fin 3 → Fin 12 :=
  ![![0, 2, 8], ![0, 2, 10], ![0, 4, 6], ![0, 4, 8], ![0, 6, 10],
    ![1, 3, 9], ![1, 3, 11], ![1, 4, 6], ![1, 4, 9], ![1, 6, 11],
    ![2, 5, 7], ![2, 5, 8], ![2, 7, 10], ![3, 5, 7], ![3, 5, 9],
    ![3, 7, 11], ![4, 8, 9], ![5, 8, 9], ![6, 10, 11], ![7, 10, 11]]

/-- Dodecahedron vertices, scaled by `φ` so their edge length is two.
The order is dual to `icoFace`. -/
private noncomputable def dodVert : Fin 20 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 : ℝ), 0, φ ^ 2], !₂[-1, 0, φ ^ 2], !₂[0, φ ^ 2, 1],
    !₂[(φ : ℝ), φ, φ], !₂[-φ, φ, φ], !₂[1, 0, -(φ ^ 2)],
    !₂[(-1 : ℝ), 0, -(φ ^ 2)], !₂[0, φ ^ 2, -1], !₂[φ, φ, -φ],
    !₂[(-φ : ℝ), φ, -φ], !₂[0, -(φ ^ 2), 1], !₂[φ, -φ, φ],
    !₂[(-φ : ℝ), -φ, φ], !₂[0, -(φ ^ 2), -1], !₂[φ, -φ, -φ],
    !₂[(-φ : ℝ), -φ, -φ], !₂[φ ^ 2, 1, 0], !₂[φ ^ 2, -1, 0],
    !₂[-(φ ^ 2), 1, 0], !₂[-(φ ^ 2), -1, 0]]

/-- Dodecahedron edge endpoints. -/
private def dodEdge : Fin 30 → Fin 20 × Fin 20 :=
  ![(0, 1), (0, 3), (0, 11), (1, 4), (1, 12),
    (2, 3), (2, 4), (2, 7), (3, 16), (4, 18),
    (5, 6), (5, 8), (5, 14), (6, 9), (6, 15),
    (7, 8), (7, 9), (8, 16), (9, 18),
    (10, 11), (10, 12), (10, 13), (11, 17), (12, 19),
    (13, 14), (13, 15), (14, 17), (15, 19), (16, 17), (18, 19)]

/-- Dodecahedron faces as cyclic vertex lists. -/
private def dodFace : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 1, 4, 2, 3], ![5, 6, 9, 7, 8], ![0, 1, 12, 10, 11],
    ![5, 6, 15, 13, 14], ![2, 3, 16, 8, 7], ![10, 11, 17, 14, 13],
    ![2, 4, 18, 9, 7], ![10, 12, 19, 15, 13], ![0, 3, 16, 17, 11],
    ![5, 8, 16, 17, 14], ![1, 4, 18, 19, 12], ![6, 9, 18, 19, 15]]

section Icosahedron

/-- The common support value for the dual golden-ratio coordinate systems. -/
private noncomputable def goldC : ℝ := 2 * φ + 1

private lemma gold_sq : φ ^ 2 = φ + 1 := by
  exact Real.goldenRatio_sq

private lemma gold_pos : 0 < φ := Real.goldenRatio_pos

private lemma gold_cube : φ ^ 3 = 2 * φ + 1 := by
  calc
    φ ^ 3 = φ * φ ^ 2 := by ring
    _ = φ * (φ + 1) := by rw [gold_sq]
    _ = 2 * φ + 1 := by nlinarith [gold_sq]

private lemma gold_four : φ ^ 4 = 3 * φ + 2 := by
  calc
    φ ^ 4 = φ * φ ^ 3 := by ring
    _ = φ * (2 * φ + 1) := by rw [gold_cube]
    _ = 3 * φ + 2 := by nlinarith [gold_sq]

private lemma gold_sq_mul (x : ℝ) : φ ^ 2 * x = (φ + 1) * x := by
  rw [gold_sq]

private lemma gold_cube_mul (x : ℝ) : φ ^ 3 * x = (2 * φ + 1) * x := by
  rw [gold_cube]

private lemma goldC_pos : 0 < goldC := by
  rw [goldC]
  nlinarith [gold_pos]

/-- Supporting-plane normals for the icosahedron faces. -/
private noncomputable def icoSuppN : Fin 20 → EuclideanSpace ℝ (Fin 3) := dodVert

/-- For each icosahedron vertex, a face containing it. -/
private def icoVertFace : Fin 12 → Fin 20 :=
  ![0, 5, 0, 5, 2, 10, 2, 10, 0, 5, 1, 6]

/-- Index witnessing the assigned icosahedron vertex-face membership. -/
private def icoVertFaceIdx : Fin 12 → Fin 3 :=
  ![0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2]

/-- The two faces containing each icosahedron edge. -/
private def icoEdgeFaces : Fin 30 → Fin 20 × Fin 20 :=
  ![(0, 1), (2, 3), (2, 4), (0, 3), (1, 4),
    (5, 6), (7, 8), (7, 9), (5, 8), (6, 9),
    (10, 11), (10, 12), (0, 11), (1, 12),
    (13, 14), (13, 15), (5, 14), (6, 15),
    (2, 7), (3, 16), (8, 16), (10, 13), (11, 17), (14, 17),
    (4, 18), (9, 18), (12, 19), (15, 19), (16, 17), (18, 19)]

/-- The five faces containing each icosahedron vertex. -/
private def icoVertFaces : Fin 12 → Fin 5 → Fin 20 :=
  ![![0, 1, 2, 3, 4], ![5, 6, 7, 8, 9], ![0, 1, 10, 11, 12],
    ![5, 6, 13, 14, 15], ![2, 3, 7, 8, 16], ![10, 11, 13, 14, 17],
    ![2, 4, 7, 9, 18], ![10, 12, 13, 15, 19], ![0, 3, 11, 16, 17],
    ![5, 8, 14, 16, 17], ![1, 4, 12, 18, 19], ![6, 9, 15, 18, 19]]

/-- Icosahedron edge lengths. -/
private lemma ico_edge_length (e : Fin 30) :
    dist (icoVert (icoEdge e).1) (icoVert (icoEdge e).2) = 2 := by
  fin_cases e
  all_goals
    simp only [icoVert, icoEdge, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      Real.dist_eq]
  all_goals rw [sq_abs, sq_abs, sq_abs]
  all_goals ring_nf
  all_goals first
    | exact cube_sqrt4
    | rw [show 2 - φ * 2 + φ ^ 2 * 2 = 4 by nlinarith [gold_sq]]
      exact cube_sqrt4

/-- Icosahedron faces are injective. -/
private lemma ico_face_inj (f : Fin 20) : Function.Injective (icoFace f) := by
  fin_cases f <;> decide

/-- Every distinct pair of vertices of an icosahedron face is a graph edge. -/
private lemma ico_face_pair_edge (f : Fin 20) (i j : Fin 3) (h : i ≠ j) :
    ∃ e : Fin 30, icoEdge e = (icoFace f i, icoFace f j) ∨
      icoEdge e = (icoFace f j, icoFace f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j
  all_goals try (exact False.elim (h rfl))
  all_goals decide

/-- Every icosahedron face edge is a graph edge. -/
private lemma ico_face_edge_exists (f : Fin 20) (i j : Fin 3)
    (h : j.val = (i.val + 1) % 3) :
    ∃ e : Fin 30, icoEdge e = (icoFace f i, icoFace f j) ∨
      icoEdge e = (icoFace f j, icoFace f i) := by
  fin_cases i <;> fin_cases j
  all_goals try (norm_num at h)
  all_goals exact ico_face_pair_edge f _ _ (by decide)

/-- Every icosahedron graph edge is a face edge. -/
private lemma ico_edge_face_exists (e : Fin 30) :
    ∃ f : Fin 20, ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (icoEdge e = (icoFace f i, icoFace f j) ∨
        icoEdge e = (icoFace f j, icoFace f i)) := by
  fin_cases e <;> decide

/-- Icosahedron edges are duplicate-free. -/
private lemma ico_edge_dup (e₁ e₂ : Fin 30)
    (h : icoEdge e₁ = icoEdge e₂ ∨ icoEdge e₁ = (icoEdge e₂).swap) :
    e₁ = e₂ := by
  revert h
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- Each icosahedron edge lies in exactly two faces. -/
private lemma ico_two_face (e : Fin 30) :
    Set.ncard {f : Fin 20 | ∃ i j : Fin 3, j.val = (i.val + 1) % 3 ∧
      (icoEdge e = (icoFace f i, icoFace f j) ∨
        icoEdge e = (icoFace f j, icoFace f i))} = 2 := by
  have hne : (icoEdgeFaces e).1 ≠ (icoEdgeFaces e).2 := by
    revert e
    decide
  refine Set.ncard_eq_two.2 ⟨_, _, hne, ?_⟩
  ext f
  fin_cases e <;> fin_cases f <;> decide

/-- Each icosahedron vertex lies in exactly five faces. -/
private lemma ico_vert_face_count (v : Fin 12) :
    Set.ncard {f : Fin 20 | ∃ i : Fin 3, icoFace f i = v} = 5 := by
  have hset : ∀ v : Fin 12, {f : Fin 20 | ∃ i : Fin 3, icoFace f i = v} =
      Set.range (icoVertFaces v) := by
    intro u
    ext f
    fin_cases u <;> fin_cases f <;> decide
  have hinj : ∀ u : Fin 12, Function.Injective (icoVertFaces u) := by
    intro u
    fin_cases u <;> decide
  rw [hset v, Set.ncard_range_of_injective (hinj v)]
  exact Nat.card_fin 5

/-- Supporting-plane upper bounds for icosahedron faces. -/
private lemma ico_supp_le (f : Fin 20) (v : Fin 12) :
    inner (𝕜 := ℝ) (icoSuppN f) (icoVert v) ≤ goldC := by
  fin_cases f <;> fin_cases v
  all_goals
    simp only [icoSuppN, dodVert, icoVert, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val, goldC]
  all_goals ring_nf
  all_goals nlinarith [gold_sq, gold_cube, gold_pos]

/-- Supporting-plane equalities on icosahedron face vertices. -/
private lemma ico_supp_eq (f : Fin 20) (i : Fin 3) :
    inner (𝕜 := ℝ) (icoSuppN f) (icoVert (icoFace f i)) = goldC := by
  fin_cases f <;> fin_cases i
  all_goals
    simp only [icoSuppN, dodVert, icoVert, icoFace, PiLp.inner_apply,
      Real.inner_apply, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Matrix.cons_val, goldC]
  all_goals ring_nf
  all_goals nlinarith [gold_sq, gold_cube]

/-- Icosahedron supporting normals are nonzero. -/
private lemma ico_supp_ne (f : Fin 20) : icoSuppN f ≠ 0 :=
  ne_zero_of_inner_eq (ico_supp_eq f 0) goldC_pos.ne'

/-- Icosahedron vertices are in convex position. -/
private lemma ico_convex_pos (v : Fin 12) :
    icoVert v ∉ convexHull ℝ (icoVert '' {u : Fin 12 | u ≠ v}) := by
  apply not_mem_convexHull_of_separation (n := icoVert v) (c := φ)
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases v <;> fin_cases u
    all_goals try (exact False.elim (hu rfl))
    all_goals
      simp only [icoVert, PiLp.inner_apply, Real.inner_apply,
        Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero,
        Fin.mk_one, Matrix.cons_val]
    all_goals ring_nf
    all_goals nlinarith [gold_sq, gold_pos]
  · fin_cases v
    all_goals
      simp only [icoVert, PiLp.inner_apply, Real.inner_apply,
        Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero,
        Fin.mk_one, Matrix.cons_val]
    all_goals ring_nf
    all_goals nlinarith [gold_sq, gold_pos]

/-- Three vertex differences spanning the icosahedron. -/
private noncomputable def icoD : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![icoVert 0 - icoVert 1, icoVert 4 - icoVert 5,
    icoVert 8 - icoVert 10]

private lemma ico_gram_det : (Matrix.gram ℝ icoD).det = 64 * φ ^ 6 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, icoD, icoVert, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val,
    PiLp.sub_apply]
  ring

/-- Full-dimensionality for the icosahedron vertex set. -/
private lemma ico_finrank : Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
    ∃ i j : Fin 12, d = icoVert i - icoVert j}) = 3 :=
  finrank_span_sub_eq_three (u := icoD)
    (by rw [ico_gram_det]; exact mul_ne_zero (by norm_num) (pow_ne_zero 6 gold_pos.ne'))
    fun k => by
      fin_cases k
      exacts [⟨0, 1, rfl⟩, ⟨4, 5, rfl⟩, ⟨8, 10, rfl⟩]

/-- Each icosahedron vertex lies in its assigned face. -/
private lemma ico_vert_mem_face :
    ∀ v : Fin 12, icoFace (icoVertFace v) (icoVertFaceIdx v) = v := by
  decide

/-- Across each edge opposite a local face vertex, the adjacent face. -/
private def icoFaceOpp : Fin 20 → Fin 3 → Fin 20 :=
  ![![11, 3, 1], ![12, 4, 0], ![7, 4, 3], ![16, 0, 2],
    ![18, 1, 2], ![14, 8, 6], ![15, 9, 5], ![2, 9, 8],
    ![16, 5, 7], ![18, 6, 7], ![13, 12, 11], ![17, 0, 10],
    ![19, 1, 10], ![10, 15, 14], ![17, 5, 13], ![19, 6, 13],
    ![17, 8, 3], ![16, 14, 11], ![19, 9, 4], ![18, 15, 12]]

private lemma gold_face_threshold :
    goldC - (φ - 1) * goldC = φ := by
  rw [goldC]
  nlinarith [gold_sq, gold_cube]

private lemma gold_face_coefficient : (φ - 1) * goldC = φ ^ 2 := by
  nlinarith [gold_face_threshold, gold_sq]

private lemma gold_face_coefficient_mul (x : ℝ) :
    ((φ - 1) * goldC) * x = φ ^ 2 * x := by
  rw [gold_face_coefficient]

/-- A face vertex is the difference of its face normal and a positive
multiple of the normal across the opposite edge. -/
private lemma ico_face_normal_relation (f : Fin 20) (i : Fin 3) :
    icoVert (icoFace f i) =
      icoSuppN f - (φ - 1) • icoSuppN (icoFaceOpp f i) := by
  ext k
  fin_cases f <;> fin_cases i <;> fin_cases k
  all_goals
    simp only [icoVert, icoFace, icoSuppN, dodVert, icoFaceOpp,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
      Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
  all_goals ring_nf
  all_goals nlinarith [gold_sq]

private lemma ico_face_inner_relation (f : Fin 20) (i : Fin 3)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner (𝕜 := ℝ) (icoVert (icoFace f i)) x =
      inner (𝕜 := ℝ) (icoSuppN f) x -
        (φ - 1) * inner (𝕜 := ℝ) (icoSuppN (icoFaceOpp f i)) x := by
  rw [ico_face_normal_relation]
  simp [inner_sub_left, inner_smul_left]

/-- The three face vertices sum to a multiple of the face normal. -/
private lemma ico_face_vertex_sum (f : Fin 20) :
    ∑ i, icoVert (icoFace f i) = φ • icoSuppN f := by
  ext k
  fin_cases f <;> fin_cases k
  all_goals
    simp only [Fin.sum_univ_three, icoVert, icoFace, icoSuppN, dodVert,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
      Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val]
  all_goals ring_nf
  all_goals nlinarith [gold_sq, gold_cube]

set_option maxHeartbeats 1000000 in
-- Expanding the 20 coordinate frames exceeds the default elaboration budget.
/-- The frame operator of each triangular face. -/
private lemma ico_face_frame (f : Fin 20) (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, inner (𝕜 := ℝ) (icoVert (icoFace f i)) x •
        icoVert (icoFace f i) =
      2 • x + ((φ - 1) * inner (𝕜 := ℝ) (icoSuppN f) x) • icoSuppN f := by
  ext k
  fin_cases f <;> fin_cases k
  all_goals
    simp only [Fin.sum_univ_three, icoVert, icoFace, icoSuppN, dodVert,
      PiLp.inner_apply, Real.inner_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val]
  all_goals ring_nf
  all_goals nlinarith [gold_sq, gold_cube, gold_sq_mul (x 0),
    gold_sq_mul (x 1), gold_sq_mul (x 2), gold_cube_mul (x 0),
    gold_cube_mul (x 1), gold_cube_mul (x 2)]

/-- Face-local barycentric weights for the icosahedron. -/
private noncomputable def icoFaceW (f : Fin 20)
    (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  (inner (𝕜 := ℝ) (icoVert (icoFace f i)) x - φ) / 2

/-- Face-local icosahedron weights are nonnegative on a supporting face. -/
private lemma ico_face_bary_nonneg (f : Fin 20)
    (x : EuclideanSpace ℝ (Fin 3))
    (hall : ∀ g : Fin 20, inner (𝕜 := ℝ) (icoSuppN g) x ≤ goldC)
    (heq : inner (𝕜 := ℝ) (icoSuppN f) x = goldC) (i : Fin 3) :
    0 ≤ icoFaceW f x i := by
  have hg := hall (icoFaceOpp f i)
  rw [icoFaceW]
  apply div_nonneg
  · apply sub_nonneg.mpr
    rw [ico_face_inner_relation, heq]
    have hcoeff : 0 ≤ φ - 1 := le_of_lt (sub_pos.mpr Real.one_lt_goldenRatio)
    have hmul := mul_le_mul_of_nonneg_left hg hcoeff
    calc
      φ = goldC - (φ - 1) * goldC := gold_face_threshold.symm
      _ ≤ goldC - (φ - 1) *
          inner (𝕜 := ℝ) (icoSuppN (icoFaceOpp f i)) x :=
        sub_le_sub_left hmul goldC
  · norm_num

/-- Face-local icosahedron weights sum to one. -/
private lemma ico_face_bary_sum (f : Fin 20)
    (x : EuclideanSpace ℝ (Fin 3))
    (heq : inner (𝕜 := ℝ) (icoSuppN f) x = goldC) :
    ∑ i, icoFaceW f x i = 1 := by
  have heqφ := congrArg (fun t : ℝ => φ * t) heq
  rw [Fin.sum_univ_three]
  fin_cases f
  all_goals
    simp only [icoFaceW, icoSuppN, dodVert, icoVert, icoFace,
      PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one,
      Matrix.cons_val, goldC] at heq heqφ ⊢
  all_goals ring_nf at heq heqφ ⊢
  all_goals nlinarith [gold_sq, gold_cube, gold_sq_mul (x 0),
    gold_sq_mul (x 1), gold_sq_mul (x 2), gold_cube_mul (x 0),
    gold_cube_mul (x 1), gold_cube_mul (x 2)]

/-- The face-local icosahedron barycentric combination recovers the point. -/
private lemma ico_face_bary_center (f : Fin 20)
    (x : EuclideanSpace ℝ (Fin 3))
    (heq : inner (𝕜 := ℝ) (icoSuppN f) x = goldC) :
    ∑ i, icoFaceW f x i • icoVert (icoFace f i) = x := by
  have hframe := ico_face_frame f x
  have hsum := ico_face_vertex_sum f
  ext k
  have hframek := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y k) hframe
  have hsumk := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y k) hsum
  have hsumkφ := congrArg (fun t : ℝ => φ * t) hsumk
  have hcoeffk := gold_face_coefficient_mul ((icoSuppN f) k)
  rw [heq] at hframek
  fin_cases k
  all_goals
    simp only [Fin.sum_univ_three, icoFaceW, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk, Fin.isValue,
      Fin.mk_zero, Fin.mk_one] at hframek hsumk hsumkφ hcoeffk ⊢
  all_goals ring_nf at hframek hsumkφ hcoeffk ⊢
  all_goals nlinarith [hframek, hsumk, hsumkφ, hcoeffk]

/-- A point satisfying all the icosahedron face inequalities, with equality for a face, lies in
that face hull. -/
private lemma ico_mem_face_of_eq (f : Fin 20)
    (x : EuclideanSpace ℝ (Fin 3))
    (hall : ∀ g : Fin 20, inner (𝕜 := ℝ) (icoSuppN g) x ≤ goldC)
    (heq : inner (𝕜 := ℝ) (icoSuppN f) x = goldC) :
    x ∈ convexHull ℝ (icoVert '' Set.range (icoFace f)) := by
  apply mem_convexHull_of_exists_fintype (icoFaceW f x)
      (fun i : Fin 3 => icoVert (icoFace f i))
      (ico_face_bary_nonneg f x hall heq) (ico_face_bary_sum f x heq)
  · intro i
    exact Set.mem_image_of_mem _ (Set.mem_range_self i)
  · exact ico_face_bary_center f x heq

/-- The origin lies in the icosahedron hull. -/
private lemma ico_zero_mem :
    0 ∈ convexHull ℝ (Set.range icoVert) :=
  zero_mem_convexHull_of_add_eq_zero (Set.mem_range_self 0) (Set.mem_range_self 3) (by
    ext k
    fin_cases k <;> simp [icoVert])

/-- Some icosahedron face normal is positive on every nonzero direction. -/
private lemma ico_normals_positive (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ≠ 0) : ∃ f : Fin 20, 0 < inner (𝕜 := ℝ) (icoSuppN f) x := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h0 := hcon 0
  have h1 := hcon 1
  have h2 := hcon 2
  have h5 := hcon 5
  have h6 := hcon 6
  have h13 := hcon 13
  simp only [icoSuppN, dodVert, PiLp.inner_apply, Real.inner_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val] at h0 h1 h2 h5 h6 h13
  ring_nf at h0 h1 h2 h5 h6 h13
  have ha : x 0 + φ ^ 2 * x 2 = 0 := by linarith
  have hb : -x 0 + φ ^ 2 * x 2 = 0 := by linarith
  have hx0 : x 0 = 0 := by linarith
  have hzprod : φ ^ 2 * x 2 = 0 := by linarith
  have hz : x 2 = 0 :=
    (mul_eq_zero.mp hzprod).resolve_left (pow_ne_zero 2 (ne_of_gt gold_pos))
  have hc : φ ^ 2 * x 1 + x 2 = 0 := by linarith
  have hyprod : φ ^ 2 * x 1 = 0 := by linarith
  have hy : x 1 = 0 :=
    (mul_eq_zero.mp hyprod).resolve_left (pow_ne_zero 2 (ne_of_gt gold_pos))
  apply hx
  ext k
  fin_cases k
  · exact hx0
  · exact hy
  · exact hz

/-- A point satisfying all the icosahedron face inequalities lies in the icosahedron hull. -/
private lemma ico_mem_hull (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ f : Fin 20, inner (𝕜 := ℝ) (icoSuppN f) x ≤ goldC) :
    x ∈ convexHull ℝ (Set.range icoVert) :=
  mem_of_mem_all_halfspaces icoSuppN goldC goldC_pos _ (convex_convexHull ℝ _)
    ico_zero_mem ico_normals_positive
    (fun f y hall heq => convexHull_mono (Set.image_subset_range _ _)
      (ico_mem_face_of_eq f y hall heq)) hx

end Icosahedron

section Dodecahedron

/-- Supporting-plane normals for the dodecahedron faces. -/
private noncomputable def dodSuppN : Fin 12 → EuclideanSpace ℝ (Fin 3) :=
  icoVert

/-- For each dodecahedron vertex, a face containing it. -/
private def dodVertFace : Fin 20 → Fin 12 :=
  ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 5, 6, 7]

/-- Index witnessing the assigned dodecahedron vertex-face membership. -/
private def dodVertFaceIdx : Fin 20 → Fin 5 :=
  ![0, 1, 3, 4, 2, 0, 1, 3, 4, 2, 3, 4, 2, 3, 4, 2, 2, 2, 2, 2]

/-- The two faces containing each dodecahedron edge. -/
private def dodEdgeFaces : Fin 30 → Fin 12 × Fin 12 :=
  ![(0, 2), (0, 8), (2, 8), (0, 10), (2, 10),
    (0, 4), (0, 6), (4, 6), (4, 8), (6, 10),
    (1, 3), (1, 9), (3, 9), (1, 11), (3, 11),
    (1, 4), (1, 6), (4, 9), (6, 11), (2, 5),
    (2, 7), (5, 7), (5, 8), (7, 10), (3, 5),
    (3, 7), (5, 9), (7, 11), (8, 9), (10, 11)]

/-- The three faces containing each dodecahedron vertex. -/
private def dodVertFaces : Fin 20 → Fin 3 → Fin 12 := icoFace

private lemma gold_sqrt_four_sq : Real.sqrt (4 * φ ^ 2) = 2 * φ := by
  rw [show 4 * φ ^ 2 = (2 * φ) ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_of_pos (mul_pos (by norm_num) gold_pos)]

private lemma gold_edge_radicand :
    1 - φ * 2 + φ ^ 2 * 3 - φ ^ 3 * 2 + φ ^ 4 = 4 := by
  nlinarith [gold_sq, gold_cube, gold_four]

private lemma gold_diag_radicand_one :
    1 + φ * 2 + φ ^ 2 * 3 - φ ^ 3 * 2 + φ ^ 4 = 4 * φ ^ 2 := by
  nlinarith [gold_sq, gold_cube, gold_four]

private lemma gold_diag_radicand_two :
    2 - φ ^ 2 * 2 + φ ^ 4 * 2 = 4 * φ ^ 2 := by
  nlinarith [gold_sq, gold_four]

/-- Dodecahedron edge lengths. -/
private lemma dod_edge_length (e : Fin 30) :
    dist (dodVert (dodEdge e).1) (dodVert (dodEdge e).2) = 2 := by
  fin_cases e
  all_goals
    simp only [dodVert, dodEdge, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      Real.dist_eq]
  all_goals rw [sq_abs, sq_abs, sq_abs]
  all_goals ring_nf
  all_goals first
    | exact cube_sqrt4
    | rw [gold_edge_radicand]
      exact cube_sqrt4

/-- Dodecahedron faces are injective. -/
private lemma dod_face_inj (f : Fin 12) : Function.Injective (dodFace f) := by
  fin_cases f <;> decide

/-- Every cyclic dodecahedron face edge is a graph edge. -/
private lemma dod_face_edge_exists (f : Fin 12) (i j : Fin 5)
    (h : j.val = (i.val + 1) % 5) :
    ∃ e : Fin 30, dodEdge e = (dodFace f i, dodFace f j) ∨
      dodEdge e = (dodFace f j, dodFace f i) := by
  fin_cases f <;> fin_cases i <;> fin_cases j
  all_goals try (norm_num at h)
  all_goals decide

/-- Dodecahedron face diagonals have length `2φ`. -/
private lemma dod_face_diag (f : Fin 12) (h i j : Fin 5)
    (hh : h.val = (i.val + 5 - 1) % 5)
    (hj : j.val = (i.val + 1) % 5) :
    dist (dodVert (dodFace f h)) (dodVert (dodFace f j)) = 2 * φ := by
  fin_cases i <;> fin_cases h <;> fin_cases j
  all_goals try (norm_num at hh)
  all_goals try (norm_num at hj)
  all_goals fin_cases f
  all_goals
    simp only [dodVert, dodFace, EuclideanSpace.dist_eq, Fin.sum_univ_three,
      Fin.reduceFinMk, Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val,
      Real.dist_eq]
  all_goals simp only [sq_abs]
  all_goals ring_nf
  all_goals first
    | simpa [mul_comm] using gold_sqrt_four_sq
    | rw [gold_diag_radicand_one]
      simpa [mul_comm] using gold_sqrt_four_sq
    | rw [gold_diag_radicand_two]
      simpa [mul_comm] using gold_sqrt_four_sq

/-- Every dodecahedron graph edge is a face edge. -/
private lemma dod_edge_face_exists (e : Fin 30) :
    ∃ f : Fin 12, ∃ i j : Fin 5, j.val = (i.val + 1) % 5 ∧
      (dodEdge e = (dodFace f i, dodFace f j) ∨
        dodEdge e = (dodFace f j, dodFace f i)) := by
  fin_cases e <;> decide

/-- Dodecahedron edges are duplicate-free. -/
private lemma dod_edge_dup (e₁ e₂ : Fin 30)
    (h : dodEdge e₁ = dodEdge e₂ ∨ dodEdge e₁ = (dodEdge e₂).swap) :
    e₁ = e₂ := by
  revert h
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- Each dodecahedron edge lies in exactly two faces. -/
private lemma dod_two_face (e : Fin 30) :
    Set.ncard {f : Fin 12 | ∃ i j : Fin 5, j.val = (i.val + 1) % 5 ∧
      (dodEdge e = (dodFace f i, dodFace f j) ∨
        dodEdge e = (dodFace f j, dodFace f i))} = 2 := by
  have hne : (dodEdgeFaces e).1 ≠ (dodEdgeFaces e).2 := by
    revert e
    decide
  refine Set.ncard_eq_two.2 ⟨_, _, hne, ?_⟩
  ext f
  fin_cases e <;> fin_cases f <;> decide

/-- Each dodecahedron vertex lies in exactly three faces. -/
private lemma dod_vert_face_count (v : Fin 20) :
    Set.ncard {f : Fin 12 | ∃ i : Fin 5, dodFace f i = v} = 3 := by
  have hset : ∀ u : Fin 20, {f : Fin 12 | ∃ i : Fin 5, dodFace f i = u} =
      Set.range (dodVertFaces u) := by
    intro u
    ext f
    fin_cases u <;> fin_cases f <;> decide
  have hinj : ∀ u : Fin 20, Function.Injective (dodVertFaces u) := by
    intro u
    fin_cases u <;> decide
  rw [hset v, Set.ncard_range_of_injective (hinj v)]
  exact Nat.card_fin 3

/-- Supporting-plane equalities on dodecahedron face vertices. -/
private lemma dod_supp_eq (f : Fin 12) (i : Fin 5) :
    inner (𝕜 := ℝ) (dodSuppN f) (dodVert (dodFace f i)) = goldC := by
  fin_cases f <;> fin_cases i
  all_goals
    simp only [dodSuppN, icoVert, dodVert, dodFace, PiLp.inner_apply,
      Real.inner_apply, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
      Fin.mk_zero, Fin.mk_one, Matrix.cons_val, goldC]
  all_goals ring_nf
  all_goals nlinarith [gold_sq, gold_cube]

/-- A dodecahedron vertex outside a face lies strictly below its support plane. -/
private lemma dod_supp_lt_of_not_mem (f : Fin 12) (v : Fin 20)
    (hnot : ¬ ∃ i : Fin 5, dodFace f i = v) :
    inner (𝕜 := ℝ) (dodSuppN f) (dodVert v) < goldC := by
  fin_cases f <;> fin_cases v
  all_goals first
    | exact False.elim (hnot (by decide))
    | simp only [dodSuppN, icoVert, dodVert, PiLp.inner_apply,
        Real.inner_apply, Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue,
        Fin.mk_zero, Fin.mk_one, Matrix.cons_val, goldC]
      ring_nf
      nlinarith [gold_sq, gold_cube, gold_four, gold_pos]

/-- Supporting-plane upper bounds for dodecahedron faces. -/
private lemma dod_supp_le (f : Fin 12) (v : Fin 20) :
    inner (𝕜 := ℝ) (dodSuppN f) (dodVert v) ≤ goldC :=
  inner_le_of_eq_of_lt (dod_supp_eq f) (dod_supp_lt_of_not_mem f) v

/-- Dodecahedron supporting normals are nonzero. -/
private lemma dod_supp_ne (f : Fin 12) : dodSuppN f ≠ 0 :=
  ne_zero_of_inner_eq (dod_supp_eq f 0) goldC_pos.ne'

set_option maxHeartbeats 1000000 in
-- The 20-by-20 explicit vertex separation table exceeds the default budget.
/-- Dodecahedron vertices are in convex position. -/
private lemma dod_convex_pos (v : Fin 20) :
    dodVert v ∉ convexHull ℝ (dodVert '' {u : Fin 20 | u ≠ v}) := by
  apply not_mem_convexHull_of_separation (n := dodVert v) (c := 3 * φ + 1)
  · intro s hs
    obtain ⟨u, hu, rfl⟩ := hs
    simp only [Set.mem_ofPred_eq] at hu
    fin_cases v <;> fin_cases u
    all_goals try (exact False.elim (hu rfl))
    all_goals
      simp only [dodVert, PiLp.inner_apply, Real.inner_apply,
        Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero,
        Fin.mk_one, Matrix.cons_val]
    all_goals ring_nf
    all_goals nlinarith [gold_sq, gold_cube, gold_four, gold_pos]
  · fin_cases v
    all_goals
      simp only [dodVert, PiLp.inner_apply, Real.inner_apply,
        Fin.sum_univ_three, Fin.reduceFinMk, Fin.isValue, Fin.mk_zero,
        Fin.mk_one, Matrix.cons_val]
    all_goals ring_nf
    all_goals nlinarith [gold_sq, gold_cube, gold_four, gold_pos]

/-- Three vertex differences spanning the dodecahedron. -/
private noncomputable def dodD : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![dodVert 0 - dodVert 1, dodVert 16 - dodVert 17,
    dodVert 2 - dodVert 7]

private lemma dod_gram_det : (Matrix.gram ℝ dodD).det = 64 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.gram_apply, dodD, dodVert, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val,
    PiLp.sub_apply]
  norm_num

/-- Full-dimensionality for the dodecahedron vertex set. -/
private lemma dod_finrank : Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
    ∃ i j : Fin 20, d = dodVert i - dodVert j}) = 3 :=
  finrank_span_sub_eq_three (u := dodD)
    (by rw [dod_gram_det]; norm_num)
    fun k => by
      fin_cases k
      exacts [⟨0, 1, rfl⟩, ⟨16, 17, rfl⟩, ⟨2, 7, rfl⟩]

/-- The origin lies in the dodecahedron hull. -/
private lemma dod_zero_mem :
    0 ∈ convexHull ℝ (Set.range dodVert) :=
  zero_mem_convexHull_of_add_eq_zero (Set.mem_range_self 0) (Set.mem_range_self 6) (by
    ext k
    fin_cases k <;> simp [dodVert])

/-- A point satisfying all the dodecahedron face inequalities lies in the dodecahedron hull. -/
private lemma dod_mem_hull (x : EuclideanSpace ℝ (Fin 3))
    (hx : ∀ f : Fin 12, inner (𝕜 := ℝ) (dodSuppN f) x ≤ goldC) :
    x ∈ convexHull ℝ (Set.range dodVert) := by
  by_contra hnot
  have hclosed : IsClosed (convexHull ℝ (Set.range dodVert)) :=
    (Set.finite_range dodVert).isClosed_convexHull ℝ
  obtain ⟨F, u, hFu, hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (Set.range dodVert)) hclosed hnot
  let n : EuclideanSpace ℝ (Fin 3) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm F
  have hn (z : EuclideanSpace ℝ (Fin 3)) :
      inner (𝕜 := ℝ) n z = F z := by
    simpa only [n] using
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := z) (y := F))
  have hu_pos : 0 < u := by
    have h0 := hFu 0 dod_zero_mem
    simpa using h0
  let y : EuclideanSpace ℝ (Fin 3) := (goldC / u) • n
  have hy : y ∈ convexHull ℝ (Set.range icoVert) := by
    refine ico_mem_hull y fun k => ?_
    have hk := hFu (dodVert k)
      (subset_convexHull ℝ _ (Set.mem_range_self k))
    have hscale : 0 ≤ goldC / u := (div_pos goldC_pos hu_pos).le
    calc
      inner (𝕜 := ℝ) (icoSuppN k) y =
          (goldC / u) * F (dodVert k) := by
        simp only [icoSuppN, y, inner_smul_right]
        rw [real_inner_comm, hn]
      _ ≤ (goldC / u) * u := mul_le_mul_of_nonneg_left hk.le hscale
      _ = goldC := div_mul_cancel₀ goldC hu_pos.ne'
  have hyx : inner (𝕜 := ℝ) y x ≤ goldC := by
    rw [real_inner_comm]
    apply inner_le_of_mem_convexHull _ hy
    intro s hs
    obtain ⟨f, rfl⟩ := hs
    rw [real_inner_comm]
    exact hx f
  have hyx' : (goldC / u) * inner (𝕜 := ℝ) n x ≤ goldC := by
    simpa only [y, inner_smul_left, conj_trivial, smul_eq_mul] using hyx
  have hscale_pos : 0 < goldC / u := div_pos goldC_pos hu_pos
  have hprod : (goldC / u) * u = goldC :=
    div_mul_cancel₀ goldC hu_pos.ne'
  have hmul : (goldC / u) * inner (𝕜 := ℝ) n x ≤
      (goldC / u) * u := by
    rwa [hprod]
  have hnx : inner (𝕜 := ℝ) n x ≤ u :=
    le_of_mul_le_mul_of_pos_left hmul hscale_pos
  rw [hn] at hnx
  exact (not_lt_of_ge hnx) hux

/-- Each dodecahedron vertex lies in its assigned face. -/
private lemma dod_vert_mem_face :
    ∀ v : Fin 20, dodFace (dodVertFace v) (dodVertFaceIdx v) = v := by
  decide

set_option maxHeartbeats 1000000 in
-- The finite check covers 120 ordered pairs of nonincident pentagon edges.
/-- Nonincident cyclic edges of a dodecahedron face are disjoint. -/
private lemma dod_edge_disjoint (f : Fin 12) (i₁ j₁ i₂ j₂ : Fin 5)
    (h1 : j₁.val = (i₁.val + 1) % 5)
    (h2 : j₂.val = (i₂.val + 1) % 5)
    (d1 : i₁ ≠ i₂) (d2 : i₁ ≠ j₂) (d3 : j₁ ≠ i₂) (d4 : j₁ ≠ j₂) :
    Disjoint
      (convexHull ℝ {dodVert (dodFace f i₁), dodVert (dodFace f j₁)})
      (convexHull ℝ {dodVert (dodFace f i₂), dodVert (dodFace f j₂)}) := by
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂
  all_goals try (norm_num at h1)
  all_goals try (norm_num at h2)
  all_goals try (exact False.elim (d1 rfl))
  all_goals try (exact False.elim (d2 rfl))
  all_goals try (exact False.elim (d3 rfl))
  all_goals fin_cases f
  all_goals
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [convexHull_pair, segment_eq_image_lineMap] at hx1 hx2
    obtain ⟨t, ht, rfl⟩ := hx1
    obtain ⟨s, hs, heq⟩ := hx2
    have heq0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) heq
    have heq1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) heq
    have heq2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) heq
    simp only [AffineMap.lineMap_apply_module, dodVert, dodFace,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.reduceFinMk,
      Fin.isValue, Fin.mk_zero, Fin.mk_one, Matrix.cons_val] at heq0 heq1 heq2
    ring_nf at heq0 heq1 heq2
    rcases ht with ⟨ht0, ht1⟩
    rcases hs with ⟨hs0, hs1⟩
    nlinarith [gold_sq, gold_cube, gold_four, gold_pos,
      gold_sq_mul t, gold_sq_mul s, gold_cube_mul t, gold_cube_mul s]

end Dodecahedron
end GoldenSolids

/-- **Classification of the Platonic solids.** Let $V, E, F, p, q$ be natural numbers with
$V, E, F > 0$ and $p, q \ge 3$, and let $l > 0$ and $d > 0$ be real numbers. Let
$x_0, \dots, x_{V-1}$ be points of the Euclidean space $\mathbb{R}^3$, let $K$ be their convex
hull and let $\partial K$ be its topological boundary. Let each edge $e < E$ be an ordered pair
$(a_e, b_e)$ of point indices, with segment $[x_{a_e}, x_{b_e}]$, and let each face $f < F$ be a
list $\phi_f(0), \dots, \phi_f(p-1)$ of point indices, read cyclically: positions are taken
modulo $p$, the sides of $f$ are the pairs $(\phi_f(i), \phi_f(i+1))$, and the filled face is
the convex hull of $x_{\phi_f(0)}, \dots, x_{\phi_f(p-1)}$. An edge $e$ lies on side $i$ of $f$
when $(a_e, b_e)$ equals $(\phi_f(i), \phi_f(i+1))$ or $(\phi_f(i+1), \phi_f(i))$. Assume:
$K$ is convex and contains every $x_i$; no $x_i$ lies in the convex hull of the $x_j$ with
$j \ne i$; the differences $x_i - x_j$ span a space of dimension $3$; every edge segment has
length $l$; for every face $f$ and position $i$,
$\operatorname{dist}(x_{\phi_f(i)}, x_{\phi_f(i+1)}) = l$ and
$\operatorname{dist}(x_{\phi_f(i-1)}, x_{\phi_f(i+1)}) = d$; the indices
$\phi_f(0), \dots, \phi_f(p-1)$ of each face are distinct; no vertex $x_{\phi_f(k)}$ of a face
lies in the convex hull of the other vertices of that face; two sides $(i_1, i_1+1)$ and
$(i_2, i_2+1)$ of a face whose four endpoint positions are all different have disjoint
segments; some edge lies on each side of every face, and every edge lies on a side of some face;
every edge lies on a side of exactly two faces; every edge segment and every filled face is
contained in $K$; the differences of the vertices of each face span a space of dimension at
most $2$; for every face $f$ there are a nonzero vector $n$ and a real $c$ with
$\langle n, x \rangle \le c$ for all $x \in K$ and $\langle n, x_{\phi_f(i)} \rangle = c$ for
every position $i$; two edges $e_1, e_2$ with $(a_{e_1}, b_{e_1})$ equal to
$(a_{e_2}, b_{e_2})$ or $(b_{e_2}, a_{e_2})$ are equal; two faces with the same set of indices
are equal; every $x_i$, every edge segment and every filled face is contained in $\partial K$;
every point of $\partial K$ lies in some filled face; every point index occurs in exactly $q$
faces; and $2E = pF$, $2E = qV$ and $V - E + F = 2$. Then $(p, q, V, E, F)$ is one of
$(3, 3, 4, 6, 4)$ (tetrahedron), $(4, 3, 8, 12, 6)$ (cube), $(3, 4, 6, 12, 8)$ (octahedron),
$(5, 3, 20, 30, 12)$ (dodecahedron) or $(3, 5, 12, 30, 20)$ (icosahedron).

Conversely, each of these five tuples $(p, q, V, E, F)$ is realized: there are points, edges,
faces and reals $l, d > 0$ satisfying all the conditions above, except that the points, edge
segments and filled faces are required to lie in $\partial K$ but not separately in $K$.

Euler's relation $V - E + F = 2$ and the incidence counts $2E = pF$, $2E = qV$ are hypotheses,
and the classification is up to the tuple $(p, q, V, E, F)$, not up to congruence. Together they
give $1/p + 1/q > 1/2$, which leaves the five tuples; explicit coordinates realize each one.

Source: https://en.wikipedia.org/wiki/Platonic_solid (statement `platonic-solids-s1`); proves
`Wanted` entry `platonic_solids_classification`.
-/
theorem platonic_solids_classification :
    ((∀ (V E F p q : ℕ) (verts : Fin V → EuclideanSpace ℝ (Fin 3))
      (edgeEnds : Fin E → Fin V × Fin V) (faceVerts : Fin F → Fin p → Fin V)
      (body : Set (EuclideanSpace ℝ (Fin 3))) (l angleDiag : ℝ),
      0 < V → 0 < E → 0 < F → 3 ≤ p → 3 ≤ q → 0 < l → 0 < angleDiag →
      body = convexHull ℝ (Set.range verts) →
      Convex ℝ body →
      (∀ v : Fin V, verts v ∈ body) →
      (∀ v : Fin V, verts v ∉ convexHull ℝ (verts '' {w : Fin V | w ≠ v})) →
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin V, d = verts i - verts j}) = 3) →
      (∀ e : Fin E, dist (verts (edgeEnds e).1) (verts (edgeEnds e).2) = l) →
      (∀ f : Fin F, ∀ i j : Fin p,
        j.val = (i.val + 1) % p →
        dist (verts (faceVerts f i)) (verts (faceVerts f j)) = l) →
      (∀ f : Fin F, ∀ h i j : Fin p,
        h.val = (i.val + p - 1) % p → j.val = (i.val + 1) % p →
        dist (verts (faceVerts f h)) (verts (faceVerts f j)) = angleDiag) →
      (∀ f : Fin F, Function.Injective (faceVerts f)) →
      (∀ f : Fin F, ∀ k : Fin p,
        verts (faceVerts f k) ∉ convexHull ℝ
          (verts '' (Set.range (faceVerts f) \ {faceVerts f k}))) →
      (∀ f : Fin F, ∀ i₁ j₁ i₂ j₂ : Fin p,
        j₁.val = (i₁.val + 1) % p → j₂.val = (i₂.val + 1) % p →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {verts (faceVerts f i₁), verts (faceVerts f j₁)})
          (convexHull ℝ {verts (faceVerts f i₂), verts (faceVerts f j₂)})) →
      (∀ f : Fin F, ∀ i j : Fin p,
        j.val = (i.val + 1) % p →
        ∃ e : Fin E, edgeEnds e = (faceVerts f i, faceVerts f j) ∨
          edgeEnds e = (faceVerts f j, faceVerts f i)) →
      (∀ e : Fin E, ∃ f : Fin F, ∃ i j : Fin p,
        j.val = (i.val + 1) % p ∧
        (edgeEnds e = (faceVerts f i, faceVerts f j) ∨
          edgeEnds e = (faceVerts f j, faceVerts f i))) →
      (∀ e : Fin E, Set.ncard {f : Fin F | ∃ i j : Fin p,
        j.val = (i.val + 1) % p ∧
        (edgeEnds e = (faceVerts f i, faceVerts f j) ∨
          edgeEnds e = (faceVerts f j, faceVerts f i))} = 2) →
      (∀ e : Fin E, convexHull ℝ {verts (edgeEnds e).1, verts (edgeEnds e).2} ⊆ body) →
      (∀ f : Fin F, convexHull ℝ (verts '' Set.range (faceVerts f)) ⊆ body) →
      (∀ f : Fin F, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin p, d = verts (faceVerts f i) - verts (faceVerts f j)}) ≤ 2) →
      (∀ f : Fin F, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ body, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin p, inner (𝕜 := ℝ) n (verts (faceVerts f i)) = c)) →
      (∀ e₁ e₂ : Fin E,
        (edgeEnds e₁ = edgeEnds e₂ ∨ edgeEnds e₁ = (edgeEnds e₂).swap) → e₁ = e₂) →
      (∀ f₁ f₂ : Fin F, Set.range (faceVerts f₁) = Set.range (faceVerts f₂) → f₁ = f₂) →
      (∀ v : Fin V, verts v ∈ frontier body) →
      (∀ e : Fin E, convexHull ℝ {verts (edgeEnds e).1, verts (edgeEnds e).2} ⊆ frontier body) →
      (∀ f : Fin F, convexHull ℝ (verts '' Set.range (faceVerts f)) ⊆ frontier body) →
      (∀ x ∈ frontier body, ∃ f : Fin F,
        x ∈ convexHull ℝ (verts '' Set.range (faceVerts f))) →
      (∀ v : Fin V, Set.ncard {f : Fin F | ∃ i, faceVerts f i = v} = q) →
      2 * E = p * F → 2 * E = q * V →
      (V : ℤ) - (E : ℤ) + (F : ℤ) = 2 →
      ((p = 3 ∧ q = 3 ∧ V = 4 ∧ E = 6 ∧ F = 4) ∨
      (p = 4 ∧ q = 3 ∧ V = 8 ∧ E = 12 ∧ F = 6) ∨
      (p = 3 ∧ q = 4 ∧ V = 6 ∧ E = 12 ∧ F = 8) ∨
      (p = 5 ∧ q = 3 ∧ V = 20 ∧ E = 30 ∧ F = 12) ∨
      (p = 3 ∧ q = 5 ∧ V = 12 ∧ E = 30 ∧ F = 20))) ∧
    ((∃ (w : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ee : Fin 6 → Fin 4 × Fin 4)
      (fv : Fin 4 → Fin 3 → Fin 4) (b : Set (EuclideanSpace ℝ (Fin 3)))
      (ll dd : ℝ),
      0 < ll ∧ 0 < dd ∧
      b = convexHull ℝ (Set.range w) ∧
      Convex ℝ b ∧
      (∀ v : Fin 4, w v ∈ frontier b) ∧
      (∀ v : Fin 4, w v ∉ convexHull ℝ (w '' {u : Fin 4 | u ≠ v})) ∧
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 4, d = w i - w j}) = 3) ∧
      (∀ e : Fin 6, dist (w (ee e).1) (w (ee e).2) = ll) ∧
      (∀ (f : Fin 4) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        dist (w (fv f i)) (w (fv f j)) = ll) ∧
      (∀ (f : Fin 4) (h i j : Fin 3), h.val = (i.val + 3 - 1) % 3 →
        j.val = (i.val + 1) % 3 → dist (w (fv f h)) (w (fv f j)) = dd) ∧
      (∀ f : Fin 4, Function.Injective (fv f)) ∧
      (∀ (f : Fin 4) (k : Fin 3), w (fv f k) ∉ convexHull ℝ
        (w '' (Set.range (fv f) \ {fv f k}))) ∧
      (∀ (f : Fin 4) (i₁ j₁ i₂ j₂ : Fin 3),
        j₁.val = (i₁.val + 1) % 3 →
        j₂.val = (i₂.val + 1) % 3 →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {w (fv f i₁), w (fv f j₁)})
          (convexHull ℝ {w (fv f i₂), w (fv f j₂)})) ∧
      (∀ (f : Fin 4) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        ∃ e : Fin 6, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i)) ∧
      (∀ e : Fin 6, ∃ f : Fin 4, ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) ∧
      (∀ e : Fin 6, Set.ncard {f : Fin 4 | ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))} = 2) ∧
      (∀ f : Fin 4, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 3, d = w (fv f i) - w (fv f j)}) ≤ 2) ∧
      (∀ f : Fin 4, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ b, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin 3, inner (𝕜 := ℝ) n (w (fv f i)) = c)) ∧
      (∀ e₁ e₂ : Fin 6, (ee e₁ = ee e₂ ∨ ee e₁ = (ee e₂).swap) → e₁ = e₂) ∧
      (∀ f₁ f₂ : Fin 4, Set.range (fv f₁) = Set.range (fv f₂) → f₁ = f₂) ∧
      (∀ e : Fin 6, convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier b) ∧
      (∀ f : Fin 4, convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier b) ∧
      (∀ x ∈ frontier b, ∃ f : Fin 4,
        x ∈ convexHull ℝ (w '' Set.range (fv f))) ∧
      (∀ v : Fin 4, Set.ncard {f : Fin 4 | ∃ i : Fin 3, fv f i = v} = 3) ∧
      2 * 6 = 3 * 4 ∧ 2 * 6 = 3 * 4 ∧ (4 : ℤ) - (6 : ℤ) + (4 : ℤ) = 2) ∧
    (∃ (w : Fin 8 → EuclideanSpace ℝ (Fin 3)) (ee : Fin 12 → Fin 8 × Fin 8)
      (fv : Fin 6 → Fin 4 → Fin 8) (b : Set (EuclideanSpace ℝ (Fin 3)))
      (ll dd : ℝ),
      0 < ll ∧ 0 < dd ∧
      b = convexHull ℝ (Set.range w) ∧
      Convex ℝ b ∧
      (∀ v : Fin 8, w v ∈ frontier b) ∧
      (∀ v : Fin 8, w v ∉ convexHull ℝ (w '' {u : Fin 8 | u ≠ v})) ∧
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 8, d = w i - w j}) = 3) ∧
      (∀ e : Fin 12, dist (w (ee e).1) (w (ee e).2) = ll) ∧
      (∀ (f : Fin 6) (i j : Fin 4), j.val = (i.val + 1) % 4 →
        dist (w (fv f i)) (w (fv f j)) = ll) ∧
      (∀ (f : Fin 6) (h i j : Fin 4), h.val = (i.val + 4 - 1) % 4 →
        j.val = (i.val + 1) % 4 → dist (w (fv f h)) (w (fv f j)) = dd) ∧
      (∀ f : Fin 6, Function.Injective (fv f)) ∧
      (∀ (f : Fin 6) (k : Fin 4), w (fv f k) ∉ convexHull ℝ
        (w '' (Set.range (fv f) \ {fv f k}))) ∧
      (∀ (f : Fin 6) (i₁ j₁ i₂ j₂ : Fin 4),
        j₁.val = (i₁.val + 1) % 4 →
        j₂.val = (i₂.val + 1) % 4 →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {w (fv f i₁), w (fv f j₁)})
          (convexHull ℝ {w (fv f i₂), w (fv f j₂)})) ∧
      (∀ (f : Fin 6) (i j : Fin 4), j.val = (i.val + 1) % 4 →
        ∃ e : Fin 12, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i)) ∧
      (∀ e : Fin 12, ∃ f : Fin 6, ∃ i j : Fin 4,
        j.val = (i.val + 1) % 4 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) ∧
      (∀ e : Fin 12, Set.ncard {f : Fin 6 | ∃ i j : Fin 4,
        j.val = (i.val + 1) % 4 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))} = 2) ∧
      (∀ f : Fin 6, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 4, d = w (fv f i) - w (fv f j)}) ≤ 2) ∧
      (∀ f : Fin 6, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ b, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin 4, inner (𝕜 := ℝ) n (w (fv f i)) = c)) ∧
      (∀ e₁ e₂ : Fin 12, (ee e₁ = ee e₂ ∨ ee e₁ = (ee e₂).swap) → e₁ = e₂) ∧
      (∀ f₁ f₂ : Fin 6, Set.range (fv f₁) = Set.range (fv f₂) → f₁ = f₂) ∧
      (∀ e : Fin 12, convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier b) ∧
      (∀ f : Fin 6, convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier b) ∧
      (∀ x ∈ frontier b, ∃ f : Fin 6,
        x ∈ convexHull ℝ (w '' Set.range (fv f))) ∧
      (∀ v : Fin 8, Set.ncard {f : Fin 6 | ∃ i : Fin 4, fv f i = v} = 3) ∧
      2 * 12 = 4 * 6 ∧ 2 * 12 = 3 * 8 ∧ (8 : ℤ) - (12 : ℤ) + (6 : ℤ) = 2) ∧
    (∃ (w : Fin 6 → EuclideanSpace ℝ (Fin 3)) (ee : Fin 12 → Fin 6 × Fin 6)
      (fv : Fin 8 → Fin 3 → Fin 6) (b : Set (EuclideanSpace ℝ (Fin 3)))
      (ll dd : ℝ),
      0 < ll ∧ 0 < dd ∧
      b = convexHull ℝ (Set.range w) ∧
      Convex ℝ b ∧
      (∀ v : Fin 6, w v ∈ frontier b) ∧
      (∀ v : Fin 6, w v ∉ convexHull ℝ (w '' {u : Fin 6 | u ≠ v})) ∧
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 6, d = w i - w j}) = 3) ∧
      (∀ e : Fin 12, dist (w (ee e).1) (w (ee e).2) = ll) ∧
      (∀ (f : Fin 8) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        dist (w (fv f i)) (w (fv f j)) = ll) ∧
      (∀ (f : Fin 8) (h i j : Fin 3), h.val = (i.val + 3 - 1) % 3 →
        j.val = (i.val + 1) % 3 → dist (w (fv f h)) (w (fv f j)) = dd) ∧
      (∀ f : Fin 8, Function.Injective (fv f)) ∧
      (∀ (f : Fin 8) (k : Fin 3), w (fv f k) ∉ convexHull ℝ
        (w '' (Set.range (fv f) \ {fv f k}))) ∧
      (∀ (f : Fin 8) (i₁ j₁ i₂ j₂ : Fin 3),
        j₁.val = (i₁.val + 1) % 3 →
        j₂.val = (i₂.val + 1) % 3 →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {w (fv f i₁), w (fv f j₁)})
          (convexHull ℝ {w (fv f i₂), w (fv f j₂)})) ∧
      (∀ (f : Fin 8) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        ∃ e : Fin 12, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i)) ∧
      (∀ e : Fin 12, ∃ f : Fin 8, ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) ∧
      (∀ e : Fin 12, Set.ncard {f : Fin 8 | ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))} = 2) ∧
      (∀ f : Fin 8, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 3, d = w (fv f i) - w (fv f j)}) ≤ 2) ∧
      (∀ f : Fin 8, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ b, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin 3, inner (𝕜 := ℝ) n (w (fv f i)) = c)) ∧
      (∀ e₁ e₂ : Fin 12, (ee e₁ = ee e₂ ∨ ee e₁ = (ee e₂).swap) → e₁ = e₂) ∧
      (∀ f₁ f₂ : Fin 8, Set.range (fv f₁) = Set.range (fv f₂) → f₁ = f₂) ∧
      (∀ e : Fin 12, convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier b) ∧
      (∀ f : Fin 8, convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier b) ∧
      (∀ x ∈ frontier b, ∃ f : Fin 8,
        x ∈ convexHull ℝ (w '' Set.range (fv f))) ∧
      (∀ v : Fin 6, Set.ncard {f : Fin 8 | ∃ i : Fin 3, fv f i = v} = 4) ∧
      2 * 12 = 3 * 8 ∧ 2 * 12 = 4 * 6 ∧ (6 : ℤ) - (12 : ℤ) + (8 : ℤ) = 2) ∧
    (∃ (w : Fin 20 → EuclideanSpace ℝ (Fin 3)) (ee : Fin 30 → Fin 20 × Fin 20)
      (fv : Fin 12 → Fin 5 → Fin 20) (b : Set (EuclideanSpace ℝ (Fin 3)))
      (ll dd : ℝ),
      0 < ll ∧ 0 < dd ∧
      b = convexHull ℝ (Set.range w) ∧
      Convex ℝ b ∧
      (∀ v : Fin 20, w v ∈ frontier b) ∧
      (∀ v : Fin 20, w v ∉ convexHull ℝ (w '' {u : Fin 20 | u ≠ v})) ∧
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 20, d = w i - w j}) = 3) ∧
      (∀ e : Fin 30, dist (w (ee e).1) (w (ee e).2) = ll) ∧
      (∀ (f : Fin 12) (i j : Fin 5), j.val = (i.val + 1) % 5 →
        dist (w (fv f i)) (w (fv f j)) = ll) ∧
      (∀ (f : Fin 12) (h i j : Fin 5), h.val = (i.val + 5 - 1) % 5 →
        j.val = (i.val + 1) % 5 → dist (w (fv f h)) (w (fv f j)) = dd) ∧
      (∀ f : Fin 12, Function.Injective (fv f)) ∧
      (∀ (f : Fin 12) (k : Fin 5), w (fv f k) ∉ convexHull ℝ
        (w '' (Set.range (fv f) \ {fv f k}))) ∧
      (∀ (f : Fin 12) (i₁ j₁ i₂ j₂ : Fin 5),
        j₁.val = (i₁.val + 1) % 5 →
        j₂.val = (i₂.val + 1) % 5 →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {w (fv f i₁), w (fv f j₁)})
          (convexHull ℝ {w (fv f i₂), w (fv f j₂)})) ∧
      (∀ (f : Fin 12) (i j : Fin 5), j.val = (i.val + 1) % 5 →
        ∃ e : Fin 30, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i)) ∧
      (∀ e : Fin 30, ∃ f : Fin 12, ∃ i j : Fin 5,
        j.val = (i.val + 1) % 5 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) ∧
      (∀ e : Fin 30, Set.ncard {f : Fin 12 | ∃ i j : Fin 5,
        j.val = (i.val + 1) % 5 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))} = 2) ∧
      (∀ f : Fin 12, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 5, d = w (fv f i) - w (fv f j)}) ≤ 2) ∧
      (∀ f : Fin 12, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ b, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin 5, inner (𝕜 := ℝ) n (w (fv f i)) = c)) ∧
      (∀ e₁ e₂ : Fin 30, (ee e₁ = ee e₂ ∨ ee e₁ = (ee e₂).swap) → e₁ = e₂) ∧
      (∀ f₁ f₂ : Fin 12, Set.range (fv f₁) = Set.range (fv f₂) → f₁ = f₂) ∧
      (∀ e : Fin 30, convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier b) ∧
      (∀ f : Fin 12, convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier b) ∧
      (∀ x ∈ frontier b, ∃ f : Fin 12,
        x ∈ convexHull ℝ (w '' Set.range (fv f))) ∧
      (∀ v : Fin 20, Set.ncard {f : Fin 12 | ∃ i : Fin 5, fv f i = v} = 3) ∧
      2 * 30 = 5 * 12 ∧ 2 * 30 = 3 * 20 ∧ (20 : ℤ) - (30 : ℤ) + (12 : ℤ) = 2) ∧
    (∃ (w : Fin 12 → EuclideanSpace ℝ (Fin 3)) (ee : Fin 30 → Fin 12 × Fin 12)
      (fv : Fin 20 → Fin 3 → Fin 12) (b : Set (EuclideanSpace ℝ (Fin 3)))
      (ll dd : ℝ),
      0 < ll ∧ 0 < dd ∧
      b = convexHull ℝ (Set.range w) ∧
      Convex ℝ b ∧
      (∀ v : Fin 12, w v ∈ frontier b) ∧
      (∀ v : Fin 12, w v ∉ convexHull ℝ (w '' {u : Fin 12 | u ≠ v})) ∧
      (Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 12, d = w i - w j}) = 3) ∧
      (∀ e : Fin 30, dist (w (ee e).1) (w (ee e).2) = ll) ∧
      (∀ (f : Fin 20) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        dist (w (fv f i)) (w (fv f j)) = ll) ∧
      (∀ (f : Fin 20) (h i j : Fin 3), h.val = (i.val + 3 - 1) % 3 →
        j.val = (i.val + 1) % 3 → dist (w (fv f h)) (w (fv f j)) = dd) ∧
      (∀ f : Fin 20, Function.Injective (fv f)) ∧
      (∀ (f : Fin 20) (k : Fin 3), w (fv f k) ∉ convexHull ℝ
        (w '' (Set.range (fv f) \ {fv f k}))) ∧
      (∀ (f : Fin 20) (i₁ j₁ i₂ j₂ : Fin 3),
        j₁.val = (i₁.val + 1) % 3 →
        j₂.val = (i₂.val + 1) % 3 →
        i₁ ≠ i₂ → i₁ ≠ j₂ → j₁ ≠ i₂ → j₁ ≠ j₂ →
        Disjoint (convexHull ℝ {w (fv f i₁), w (fv f j₁)})
          (convexHull ℝ {w (fv f i₂), w (fv f j₂)})) ∧
      (∀ (f : Fin 20) (i j : Fin 3), j.val = (i.val + 1) % 3 →
        ∃ e : Fin 30, ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i)) ∧
      (∀ e : Fin 30, ∃ f : Fin 20, ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))) ∧
      (∀ e : Fin 30, Set.ncard {f : Fin 20 | ∃ i j : Fin 3,
        j.val = (i.val + 1) % 3 ∧
        (ee e = (fv f i, fv f j) ∨ ee e = (fv f j, fv f i))} = 2) ∧
      (∀ f : Fin 20, Module.finrank ℝ (Submodule.span ℝ {d : EuclideanSpace ℝ (Fin 3) |
        ∃ i j : Fin 3, d = w (fv f i) - w (fv f j)}) ≤ 2) ∧
      (∀ f : Fin 20, ∃ n : EuclideanSpace ℝ (Fin 3), ∃ c : ℝ,
        n ≠ 0 ∧ (∀ x ∈ b, inner (𝕜 := ℝ) n x ≤ c) ∧
        (∀ i : Fin 3, inner (𝕜 := ℝ) n (w (fv f i)) = c)) ∧
      (∀ e₁ e₂ : Fin 30, (ee e₁ = ee e₂ ∨ ee e₁ = (ee e₂).swap) → e₁ = e₂) ∧
      (∀ f₁ f₂ : Fin 20, Set.range (fv f₁) = Set.range (fv f₂) → f₁ = f₂) ∧
      (∀ e : Fin 30, convexHull ℝ {w (ee e).1, w (ee e).2} ⊆ frontier b) ∧
      (∀ f : Fin 20, convexHull ℝ (w '' Set.range (fv f)) ⊆ frontier b) ∧
      (∀ x ∈ frontier b, ∃ f : Fin 20,
        x ∈ convexHull ℝ (w '' Set.range (fv f))) ∧
      (∀ v : Fin 12, Set.ncard {f : Fin 20 | ∃ i : Fin 3, fv f i = v} = 5) ∧
      2 * 30 = 3 * 20 ∧ 2 * 30 = 5 * 12 ∧ (12 : ℤ) - (30 : ℤ) + (20 : ℤ) = 2))) := by
  constructor
  · -- Classification: only the counting hypotheses and Euler are needed.
    intro V E F p q verts edgeEnds faceVerts body l angleDiag
      hV hE hF hp hq hl hdiag hbody hconv hmem hconvexpos hdim hedge hfaceedge
      hdiag2 hinj hfaceconv hdisj hfaceedge2 hedgeface htwoface hedgebody
      hfacebody hplanar hsupp hedgedup hfacedup hfront hfrontedge hfrontface
      hcover hcount hcount1 hcount2 hEuler
    exact platonic_count_classification V E F p q hE hp hq hcount1 hcount2 hEuler
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Tetrahedron.
      exact ⟨tetVert, tetEdge, tetFace, _, 2 * Real.sqrt 2, 2 * Real.sqrt 2,
        by positivity, by positivity, rfl, convex_convexHull ℝ _,
        vertex_mem_frontier tet_supp_le tet_supp_eq tet_supp_ne tet_vert_mem_face,
        tet_convex_pos, tet_finrank, tet_edge_length,
        face_edge_length tet_edge_length tet_face_edge_exists,
        triangle_diagonal_length (face_edge_length tet_edge_length tet_face_edge_exists),
        tet_face_inj, fun _ _ => not_mem_convexHull_image_diff (tet_convex_pos _) _,
        fun _ i₁ j₁ i₂ j₂ h1 h2 d1 d2 d3 d4 =>
          (tet_disjoint_neg i₁ j₁ i₂ j₂ ⟨h1, h2, d1, d2, d3, d4⟩).elim,
        tet_face_edge_exists, tet_edge_face_exists, tet_two_face,
        fun f => finrank_span_sub_le_two (tet_supp_ne f) (tet_supp_eq f),
        exists_supporting_plane tet_supp_le tet_supp_eq tet_supp_ne, tet_edge_dup,
        face_eq_of_range_eq (by decide),
        edge_subset_frontier tet_supp_le tet_supp_eq tet_supp_ne tet_edge_face_exists,
        face_subset_frontier tet_supp_le tet_supp_eq tet_supp_ne,
        exists_face_of_mem_frontier tet_supp_le tet_mem_hull fun f _ =>
          mem_convexHull_face_of_inner_eq (tet_supp_le f) (tet_supp_lt_of_not_mem f),
        tet_vert_face_count, rfl, rfl, rfl⟩
    · -- Cube.
      exact ⟨cubeVert, cubeEdge, cubeFace, _, 2, 2 * Real.sqrt 2, by norm_num, by positivity,
        rfl, convex_convexHull ℝ _,
        vertex_mem_frontier cube_supp_le cube_supp_eq cube_supp_ne cube_vert_mem_face,
        cube_convex_pos, cube_finrank, cube_edge_length,
        face_edge_length cube_edge_length cube_face_edge_exists,
        cube_face_diag, cube_face_inj,
        fun _ _ => not_mem_convexHull_image_diff (cube_convex_pos _) _, cube_edge_disjoint,
        cube_face_edge_exists, cube_edge_face_exists, cube_two_face,
        fun f => finrank_span_sub_le_two (cube_supp_ne f) (cube_supp_eq f),
        exists_supporting_plane cube_supp_le cube_supp_eq cube_supp_ne, cube_edge_dup,
        face_eq_of_range_eq (by decide),
        edge_subset_frontier cube_supp_le cube_supp_eq cube_supp_ne cube_edge_face_exists,
        face_subset_frontier cube_supp_le cube_supp_eq cube_supp_ne,
        exists_face_of_mem_frontier cube_supp_le cube_mem_hull fun f _ =>
          mem_convexHull_face_of_inner_eq (cube_supp_le f) (cube_supp_lt_of_not_mem f),
        cube_vert_face_count, rfl, rfl, rfl⟩
    · -- Octahedron.
      exact ⟨octVert, octEdge, octFace, _, Real.sqrt 2, Real.sqrt 2, by positivity, by positivity,
        rfl, convex_convexHull ℝ _,
        vertex_mem_frontier oct_supp_le oct_supp_eq oct_supp_ne oct_vert_mem_face,
        oct_convex_pos, oct_finrank, oct_edge_length,
        face_edge_length oct_edge_length oct_face_edge_exists,
        triangle_diagonal_length (face_edge_length oct_edge_length oct_face_edge_exists),
        oct_face_inj, fun _ _ => not_mem_convexHull_image_diff (oct_convex_pos _) _,
        fun _ i₁ j₁ i₂ j₂ h1 h2 d1 d2 d3 d4 =>
          (tet_disjoint_neg i₁ j₁ i₂ j₂ ⟨h1, h2, d1, d2, d3, d4⟩).elim,
        oct_face_edge_exists, oct_edge_face_exists, oct_two_face,
        fun f => finrank_span_sub_le_two (oct_supp_ne f) (oct_supp_eq f),
        exists_supporting_plane oct_supp_le oct_supp_eq oct_supp_ne, oct_edge_dup,
        face_eq_of_range_eq (by decide),
        edge_subset_frontier oct_supp_le oct_supp_eq oct_supp_ne oct_edge_face_exists,
        face_subset_frontier oct_supp_le oct_supp_eq oct_supp_ne,
        exists_face_of_mem_frontier oct_supp_le oct_mem_hull fun f _ =>
          mem_convexHull_face_of_inner_eq (oct_supp_le f) (oct_supp_lt_of_not_mem f),
        oct_vert_face_count, rfl, rfl, rfl⟩
    · -- Dodecahedron.
      exact ⟨dodVert, dodEdge, dodFace, _, 2, 2 * gold, by norm_num, mul_pos two_pos gold_pos,
        rfl, convex_convexHull ℝ _,
        vertex_mem_frontier dod_supp_le dod_supp_eq dod_supp_ne dod_vert_mem_face,
        dod_convex_pos, dod_finrank, dod_edge_length,
        face_edge_length dod_edge_length dod_face_edge_exists,
        dod_face_diag, dod_face_inj, fun _ _ => not_mem_convexHull_image_diff (dod_convex_pos _) _,
        dod_edge_disjoint,
        dod_face_edge_exists, dod_edge_face_exists, dod_two_face,
        fun f => finrank_span_sub_le_two (dod_supp_ne f) (dod_supp_eq f),
        exists_supporting_plane dod_supp_le dod_supp_eq dod_supp_ne, dod_edge_dup,
        face_eq_of_range_eq (by decide),
        edge_subset_frontier dod_supp_le dod_supp_eq dod_supp_ne dod_edge_face_exists,
        face_subset_frontier dod_supp_le dod_supp_eq dod_supp_ne,
        exists_face_of_mem_frontier dod_supp_le dod_mem_hull fun f _ =>
          mem_convexHull_face_of_inner_eq (dod_supp_le f) (dod_supp_lt_of_not_mem f),
        dod_vert_face_count, rfl, rfl, rfl⟩
    · -- Icosahedron.
      exact ⟨icoVert, icoEdge, icoFace, _, 2, 2, by norm_num, by norm_num,
        rfl, convex_convexHull ℝ _,
        vertex_mem_frontier ico_supp_le ico_supp_eq ico_supp_ne ico_vert_mem_face,
        ico_convex_pos, ico_finrank, ico_edge_length,
        face_edge_length ico_edge_length ico_face_edge_exists,
        triangle_diagonal_length (face_edge_length ico_edge_length ico_face_edge_exists),
        ico_face_inj, fun _ _ => not_mem_convexHull_image_diff (ico_convex_pos _) _,
        fun _ i₁ j₁ i₂ j₂ h1 h2 d1 d2 d3 d4 =>
          (tet_disjoint_neg i₁ j₁ i₂ j₂ ⟨h1, h2, d1, d2, d3, d4⟩).elim,
        ico_face_edge_exists, ico_edge_face_exists, ico_two_face,
        fun f => finrank_span_sub_le_two (ico_supp_ne f) (ico_supp_eq f),
        exists_supporting_plane ico_supp_le ico_supp_eq ico_supp_ne, ico_edge_dup,
        face_eq_of_range_eq (by decide),
        edge_subset_frontier ico_supp_le ico_supp_eq ico_supp_ne ico_edge_face_exists,
        face_subset_frontier ico_supp_le ico_supp_eq ico_supp_ne,
        exists_face_of_mem_frontier ico_supp_le ico_mem_hull fun f x hx =>
          ico_mem_face_of_eq f x fun g => inner_le_of_mem_convexHull_range (ico_supp_le g) hx,
        ico_vert_face_count, rfl, rfl, rfl⟩

end
end MetaMathlibExt
