/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MathlibExt.Geometry.SegmentVisibilityShared
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A six-segment obstruction to a circumscribing polygon

Join the base of a triangle and draw a median stopping just short of the base. On each side
place two more segments parallel to that side. The outer one screens the inner one from the
corners. The tip of the median must connect to each group of four, or the polygon would leave
an outer segment uncovered. Counting the edges that cross from the five vertices strictly on the
left to the rest now gives three, impossible in a cycle.

The construction and proof are derived here. Problem adapted from the UnsolvedMath dataset,
ulamai/UnsolvedMath v1.8.0, CC BY 4.0, record UM-00800545 (`AMR-131-0014`) (not read; unverified).
The noncollinearity restriction excludes families whose endpoints all lie on one line; for
example, one segment alone would give too few vertices for a simple polygon.
-/

namespace MathlibExt.Geometry.CircumscribingPolygonAMR131Problem0014Wanted

open MathlibExt.Geometry.SegmentVisibilityShared

@[expose] public section

-- Index bounds for the endpoints of the `k`-th segment.
theorem two_mul_val_add_one_lt {m : ℕ} (k : Fin m) : 2 * k.val + 1 < 2 * m :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * k.val + 1)) (Nat.mul_le_mul_left 2 k.isLt)

theorem two_mul_val_lt {m : ℕ} (k : Fin m) : 2 * k.val < 2 * m :=
  Nat.lt_trans (Nat.lt_succ_self (2 * k.val)) (two_mul_val_add_one_lt k)

/-- In the cyclic order `π` of the endpoint indices, the union of the edges is the frontier
of a compact set with nonempty interior. For each input segment, either its indices are
consecutive or every convex combination of its endpoints with both weights positive belongs
to that interior. The latter test includes the common point if the two endpoints coincide. -/
def IsCircumscribing {m : ℕ} (e : Fin (2 * m) → ℝ × ℝ) (π : Equiv.Perm (Fin (2 * m))) : Prop :=
  ∃ K : Set (ℝ × ℝ), IsRegion (e ∘ π) K ∧ ∀ k : Fin m,
    (∃ t, ({π t, π (finRotate (2 * m) t)} : Set (Fin (2 * m))) =
        {⟨2 * k.val, two_mul_val_lt k⟩, ⟨2 * k.val + 1, two_mul_val_add_one_lt k⟩}) ∨
      openSegment ℝ (e ⟨2 * k.val, two_mul_val_lt k⟩)
          (e ⟨2 * k.val + 1, two_mul_val_add_one_lt k⟩) ⊆ interior K

/-- **Mirzaian's circumscribing polygon conjecture.** Consider any finite family of pairwise
disjoint nondegenerate closed segments in the plane with endpoints not all on a line. The
conjecture asks for a cyclic order of all endpoints, each used once, satisfying the following
conditions.

* The order is a Hamiltonian cycle in the visibility graph: the open segment between successive
  endpoints misses every input segment unless those endpoints belong to the same input segment.
* It draws a simple polygon: there are at least three vertices; edges have positive length;
  adjacent edges intersect only at their shared vertex and nonadjacent edges are disjoint.
* The polygon is the frontier of a compact set with nonempty interior. Each input segment is
  an edge or has its relative interior in the interior of this set.

Source: [S. K. Ghosh and P. P. Goswami, *Unsolved problems in visibility graphs of points,
segments and polygons* (arXiv:1012.5187v4, §3, Conjecture 9)
(not read; unverified)][ghoshGoswami2010visibility]. -/
def circumscribingPolygonExists : Prop :=
  ∀ (m : ℕ) (e : Fin (2 * m) → ℝ × ℝ), IsDisjointSegmentFamily e → ¬ Collinear ℝ (Set.range e) →
    ∃ π : Equiv.Perm (Fin (2 * m)), (∀ t, SegAdj e (π t) (π (finRotate (2 * m) t))) ∧
      IsSimplePolygon (e ∘ π) ∧ IsCircumscribing e π

end

/-! ## Integer tests for segments -/

private def orient {R : Type} [CommRing R] (a b c : R × R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private noncomputable def point (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

private theorem cast_orient (a b c : ℤ × ℤ) :
    (↑(orient a b c) : ℝ) = orient (point a) (point b) (point c) := by
  simp [orient, point]

private theorem straddle {a b c d x : ℝ × ℝ} (hx : x ∈ segment ℝ c d)
    (hz : orient a b x = 0) : orient a b c * orient a b d ≤ 0 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have h : u * orient a b c + v * orient a b d = 0 := by
    rw [← hz]
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [show v = 1 - u by linarith]
    ring
  by_contra! hpos
  rcases mul_pos_iff.mp hpos with hpos | hneg
  · rcases lt_or_eq_of_le hu with hu' | rfl
    · exact (add_pos_of_pos_of_nonneg (mul_pos hu' hpos.1) (mul_nonneg hv hpos.2.le)).ne' h
    · simp [show v = 1 by linarith, hpos.2.ne'] at h
  · rcases lt_or_eq_of_le hu with hu' | rfl
    · exact (add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hu' hneg.1)
        (mul_nonpos_of_nonneg_of_nonpos hv hneg.2.le)).ne h
    · simp [show v = 1 by linarith, hneg.2.ne] at h

private theorem line_zero {a b x : ℝ × ℝ} (hx : x ∈ segment ℝ a b) : orient a b x = 0 := by
  obtain ⟨u, v, _, _, huv, rfl⟩ := hx
  rw [show v = 1 - u by linarith]
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem weights {x y : ℝ} (h : x * y < 0) :
    0 < y / (y - x) ∧ 0 < -x / (y - x) ∧ y / (y - x) + -x / (y - x) = 1 := by
  rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hn := sub_neg.mpr (hy.trans hx)
    exact ⟨div_pos_of_neg_of_neg hy hn, div_pos_of_neg_of_neg (neg_neg_of_pos hx) hn,
      by rw [← add_div, ← sub_eq_add_neg, div_self hn.ne]⟩
  · have hp := sub_pos.mpr (hx.trans hy)
    exact ⟨div_pos hy hp, div_pos (neg_pos.mpr hx) hp,
      by rw [← add_div, ← sub_eq_add_neg, div_self hp.ne']⟩

-- Opposite strict signs in both tests give an interior intersection by interpolation.
private theorem crossing {a b c d : ℝ × ℝ} (h : orient a b c * orient a b d < 0)
    (k : orient c d a * orient c d b < 0) :
    ¬ Disjoint (openSegment ℝ a b) (segment ℝ c d) := by
  obtain ⟨ha, hb, hab⟩ := weights k
  obtain ⟨hc, hd, hcd⟩ := weights h
  apply Set.not_disjoint_iff.mpr
  refine ⟨_, ⟨_, _, ha, hb, hab, rfl⟩, _, _, hc.le, hd.le, hcd, ?_⟩
  rw [show orient c d b - orient c d a = -(orient a b d - orient a b c) by unfold orient; ring]
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    div_neg, div_mul_eq_mul_div, neg_div] <;> unfold orient <;> ring

-- 0,1: base; 2,3: median; 4,5 and 6,7: left pair; 8,9 and 10,11: right pair.
private def pos : Fin 12 → ℤ × ℤ :=
  ![(-20, 0), (20, 0), (0, 20), (0, 1), (-2, 12), (-12, 2), (-4, 8), (-8, 4),
    (2, 12), (12, 2), (4, 8), (8, 4)]

private noncomputable def vertices (i : Fin 12) := point (pos i)

private def first (k : Fin 6) : Fin 12 := ⟨2 * k.val, two_mul_val_lt k⟩
private def last (k : Fin 6) : Fin 12 := ⟨2 * k.val + 1, two_mul_val_add_one_lt k⟩

private def test (i j k l : Fin 12) :=
  orient (pos i) (pos j) (pos k) * orient (pos i) (pos j) (pos l)

private theorem cast_test (i j k l : Fin 12) :
    (test i j k l : ℝ) = orient (vertices i) (vertices j) (vertices k) *
      orient (vertices i) (vertices j) (vertices l) := by
  simp only [test, vertices, Int.cast_mul, cast_orient]

private theorem disjoint_family : IsDisjointSegmentFamily (m := 6) vertices := by
  constructor
  · intro k h
    have hn : ∀ l : Fin 6, pos (first l) ≠ pos (last l) := by decide +kernel
    apply hn k
    change point (pos (first k)) = point (pos (last k)) at h
    simpa [point, Prod.ext_iff] using h
  · have sep : ∀ k l : Fin 6, k ≠ l → 0 < test (first k) (last k) (first l) (last l) ∨
        0 < test (first l) (last l) (first k) (last k) := by decide +kernel
    have aux (k l : Fin 6) (h : 0 < test (first k) (last k) (first l) (last l)) :
        Disjoint (seg (m := 6) vertices k) (seg vertices l) := by
      have hp : (0 : ℝ) < test (first k) (last k) (first l) (last l) := by exact_mod_cast h
      rw [cast_test] at hp
      exact Set.disjoint_left.mpr fun _ hx hy ↦ hp.not_ge (straddle hy (line_zero hx))
    intro k l h
    exact (sep k l h).elim (aux k l) fun t ↦ (aux l k t).symm

private theorem noncollinear : ¬ Collinear ℝ (Set.range vertices) := by
  intro h
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_range_self (f := vertices) 0)).mp h
  obtain ⟨r, hr⟩ := hv _ (Set.mem_range_self 1)
  obtain ⟨s, hs⟩ := hv _ (Set.mem_range_self 2)
  norm_num [vertices, point, pos, Prod.ext_iff] at hr hs
  rcases hr.2 with h | h
  · norm_num [h] at hr
  · norm_num [h] at hs

/-! ## Counting edges of the cycle -/

private abbrev Order12 := Equiv.Perm (Fin 12)

private def step (π : Order12) : Order12 := π.symm.trans ((finRotate 12).trans π)

private def link (π : Order12) (i j : Fin 12) : ℕ :=
  (if step π i = j then 1 else 0) + (if (step π).symm i = j then 1 else 0)

private theorem link_comm (π : Order12) (i j : Fin 12) : link π i j = link π j i := by
  simp only [link, Equiv.symm_apply_eq]
  rw [add_comm]
  simp only [eq_comm]

private theorem link_self (π : Order12) (i : Fin 12) : link π i i = 0 := by
  have h : step π i ≠ i := by simp [step, ← Equiv.eq_symm_apply]
  simp [link, Equiv.symm_apply_eq, h, Ne.symm h]

private theorem link_le (π : Order12) (i j : Fin 12) : link π i j ≤ 1 := by
  have hf : ∀ t, finRotate 12 (finRotate 12 t) ≠ t := by decide +kernel
  have h : step π (step π i) ≠ i := by
    simpa [step, ← Equiv.eq_symm_apply] using hf (π.symm i)
  simp only [link, Equiv.symm_apply_eq]
  split_ifs <;> grind

private theorem row (π : Order12) (i : Fin 12) (s : Finset (Fin 12)) :
    ∑ j ∈ s, link π i j =
      (if step π i ∈ s then 1 else 0) + (if (step π).symm i ∈ s then 1 else 0) := by
  simp [link, Finset.sum_add_distrib]

-- Every nonempty proper set of vertices has at least one successor outside it.
private theorem internal (π : Order12) (s : Finset (Fin 12)) (hs : s.Nonempty)
    (hn : s ≠ Finset.univ) : ∑ i ∈ s, ∑ j ∈ s, link π i j < s.card * 2 := by
  have exit : ∃ i ∈ s, step π i ∉ s := by
    by_contra! h
    obtain ⟨i, hi⟩ := hs
    have iter (n : ℕ) : π ((finRotate 12)^[n] (π.symm i)) ∈ s := by
      induction n with
      | zero => simpa
      | succ n ih => simpa [step, Function.iterate_succ_apply'] using h _ ih
    apply hn
    apply Finset.eq_univ_of_forall
    intro j
    have ht := iter (π.symm j - π.symm i).val
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply, add_sub_cancel, π.apply_symm_apply] at ht
    exact ht
  rw [← Finset.sum_const_nat (s := s) (f := fun _ ↦ 2) (fun _ _ ↦ rfl)]
  apply Finset.sum_lt_sum
  · intro i _
    rw [row]
    split_ifs <;> decide
  · obtain ⟨i, hi, h⟩ := exit
    refine ⟨i, hi, ?_⟩
    rw [row, ite_eq_right h]
    split <;> decide

private abbrev VisibleCycle (π : Order12) :=
  ∀ t, SegAdj (m := 6) vertices (π t) (π (finRotate 12 t))

-- Possible neighbours after testing for proper crossings with the six input segments.
private def neighbours : Fin 12 → Finset (Fin 12) :=
  ![{1, 2, 3, 4, 5}, {0, 2, 3, 8, 9}, {0, 1, 3, 4, 5, 8, 9},
    {0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11}, {0, 2, 3, 5, 6, 7}, {0, 2, 3, 4, 6, 7},
    {3, 4, 5, 7}, {3, 4, 5, 6}, {1, 2, 3, 9, 10, 11}, {1, 2, 3, 8, 10, 11},
    {3, 8, 9, 11}, {3, 8, 9, 10}]

private theorem visible {i j : Fin 12} (h : SegAdj (m := 6) vertices i j) : j ∈ neighbours i := by
  have check : ∀ i j : Fin 12, i ≠ j → j ∉ neighbours i → i.val / 2 ≠ j.val / 2 ∧
      ∃ k : Fin 6, test i j (first k) (last k) < 0 ∧ test (first k) (last k) i j < 0 := by
    decide +kernel
  by_contra hn
  obtain ⟨hne, k, h₁, h₂⟩ := check i j h.1 hn
  have neg {a b c d} (ht : test a b c d < 0) :
      orient (vertices a) (vertices b) (vertices c) *
      orient (vertices a) (vertices b) (vertices d) < 0 := by
    rw [← cast_test]
    exact_mod_cast ht
  exact crossing (neg h₁) (neg h₂) (h.2.resolve_left hne k)

private theorem degree {π : Order12} (hv : VisibleCycle π) (i : Fin 12) :
    ∑ j ∈ neighbours i, link π i j = 2 := by
  have hf : step π i ∈ neighbours i := by simpa [step] using visible (hv (π.symm i))
  have hb : (step π).symm i ∈ neighbours i := by
    have symm : ∀ i j : Fin 12, j ∈ neighbours i → i ∈ neighbours j := by decide +kernel
    apply symm
    simpa [step] using visible (hv ((finRotate 12).symm (π.symm i)))
  rw [row, ite_eq_left hf, ite_eq_left hb]

private theorem link_edge {π : Order12} {i j : Fin 12} (h : 0 < link π i j) :
    ∃ t, (π t = i ∧ π (finRotate 12 t) = j) ∨ (π t = j ∧ π (finRotate 12 t) = i) := by
  by_cases he : step π i = j
  · exact ⟨π.symm i, Or.inl ⟨π.apply_symm_apply i, he⟩⟩
  · have h' : step π j = i := by
      by_contra hn
      simp [link, he, Equiv.symm_apply_eq, Ne.symm hn] at h
    exact ⟨π.symm j, Or.inr ⟨π.apply_symm_apply j, h'⟩⟩

-- The two diagonals of either outer trapezoid cannot both be polygon edges.
private theorem no_cross {π : Order12} (hs : IsSimplePolygon (vertices ∘ π))
    (i j k l : Fin 12) (hne : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l)
    (h₁ : test i j k l < 0) (h₂ : test k l i j < 0) :
    link π i j = 0 ∨ link π k l = 0 := by
  by_contra! h
  obtain ⟨t, ht⟩ := link_edge (Nat.pos_of_ne_zero h.1)
  obtain ⟨u, hu⟩ := link_edge (Nat.pos_of_ne_zero h.2)
  have e (v a b : Fin 12) (hv : (π v = a ∧ π (finRotate 12 v) = b) ∨
      (π v = b ∧ π (finRotate 12 v) = a)) :
      edge (vertices ∘ π) v = segment ℝ (vertices a) (vertices b) := by
    rcases hv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [edge, Function.comp_apply, h, h', segment_symm]
  have hd := (hs.2.2 t u (by grind)).2.2 (by grind) (by grind)
  rw [e t i j ht, e u k l hu] at hd
  apply crossing (a := vertices i) (b := vertices j) (c := vertices k) (d := vertices l)
    _ _ (hd.mono_left (openSegment_subset_segment ℝ _ _))
  · rw [← cast_test]; exact_mod_cast h₁
  · rw [← cast_test]; exact_mod_cast h₂

/-! ## Rays that must meet the boundary -/

-- Take the last point on the ray still in the compact set. A continuous left inverse
-- bounds its parameter, so the argument also works when the ray starts on the boundary.
private theorem ray_exit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (g : ℝ → ℝ × ℝ)
    (f : ℝ × ℝ → ℝ) (hg : Continuous g) (hf : Continuous f) (hfg : ∀ t, f (g t) = t)
    (h : g 0 ∈ K) : ∃ t : ℝ, 0 ≤ t ∧ g t ∈ frontier K := by
  have hm {t} (ht : g t ∈ K) : t ∈ (f '' K) ∩ g ⁻¹' K := ⟨⟨_, ht, hfg t⟩, ht⟩
  obtain ⟨t, ht, hmax⟩ := ((hK.image hf).inter_right (hK.isClosed.preimage hg)).exists_isMaxOn
    ⟨_, hm h⟩ continuous_id.continuousOn
  refine ⟨t, hmax (hm h), subset_closure ht.2, ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hg) t hi
  have hh : t + ε / 2 ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  exact (show t < t + ε / 2 by linarith).not_ge (hmax (hm (interior_subset (hball hh))))

-- The endpoints must straddle the ray's line. The orientation of the starting point
-- relative to the edge must not have the same strict sign as its rate along the ray.
private abbrev hits (p d : ℤ × ℤ) (i j : Fin 12) : Prop :=
  orient p (p + d) (pos i) * orient p (p + d) (pos j) ≤ 0 ∧
    orient (pos i) (pos j) p * (orient (pos i) (pos j) (p + d) - orient (pos i) (pos j) p) ≤ 0

private theorem hits_of_mem {p d : ℤ × ℤ} {t : ℝ} {i j : Fin 12} (ht : 0 ≤ t)
    (hx : point p + t • point d ∈ segment ℝ (vertices i) (vertices j)) : hits p d i j := by
  have add : point (p + d) = point p + point d := by ext <;> simp [point]
  constructor
  · apply (Int.cast_nonpos (R := ℝ)).mp
    rw [Int.cast_mul, cast_orient, cast_orient, add]
    apply straddle hx
    simp [orient]; ring
  · apply (Int.cast_nonpos (R := ℝ)).mp
    rw [Int.cast_mul, Int.cast_sub, cast_orient, cast_orient, add]
    have hz := line_zero hx
    have aux (a b x y : ℝ × ℝ) : orient a b (x + t • y) =
        orient a b x + t * (orient a b (x + y) - orient a b x) := by simp [orient]; ring
    rw [aux] at hz
    simp only [vertices] at hz
    generalize orient (point (pos i)) (point (pos j)) (point p) = a at *
    generalize orient (point (pos i)) (point (pos j)) (point p + point d) = b at *
    nlinarith [mul_nonneg ht (sq_nonneg (b - a)), congrArg (fun z ↦ z * (b - a)) hz]

private theorem ray_link {π : Order12} (hv : VisibleCycle π)
    (hc : IsCircumscribing (m := 6) vertices π) (k : Fin 6) (p d : ℤ × ℤ)
    (hp : point p ∈ openSegment ℝ (vertices (first k)) (vertices (last k)))
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (s : Finset (Fin 12 × Fin 12))
    (check : ∀ i j, j ∈ neighbours i → hits p d i j → (i, j) ∈ s ∨ (j, i) ∈ s) :
    ∃ z ∈ s, 0 < link π z.1 z.2 := by
  obtain ⟨K, ⟨hK, _, hb⟩, hseg⟩ := hc
  have h : point p ∈ K := by
    rcases hseg k with ⟨t, he⟩ | hi
    · apply hK.isClosed.frontier_subset
      rw [hb]
      apply Set.mem_iUnion.mpr
      refine ⟨t, ?_⟩
      change ({π t, π (finRotate 12 t)} : Set (Fin 12)) = {first k, last k} at he
      rcases Set.pair_eq_pair_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        simpa only [edge, Function.comp_apply, h₁, h₂, segment_symm] using
          openSegment_subset_segment ℝ _ _ hp
    · exact interior_subset (hi hp)
  let f := fun x : ℝ × ℝ ↦ (x.1 - (point p).1) * (point d).1 + (x.2 - (point p).2) * (point d).2
  have left (t : ℝ) : f (point p + t • point d) = t := by
    have hd' : (point d).1 ^ 2 + (point d).2 ^ 2 = 1 := by unfold point; dsimp; exact_mod_cast hd
    simp [f]
    linear_combination t * hd'
  obtain ⟨u, hu, hbu⟩ := ray_exit hK (fun t ↦ point p + t • point d) f (by fun_prop)
    (by unfold f; fun_prop) left (by simpa using h)
  rw [hb] at hbu
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hbu
  have hl : 0 < link π (π t) (π (finRotate 12 t)) := by simp [link, step]
  rcases check _ _ (visible (hv t)) (hits_of_mem hu ht) with h₁ | h₂
  · exact ⟨_, h₁, hl⟩
  · exact ⟨_, h₂, by rwa [link_comm]⟩

/-! ## The five necessary boundary crossings -/

private theorem base_link {π : Order12} (hv : VisibleCycle π)
    (hc : IsCircumscribing (m := 6) vertices π) : link π 0 1 = 1 := by
  have h := ray_link hv hc 0 (-1, 0) (0, -1)
    ⟨21 / 40, 19 / 40, by norm_num, by norm_num, by norm_num,
      by norm_num [first, last, vertices, pos, point, Prod.ext_iff]⟩
    (by decide) {(0, 1)} (by decide +kernel)
  exact le_antisymm (link_le π 0 1) (show 0 < link π 0 1 by simpa using h)

private theorem top_links {π : Order12} (hv : VisibleCycle π)
    (hc : IsCircumscribing (m := 6) vertices π) :
    link π 0 2 + link π 2 4 + link π 2 5 ≤ 1 ∧
    link π 1 2 + link π 2 8 + link π 2 9 ≤ 1 := by
  have hp : point (0, 19) ∈ openSegment ℝ (vertices (first 1)) (vertices (last 1)) :=
    ⟨18 / 19, 1 / 19, by norm_num, by norm_num, by norm_num,
      by norm_num [first, last, vertices, pos, point, Prod.ext_iff]⟩
  have hl := ray_link hv hc 1 (0, 19) (-1, 0) hp (by decide)
    {(0, 2), (2, 3), (2, 4), (2, 5)} (by decide +kernel)
  have hr := ray_link hv hc 1 (0, 19) (1, 0) hp (by decide)
    {(1, 2), (2, 3), (2, 8), (2, 9)} (by decide +kernel)
  have hd := degree hv 2
  norm_num [neighbours, link_comm] at hl hr hd ⊢
  omega

-- If the tip (3) misses a wing, both inner vertices have to use the two outer
-- vertices as exits. The cuts of the triples and the quadruple rule out small cycles.
-- Each outer vertex then needs a corner, and the outer ray forces crossing diagonals.
private theorem tip_link {π : Order12} (hv : VisibleCycle π)
    (hc : IsCircumscribing (m := 6) vertices π) (a j k p q : Fin 12)
    (side : (a, j, k, p, q) = (0, 4, 5, 6, 7) ∨ (a, j, k, p, q) = (1, 8, 9, 10, 11))
    (hr : ∃ z ∈ ({(a, 2), (a, j), (2, k), (j, k)} : Finset (Fin 12 × Fin 12)),
      0 < link π z.1 z.2) (hx : link π a j = 0 ∨ link π 2 k = 0) :
    0 < link π 3 j + link π 3 k + link π 3 p + link π 3 q := by
  have proper (s : Finset (Fin 12)) (h : s.card ≤ 4) : s ≠ Finset.univ := by
    rintro rfl
    norm_num at h
  have h₁ := internal π {j, p, q} (by simp) (proper _ (Finset.card_le_three.trans (by decide)))
  have h₂ := internal π {k, p, q} (by simp) (proper _ (Finset.card_le_three.trans (by decide)))
  have h₃ := internal π {j, k, p, q} (by simp) (proper _ Finset.card_le_four)
  have hj := degree hv j
  have hk := degree hv k
  have hp := degree hv p
  have hq := degree hv q
  have ha := degree hv a
  have hb := base_link hv hc
  have ht := top_links hv hc
  have he := link_le π p q
  simp only [Prod.mk.injEq] at side
  rcases side with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ <;>
    norm_num [neighbours, link_self, link_comm] at * <;> omega

-- The cut separating 0,4,5,6,7 now consists of the base, one edge at the apex and one
-- at the tip. Summing degrees on the left counts every internal edge twice.
private theorem obstruction {π : Order12} (hv : VisibleCycle π)
    (hs : IsSimplePolygon (vertices ∘ π)) (hc : IsCircumscribing (m := 6) vertices π) : False := by
  have hl := tip_link hv hc 0 4 5 6 7 (by decide)
    (ray_link hv hc 2 (-7, 7) (-1, 0)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by norm_num [first, last, vertices, pos, point, Prod.ext_iff]⟩
      (by decide) _ (by decide +kernel))
    (no_cross hs 0 4 2 5 (by decide) (by decide +kernel) (by decide +kernel))
  have hr := tip_link hv hc 1 8 9 10 11 (by decide)
    (ray_link hv hc 4 (7, 7) (1, 0)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
        by norm_num [first, last, vertices, pos, point, Prod.ext_iff]⟩
      (by decide) _ (by decide +kernel))
    (no_cross hs 1 8 2 9 (by decide) (by decide +kernel) (by decide +kernel))
  have hb := base_link hv hc
  have ht := top_links hv hc
  have h₀ := degree hv 0
  have h₂ := degree hv 2
  have h₃ := degree hv 3
  have h₄ := degree hv 4
  have h₅ := degree hv 5
  have h₆ := degree hv 6
  have h₇ := degree hv 7
  norm_num [neighbours, link_comm] at *
  omega

/-- **Mirzaian's circumscribing polygon conjecture is false.** Some finite family of pairwise
disjoint nondegenerate closed segments in the plane has endpoints not all on a line and admits
no simple circumscribing polygon tracing a Hamiltonian cycle of the segment visibility graph.

Such a cycle visits each endpoint once. Consecutive endpoints must belong to the same input
segment or have the open segment between them disjoint from every input segment. Simplicity
requires at least three vertices, nonzero edge lengths and no edge intersections other than
the shared vertex of adjacent edges. The polygon must be the frontier of a compact set with
nonempty interior, each input segment either an edge or contained except for its endpoints
in the interior of that set.

Sources:
- Conjecture: [S. K. Ghosh and P. P. Goswami, *Unsolved problems in visibility graphs of points,
  segments and polygons* (arXiv:1012.5187v4, §3, Conjecture 9)
  (not read; unverified)][ghoshGoswami2010visibility].
- Earlier counterexample: [M. Urabe and M. Watanabe, *On a counterexample to a conjecture of
  Mirzaian* (Computational Geometry 2, 1992, pp. 51–53)
  (not read; unverified)][urabeWatanabe1992counterexample]. -/
public theorem circumscribingPolygonExists_refuted : ¬ circumscribingPolygonExists := by
  intro h
  obtain ⟨π, hv, hs, hc⟩ := h 6 vertices disjoint_family noncollinear
  exact obstruction hv hs hc

end MathlibExt.Geometry.CircumscribingPolygonAMR131Problem0014Wanted
