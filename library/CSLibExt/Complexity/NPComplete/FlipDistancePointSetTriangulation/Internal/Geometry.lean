/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationDefs
public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.TriangleEdgeFunctions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planar geometry of point-set triangulations in general position

Internal geometric infrastructure for `FlipDistancePointSetTriangulation`:

* equivalence between `SimpleGraph.Segment` and Mathlib's `segment ℝ`, and between `Collinear ℝ`
  and vanishing cross product;
* exact crossing characterization of `SegmentsMeetAtEndpoints` and `IsTriangulation` for point sets
  in general position;
* barycentric coordinates, boundary-exit lemmas, and empty triangles (`EmptyTri`) of a
  triangulation, including uniqueness and existence of the empty triangle on any populated side of
  an edge;
* strictly convex quadrilateral edge flips preserving `IsTriangulation` and transforming the set of
  empty triangles by replacing `{△abc, △bad}` with `{△cdb, △dca}`.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry

open Set
open ConstrainedTriangulation (SegmentsMeetAtEndpoints coord point)
open Cslib.Algorithms.Lean.Geometry
  (cross direction Straddles eq_param_of_direction_eq_zero direction_eq_zero_of_mem
   inter_nonempty_of_straddles straddles_or_endpoint_mem triangle_mem_iff_edge_signs)

/-! ### Segments, collinearity, and general position -/

-- `SimpleGraph.Segment` coincides with Mathlib's `segment ℝ`.
theorem segment_eq_segment (a b : ℝ × ℝ) : SimpleGraph.Segment a b = segment ℝ a b := by
  ext p
  constructor
  · rintro ⟨t, ht0, ht1, h1, h2⟩
    refine ⟨1 - t, t, by linarith, ht0, by ring, Prod.ext ?_ ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h2]; ring
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hu' : u = 1 - v := by linarith
    refine ⟨v, hv, by linarith, ?_, ?_⟩
    · simp only [hu', Prod.fst_add, Prod.smul_fst, smul_eq_mul]; ring
    · simp only [hu', Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring

-- Three planar points are collinear if and only if their cross product vanishes.
theorem collinear_iff_cross_eq_zero (a b c : ℝ × ℝ) :
    Collinear ℝ ({a, b, c} : Set (ℝ × ℝ)) ↔ cross (b - a) (c - a) = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert a _)]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rb, hrb⟩ := hv b (by simp)
    obtain ⟨rc, hrc⟩ := hv c (by simp)
    have hb : b = rb • v + a := by simpa [vadd_eq_add] using hrb
    have hc : c = rc • v + a := by simpa [vadd_eq_add] using hrc
    simp only [hb, hc, add_sub_cancel_right, cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · intro h
    by_cases hab : a = b
    · subst hab
      refine ⟨c - a, fun p hp => ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · have hd : direction a b c = 0 := by
        simp only [direction, cross, Prod.fst_sub, Prod.snd_sub] at h ⊢
        linarith
      obtain ⟨μ, h1, h2⟩ := eq_param_of_direction_eq_zero hab hd
      refine ⟨b - a, fun p hp => ?_⟩
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · refine ⟨μ, Prod.ext ?_ ?_⟩
        · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, h1]; ring
        · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, h2]; ring

-- A finite point set in general position: pairwise distinct points, no three collinear.
def GeneralPosition {n : ℕ} (pts : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective pts ∧
    ∀ u v w : Fin n, u ≠ v → v ≠ w → u ≠ w → ¬ Collinear ℝ ({pts u, pts v, pts w} : Set (ℝ × ℝ))

-- Well-formed flip-distance instances have point sets in general position.
theorem generalPosition_of_wellFormed {i : FlipDistancePointSetTriangulationInstance}
    (hi : WellFormed i) : GeneralPosition (point (pointSet i)) := by
  refine ⟨fun u v h => hi.2.1 ?_, hi.2.2.1⟩
  have h1 : ((coord (pointSet i) u).1 : ℝ) = ((coord (pointSet i) v).1 : ℝ) := congrArg Prod.fst h
  have h2 : ((coord (pointSet i) u).2 : ℝ) = ((coord (pointSet i) v).2 : ℝ) := congrArg Prod.snd h
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

-- Twice the signed area of triangle `(a, b, c)`: positive when counterclockwise.
noncomputable def Orient {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) : ℝ :=
  cross (pts b - pts a) (pts c - pts a)

theorem orient_self_left {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b : Fin n) :
    Orient pts a a b = 0 := by
  simp [Orient, cross]

theorem orient_self_right {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b : Fin n) :
    Orient pts a b a = 0 := by
  simp [Orient, cross]

theorem orient_self_mid {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b : Fin n) :
    Orient pts a b b = 0 := by
  simp [Orient, cross]

theorem orient_swap_bc {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) :
    Orient pts a c b = -Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem orient_swap_ab {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) :
    Orient pts b a c = -Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem orient_cyclic {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) :
    Orient pts b c a = Orient pts a b c := by
  simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem direction_eq_neg_orient {n : ℕ} (pts : Fin n → ℝ × ℝ) (a b c : Fin n) :
    direction (pts a) (pts b) (pts c) = -Orient pts a b c := by
  simp only [direction, Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem orient_ne_zero {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    Orient pts a b c ≠ 0 := by
  intro h
  exact hgp.2 a b c hab hbc hac ((collinear_iff_cross_eq_zero _ _ _).mpr h)

-- Integer determinant formula matching `Orient` on the instance's points.
theorem orient_point_eq_int (i : FlipDistancePointSetTriangulationInstance) (a b c : Fin i.1) :
    Orient (point (pointSet i)) a b c =
      ((((coord (pointSet i) b).1 - (coord (pointSet i) a).1) *
          ((coord (pointSet i) c).2 - (coord (pointSet i) a).2) -
        ((coord (pointSet i) b).2 - (coord (pointSet i) a).2) *
          ((coord (pointSet i) c).1 - (coord (pointSet i) a).1) : ℤ) : ℝ) := by
  simp only [Orient, cross, point, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

-- Plücker identity for four vectors in the plane.
theorem cross_plucker (u v w z : ℝ × ℝ) :
    cross u w * cross v z = cross u v * cross w z + cross u z * cross v w := by
  simp only [cross]; ring

-- Proper segment crossing predicate via opposing orientations.
def Crosses {n : ℕ} (pts : Fin n → ℝ × ℝ) (u v x y : Fin n) : Prop :=
  Straddles (Orient pts x y u) (Orient pts x y v) ∧ Straddles (Orient pts u v x) (Orient pts u v y)

private theorem straddles_neg_iff {d e : ℝ} : Straddles (-d) (-e) ↔ Straddles d e := by
  simp only [Straddles, Left.neg_pos_iff, Left.neg_neg_iff]
  tauto

private theorem straddles_comm {d e : ℝ} : Straddles d e ↔ Straddles e d := by
  simp only [Straddles]; tauto

theorem Crosses.symm {n : ℕ} {pts : Fin n → ℝ × ℝ} {u v x y : Fin n}
    (h : Crosses pts u v x y) : Crosses pts x y u v :=
  ⟨h.2, h.1⟩

theorem Crosses.swap_left {n : ℕ} {pts : Fin n → ℝ × ℝ} {u v x y : Fin n}
    (h : Crosses pts u v x y) : Crosses pts v u x y := by
  refine ⟨straddles_comm.mp h.1, ?_⟩
  rw [orient_swap_ab pts u v x, orient_swap_ab pts u v y, straddles_neg_iff]
  exact h.2

theorem Crosses.swap_right {n : ℕ} {pts : Fin n → ℝ × ℝ} {u v x y : Fin n}
    (h : Crosses pts u v x y) : Crosses pts u v y x :=
  (h.symm.swap_left).symm

theorem Crosses.distinct {n : ℕ} {pts : Fin n → ℝ × ℝ} {u v x y : Fin n}
    (h : Crosses pts u v x y) :
    u ≠ v ∧ x ≠ y ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
  have hne : ∀ {d e : ℝ}, Straddles d e → d ≠ 0 ∧ e ≠ 0 ∧ d ≠ e := by
    rintro d e (⟨hd, he⟩ | ⟨hd, he⟩) <;> refine ⟨by linarith, by linarith, by linarith⟩
  have ⟨h1, h2, h12⟩ := hne h.1
  have ⟨h3, h4, h34⟩ := hne h.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he; subst he; exact h12 rfl
  · intro he; subst he; exact h34 rfl
  · intro he; subst he; exact h1 (orient_self_right pts u y)
  · intro he; subst he; exact h1 (orient_self_mid pts x u)
  · intro he; subst he; exact h2 (orient_self_right pts v y)
  · intro he; subst he; exact h2 (orient_self_mid pts x v)

theorem not_mem_segment_of_ne {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {u v w : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) :
    pts w ∉ segment ℝ (pts u) (pts v) := by
  intro hw
  by_cases huv : u = v
  · subst huv
    rw [segment_same, Set.mem_singleton_iff] at hw
    exact hwu (hgp.1 hw)
  · have hd := direction_eq_zero_of_mem hw
    rw [direction_eq_neg_orient, neg_eq_zero] at hd
    exact orient_ne_zero hgp huv hwv.symm hwu.symm hd

theorem segment_inter_shared_endpoint {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    segment ℝ (pts u) (pts v) ∩ segment ℝ (pts u) (pts w) ⊆ {pts u} := by
  rintro z ⟨⟨a, b, ha, hb, hab, hz1⟩, ⟨a', b', ha', hb', hab', hz2⟩⟩
  rw [Set.mem_singleton_iff]
  by_contra hzu
  have hb0 : b ≠ 0 := by
    rintro rfl
    have ha1 : a = 1 := by linarith
    subst ha1
    apply hzu
    simpa using hz1.symm
  have h1 : z - pts u = b • (pts v - pts u) := by
    have ha' : a = 1 - b := by linarith
    rw [← hz1, ha']
    apply Prod.ext <;> simp <;> ring
  have h2 : z - pts u = b' • (pts w - pts u) := by
    have ha'' : a' = 1 - b' := by linarith
    rw [← hz2, ha'']
    apply Prod.ext <;> simp <;> ring
  have hcross : b * Orient pts u v w = 0 := by
    have heq : b • (pts v - pts u) = b' • (pts w - pts u) := h1.symm.trans h2
    have hfx : b * (pts v - pts u).1 = b' * (pts w - pts u).1 := by
      simpa using congrArg Prod.fst heq
    have hfy : b * (pts v - pts u).2 = b' * (pts w - pts u).2 := by
      simpa using congrArg Prod.snd heq
    simp only [Orient, cross]
    linear_combination (pts w - pts u).2 * hfx - (pts w - pts u).1 * hfy
  rcases mul_eq_zero.mp hcross with rfl | ho
  · exact hb0 rfl
  · exact orient_ne_zero hgp huv hvw huw ho

theorem segment_inter_nonempty_iff_crosses {n : ℕ} {pts : Fin n → ℝ × ℝ}
    (hgp : GeneralPosition pts) {u v x y : Fin n}
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    (segment ℝ (pts u) (pts v) ∩ segment ℝ (pts x) (pts y)).Nonempty ↔ Crosses pts u v x y := by
  constructor
  · rintro ⟨z, hz1, hz2⟩
    rcases straddles_or_endpoint_mem hz1 hz2 with ⟨h1, h2⟩ | h | h | h | h
    · exact ⟨by simpa [direction_eq_neg_orient, straddles_neg_iff] using h1,
        by simpa [direction_eq_neg_orient, straddles_neg_iff] using h2⟩
    · exact (not_mem_segment_of_ne hgp hux huy h).elim
    · exact (not_mem_segment_of_ne hgp hvx hvy h).elim
    · exact (not_mem_segment_of_ne hgp hux.symm hvx.symm h).elim
    · exact (not_mem_segment_of_ne hgp huy.symm hvy.symm h).elim
  · rintro ⟨h1, h2⟩
    exact inter_nonempty_of_straddles
      (by simpa [direction_eq_neg_orient, straddles_neg_iff] using h1)
      (by simpa [direction_eq_neg_orient, straddles_neg_iff] using h2)

-- Exact crossing parameter of two properly crossing segments.
noncomputable def crossParam (a b c d : ℝ × ℝ) : ℝ :=
  cross (d - c) (a - c) / (cross (d - c) (a - c) - cross (d - c) (b - c))

theorem crossParam_spec {a b c d : ℝ × ℝ}
    (h1 : Straddles (cross (d - c) (a - c)) (cross (d - c) (b - c)))
    (h2 : Straddles (cross (b - a) (c - a)) (cross (b - a) (d - a))) :
    let t := crossParam a b c d
    let s := crossParam c d a b
    0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (1 - t) • a + t • b = (1 - s) • c + s • d := by
  have hstrict : ∀ {p q : ℝ}, Straddles p q → 0 < p / (p - q) ∧ p / (p - q) < 1 := by
    rintro p q (⟨hp, hq⟩ | ⟨hp, hq⟩)
    · exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg hp (by linarith),
        (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  have ⟨ht0, ht1⟩ := hstrict h1
  have ⟨hs0, hs1⟩ := hstrict h2
  refine ⟨ht0, ht1, hs0, hs1, ?_⟩
  have hne2 : cross (b - a) (c - a) - cross (b - a) (d - a) ≠ 0 := h2.sub_ne_zero
  have hden : cross (d - c) (a - c) - cross (d - c) (b - c) =
      -(cross (b - a) (c - a) - cross (b - a) (d - a)) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  apply Prod.ext
  · simp only [crossParam, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    rw [hden]
    generalize hB : cross (b - a) (c - a) - cross (b - a) (d - a) = B at hne2 ⊢
    field_simp
    subst hB
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  · simp only [crossParam, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [hden]
    generalize hB : cross (b - a) (c - a) - cross (b - a) (d - a) = B at hne2 ⊢
    field_simp
    subst hB
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem crossParam_unique {a b c d : ℝ × ℝ}
    (h1 : Straddles (cross (d - c) (a - c)) (cross (d - c) (b - c)))
    {t s : ℝ} (h : (1 - t) • a + t • b = (1 - s) • c + s • d) :
    t = crossParam a b c d := by
  have hne : cross (d - c) (a - c) - cross (d - c) (b - c) ≠ 0 := h1.sub_ne_zero
  have hfx : (1 - t) * a.1 + t * b.1 = (1 - s) * c.1 + s * d.1 := by
    simpa using congrArg Prod.fst h
  have hfy : (1 - t) * a.2 + t * b.2 = (1 - s) * c.2 + s * d.2 := by
    simpa using congrArg Prod.snd h
  have hlin : cross (d - c) (a - c) - t * (cross (d - c) (a - c) - cross (d - c) (b - c)) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination -(d.2 - c.2) * hfx + (d.1 - c.1) * hfy
  dsimp only [crossParam]
  rw [eq_div_iff hne]
  linarith

-- Characterization of `SegmentsMeetAtEndpoints` via `Crosses` in general position.
theorem segmentsMeetAtEndpoints_iff_not_crosses
    {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (T : SimpleGraph (Fin i.1)) :
    SegmentsMeetAtEndpoints (pointSet i) T ↔
      ∀ u v x y, T.Adj u v → T.Adj x y → ¬ Crosses (point (pointSet i)) u v x y := by
  set pts := point (pointSet i)
  constructor
  · intro h u v x y huv hxy hcr
    have ⟨_, _, hux, huy, hvx, hvy⟩ := hcr.distinct
    have hne : s(u, v) ≠ s(x, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux rfl
      · exact huy rfl
    obtain ⟨z, hz1, hz2⟩ :=
      (segment_inter_nonempty_iff_crosses hgp hux huy hvx hvy).mpr hcr
    have hsub := h huv hxy hne
    rw [segment_eq_segment, segment_eq_segment] at hsub
    have hzmem := hsub ⟨hz1, hz2⟩
    rcases hzmem.1 with rfl | rfl <;> rcases hzmem.2 with h' | h'
    · exact hux (hgp.1 h')
    · exact huy (hgp.1 h')
    · exact hvx (hgp.1 h')
    · exact hvy (hgp.1 h')
  · intro h u v x y huv hxy hne
    rw [segment_eq_segment, segment_eq_segment]
    have huv' : u ≠ v := T.ne_of_adj huv
    have hxy' : x ≠ y := T.ne_of_adj hxy
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun hvy => hne (by subst hvy; rfl)
      exact (segment_inter_shared_endpoint hgp huv' hxy' hvy).trans (by simp [pts])
    by_cases huy : u = y
    · subst huy
      have hvx : v ≠ x := fun hvx => hne (by subst hvx; exact Sym2.eq_swap)
      rw [segment_symm ℝ (pts x) (pts u)]
      exact (segment_inter_shared_endpoint hgp huv' hxy'.symm hvx).trans (by simp [pts])
    by_cases hvx : v = x
    · subst hvx
      rw [segment_symm ℝ (pts u) (pts v)]
      exact (segment_inter_shared_endpoint hgp huv'.symm hxy' huy).trans (by simp [pts])
    by_cases hvy : v = y
    · subst hvy
      rw [segment_symm ℝ (pts u) (pts v), segment_symm ℝ (pts x) (pts v)]
      exact (segment_inter_shared_endpoint hgp huv'.symm hxy'.symm hux).trans (by simp [pts])
    intro z hz
    exfalso
    exact h u v x y huv hxy
      ((segment_inter_nonempty_iff_crosses hgp hux huy hvx hvy).mp ⟨z, hz⟩)

-- Characterization of `IsTriangulation` in general position: crossing-free and maximal.
theorem isTriangulation_iff {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (T : SimpleGraph (Fin i.1)) :
    IsTriangulation i T ↔
      (∀ u v x y, T.Adj u v → T.Adj x y → ¬ Crosses (point (pointSet i)) u v x y) ∧
      (∀ u v, u ≠ v → ¬ T.Adj u v →
        ∃ x y, T.Adj x y ∧ Crosses (point (pointSet i)) u v x y) := by
  set pts := point (pointSet i)
  constructor
  · intro hT
    have hnc := (segmentsMeetAtEndpoints_iff_not_crosses hgp T).mp hT.prop
    refine ⟨hnc, fun u v huv hna => ?_⟩
    by_contra hnone
    push Not at hnone
    let T' : SimpleGraph (Fin i.1) :=
      { Adj := fun a b => T.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        symm := ⟨by
          rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact T.ne_of_adj h rfl
          · exact huv h
          · exact huv h.symm⟩ }
    have hle : T ≤ T' := fun _ _ h => Or.inl h
    have hT'nc : SegmentsMeetAtEndpoints (pointSet i) T' := by
      rw [segmentsMeetAtEndpoints_iff_not_crosses hgp]
      intro a b c d hab hcd hcr
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc a b c d hab hcd hcr
        · exact hnone a b hab hcr.symm
        · exact hnone a b hab hcr.symm.swap_left
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnone c d hcd hcr
        · exact hcr.distinct.2.2.1 rfl
        · exact hcr.distinct.2.2.2.1 rfl
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnone c d hcd hcr.swap_left
        · exact hcr.distinct.2.2.2.1 rfl
        · exact hcr.distinct.2.2.1 rfl
    have hge : T' ≤ T := hT.le_of_ge hT'nc hle
    exact hna (hge (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rintro ⟨hnc, hmax⟩
    refine ⟨(segmentsMeetAtEndpoints_iff_not_crosses hgp T).mpr hnc, fun T' hT' hle u v huv => ?_⟩
    by_contra hna
    have hT'nc := (segmentsMeetAtEndpoints_iff_not_crosses hgp T').mp hT'
    obtain ⟨x, y, hxy, hcr⟩ := hmax u v (T'.ne_of_adj huv) hna
    exact hT'nc u v x y huv (hle hxy) hcr

-- Every convex hull edge (all points on one closed side) belongs to every triangulation.
theorem adj_of_all_orient_nonneg {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {u v : Fin i.1} (huv : u ≠ v)
    (hall : ∀ w : Fin i.1, 0 ≤ Orient (point (pointSet i)) u v w) : T.Adj u v := by
  by_contra hna
  obtain ⟨x, y, _, hcr⟩ := ((isTriangulation_iff hgp T).mp hT).2 u v huv hna
  rcases hcr.2 with ⟨_, hy⟩ | ⟨hx, _⟩
  · linarith [hall y]
  · linarith [hall x]

/-! ### Barycentric coordinates and boundary exit -/

-- Barycentric coordinates of `x` with respect to noncollinear points `a, b, c`.
noncomputable def bary1 (a b c x : ℝ × ℝ) : ℝ :=
  cross (c - b) (x - b) / cross (b - a) (c - a)

noncomputable def bary2 (a b c x : ℝ × ℝ) : ℝ :=
  cross (a - c) (x - c) / cross (b - a) (c - a)

noncomputable def bary3 (a b c x : ℝ × ℝ) : ℝ :=
  cross (b - a) (x - a) / cross (b - a) (c - a)

theorem bary_sum {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) (x : ℝ × ℝ) :
    bary1 a b c x + bary2 a b c x + bary3 a b c x = 1 := by
  dsimp only [bary1, bary2, bary3]
  rw [← add_div, ← add_div, div_eq_iff h, one_mul]
  simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring

theorem bary_comb {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) (x : ℝ × ℝ) :
    bary1 a b c x • a + bary2 a b c x • b + bary3 a b c x • c = x := by
  apply Prod.ext <;>
    simp only [bary1, bary2, bary3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;>
    field_simp [h] <;>
    simp only [cross, Prod.fst_sub, Prod.snd_sub] <;> ring

theorem bary_unique {a b c x : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) {α β γ : ℝ}
    (hsum : α + β + γ = 1) (hx : α • a + β • b + γ • c = x) :
    α = bary1 a b c x ∧ β = bary2 a b c x ∧ γ = bary3 a b c x := by
  have hx1 : x.1 = α * a.1 + β * b.1 + γ * c.1 := by simpa using (congrArg Prod.fst hx).symm
  have hx2 : x.2 = α * a.2 + β * b.2 + γ * c.2 := by simpa using (congrArg Prod.snd hx).symm
  have hγ : γ = 1 - α - β := by linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bary1]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring
  · dsimp only [bary2]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring
  · dsimp only [bary3]; rw [eq_div_iff h]
    simp only [cross, Prod.fst_sub, Prod.snd_sub, hx1, hx2, hγ]; ring

theorem bary1_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary1 a b c (r • x + s • y) = r * bary1 a b c x + s * bary1 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary1]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

theorem bary2_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary2 a b c (r • x + s • y) = r * bary2 a b c x + s * bary2 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary2]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

theorem bary3_affine {a b c x y : ℝ × ℝ} {r s : ℝ} (hrs : r + s = 1) :
    bary3 a b c (r • x + s • y) = r * bary3 a b c x + s * bary3 a b c y := by
  have hs : s = 1 - r := by linarith
  dsimp only [bary3]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  congr 1
  simp only [hs, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]; ring

theorem bary_left {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c a = 1 ∧ bary2 a b c a = 0 ∧ bary3 a b c a = 0 := by
  have h1 : cross (c - b) (a - b) = cross (b - a) (c - a) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [bary1, h1, div_self h]
  · have : cross (a - c) (a - c) = 0 := by simp [cross]
    simp [bary2, this]
  · simp [bary3, cross]

theorem bary_mid {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c b = 0 ∧ bary2 a b c b = 1 ∧ bary3 a b c b = 0 := by
  have h2 : cross (a - c) (b - c) = cross (b - a) (c - a) := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp [bary1, cross]
  · simp only [bary2, h2, div_self h]
  · have : cross (b - a) (b - a) = 0 := by simp [cross]
    simp [bary3, this]

theorem bary_right {a b c : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    bary1 a b c c = 0 ∧ bary2 a b c c = 0 ∧ bary3 a b c c = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : cross (c - b) (c - b) = 0 := by simp [cross]
    simp [bary1, this]
  · simp [bary2, cross]
  · simp only [bary3, div_self h]

-- Closed and open triangle membership via barycentric coordinates (orientation-independent).
theorem mem_triangle_iff_bary {a b c x : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0) :
    (x ∈ convexHull ℝ {a, b, c} ↔
      0 ≤ bary1 a b c x ∧ 0 ≤ bary2 a b c x ∧ 0 ≤ bary3 a b c x) ∧
    (x ∈ interior (convexHull ℝ {a, b, c}) ↔
      0 < bary1 a b c x ∧ 0 < bary2 a b c x ∧ 0 < bary3 a b c x) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have hpos' : 0 < cross (c - a) (b - a) := by
      simp only [cross, Prod.fst_sub, Prod.snd_sub] at hneg ⊢; linarith
    have hset : ({a, b, c} : Set (ℝ × ℝ)) = {a, c, b} := by
      ext y; simp [or_comm]
    rw [hset]
    have ht := triangle_mem_iff_edge_signs a c b x hpos'
    have h1 : bary1 a b c x = cross (b - c) (x - c) / cross (c - a) (b - a) := by
      dsimp only [bary1]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    have h2 : bary2 a b c x = cross (c - a) (x - a) / cross (c - a) (b - a) := by
      dsimp only [bary2]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    have h3 : bary3 a b c x = cross (a - b) (x - b) / cross (c - a) (b - a) := by
      dsimp only [bary3]
      rw [div_eq_div_iff h hpos'.ne']
      simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
    rw [ht.1, ht.2, h1, h2, h3,
      div_nonneg_iff, div_nonneg_iff, div_nonneg_iff,
      div_pos_iff, div_pos_iff, div_pos_iff]
    constructor <;> (constructor <;> intro hh <;>
      rcases hh with ⟨hA, hB, hC⟩)
    · exact ⟨Or.inl ⟨hB, hpos'.le⟩, Or.inl ⟨hA, hpos'.le⟩, Or.inl ⟨hC, hpos'.le⟩⟩
    · exact ⟨by rcases hB with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hA with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hC with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
    · exact ⟨Or.inl ⟨hB, hpos'⟩, Or.inl ⟨hA, hpos'⟩, Or.inl ⟨hC, hpos'⟩⟩
    · exact ⟨by rcases hB with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hA with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
        by rcases hC with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
  · have ht := triangle_mem_iff_edge_signs a b c x hpos
    rw [ht.1, ht.2]
    dsimp only [bary1, bary2, bary3]
    constructor
    · rw [div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inl ⟨h2, hpos.le⟩, Or.inl ⟨h3, hpos.le⟩, Or.inl ⟨h1, hpos.le⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rcases h3 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h1 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h2 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩
    · rw [div_pos_iff, div_pos_iff, div_pos_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨Or.inl ⟨h2, hpos⟩, Or.inl ⟨h3, hpos⟩, Or.inl ⟨h1, hpos⟩⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rcases h3 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h1 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith,
          by rcases h2 with ⟨u, _⟩ | ⟨_, u⟩ <;> linarith⟩

-- Boundary exit along a segment starting inside a triangle and ending outside its interior.
theorem segment_exit_from_interior {a b c p q : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hp : p ∈ interior (convexHull ℝ {a, b, c}))
    (hq : q ∉ interior (convexHull ℝ {a, b, c})) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → (1 - s) • p + s • q ∈ interior (convexHull ℝ {a, b, c})) ∧
      let z := (1 - t) • p + t • q
      z ∈ convexHull ℝ {a, b, c} ∧
        (bary1 a b c z = 0 ∨ bary2 a b c z = 0 ∨ bary3 a b c z = 0) := by
  have ⟨hp1, hp2, hp3⟩ := (mem_triangle_iff_bary h).2.mp hp
  have hqn : ¬ (0 < bary1 a b c q ∧ 0 < bary2 a b c q ∧ 0 < bary3 a b c q) := fun hh =>
    hq ((mem_triangle_iff_bary h).2.mpr hh)
  let r (f : ℝ × ℝ → ℝ) : ℝ := if f q ≤ 0 then f p / (f p - f q) else 2
  have hr_pos : ∀ f : ℝ × ℝ → ℝ, 0 < f p → 0 < r f := by
    intro f hfp
    dsimp only [r]
    split_ifs with hfq
    · exact div_pos hfp (by linarith)
    · norm_num
  have hr_le : ∀ f : ℝ × ℝ → ℝ, 0 < f p → f q ≤ 0 → r f ≤ 1 := by
    intro f hfp hfq
    simp only [r, hfq, ite_true]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hr_eval : ∀ (f : ℝ × ℝ → ℝ) (t : ℝ), 0 < f p → 0 ≤ t → t ≤ 1 → t ≤ r f →
      0 ≤ (1 - t) * f p + t * f q := by
    intro f t hfp ht0 ht1 htr
    dsimp only [r] at htr
    split_ifs at htr with hfq
    · have hden : 0 < f p - f q := by linarith
      have hmul : t * (f p - f q) ≤ f p := (le_div_iff₀ hden).mp htr
      linarith
    · push Not at hfq
      nlinarith
  have hr_strict : ∀ (f : ℝ × ℝ → ℝ) (t : ℝ), 0 < f p → 0 ≤ t → t ≤ 1 → t < r f →
      0 < (1 - t) * f p + t * f q := by
    intro f t hfp ht0 ht1 htr
    dsimp only [r] at htr
    split_ifs at htr with hfq
    · have hden : 0 < f p - f q := by linarith
      have hmul : t * (f p - f q) < f p := (lt_div_iff₀ hden).mp htr
      linarith
    · push Not at hfq
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith
      · nlinarith
  have hr_zero : ∀ f : ℝ × ℝ → ℝ, 0 < f p → f q ≤ 0 →
      (1 - r f) * f p + r f * f q = 0 := by
    intro f hfp hfq
    simp only [r, hfq, ite_true]
    have hden : f p - f q ≠ 0 := by linarith
    field_simp [hden]; ring
  let t1 := r (bary1 a b c)
  let t2 := r (bary2 a b c)
  let t3 := r (bary3 a b c)
  let t := min t1 (min t2 t3)
  have ht0 : 0 < t := lt_min (hr_pos _ hp1) (lt_min (hr_pos _ hp2) (hr_pos _ hp3))
  have ht1 : t ≤ 1 := by
    by_cases h1 : bary1 a b c q ≤ 0
    · exact (min_le_left _ _).trans (hr_le _ hp1 h1)
    by_cases h2 : bary2 a b c q ≤ 0
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hr_le _ hp2 h2)
    by_cases h3 : bary3 a b c q ≤ 0
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hr_le _ hp3 h3)
    push Not at h1 h2 h3
    exact (hqn ⟨h1, h2, h3⟩).elim
  refine ⟨t, ht0, ht1, fun s hs0 hst => ?_, ?_, ?_⟩
  · rw [(mem_triangle_iff_bary h).2]
    have hsum : (1 - s) + s = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    exact ⟨hr_strict _ s hp1 hs0 (by linarith) (lt_of_lt_of_le hst (min_le_left _ _)),
      hr_strict _ s hp2 hs0 (by linarith)
        (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))),
      hr_strict _ s hp3 hs0 (by linarith)
        (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · rw [(mem_triangle_iff_bary h).1]
    have hsum : (1 - t) + t = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    have ht0' : 0 ≤ t := ht0.le
    exact ⟨hr_eval _ t hp1 ht0' ht1 (min_le_left _ _),
      hr_eval _ t hp2 ht0' ht1 ((min_le_right _ _).trans (min_le_left _ _)),
      hr_eval _ t hp3 ht0' ht1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  · have hsum : (1 - t) + t = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    have hmin : t = t1 ∨ t = t2 ∨ t = t3 := by
      rcases min_choice t1 (min t2 t3) with h' | h'
      · exact Or.inl h'
      · rcases min_choice t2 t3 with h'' | h''
        · exact Or.inr (Or.inl (h'.trans h''))
        · exact Or.inr (Or.inr (h'.trans h''))
    rcases hmin with heq | heq | heq
    · have hle1 : t1 ≤ 1 := heq ▸ ht1
      have hq1 : bary1 a b c q ≤ 0 := by
        by_contra hpos; simp only [t1, r, hpos, ite_false] at hle1; linarith
      exact Or.inl (heq ▸ hr_zero _ hp1 hq1)
    · have hle2 : t2 ≤ 1 := heq ▸ ht1
      have hq2 : bary2 a b c q ≤ 0 := by
        by_contra hpos; simp only [t2, r, hpos, ite_false] at hle2; linarith
      exact Or.inr (Or.inl (heq ▸ hr_zero _ hp2 hq2))
    · have hle3 : t3 ≤ 1 := heq ▸ ht1
      have hq3 : bary3 a b c q ≤ 0 := by
        by_contra hpos; simp only [t3, r, hpos, ite_false] at hle3; linarith
      exact Or.inr (Or.inr (heq ▸ hr_zero _ hp3 hq3))

-- A point in a closed triangle with one vanishing barycentric coordinate lies on the opposite edge.
theorem mem_edge_of_bary_zero {a b c z : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hz : z ∈ convexHull ℝ {a, b, c}) :
    (bary1 a b c z = 0 → z ∈ segment ℝ b c) ∧
    (bary2 a b c z = 0 → z ∈ segment ℝ a c) ∧
    (bary3 a b c z = 0 → z ∈ segment ℝ a b) := by
  have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h).1.mp hz
  have hsum := bary_sum h z
  have hcomb := bary_comb h z
  refine ⟨fun hz1 => ?_, fun hz2 => ?_, fun hz3 => ?_⟩
  · refine ⟨bary2 a b c z, bary3 a b c z, h2, h3, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz1, zero_smul, zero_add]
  · refine ⟨bary1 a b c z, bary3 a b c z, h1, h3, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz2, zero_smul, add_zero]
  · refine ⟨bary1 a b c z, bary2 a b c z, h1, h2, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz3, zero_smul, add_zero]

-- Boundary exit along a segment starting on open edge `ac` and heading into the `b`-side.
theorem segment_exit_from_ac_edge {a b c p q : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hp1 : 0 < bary1 a b c p) (hp2 : bary2 a b c p = 0) (hp3 : 0 < bary3 a b c p)
    (hq2 : 0 < bary2 a b c q) (hqout : q ∉ interior (convexHull ℝ {a, b, c})) :
    ∃ z ∈ segment ℝ p q, 0 < bary2 a b c z ∧ (z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c) := by
  have hqn : ¬ (0 < bary1 a b c q ∧ 0 < bary2 a b c q ∧ 0 < bary3 a b c q) := fun hh =>
    hqout ((mem_triangle_iff_bary h).2.mpr hh)
  have h13 : bary1 a b c q ≤ 0 ∨ bary3 a b c q ≤ 0 := by
    by_contra hboth
    push Not at hboth
    exact hqn ⟨hboth.1, hq2, hboth.2⟩
  let r1 := if bary1 a b c q ≤ 0 then bary1 a b c p / (bary1 a b c p - bary1 a b c q) else 2
  let r3 := if bary3 a b c q ≤ 0 then bary3 a b c p / (bary3 a b c p - bary3 a b c q) else 2
  let t := min r1 r3
  have ht0 : 0 < t := by
    apply lt_min
    · dsimp only [r1]; split_ifs with h1
      · exact div_pos hp1 (by linarith)
      · norm_num
    · dsimp only [r3]; split_ifs with h3
      · exact div_pos hp3 (by linarith)
      · norm_num
  have ht1 : t ≤ 1 := by
    rcases h13 with h1 | h3
    · refine (min_le_left _ _).trans ?_
      simp only [r1, h1, ite_true]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · refine (min_le_right _ _).trans ?_
      simp only [r3, h3, ite_true]
      exact (div_le_one (by linarith)).mpr (by linarith)
  let z := (1 - t) • p + t • q
  have hsum : (1 - t) + t = 1 := by ring
  have hzmem : z ∈ segment ℝ p q := ⟨1 - t, t, by linarith, ht0.le, hsum, rfl⟩
  have hz2 : 0 < bary2 a b c z := by
    dsimp only [z]
    rw [bary2_affine hsum, hp2, mul_zero, zero_add]
    exact mul_pos ht0 hq2
  have hz1 : 0 ≤ bary1 a b c z := by
    dsimp only [z]; rw [bary1_affine hsum]
    have htr : t ≤ r1 := min_le_left _ _
    dsimp only [r1] at htr
    split_ifs at htr with h1
    · have := (le_div_iff₀ (by linarith : 0 < bary1 a b c p - bary1 a b c q)).mp htr; linarith
    · push Not at h1; nlinarith
  have hz3 : 0 ≤ bary3 a b c z := by
    dsimp only [z]; rw [bary3_affine hsum]
    have htr : t ≤ r3 := min_le_right _ _
    dsimp only [r3] at htr
    split_ifs at htr with h3
    · have := (le_div_iff₀ (by linarith : 0 < bary3 a b c p - bary3 a b c q)).mp htr; linarith
    · push Not at h3; nlinarith
  have hztri : z ∈ convexHull ℝ {a, b, c} := (mem_triangle_iff_bary h).1.mpr ⟨hz1, hz2.le, hz3⟩
  refine ⟨z, hzmem, hz2, ?_⟩
  rcases min_choice r1 r3 with heq | heq
  · have hle : r1 ≤ 1 := heq ▸ ht1
    have hq1 : bary1 a b c q ≤ 0 := by
      by_contra hpos; simp only [r1, hpos, ite_false] at hle; linarith
    have hz10 : bary1 a b c z = 0 := by
      dsimp only [z, t]; rw [bary1_affine (by ring), heq]
      simp only [r1, hq1, ite_true]
      have hden : bary1 a b c p - bary1 a b c q ≠ 0 := by linarith
      field_simp [hden]; ring
    exact Or.inr ((mem_edge_of_bary_zero h hztri).1 hz10)
  · have hle : r3 ≤ 1 := heq ▸ ht1
    have hq3 : bary3 a b c q ≤ 0 := by
      by_contra hpos; simp only [r3, hpos, ite_false] at hle; linarith
    have hz30 : bary3 a b c z = 0 := by
      dsimp only [z, t]; rw [bary3_affine (by ring), heq]
      simp only [r3, hq3, ite_true]
      have hden : bary3 a b c p - bary3 a b c q ≠ 0 := by linarith
      field_simp [hden]; ring
    exact Or.inl ((mem_edge_of_bary_zero h hztri).2.2 hz30)

/-! ### Empty triangles of a triangulation -/

-- An oriented counterclockwise empty triangle of `T`: all three edges are in `T` and no vertex
-- lies in its interior.
def EmptyTri {n : ℕ} (pts : Fin n → ℝ × ℝ) (T : SimpleGraph (Fin n)) (a b c : Fin n) : Prop :=
  0 < Orient pts a b c ∧ T.Adj a b ∧ T.Adj b c ∧ T.Adj c a ∧
    ∀ w : Fin n, pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c})

theorem EmptyTri.distinct {n : ℕ} {pts : Fin n → ℝ × ℝ} {T : SimpleGraph (Fin n)} {a b c : Fin n}
    (h : EmptyTri pts T a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨T.ne_of_adj h.2.1, T.ne_of_adj h.2.2.1, (T.ne_of_adj h.2.2.2.1).symm⟩

theorem EmptyTri.cyclic {n : ℕ} {pts : Fin n → ℝ × ℝ} {T : SimpleGraph (Fin n)} {a b c : Fin n}
    (h : EmptyTri pts T a b c) : EmptyTri pts T b c a := by
  have hset : ({pts b, pts c, pts a} : Set (ℝ × ℝ)) = {pts a, pts b, pts c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨by rw [orient_cyclic]; exact h.1, h.2.2.1, h.2.2.2.1, h.2.1,
    by simpa [hset] using h.2.2.2.2⟩

theorem EmptyTri.interior_nonempty {n : ℕ} {pts : Fin n → ℝ × ℝ} {T : SimpleGraph (Fin n)}
    {a b c : Fin n} (h : EmptyTri pts T a b c) :
    (interior (convexHull ℝ {pts a, pts b, pts c})).Nonempty := by
  let g := ((1 : ℝ) / 3) • pts a + ((1 : ℝ) / 3) • pts b + ((1 : ℝ) / 3) • pts c
  refine ⟨g, (mem_triangle_iff_bary h.1.ne').2.mpr ?_⟩
  have ⟨h1, h2, h3⟩ := bary_unique h.1.ne' (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3) (by norm_num) rfl
  rw [← h1, ← h2, ← h3]
  norm_num

theorem EmptyTri.not_mem_closed_of_ne {n : ℕ} {pts : Fin n → ℝ × ℝ} (hgp : GeneralPosition pts)
    {T : SimpleGraph (Fin n)} {a b c w : Fin n} (h : EmptyTri pts T a b c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    pts w ∉ convexHull ℝ {pts a, pts b, pts c} := by
  intro hw
  have ⟨hab, hbc, hac⟩ := h.distinct
  have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h.1.ne').1.mp hw
  have h1ne : bary1 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary1]
    exact div_ne_zero (orient_ne_zero hgp hbc hwc.symm hwb.symm) h.1.ne'
  have h2ne : bary2 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary2]
    exact div_ne_zero (orient_ne_zero hgp hac.symm hwa.symm hwc.symm) h.1.ne'
  have h3ne : bary3 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary3]
    exact div_ne_zero (orient_ne_zero hgp hab hwb.symm hwa.symm) h.1.ne'
  exact h.2.2.2.2 w ((mem_triangle_iff_bary h.1.ne').2.mpr
    ⟨lt_of_le_of_ne h1 h1ne.symm, lt_of_le_of_ne h2 h2ne.symm, lt_of_le_of_ne h3 h3ne.symm⟩)

-- No edge of a crossing-free graph meets the interior of one of its empty triangles.
theorem EmptyTri.no_edge_meets_interior {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hnc : SegmentsMeetAtEndpoints (pointSet i) T)
    {a b c u v : Fin i.1} (h : EmptyTri (point (pointSet i)) T a b c) (huv : T.Adj u v) :
    segment ℝ (point (pointSet i) u) (point (pointSet i) v) ∩
      interior (convexHull ℝ {point (pointSet i) a, point (pointSet i) b, point (pointSet i) c}) =
      ∅ := by
  set pts := point (pointSet i)
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hzs, hzi⟩
  have hexit : ∀ w ∈ ({u, v} : Set (Fin i.1)),
      w ∉ ({a, b, c} : Set (Fin i.1)) →
        ∃ e1 e2 : Fin i.1, T.Adj e1 e2 ∧ s(e1, e2) ≠ s(u, v) ∧
          (∃ q ∈ segment ℝ (pts u) (pts v) ∩ segment ℝ (pts e1) (pts e2),
            q ∉ ({pts u, pts v} : Set (ℝ × ℝ)) ∩ {pts e1, pts e2}) := by
    intro w hw hwnot
    obtain ⟨t, ht0, ht1, _, hzt, hzb⟩ := segment_exit_from_interior h.1.ne' hzi (h.2.2.2.2 w)
    set q := (1 - t) • z + t • pts w
    have hquv : q ∈ segment ℝ (pts u) (pts v) := by
      have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
      have hwu : pts w ∈ segment ℝ (pts u) (pts v) := by
        rcases hw with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact hconv hzs hwu (by linarith) ht0.le (by ring)
    have hme := mem_edge_of_bary_zero h.1.ne' hzt
    have hcase : ∃ e1 e2 : Fin i.1, T.Adj e1 e2 ∧
        (e1 = a ∧ e2 = b ∨ e1 = b ∧ e2 = c ∨ e1 = c ∧ e2 = a) ∧
        q ∈ segment ℝ (pts e1) (pts e2) := by
      rcases hzb with hb1 | hb2 | hb3
      · exact ⟨b, c, h.2.2.1, Or.inr (Or.inl ⟨rfl, rfl⟩), hme.1 hb1⟩
      · exact ⟨c, a, h.2.2.2.1, Or.inr (Or.inr ⟨rfl, rfl⟩),
          segment_symm ℝ (pts a) (pts c) ▸ hme.2.1 hb2⟩
      · exact ⟨a, b, h.2.1, Or.inl ⟨rfl, rfl⟩, hme.2.2 hb3⟩
    obtain ⟨e1, e2, he12, hwhich, hqe⟩ := hcase
    have hne : s(e1, e2) ≠ s(u, v) := by
      intro heq
      have hwm : w ∈ s(u, v) := by rcases hw with rfl | rfl <;> simp
      rw [← heq] at hwm
      rcases Sym2.mem_iff.mp hwm with rfl | rfl <;>
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
    refine ⟨e1, e2, he12, hne, q, ⟨hquv, hqe⟩, ?_⟩
    rintro ⟨hquv_end, hqe_end⟩
    have hqw : q ≠ pts w := by
      intro hqeq
      rw [hqeq] at hqe_end
      rcases hqe_end with h' | h'
      · have := hgp.1 h'; subst this
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
      · have := hgp.1 h'; subst this
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
    have hq_other : ∀ w' : Fin i.1, w' ∈ ({u, v} : Set (Fin i.1)) → w' ≠ w → q ≠ pts w' := by
      intro w' hw' hww' hqeq
      have hzne : z ≠ pts w' := fun hzw' => h.2.2.2.2 w' (hzw' ▸ hzi)
      have hseg : segment ℝ (pts u) (pts v) = segment ℝ (pts w') (pts w) := by
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
        · exact (hww' rfl).elim
        · exact segment_symm ℝ _ _
        · rfl
        · exact (hww' rfl).elim
      rw [hseg] at hzs
      obtain ⟨α, β, hα, hβ, hαβ, hzcomb⟩ := hzs
      have hβ0 : β ≠ 0 := by
        rintro rfl
        have hα1 : α = 1 := by linarith
        subst hα1; apply hzne; simpa using hzcomb.symm
      have hcoeff : ((1 - t) * β + t) • (pts w - pts w') = 0 := by
        have hα' : α = 1 - β := by linarith
        have h1 : q - pts w' = ((1 - t) * β + t) • (pts w - pts w') := by
          change (1 - t) • z + t • pts w - pts w' = _
          rw [← hzcomb, hα']
          apply Prod.ext <;> simp <;> ring
        rw [← h1, hqeq, sub_self]
      have hpos : 0 < (1 - t) * β + t := by nlinarith
      have hzero : pts w - pts w' = 0 := (smul_eq_zero.mp hcoeff).resolve_left hpos.ne'
      exact hww'.symm (hgp.1 (sub_eq_zero.mp hzero))
    rcases hquv_end with h' | h'
    · by_cases hwu : u = w
      · exact hqw (hwu ▸ h')
      · exact hq_other u (by simp) hwu h'
    · by_cases hwv : v = w
      · exact hqw (hwv ▸ h')
      · exact hq_other v (by simp) hwv h'
  by_cases hu : u ∈ ({a, b, c} : Set (Fin i.1))
  · by_cases hv : v ∈ ({a, b, c} : Set (Fin i.1))
    · have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h.1.ne').2.mp hzi
      obtain ⟨α, β, hα, hβ, hαβ, hzcomb⟩ := hzs
      have hba := bary_left h.1.ne'
      have hbb := bary_mid h.1.ne'
      have hbc := bary_right h.1.ne'
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact T.ne_of_adj huv rfl
      · rw [← hzcomb, bary3_affine hαβ, hba.2.2, hbb.2.2] at h3; linarith
      · rw [← hzcomb, bary2_affine hαβ, hba.2.1, hbc.2.1] at h2; linarith
      · rw [← hzcomb, bary3_affine hαβ, hbb.2.2, hba.2.2] at h3; linarith
      · exact T.ne_of_adj huv rfl
      · rw [← hzcomb, bary1_affine hαβ, hbb.1, hbc.1] at h1; linarith
      · rw [← hzcomb, bary2_affine hαβ, hbc.2.1, hba.2.1] at h2; linarith
      · rw [← hzcomb, bary1_affine hαβ, hbc.1, hbb.1] at h1; linarith
      · exact T.ne_of_adj huv rfl
    · obtain ⟨e1, e2, he12, hne, q, hq, hqnot⟩ := hexit v (by simp) hv
      have hsub := hnc huv he12 hne.symm
      rw [segment_eq_segment, segment_eq_segment] at hsub
      exact hqnot (hsub hq)
  · obtain ⟨e1, e2, he12, hne, q, hq, hqnot⟩ := hexit u (by simp) hu
    have hsub := hnc huv he12 hne.symm
    rw [segment_eq_segment, segment_eq_segment] at hsub
    exact hqnot (hsub hq)

-- Distinct empty triangles of a crossing-free graph have disjoint interiors.
theorem EmptyTri.interior_disjoint {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hnc : SegmentsMeetAtEndpoints (pointSet i) T)
    {a b c a' b' c' : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T a' b' c')
    (hne : ({a, b, c} : Finset (Fin i.1)) ≠ {a', b', c'}) :
    interior (convexHull ℝ {point (pointSet i) a, point (pointSet i) b, point (pointSet i) c}) ∩
      interior (convexHull ℝ {point (pointSet i) a', point (pointSet i) b',
        point (pointSet i) c'}) = ∅ := by
  set pts := point (pointSet i)
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hz1, hz2⟩
  have hex : ∃ w ∈ ({a', b', c'} : Finset (Fin i.1)), w ∉ ({a, b, c} : Finset (Fin i.1)) := by
    by_contra hall
    push Not at hall
    have hsub : ({a', b', c'} : Finset (Fin i.1)) ⊆ {a, b, c} := hall
    have ⟨hab, hbc, hac⟩ := h1.distinct
    have ⟨hab', hbc', hac'⟩ := h2.distinct
    have hc1 : ({a, b, c} : Finset (Fin i.1)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hbc, hac]
    have hc2 : ({a', b', c'} : Finset (Fin i.1)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab', hbc', hac']
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨w, hw2, hw1⟩ := hex
  have hw1_not : pts w ∉ convexHull ℝ {pts a, pts b, pts c} := by
    have hwa : w ≠ a := fun h => hw1 (by subst h; simp)
    have hwb : w ≠ b := fun h => hw1 (by subst h; simp)
    have hwc : w ≠ c := fun h => hw1 (by subst h; simp)
    exact h1.not_mem_closed_of_ne hgp hwa hwb hwc
  have hw1_int : pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c}) :=
    fun hi => hw1_not (interior_subset hi)
  obtain ⟨t, ht0, ht1, _, hzt, hzb⟩ := segment_exit_from_interior h1.1.ne' hz1 hw1_int
  set q := (1 - t) • z + t • pts w
  have htlt : t < 1 := by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exfalso; apply hw1_not; simpa [q] using hzt
    · exact hlt
  have hq2 : q ∈ interior (convexHull ℝ {pts a', pts b', pts c'}) := by
    have ⟨ha'1, ha'2, ha'3⟩ := (mem_triangle_iff_bary h2.1.ne').2.mp hz2
    have hwm : pts w ∈ convexHull ℝ {pts a', pts b', pts c'} := by
      apply subset_convexHull ℝ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl | rfl <;> simp
    have ⟨hw'1, hw'2, hw'3⟩ := (mem_triangle_iff_bary h2.1.ne').1.mp hwm
    have hsum : (1 - t) + t = 1 := by ring
    rw [(mem_triangle_iff_bary h2.1.ne').2]
    change 0 < bary1 _ _ _ ((1 - t) • z + t • pts w) ∧
      0 < bary2 _ _ _ ((1 - t) • z + t • pts w) ∧
      0 < bary3 _ _ _ ((1 - t) • z + t • pts w)
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hme := mem_edge_of_bary_zero h1.1.ne' hzt
  rcases hzb with hb1 | hb2 | hb3
  · have := h2.no_edge_meets_interior hgp hnc h1.2.2.1
    exact Set.eq_empty_iff_forall_notMem.mp this q ⟨hme.1 hb1, hq2⟩
  · have := h2.no_edge_meets_interior hgp hnc h1.2.2.2.1
    exact Set.eq_empty_iff_forall_notMem.mp this q
      ⟨segment_symm ℝ (pts a) (pts c) ▸ hme.2.1 hb2, hq2⟩
  · have := h2.no_edge_meets_interior hgp hnc h1.2.1
    exact Set.eq_empty_iff_forall_notMem.mp this q ⟨hme.2.2 hb3, hq2⟩

-- Uniqueness of the empty triangle on the left side of a directed edge `a → b`.
theorem EmptyTri.unique_left {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hnc : SegmentsMeetAtEndpoints (pointSet i) T) {a b c₁ c₂ : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c₁)
    (h2 : EmptyTri (point (pointSet i)) T a b c₂) : c₁ = c₂ := by
  set pts := point (pointSet i)
  by_contra hne
  have hsetne : ({a, b, c₁} : Finset (Fin i.1)) ≠ {a, b, c₂} := by
    intro he
    have hc1m : c₁ ∈ ({a, b, c₂} : Finset (Fin i.1)) := he ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc1m
    rcases hc1m with rfl | rfl | h
    · exact h1.distinct.2.2 rfl
    · exact h1.distinct.2.1.symm rfl
    · exact hne h
  let m : ℝ × ℝ := ((1 : ℝ) / 2) • pts a + ((1 : ℝ) / 2) • pts b
  let d : ℝ × ℝ := (-(pts b - pts a).2, (pts b - pts a).1)
  have hdpos : 0 < cross (pts b - pts a) d := by
    have hab : pts a ≠ pts b := fun h => h1.distinct.1 (hgp.1 h)
    have hneq : (pts b - pts a).1 ≠ 0 ∨ (pts b - pts a).2 ≠ 0 := by
      by_contra h0
      push Not at h0
      simp only [Prod.fst_sub, Prod.snd_sub] at h0
      apply hab
      exact Prod.ext (by linarith [h0.1]) (by linarith [h0.2])
    dsimp only [d, cross]
    rcases hneq with h' | h'
    · nlinarith [sq_pos_of_ne_zero h', sq_nonneg (pts b - pts a).2]
    · nlinarith [sq_pos_of_ne_zero h', sq_nonneg (pts b - pts a).1]
  have hlin : ∀ c : Fin i.1, 0 < Orient pts a b c →
      ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
        m + t • d ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
    intro c hc
    have hbm1 : bary1 (pts a) (pts b) (pts c) m = 1 / 2 := by
      have hm : m = ((1 : ℝ) / 2) • pts a + ((1 : ℝ) / 2) • pts b + (0 : ℝ) • pts c := by
        simp [m]
      exact (bary_unique hc.ne' (by norm_num) hm.symm).1.symm
    have hbm2 : bary2 (pts a) (pts b) (pts c) m = 1 / 2 := by
      have hm : m = ((1 : ℝ) / 2) • pts a + ((1 : ℝ) / 2) • pts b + (0 : ℝ) • pts c := by
        simp [m]
      exact (bary_unique hc.ne' (by norm_num) hm.symm).2.1.symm
    let s1 := cross (pts c - pts b) d / Orient pts a b c
    let s2 := cross (pts a - pts c) d / Orient pts a b c
    let ε := 1 / (2 * (|s1| + |s2| + 1))
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun t ht0 htε => (mem_triangle_iff_bary hc.ne').2.mpr ?_⟩
    have hb1 : bary1 (pts a) (pts b) (pts c) (m + t • d) = 1 / 2 + t * s1 := by
      rw [← hbm1]
      dsimp only [bary1, s1, Orient]
      rw [← mul_div_assoc, ← add_div]
      congr 1
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hb2 : bary2 (pts a) (pts b) (pts c) (m + t • d) = 1 / 2 + t * s2 := by
      rw [← hbm2]
      dsimp only [bary2, s2, Orient]
      rw [← mul_div_assoc, ← add_div]
      congr 1
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hb3 : bary3 (pts a) (pts b) (pts c) (m + t • d) =
        t * cross (pts b - pts a) d / Orient pts a b c := by
      dsimp only [bary3, m, Orient]
      congr 1
      simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    have hden : 0 < |s1| + |s2| + 1 := by positivity
    have htbound : t * (|s1| + |s2| + 1) < 1 / 2 := by
      have : t * (2 * (|s1| + |s2| + 1)) < 1 := by
        rwa [lt_div_iff₀ (by linarith)] at htε
      linarith
    have h1' : -|s1| ≤ s1 := neg_abs_le s1
    have h2' : -|s2| ≤ s2 := neg_abs_le s2
    refine ⟨?_, ?_, ?_⟩
    · rw [hb1]; nlinarith [abs_nonneg s1, abs_nonneg s2]
    · rw [hb2]; nlinarith [abs_nonneg s1, abs_nonneg s2]
    · rw [hb3]; exact div_pos (mul_pos ht0 hdpos) hc
  obtain ⟨ε1, hε1, hmem1⟩ := hlin c₁ h1.1
  obtain ⟨ε2, hε2, hmem2⟩ := hlin c₂ h2.1
  let t := min ε1 ε2 / 2
  have ht0 : 0 < t := by positivity
  have ht1 : t < ε1 := by dsimp only [t]; have := min_le_left ε1 ε2; linarith
  have ht2 : t < ε2 := by dsimp only [t]; have := min_le_right ε1 ε2; linarith
  have hdisj := h1.interior_disjoint hgp hnc h2 hsetne
  exact Set.eq_empty_iff_forall_notMem.mp hdisj (m + t • d) ⟨hmem1 t ht0 ht1, hmem2 t ht0 ht2⟩

/-! ### Existence of an empty triangle on a populated side of an edge -/

-- Pick an edge of `T` crossing `a p` with minimum crossing parameter along `a → p`.
private theorem exists_min_crossing_edge {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a p : Fin i.1} (hap : a ≠ p) (hna : ¬ T.Adj a p) :
    ∃ (u v : Fin i.1), T.Adj u v ∧ Crosses (point (pointSet i)) a p u v ∧
      let t := crossParam (point (pointSet i) a) (point (pointSet i) p)
        (point (pointSet i) u) (point (pointSet i) v)
      let q := (1 - t) • point (pointSet i) a + t • point (pointSet i) p
      0 < t ∧ t < 1 ∧ q ∈ openSegment ℝ (point (pointSet i) u) (point (pointSet i) v) ∧
      ∀ (x y : Fin i.1), T.Adj x y →
        segment ℝ (point (pointSet i) x) (point (pointSet i) y) ∩
          openSegment ℝ (point (pointSet i) a) q = ∅ := by
  classical
  set pts := point (pointSet i)
  let S : Finset (Fin i.1 × Fin i.1) :=
    Finset.univ.filter fun e => T.Adj e.1 e.2 ∧ Crosses pts a p e.1 e.2
  have hSne : S.Nonempty := by
    obtain ⟨u, v, huv, hcr⟩ := ((isTriangulation_iff hgp T).mp hT).2 a p hap hna
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hcr⟩⟩
  obtain ⟨⟨u, v⟩, huvS, hmin⟩ :=
    S.exists_min_image (fun e => crossParam (pts a) (pts p) (pts e.1) (pts e.2)) hSne
  obtain ⟨huv, hcr⟩ := (Finset.mem_filter.mp huvS).2
  have hspec := crossParam_spec hcr.1 hcr.2
  set t := crossParam (pts a) (pts p) (pts u) (pts v)
  set s := crossParam (pts u) (pts v) (pts a) (pts p)
  let q := (1 - t) • pts a + t • pts p
  have ht0 : 0 < t := hspec.1
  have ht1 : t < 1 := hspec.2.1
  have hs0 : 0 < s := hspec.2.2.1
  have hs1 : s < 1 := hspec.2.2.2.1
  have hqeq : q = (1 - s) • pts u + s • pts v := hspec.2.2.2.2
  refine ⟨u, v, huv, hcr, ht0, ht1, ⟨1 - s, s, by linarith, hs0, by ring, hqeq.symm⟩, ?_⟩
  intro x y hxy
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hzxy, hzaq⟩
  obtain ⟨α, β, hα, hβ, hαβ, hzq⟩ := hzaq
  have hz_ap : z = (1 - β * t) • pts a + (β * t) • pts p := by
    have hα' : α = 1 - β := by linarith
    rw [← hzq, hα']
    apply Prod.ext <;> simp <;> ring
  have hβt0 : 0 < β * t := mul_pos hβ ht0
  have hβt_lt : β * t < t := by nlinarith
  have hβt1 : β * t < 1 := hβt_lt.trans ht1
  have hzap_seg : z ∈ segment ℝ (pts a) (pts p) :=
    ⟨1 - β * t, β * t, by linarith, hβt0.le, by ring, hz_ap.symm⟩
  have hxy' : x ≠ y := T.ne_of_adj hxy
  have hz_ne_a : z ≠ pts a := by
    intro hza
    have h0 : (β * t) • (pts p - pts a) = 0 := by
      have : z - pts a = (β * t) • (pts p - pts a) := by
        rw [hz_ap]; apply Prod.ext <;> simp <;> ring
      rw [← this, hza, sub_self]
    have hpa : pts p - pts a = 0 := (smul_eq_zero.mp h0).resolve_left hβt0.ne'
    exact hap (hgp.1 (sub_eq_zero.mp hpa)).symm
  have hz_ne_p : z ≠ pts p := by
    intro hzp
    have h0 : (1 - β * t) • (pts a - pts p) = 0 := by
      have : z - pts p = (1 - β * t) • (pts a - pts p) := by
        rw [hz_ap]; apply Prod.ext <;> simp <;> ring
      rw [← this, hzp, sub_self]
    have hap' : pts a - pts p = 0 := (smul_eq_zero.mp h0).resolve_left (by linarith)
    exact hap (hgp.1 (sub_eq_zero.mp hap'))
  have hdisj : x ≠ a ∧ x ≠ p ∧ y ≠ a ∧ y ≠ p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hxa; subst x
      by_cases hyp : y = p
      · subst y; exact hna hxy
      · exact hz_ne_a (segment_inter_shared_endpoint hgp hap hxy' (Ne.symm hyp) ⟨hzap_seg, hzxy⟩)
    · intro hxp; subst x
      by_cases hya : y = a
      · subst y; exact hna hxy.symm
      · rw [segment_symm ℝ (pts a) (pts p)] at hzap_seg
        exact hz_ne_p (segment_inter_shared_endpoint hgp hap.symm hxy' (Ne.symm hya)
          ⟨hzap_seg, hzxy⟩)
    · intro hya; subst y
      by_cases hxp : x = p
      · subst x; exact hna hxy.symm
      · rw [segment_symm ℝ (pts x) (pts a)] at hzxy
        exact hz_ne_a (segment_inter_shared_endpoint hgp hap hxy'.symm (Ne.symm hxp)
          ⟨hzap_seg, hzxy⟩)
    · intro hyp; subst y
      by_cases hxa : x = a
      · subst x; exact hna hxy
      · rw [segment_symm ℝ (pts a) (pts p)] at hzap_seg
        rw [segment_symm ℝ (pts x) (pts p)] at hzxy
        exact hz_ne_p (segment_inter_shared_endpoint hgp hap.symm hxy'.symm (Ne.symm hxa)
          ⟨hzap_seg, hzxy⟩)
  have hcr_xy : Crosses pts a p x y :=
    (segment_inter_nonempty_iff_crosses hgp hdisj.1.symm hdisj.2.2.1.symm
      hdisj.2.1.symm hdisj.2.2.2.symm).mp ⟨z, hzap_seg, hzxy⟩
  obtain ⟨r1, r2, _, _, hr12, hzxy_comb⟩ := hzxy
  have heq_t : β * t = crossParam (pts a) (pts p) (pts x) (pts y) := by
    apply crossParam_unique hcr_xy.1 (s := r2)
    have hr1' : r1 = 1 - r2 := by linarith
    rw [← hz_ap, ← hzxy_comb, hr1']
  have hle_min := hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hcr_xy⟩)
  linarith

-- Universal triangle-shrinking strong induction for finding an adjacent vertex of `a` inside a
-- convex cone `U` based at `pts a`.
open Classical in
private theorem exists_adj_in_cone {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) (a : Fin i.1) (U : Set (ℝ × ℝ))
    (hUconv : Convex ℝ U)
    (hUcone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → point (pointSet i) a + t • (x - point (pointSet i) a) ∈ U)
    (k : ℕ) :
    ∀ (p u v : Fin i.1) (q : ℝ × ℝ),
      T.Adj u v → (p = u ∨ p = v) →
      point (pointSet i) p ∈ U → q ∈ U →
      cross (q - point (pointSet i) a) (point (pointSet i) p - point (pointSet i) a) ≠ 0 →
      q ∈ openSegment ℝ (point (pointSet i) u) (point (pointSet i) v) →
      (∀ x y : Fin i.1, T.Adj x y →
        segment ℝ (point (pointSet i) x) (point (pointSet i) y) ∩
          openSegment ℝ (point (pointSet i) a) q = ∅) →
      (Finset.univ.filter fun w : Fin i.1 =>
        point (pointSet i) w ∈
          interior (convexHull ℝ {point (pointSet i) a, q, point (pointSet i) p})).card = k →
      ∃ c : Fin i.1, T.Adj a c ∧ point (pointSet i) c ∈ U := by
  set pts := point (pointSet i)
  have hnc : SegmentsMeetAtEndpoints (pointSet i) T := hT.prop
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p u v q huv hpuv hpU hqU hcross hquv hnoaq hcard
    by_cases hap_adj : T.Adj a p
    · exact ⟨p, hap_adj, hpU⟩
    · have hap : a ≠ p := by
        rintro rfl; simp [cross] at hcross
      obtain ⟨x, y, hxy, hcr, ht0, ht1, hq'xy, hnoaq'⟩ :=
        exists_min_crossing_edge hgp hT hap hap_adj
      set t' := crossParam (pts a) (pts p) (pts x) (pts y)
      let q' := (1 - t') • pts a + t' • pts p
      have hb2_ne : ∀ w : Fin i.1, bary2 (pts a) q (pts p) (pts w) =
          -Orient pts a p w / cross (q - pts a) (pts p - pts a) := by
        intro w
        dsimp only [bary2, Orient]
        congr 1
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hstr : Straddles (bary2 (pts a) q (pts p) (pts x))
          (bary2 (pts a) q (pts p) (pts y)) := by
        rw [hb2_ne x, hb2_ne y]
        rcases lt_or_gt_of_ne hcross with hneg | hpos
        · rcases hcr.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨div_pos_of_neg_of_neg (by linarith) hneg,
              div_neg_of_pos_of_neg (by linarith) hneg⟩
          · exact Or.inr ⟨div_neg_of_pos_of_neg (by linarith) hneg,
              div_pos_of_neg_of_neg (by linarith) hneg⟩
        · rcases hcr.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inr ⟨div_neg_of_neg_of_pos (by linarith) hpos,
              div_pos (by linarith) hpos⟩
          · exact Or.inl ⟨div_pos (by linarith) hpos,
              div_neg_of_neg_of_pos (by linarith) hpos⟩
      have hex_pos : ∃ w : Fin i.1, (w = x ∨ w = y) ∧ 0 < bary2 (pts a) q (pts p) (pts w) := by
        rcases hstr with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact ⟨x, Or.inl rfl, hx⟩
        · exact ⟨y, Or.inr rfl, hy⟩
      obtain ⟨w, hwxy, hw2⟩ := hex_pos
      have hwin : pts w ∈ interior (convexHull ℝ {pts a, q, pts p}) := by
        by_contra hwout
        have hq'b : bary1 (pts a) q (pts p) q' = 1 - t' ∧ bary2 (pts a) q (pts p) q' = 0 ∧
            bary3 (pts a) q (pts p) q' = t' := by
          have hq'c : (1 - t') • pts a + (0 : ℝ) • q + t' • pts p = q' := by simp [q']
          have := bary_unique hcross (by ring) hq'c
          exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
        obtain ⟨z, hzq'w, hz2, hzedge⟩ := segment_exit_from_ac_edge hcross
          (by linarith : 0 < bary1 (pts a) q (pts p) q') hq'b.2.1
          (by linarith : 0 < bary3 (pts a) q (pts p) q') hw2 hwout
        have hz_xy : z ∈ segment ℝ (pts x) (pts y) := by
          have hconv := convex_segment (𝕜 := ℝ) (pts x) (pts y)
          have hq'seg : q' ∈ segment ℝ (pts x) (pts y) := openSegment_subset_segment ℝ _ _ hq'xy
          have hwseg : pts w ∈ segment ℝ (pts x) (pts y) := by
            rcases hwxy with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          exact hconv.segment_subset hq'seg hwseg hzq'w
        have hne_edges : s(x, y) ≠ s(u, v) := by
          intro he
          have hp_in : p ∈ s(u, v) := by rcases hpuv with rfl | rfl <;> simp
          rw [← he] at hp_in
          rcases Sym2.mem_iff.mp hp_in with rfl | rfl
          · exact hcr.distinct.2.2.2.2.1 rfl
          · exact hcr.distinct.2.2.2.2.2 rfl
        have hq_not_end : q ∉ ({pts u, pts v} : Set (ℝ × ℝ)) := by
          obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
          have huv' : pts u ≠ pts v := fun he => T.ne_of_adj huv (hgp.1 he)
          rintro (hqu | hqv)
          · have h0 : β • (pts v - pts u) = 0 := by
              have : q - pts u = β • (pts v - pts u) := by
                have hα' : α = 1 - β := by linarith
                rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
              rw [← this, hqu, sub_self]
            exact huv'.symm (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hβ.ne'))
          · have h0 : α • (pts u - pts v) = 0 := by
              have : q - pts v = α • (pts u - pts v) := by
                have hβ' : β = 1 - α := by linarith
                rw [← hqc, hβ']; apply Prod.ext <;> simp <;> ring
              rw [← this, hqv, sub_self]
            exact huv' (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hα.ne'))
        rcases hzedge with hzaq | hzqp
        · obtain ⟨α, β, hα, hβ, hαβ, hzc⟩ := hzaq
          rcases eq_or_lt_of_le hα with rfl | hαpos
          · have hβ1 : β = 1 := by linarith
            subst hβ1
            have hzq : z = q := by simpa using hzc.symm
            have hsub := hnc hxy huv hne_edges
            rw [segment_eq_segment, segment_eq_segment] at hsub
            have hzmem := hsub ⟨hz_xy, hzq ▸ openSegment_subset_segment ℝ _ _ hquv⟩
            exact hq_not_end (hzq ▸ hzmem.2)
          · rcases eq_or_lt_of_le hβ with rfl | hβpos
            · have hα1 : α = 1 := by linarith
              subst hα1
              have hza : z = pts a := by simpa using hzc.symm
              rw [hza, (bary_left hcross).2.1] at hz2
              linarith
            · exact Set.eq_empty_iff_forall_notMem.mp (hnoaq x y hxy) z
                ⟨hz_xy, α, β, hαpos, hβpos, hαβ, hzc⟩
        · have hz_uv : z ∈ segment ℝ (pts u) (pts v) := by
            have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
            have hpseg : pts p ∈ segment ℝ (pts u) (pts v) := by
              rcases hpuv with rfl | rfl
              · exact left_mem_segment ℝ _ _
              · exact right_mem_segment ℝ _ _
            exact hconv.segment_subset (openSegment_subset_segment ℝ _ _ hquv) hpseg hzqp
          have hsub := hnc hxy huv hne_edges
          rw [segment_eq_segment, segment_eq_segment] at hsub
          have hzmem := hsub ⟨hz_xy, hz_uv⟩
          -- For any `r ≠ p`, if `q ∈ openSegment(p, r)` and `z ∈ segment(q, p)`, then `z ≠ pts r`.
          have hne_other : ∀ r : Fin i.1, r ≠ p →
              q ∈ openSegment ℝ (pts p) (pts r) → z ≠ pts r := by
            intro r hrp hqpr hzr
            obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hqpr
            obtain ⟨c1, c2, hc1, hc2, hc12, hzc⟩ := hzqp
            have h0 : (c1 * α + c2) • (pts p - pts r) = 0 := by
              have hβ' : β = 1 - α := by linarith
              have hc1' : c1 = 1 - c2 := by linarith
              have : z - pts r = (c1 * α + c2) • (pts p - pts r) := by
                rw [← hzc, ← hqc, hβ', hc1']
                apply Prod.ext <;> simp <;> ring
              rw [← this, hzr, sub_self]
            have hpos : 0 < c1 * α + c2 := by
              rcases eq_or_lt_of_le hc2 with rfl | hc2'
              · have hc11 : c1 = 1 := by linarith
                subst hc11; linarith
              · nlinarith
            exact hrp.symm (hgp.1 (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hpos.ne')))
          have hzp : z = pts p := by
            rcases hpuv with hpu | hpv
            · subst u
              rcases hzmem.2 with hzp' | hzv
              · exact hzp'
              · exact (hne_other v (T.ne_of_adj huv).symm hquv hzv).elim
            · subst v
              rcases hzmem.2 with hzu | hzp'
              · exact (hne_other u (T.ne_of_adj huv)
                  (openSegment_symm ℝ (pts u) (pts p) ▸ hquv) hzu).elim
              · exact hzp'
          rw [hzp] at hzmem
          rcases hzmem.1 with h' | h'
          · exact hcr.distinct.2.2.2.2.1 (hgp.1 h')
          · exact hcr.distinct.2.2.2.2.2 (hgp.1 h')
      have hq'U : q' ∈ U := by
        have hq'eq : q' = pts a + t' • (pts p - pts a) := by
          dsimp only [q']; apply Prod.ext <;> simp <;> ring
        rw [hq'eq]
        exact hUcone (pts p) hpU t' ht0
      have hwU : pts w ∈ U := by
        have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary hcross).2.mp hwin
        have hsum := bary_sum hcross (pts w)
        have hcomb := bary_comb hcross (pts w)
        let s := bary2 (pts a) q (pts p) (pts w) + bary3 (pts a) q (pts p) (pts w)
        have hs : 0 < s := by linarith
        let m := (bary2 (pts a) q (pts p) (pts w) / s) • q +
          (bary3 (pts a) q (pts p) (pts w) / s) • pts p
        have hmU : m ∈ U :=
          hUconv hqU hpU (div_nonneg h2.le hs.le) (div_nonneg h3.le hs.le)
            (by rw [← add_div, div_self hs.ne'])
        have hweq : pts w = pts a + s • (m - pts a) := by
          rw [← hcomb]
          have hb1 : bary1 (pts a) q (pts p) (pts w) = 1 - s := by linarith
          dsimp only [m]
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb1] <;>
            field_simp [hs.ne'] <;> dsimp only [s] <;> ring
        rw [hweq]
        exact hUcone m hmU s hs
      have hcross' : cross (q' - pts a) (pts w - pts a) ≠ 0 := by
        have hce : cross (q' - pts a) (pts w - pts a) = t' * Orient pts a p w := by
          dsimp only [q', Orient, cross]
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hce]
        have hwo : Orient pts a p w ≠ 0 := by
          rcases hwxy with rfl | rfl
          · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
          · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
        exact mul_ne_zero ht0.ne' hwo
      have hsub_tri : convexHull ℝ {pts a, q', pts w} ⊆ convexHull ℝ {pts a, q, pts p} := by
        apply convexHull_min _ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · have hconv := convex_convexHull ℝ ({pts a, q, pts p} : Set (ℝ × ℝ))
          exact hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (by linarith) ht0.le (by ring)
        · exact interior_subset hwin
      have hsub_fin : (Finset.univ.filter fun z : Fin i.1 =>
          pts z ∈ interior (convexHull ℝ {pts a, q', pts w})) ⊂
          (Finset.univ.filter fun z : Fin i.1 =>
            pts z ∈ interior (convexHull ℝ {pts a, q, pts p})) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, interior_mono hsub_tri (Finset.mem_filter.mp hz).2⟩, ?_⟩
        intro heq
        have hw_in' : pts w ∈ interior (convexHull ℝ {pts a, q', pts w}) := by
          have : w ∈ Finset.univ.filter (fun z : Fin i.1 =>
              pts z ∈ interior (convexHull ℝ {pts a, q', pts w})) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin⟩
          exact (Finset.mem_filter.mp this).2
        have h3pos := ((mem_triangle_iff_bary hcross').2.mp hw_in').1
        rw [(bary_right hcross').1] at h3pos
        linarith
      have hlt : (Finset.univ.filter fun z : Fin i.1 =>
          pts z ∈ interior (convexHull ℝ {pts a, q', pts w})).card < k :=
        hcard ▸ Finset.card_lt_card hsub_fin
      exact ih _ hlt w x y q' hxy hwxy hwU hq'U hcross' hq'xy hnoaq' rfl

-- Every edge of a triangulation with a point on its left has a neighbor of `a` on its left.
private theorem exists_left_neighbor {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b p₀ : Fin i.1} (hp₀ : 0 < Orient (point (pointSet i)) a b p₀) :
    ∃ c : Fin i.1, T.Adj a c ∧ 0 < Orient (point (pointSet i)) a b c := by
  set pts := point (pointSet i)
  by_cases hap : T.Adj a p₀
  · exact ⟨p₀, hap, hp₀⟩
  · have hne : a ≠ p₀ := by rintro rfl; simp [Orient, cross] at hp₀
    obtain ⟨u, v, huv, hcr, ht0, ht1, hquv, hnoaq⟩ := exists_min_crossing_edge hgp hT hne hap
    set t := crossParam (pts a) (pts p₀) (pts u) (pts v)
    let q := (1 - t) • pts a + t • pts p₀
    let H : Set (ℝ × ℝ) := {x | 0 < cross (pts b - pts a) (x - pts a)}
    have hHconv : Convex ℝ H := by
      intro x hx y hy r s hr hs hrs
      change 0 < cross (pts b - pts a) (x - pts a) at hx
      change 0 < cross (pts b - pts a) (y - pts a) at hy
      change 0 < cross (pts b - pts a) (r • x + s • y - pts a)
      have haff : cross (pts b - pts a) (r • x + s • y - pts a) =
          r * cross (pts b - pts a) (x - pts a) + s * cross (pts b - pts a) (y - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [haff]
      rcases eq_or_lt_of_le hr with rfl | hr'
      · have hs1 : s = 1 := by linarith
        subst hs1; linarith
      · nlinarith
    have hHcone : ∀ x ∈ H, ∀ r : ℝ, 0 < r → pts a + r • (x - pts a) ∈ H := by
      intro x hx r hr
      change 0 < cross (pts b - pts a) (x - pts a) at hx
      change 0 < cross (pts b - pts a) (pts a + r • (x - pts a) - pts a)
      have hlin : cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) =
          r * cross (pts b - pts a) (x - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hlin]; exact mul_pos hr hx
    have hqH : q ∈ H := by
      have : q = pts a + t • (pts p₀ - pts a) := by
        dsimp only [q]; apply Prod.ext <;> simp <;> ring
      rw [this]; exact hHcone (pts p₀) hp₀ t ht0
    have hex_uv : ∃ p : Fin i.1, (p = u ∨ p = v) ∧ pts p ∈ H := by
      obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
      have haff : cross (pts b - pts a) (q - pts a) =
          α * cross (pts b - pts a) (pts u - pts a) +
            β * cross (pts b - pts a) (pts v - pts a) := by
        have hα' : α = 1 - β := by linarith
        dsimp only [q, pts]
        rw [← hqc, hα']
        simp only [cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      by_contra hnone
      push Not at hnone
      have hu : cross (pts b - pts a) (pts u - pts a) ≤ 0 := not_lt.mp (hnone u (Or.inl rfl))
      have hv : cross (pts b - pts a) (pts v - pts a) ≤ 0 := not_lt.mp (hnone v (Or.inr rfl))
      have hqpos : 0 < cross (pts b - pts a) (q - pts a) := hqH
      nlinarith
    obtain ⟨p, hpuv, hpH⟩ := hex_uv
    have hcross : cross (q - pts a) (pts p - pts a) ≠ 0 := by
      have hce : cross (q - pts a) (pts p - pts a) = t * Orient pts a p₀ p := by
        dsimp only [q, Orient, cross]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hce]
      have ho : Orient pts a p₀ p ≠ 0 := by
        rcases hpuv with rfl | rfl
        · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
        · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
      exact mul_ne_zero ht0.ne' ho
    exact exists_adj_in_cone hgp hT a H hHconv hHcone _ p u v q huv hpuv hpH hqH hcross hquv
      hnoaq rfl

-- Existence of the empty triangle on the left side of any triangulation edge with a point on its
-- left.
theorem exists_emptyTri_left {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b : Fin i.1} (hab : T.Adj a b)
    (hpop : ∃ p : Fin i.1, 0 < Orient (point (pointSet i)) a b p) :
    ∃ c : Fin i.1, EmptyTri (point (pointSet i)) T a b c := by
  classical
  set pts := point (pointSet i)
  have hnc : SegmentsMeetAtEndpoints (pointSet i) T := hT.prop
  obtain ⟨p₀, hp₀⟩ := hpop
  let N : Finset (Fin i.1) := Finset.univ.filter fun c => T.Adj a c ∧ 0 < Orient pts a b c
  have hNne : N.Nonempty := by
    obtain ⟨c, hac, hco⟩ := exists_left_neighbor hgp hT hp₀
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hco⟩⟩
  have hex_min : ∀ (S : Finset (Fin i.1)), S.Nonempty → S ⊆ N →
      ∃ c ∈ S, ∀ w ∈ S, w ≠ c → 0 < Orient pts a c w := by
    intro S
    induction S using Finset.induction with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert x s hx ih =>
      intro _ hsub
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨x, by simp, fun w hw hwx => (hwx (Finset.mem_singleton.mp hw)).elim⟩
      · obtain ⟨m, hm, hmin⟩ := ih hsne (fun y hy => hsub (Finset.mem_insert_of_mem hy))
        have hxN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self x s))).2
        have hmN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hm))).2
        have hxm : x ≠ m := fun h => hx (h ▸ hm)
        have hxa : a ≠ x := T.ne_of_adj hxN.1
        have hma : a ≠ m := T.ne_of_adj hmN.1
        rcases lt_or_gt_of_ne (orient_ne_zero hgp hma hxm.symm hxa) with hlt | hgt
        · have hxm_pos : 0 < Orient pts a x m := by rw [orient_swap_bc]; linarith
          refine ⟨x, Finset.mem_insert_self _ _, fun w hw hwx => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact (hwx rfl).elim
          · by_cases hwm : w = m
            · exact hwm ▸ hxm_pos
            · have hmw_pos := hmin w hws hwm
              have hwN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hws))).2
              have hpl : Orient pts a b m * Orient pts a x w =
                  Orient pts a b x * Orient pts a m w + Orient pts a b w * Orient pts a x m :=
                cross_plucker (pts b - pts a) (pts x - pts a) (pts m - pts a) (pts w - pts a)
              have hbm : 0 < Orient pts a b m := hmN.2
              have hbx : 0 < Orient pts a b x := hxN.2
              have hbw : 0 < Orient pts a b w := hwN.2
              nlinarith
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun w hw hwm => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact hgt
          · exact hmin w hws hwm
  obtain ⟨c, hcN, hcmin⟩ := hex_min N hNne (Finset.Subset.refl N)
  obtain ⟨hac, hco⟩ := (Finset.mem_filter.mp hcN).2
  -- Claim 1: `interior (convexHull ℝ {pts a, pts b, pts c})` contains no vertex.
  have hempty : ∀ w : Fin i.1, pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c}) := by
    intro w hwin
    let W : Set (ℝ × ℝ) :=
      {x | 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a)}
    have hWconv : Convex ℝ W := by
      intro x hx y hy r s hr hs hrs
      change 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a) at hx
      change 0 < cross (pts b - pts a) (y - pts a) ∧ 0 < cross (y - pts a) (pts c - pts a) at hy
      change 0 < cross (pts b - pts a) (r • x + s • y - pts a) ∧
        0 < cross (r • x + s • y - pts a) (pts c - pts a)
      have haff : cross (pts b - pts a) (r • x + s • y - pts a) =
          r * cross (pts b - pts a) (x - pts a) + s * cross (pts b - pts a) (y - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have haff2 : cross (r • x + s • y - pts a) (pts c - pts a) =
          r * cross (x - pts a) (pts c - pts a) + s * cross (y - pts a) (pts c - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      refine ⟨?_, ?_⟩
      · rw [haff]
        rcases eq_or_lt_of_le hr with rfl | hr'
        · have hs1 : s = 1 := by linarith
          subst hs1; linarith [hy.1]
        · nlinarith [hx.1, hy.1]
      · rw [haff2]
        rcases eq_or_lt_of_le hr with rfl | hr'
        · have hs1 : s = 1 := by linarith
          subst hs1; linarith [hy.2]
        · nlinarith [hx.2, hy.2]
    have hWcone : ∀ x ∈ W, ∀ r : ℝ, 0 < r → pts a + r • (x - pts a) ∈ W := by
      intro x hx r hr
      change 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a) at hx
      change 0 < cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) ∧
        0 < cross (pts a + r • (x - pts a) - pts a) (pts c - pts a)
      have h1 : cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) =
          r * cross (pts b - pts a) (x - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have h2 : cross (pts a + r • (x - pts a) - pts a) (pts c - pts a) =
          r * cross (x - pts a) (pts c - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by rw [h1]; exact mul_pos hr hx.1, by rw [h2]; exact mul_pos hr hx.2⟩
    have htri_in_W : ∀ z ∈ interior (convexHull ℝ {pts a, pts b, pts c}), z ∈ W := by
      intro z hz
      have ⟨_, h2, h3⟩ := (mem_triangle_iff_bary hco.ne').2.mp hz
      have h2' : 0 < cross (pts a - pts c) (z - pts c) := by
        dsimp only [bary2] at h2
        exact (div_pos_iff_of_pos_right hco).mp h2
      have h3' : 0 < cross (pts b - pts a) (z - pts a) := by
        dsimp only [bary3] at h3
        exact (div_pos_iff_of_pos_right hco).mp h3
      have h2eq : cross (z - pts a) (pts c - pts a) = cross (pts a - pts c) (z - pts c) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      exact ⟨h3', h2eq ▸ h2'⟩
    have hno_W : ∀ c' : Fin i.1, T.Adj a c' → pts c' ∉ W := by
      intro c' hac' hc'W
      have hc'N : c' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac', hc'W.1⟩
      have hne : c' ≠ c := by
        intro he; subst he
        have : cross (pts c' - pts a) (pts c' - pts a) = 0 := by simp [cross]
        linarith [hc'W.2]
      have hgt := hcmin c' hc'N hne
      have hneg : Orient pts a c c' = -cross (pts c' - pts a) (pts c - pts a) := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [hc'W.2]
    have hna : ¬ T.Adj a w := fun haw => hno_W w haw (htri_in_W (pts w) hwin)
    have haw : a ≠ w := by
      rintro rfl
      have := ((mem_triangle_iff_bary hco.ne').2.mp hwin).2.1
      rw [(bary_left hco.ne').2.1] at this; linarith
    obtain ⟨u, v, huv, hcr, ht0, ht1, hquv, hnoaq⟩ := exists_min_crossing_edge hgp hT haw hna
    set t := crossParam (pts a) (pts w) (pts u) (pts v)
    let q := (1 - t) • pts a + t • pts w
    have hq_in_tri : q ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
      have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary hco.ne').2.mp hwin
      have hsum : (1 - t) + t = 1 := by ring
      rw [(mem_triangle_iff_bary hco.ne').2]
      dsimp only [q]
      rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum,
        (bary_left hco.ne').1, (bary_left hco.ne').2.1, (bary_left hco.ne').2.2]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hqW : q ∈ W := htri_in_W q hq_in_tri
    have hex_uv : ∃ p : Fin i.1, (p = u ∨ p = v) ∧ pts p ∈ W := by
      by_contra hnone
      push Not at hnone
      have huW : pts u ∉ W := hnone u (Or.inl rfl)
      have hvW : pts v ∉ W := hnone v (Or.inr rfl)
      have hqseg : q ∈ segment ℝ (pts u) (pts v) := openSegment_subset_segment ℝ _ _ hquv
      obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
      have hq_b := (mem_triangle_iff_bary hco.ne').2.mp hq_in_tri
      have hb1_uv : 0 < bary1 (pts a) (pts b) (pts c) (pts u) ∨
          0 < bary1 (pts a) (pts b) (pts c) (pts v) := by
        by_contra hle
        push Not at hle
        have hq1 : bary1 (pts a) (pts b) (pts c) q =
            α * bary1 (pts a) (pts b) (pts c) (pts u) +
              β * bary1 (pts a) (pts b) (pts c) (pts v) := by
          dsimp only [q, pts]; rw [← hqc, bary1_affine hαβ]
        nlinarith [hq_b.1]
      have hbad : ∀ x0 : Fin i.1, (x0 = u ∨ x0 = v) →
          0 < bary1 (pts a) (pts b) (pts c) (pts x0) → pts x0 ∉ W → False := by
        intro x0 hx0 hx0b1 hx0W
        have hx0_not_int : pts x0 ∉ interior (convexHull ℝ {pts a, pts b, pts c}) :=
          fun hi => hx0W (htri_in_W _ hi)
        obtain ⟨s, hs0, hs1, _, hzs, hzb⟩ :=
          segment_exit_from_interior hco.ne' hq_in_tri hx0_not_int
        let r := (1 - s) • q + s • pts x0
        have hrb1 : 0 < bary1 (pts a) (pts b) (pts c) r := by
          dsimp only [r]
          rw [bary1_affine (by ring : (1 - s) + s = 1)]
          rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · linarith
          · nlinarith [hq_b.1]
        have hr_uv : r ∈ segment ℝ (pts u) (pts v) := by
          have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
          have hx0seg : pts x0 ∈ segment ℝ (pts u) (pts v) := by
            rcases hx0 with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          exact hconv hqseg hx0seg (by linarith) hs0.le (by ring)
        have hme := mem_edge_of_bary_zero hco.ne' hzs
        have hne_a : r ≠ pts a := fun hra =>
          not_mem_segment_of_ne hgp hcr.distinct.2.2.1 hcr.distinct.2.2.2.1 (hra ▸ hr_uv)
        have hhit_edge : ∀ e1 e2 : Fin i.1, T.Adj e1 e2 →
            (e1 = a ∧ e2 = b ∨ e1 = a ∧ e2 = c) → r ∈ segment ℝ (pts e1) (pts e2) → False := by
          intro e1 e2 he12 hwhich hre
          have hne_ed : s(u, v) ≠ s(e1, e2) := by
            intro heq
            have ha_in : a ∈ s(e1, e2) := by rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            rw [← heq] at ha_in
            rcases Sym2.mem_iff.mp ha_in with rfl | rfl
            · exact hcr.distinct.2.2.1 rfl
            · exact hcr.distinct.2.2.2.1 rfl
          have hsub := hnc huv he12 hne_ed
          rw [segment_eq_segment, segment_eq_segment] at hsub
          have hrmem := hsub ⟨hr_uv, hre⟩
          rcases hrmem.2 with hr1 | hr2
          · exact hne_a (by rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hr1)
          · rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hr2, (bary_mid hco.ne').1] at hrb1; linarith
            · rw [hr2, (bary_right hco.ne').1] at hrb1; linarith
        rcases hzb with hb1 | hb2 | hb3
        · linarith
        · exact hhit_edge a c hac (Or.inr ⟨rfl, rfl⟩) (hme.2.1 hb2)
        · exact hhit_edge a b hab (Or.inl ⟨rfl, rfl⟩) (hme.2.2 hb3)
      rcases hb1_uv with hu1 | hv1
      · exact hbad u (Or.inl rfl) hu1 huW
      · exact hbad v (Or.inr rfl) hv1 hvW
    obtain ⟨p, hpuv, hpW⟩ := hex_uv
    have hcross : cross (q - pts a) (pts p - pts a) ≠ 0 := by
      have hce : cross (q - pts a) (pts p - pts a) = t * Orient pts a w p := by
        dsimp only [q, Orient, cross]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hce]
      have ho : Orient pts a w p ≠ 0 := by
        rcases hpuv with rfl | rfl
        · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
        · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
      exact mul_ne_zero ht0.ne' ho
    obtain ⟨c', hac', hc'W⟩ :=
      exists_adj_in_cone hgp hT a W hWconv hWcone _ p u v q huv hpuv hpW hqW hcross hquv hnoaq rfl
    exact hno_W c' hac' hc'W
  -- Claim 2: `T.Adj b c`.
  have hbc : T.Adj b c := by
    by_contra hnbc
    have hbcne : b ≠ c := by rintro rfl; simp [Orient, cross] at hco
    obtain ⟨u, v, huv, hcr⟩ := ((isTriangulation_iff hgp T).mp hT).2 b c hbcne hnbc
    have hspec := crossParam_spec hcr.1 hcr.2
    set t := crossParam (pts b) (pts c) (pts u) (pts v)
    set s := crossParam (pts u) (pts v) (pts b) (pts c)
    let q := (1 - t) • pts b + t • pts c
    have hq_uv : q ∈ segment ℝ (pts u) (pts v) :=
      ⟨1 - s, s, by linarith [hspec.2.2.2.1], hspec.2.2.1.le, by ring, hspec.2.2.2.2.symm⟩
    have hstr : Straddles (bary1 (pts a) (pts b) (pts c) (pts u))
        (bary1 (pts a) (pts b) (pts c) (pts v)) := by
      have h1 : ∀ x : Fin i.1, bary1 (pts a) (pts b) (pts c) (pts x) =
          Orient pts b c x / Orient pts a b c := fun _ => rfl
      rw [h1 u, h1 v]
      rcases hcr.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨div_pos hu hco, div_neg_of_neg_of_pos hv hco⟩
      · exact Or.inr ⟨div_neg_of_neg_of_pos hu hco, div_pos hv hco⟩
    have hex_w : ∃ w : Fin i.1, (w = u ∨ w = v) ∧ 0 < bary1 (pts a) (pts b) (pts c) (pts w) := by
      rcases hstr with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact ⟨u, Or.inl rfl, hu⟩
      · exact ⟨v, Or.inr rfl, hv⟩
    obtain ⟨w, hwuv, hwb1⟩ := hex_w
    have hwa : w ≠ a := by
      intro hwa_eq
      subst w
      have hex_other : ∃ w' : Fin i.1, T.Adj a w' ∧ q ∈ openSegment ℝ (pts a) (pts w') := by
        rcases hwuv with hau | hav
        · subst u
          exact ⟨v, huv, 1 - s, s, by linarith [hspec.2.2.2.1], hspec.2.2.1, by ring,
            hspec.2.2.2.2.symm⟩
        · subst v
          exact ⟨u, huv.symm, s, 1 - s, hspec.2.2.1, by linarith [hspec.2.2.2.1], by ring,
            by rw [add_comm]; exact hspec.2.2.2.2.symm⟩
      obtain ⟨w', haw', α, β, hα, hβ, hαβ, hqc⟩ := hex_other
      have hob : β * Orient pts a b w' = t * Orient pts a b c := by
        have h1 : q - pts a = β • (pts w' - pts a) := by
          have hα' : α = 1 - β := by linarith
          rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
        have h2 : q - pts a = (1 - t) • (pts b - pts a) + t • (pts c - pts a) := by
          dsimp only [q]; apply Prod.ext <;> simp <;> ring
        have h3 := congrArg (cross (pts b - pts a)) (h1.symm.trans h2)
        simp only [Orient, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h3 ⊢
        linarith
      have hoc : β * Orient pts a c w' = -(1 - t) * Orient pts a b c := by
        have h1 : q - pts a = β • (pts w' - pts a) := by
          have hα' : α = 1 - β := by linarith
          rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
        have h2 : q - pts a = (1 - t) • (pts b - pts a) + t • (pts c - pts a) := by
          dsimp only [q]; apply Prod.ext <;> simp <;> ring
        have h3 := congrArg (cross (pts c - pts a)) (h1.symm.trans h2)
        simp only [Orient, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h3 ⊢
        linarith
      have hbw'_pos : 0 < Orient pts a b w' := by nlinarith [hspec.1, hco]
      have hcw'_neg : Orient pts a c w' < 0 := by nlinarith [hspec.2.1, hco]
      have hw'N : w' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw', hbw'_pos⟩
      have hw'ne : w' ≠ c := by rintro rfl; simp [Orient, cross] at hcw'_neg
      linarith [hcmin w' hw'N hw'ne]
    have hbac : cross (pts a - pts b) (pts c - pts b) ≠ 0 := by
      have : cross (pts a - pts b) (pts c - pts b) = -Orient pts a b c := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; linarith
    have hset_bac : ({pts b, pts a, pts c} : Set (ℝ × ℝ)) = {pts a, pts b, pts c} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hqb_bac : bary1 (pts b) (pts a) (pts c) q = 1 - t ∧
        bary2 (pts b) (pts a) (pts c) q = 0 ∧ bary3 (pts b) (pts a) (pts c) q = t := by
      have hqc : (1 - t) • pts b + (0 : ℝ) • pts a + t • pts c = q := by simp [q]
      have := bary_unique hbac (by ring) hqc
      exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
    have hwb2_bac : bary2 (pts b) (pts a) (pts c) (pts w) =
        bary1 (pts a) (pts b) (pts c) (pts w) := by
      dsimp only [bary2, bary1]
      have hnum : cross (pts b - pts c) (pts w - pts c) =
          -cross (pts c - pts b) (pts w - pts b) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hden : cross (pts a - pts b) (pts c - pts b) =
          -cross (pts b - pts a) (pts c - pts a) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hnum, hden, neg_div_neg_eq]
    obtain ⟨z, hzqw, hz2, hzedge⟩ := segment_exit_from_ac_edge hbac
      (by linarith [hspec.2.1] : 0 < bary1 (pts b) (pts a) (pts c) q)
      hqb_bac.2.1
      (by linarith [hspec.1] : 0 < bary3 (pts b) (pts a) (pts c) q)
      (hwb2_bac ▸ hwb1)
      (hset_bac ▸ hempty w)
    have hz_uv : z ∈ segment ℝ (pts u) (pts v) := by
      have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
      have hwseg : pts w ∈ segment ℝ (pts u) (pts v) := by
        rcases hwuv with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact hconv.segment_subset hq_uv hwseg hzqw
    have hne_a : z ≠ pts a := by
      intro hza
      have ha_uv : a = u ∨ a = v := by
        by_contra hnot
        push Not at hnot
        exact not_mem_segment_of_ne hgp hnot.1 hnot.2 (hza ▸ hz_uv)
      have ha1 : bary1 (pts a) (pts b) (pts c) (pts a) = 1 := (bary_left hco.ne').1
      rcases ha_uv with hau | hav
      · subst u
        rcases hwuv with h | h
        · exact hwa h
        · subst w
          rcases hstr with ⟨_, hvneg⟩ | ⟨huneg, _⟩
          · linarith
          · linarith
      · subst v
        rcases hwuv with h | h
        · subst w
          rcases hstr with ⟨_, hvneg⟩ | ⟨huneg, _⟩
          · linarith
          · linarith
        · exact hwa h
    have hhit : ∀ e1 e2 : Fin i.1, T.Adj e1 e2 →
        (e1 = b ∧ e2 = a ∨ e1 = a ∧ e2 = c) → z ∈ segment ℝ (pts e1) (pts e2) → False := by
      intro e1 e2 he12 hwhich hze
      have hne_ed : s(u, v) ≠ s(e1, e2) := by
        intro heq
        rcases hwhich with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · subst e1; subst e2
          have hb_in : b ∈ s(u, v) := heq ▸ by simp
          rcases Sym2.mem_iff.mp hb_in with rfl | rfl
          · exact hcr.distinct.2.2.1 rfl
          · exact hcr.distinct.2.2.2.1 rfl
        · subst e1; subst e2
          have hc_in : c ∈ s(u, v) := heq ▸ by simp
          rcases Sym2.mem_iff.mp hc_in with rfl | rfl
          · exact hcr.distinct.2.2.2.2.1 rfl
          · exact hcr.distinct.2.2.2.2.2 rfl
      have hsub := hnc huv he12 hne_ed
      rw [segment_eq_segment, segment_eq_segment] at hsub
      have hzmem := hsub ⟨hz_uv, hze⟩
      rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzmem.2 with hz1' | hz2'
        · rw [hz1', (bary_left hbac).2.1] at hz2; linarith
        · exact hne_a hz2'
      · rcases hzmem.2 with hz1' | hz2'
        · exact hne_a hz1'
        · rw [hz2', (bary_right hbac).2.1] at hz2; linarith
    rcases hzedge with hzba | hzac
    · exact hhit b a hab.symm (Or.inl ⟨rfl, rfl⟩) hzba
    · exact hhit a c hac (Or.inr ⟨rfl, rfl⟩) hzac
  exact ⟨c, hco, hab, hbc, hac.symm, hempty⟩

-- Existence and uniqueness of the empty triangle on a populated side of a triangulation edge.
theorem exists_unique_emptyTri_left {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b : Fin i.1} (hab : T.Adj a b)
    (hpop : ∃ p : Fin i.1, 0 < Orient (point (pointSet i)) a b p) :
    ∃! c : Fin i.1, EmptyTri (point (pointSet i)) T a b c := by
  obtain ⟨c, hc⟩ := exists_emptyTri_left hgp hT hab hpop
  exact ⟨c, hc, fun c' hc' => hc'.unique_left hgp hT.prop hc⟩

-- For `n ≥ 3`, every edge of a triangulation belongs to at least one empty triangle.
theorem exists_emptyTri_of_adj {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) (hn : 3 ≤ i.1) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b : Fin i.1} (hab : T.Adj a b) :
    (∃ c : Fin i.1, EmptyTri (point (pointSet i)) T a b c) ∨
      (∃ c : Fin i.1, EmptyTri (point (pointSet i)) T b a c) := by
  have hex : ∃ p : Fin i.1, p ≠ a ∧ p ≠ b := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin i.1)) ⊆ {a, b} := by
      intro p _
      by_cases hpa : p = a
      · simp [hpa]
      · simp [hall p hpa]
    have hcard := Finset.card_le_card hsub
    have hle : ({a, b} : Finset (Fin i.1)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨p, hpa, hpb⟩ := hex
  rcases lt_or_gt_of_ne (orient_ne_zero hgp (T.ne_of_adj hab) hpb.symm hpa.symm) with hlt | hgt
  · refine Or.inr (exists_emptyTri_left hgp hT hab.symm ⟨p, ?_⟩)
    rw [orient_swap_ab]; linarith
  · exact Or.inl (exists_emptyTri_left hgp hT hab ⟨p, hgt⟩)

/-! ### Strictly convex quadrilateral flips -/

-- Graph obtained by removing edge `s(a, b)` and inserting edge `s(c, d)`.
def flipEdge {n : ℕ} (T : SimpleGraph (Fin n)) (a b c d : Fin n) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((T.Adj x y ∧ s(x, y) ≠ s(a, b)) ∨ s(x, y) = s(c, d))
  symm := ⟨by
    rintro x y ⟨hne, ⟨hxy, hne'⟩ | heq⟩
    · exact ⟨hne.symm, Or.inl ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩⟩
    · exact ⟨hne.symm, Or.inr (by rwa [Sym2.eq_swap])⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem flipEdge_edgeSet {n : ℕ} (T : SimpleGraph (Fin n)) {a b c d : Fin n} (hcd : c ≠ d) :
    (flipEdge T a b c d).edgeSet = insert s(c, d) (T.edgeSet \ {s(a, b)}) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeSet, flipEdge, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨hxy, hne⟩ | heq⟩
      · exact Or.inr ⟨hxy, hne⟩
      · exact Or.inl heq
    · rintro (heq | ⟨hxy, hne⟩)
      · have hxy : x ≠ y := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcd
          · exact hcd.symm
        exact ⟨hxy, Or.inr heq⟩
      · exact ⟨T.ne_of_adj hxy, Or.inl ⟨hxy, hne⟩⟩

-- Orientation of the flipped triangles in a strictly convex quadrilateral `(a, d, b, c)`.
theorem quad_orient_flipped {n : ℕ} {pts : Fin n → ℝ × ℝ} {a b c d : Fin n}
    (habc : 0 < Orient pts a b c) (hbad : 0 < Orient pts b a d) (hcr : Crosses pts a b c d) :
    0 < Orient pts c d b ∧ 0 < Orient pts d c a := by
  have hspec := crossParam_spec hcr.1 hcr.2
  set t := crossParam (pts a) (pts b) (pts c) (pts d)
  set s := crossParam (pts c) (pts d) (pts a) (pts b)
  have hcomb : (1 - t) • pts a + t • pts b = (1 - s) • pts c + s • pts d := hspec.2.2.2.2
  have h1 : (1 - t) * Orient pts c d a + t * Orient pts c d b = 0 := by
    have hfx : (1 - t) * (pts a).1 + t * (pts b).1 = (1 - s) * (pts c).1 + s * (pts d).1 := by
      simpa using congrArg Prod.fst hcomb
    have hfy : (1 - t) * (pts a).2 + t * (pts b).2 = (1 - s) * (pts c).2 + s * (pts d).2 := by
      simpa using congrArg Prod.snd hcomb
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]
    linear_combination -((pts d).2 - (pts c).2) * hfx + ((pts d).1 - (pts c).1) * hfy
  have hdiff : Orient pts c d b - Orient pts c d a = Orient pts a b c + Orient pts b a d := by
    simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
  have hpos_b : 0 < Orient pts c d b := by nlinarith [hspec.1, hspec.2.1]
  have hneg_a : Orient pts c d a < 0 := by nlinarith [hspec.1, hspec.2.1]
  exact ⟨hpos_b, by rw [orient_swap_ab]; linarith⟩

-- The union of the two triangles of a strictly convex quadrilateral is invariant under flipping.
theorem quad_union_eq {n : ℕ} {pts : Fin n → ℝ × ℝ} {a b c d : Fin n}
    (habc : 0 < Orient pts a b c) (hbad : 0 < Orient pts b a d) (hcr : Crosses pts a b c d) :
    convexHull ℝ {pts a, pts b, pts c} ∪ convexHull ℝ {pts b, pts a, pts d} =
      convexHull ℝ {pts c, pts d, pts b} ∪ convexHull ℝ {pts d, pts c, pts a} := by
  have ⟨hcdb, hdca⟩ := quad_orient_flipped habc hbad hcr
  have hsub : ∀ {p q r s : Fin n},
      0 < Orient pts p q r → 0 < Orient pts q p s →
      0 < Orient pts r s q → 0 < Orient pts s r p →
      convexHull ℝ {pts p, pts q, pts r} ⊆
        convexHull ℝ {pts r, pts s, pts q} ∪ convexHull ℝ {pts s, pts r, pts p} := by
    intro p q r s hpqr hqps hrsq hsrp x hx
    have ⟨_, h2, h3⟩ := (triangle_mem_iff_edge_signs (pts p) (pts q) (pts r) x hpqr).1.mp hx
    have hq_side : 0 ≤ cross (pts q - pts s) (x - pts s) := by
      have ⟨hb1, _, hb3⟩ := (mem_triangle_iff_bary hpqr.ne').1.mp hx
      have hsum := bary_sum hpqr.ne' x
      have hcomb := bary_comb hpqr.ne' x
      have heq : cross (pts q - pts s) (x - pts s) =
          bary1 (pts p) (pts q) (pts r) x * Orient pts q p s +
            bary3 (pts p) (pts q) (pts r) x * Orient pts r s q := by
        conv_lhs => rw [← hcomb]
        have hb2' : bary2 (pts p) (pts q) (pts r) x =
            1 - bary1 (pts p) (pts q) (pts r) x - bary3 (pts p) (pts q) (pts r) x := by linarith
        simp only [hb2', Orient, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [heq]; nlinarith
    have hp_side : 0 ≤ cross (pts s - pts p) (x - pts p) := by
      have ⟨_, hb2, hb3⟩ := (mem_triangle_iff_bary hpqr.ne').1.mp hx
      have hsum := bary_sum hpqr.ne' x
      have hcomb := bary_comb hpqr.ne' x
      have heq : cross (pts s - pts p) (x - pts p) =
          bary2 (pts p) (pts q) (pts r) x * Orient pts q p s +
            bary3 (pts p) (pts q) (pts r) x * Orient pts s r p := by
        conv_lhs => rw [← hcomb]
        have hb1' : bary1 (pts p) (pts q) (pts r) x =
            1 - bary2 (pts p) (pts q) (pts r) x - bary3 (pts p) (pts q) (pts r) x := by linarith
        simp only [hb1', Orient, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [heq]; nlinarith
    by_cases hcd : 0 ≤ cross (pts s - pts r) (x - pts r)
    · exact Or.inl ((triangle_mem_iff_edge_signs (pts r) (pts s) (pts q) x hrsq).1.mpr
        ⟨hcd, hq_side, h2⟩)
    · push Not at hcd
      refine Or.inr ((triangle_mem_iff_edge_signs (pts s) (pts r) (pts p) x hsrp).1.mpr
        ⟨?_, h3, hp_side⟩)
      have : cross (pts r - pts s) (x - pts s) = -cross (pts s - pts r) (x - pts r) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      linarith
  apply Set.Subset.antisymm
  · refine Set.union_subset (hsub habc hbad hcdb hdca) ?_
    rw [Set.union_comm]
    exact hsub hbad habc hdca hcdb
  · refine Set.union_subset ?_ ?_
    · rw [Set.union_comm]
      exact hsub hcdb hdca hbad habc
    · exact hsub hdca hcdb habc hbad

-- Flipping the shared diagonal of a strictly convex empty quadrilateral preserves
-- `IsTriangulation`.
theorem flip_isTriangulation {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b c d : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T b a d)
    (hcr : Crosses (point (pointSet i)) a b c d) :
    IsTriangulation i (flipEdge T a b c d) := by
  set pts := point (pointSet i)
  set T' := flipEdge T a b c d
  have hnc := (segmentsMeetAtEndpoints_iff_not_crosses hgp T).mp hT.prop
  have ⟨hab, hcd, hac, had, hbc, hbd⟩ := hcr.distinct
  have hspec := crossParam_spec hcr.1 hcr.2
  set t := crossParam (pts a) (pts b) (pts c) (pts d)
  set s := crossParam (pts c) (pts d) (pts a) (pts b)
  let q := (1 - t) • pts a + t • pts b
  have hqeq : q = (1 - s) • pts c + s • pts d := hspec.2.2.2.2
  have hnc' : ∀ u v x y, T'.Adj u v → T'.Adj x y → ¬ Crosses pts u v x y := by
    have hcd_nc : ∀ x y, T.Adj x y → s(x, y) ≠ s(a, b) → ¬ Crosses pts c d x y := by
      intro x y hxy hne hcr_cd
      have hspec2 := crossParam_spec hcr_cd.1 hcr_cd.2
      set s' := crossParam (pts c) (pts d) (pts x) (pts y)
      let r := (1 - s') • pts c + s' • pts d
      have hr_xy : r ∈ segment ℝ (pts x) (pts y) :=
        ⟨1 - crossParam (pts x) (pts y) (pts c) (pts d),
          crossParam (pts x) (pts y) (pts c) (pts d),
          by linarith [hspec2.2.2.2.1], hspec2.2.2.1.le, by ring, hspec2.2.2.2.2.symm⟩
      rcases lt_trichotomy s' s with hlt | heq | hgt
      · have hr_in : r ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
          have hs'0 := hspec2.1
          have hs0 := hspec.2.2.1
          have ht0 := hspec.1
          have ht1 := hspec.2.1
          have hr_comb : r = (s' / s * (1 - t)) • pts a + (s' / s * t) • pts b +
              (1 - s' / s) • pts c := by
            have hq' : pts d = (1 / s) • q - ((1 - s) / s) • pts c := by
              rw [hqeq]; apply Prod.ext <;> simp <;> field_simp [hs0.ne'] <;> ring
            dsimp only [r]
            rw [hq']
            dsimp only [q]
            apply Prod.ext <;> simp <;> field_simp [hs0.ne'] <;> ring
          have ⟨hb1, hb2, hb3⟩ := bary_unique h1.1.ne' (by ring) hr_comb.symm
          rw [(mem_triangle_iff_bary h1.1.ne').2, ← hb1, ← hb2, ← hb3]
          have hrat0 : 0 < s' / s := div_pos hs'0 hs0
          have hrat1 : s' / s < 1 := (div_lt_one hs0).mpr hlt
          exact ⟨by nlinarith, by nlinarith, by linarith⟩
        exact Set.eq_empty_iff_forall_notMem.mp (h1.no_edge_meets_interior hgp hT.prop hxy)
          r ⟨hr_xy, hr_in⟩
      · have hrq : r = q := by dsimp only [r]; rw [heq, hqeq]
        have hq_ab : q ∈ segment ℝ (pts a) (pts b) :=
          ⟨1 - t, t, by linarith [hspec.2.1], hspec.1.le, by ring, rfl⟩
        have hsub := hT.prop hxy h1.2.1 hne
        rw [segment_eq_segment, segment_eq_segment] at hsub
        have hqend := (hsub ⟨hrq ▸ hr_xy, hq_ab⟩).2
        rcases hqend with hqa | hqb
        · have h0 : t • (pts b - pts a) = 0 := by
            have : q - pts a = t • (pts b - pts a) := by
              dsimp only [q]; apply Prod.ext <;> simp <;> ring
            rw [← this, hqa, sub_self]
          exact hab (hgp.1 (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hspec.1.ne'))).symm
        · have h0 : (1 - t) • (pts a - pts b) = 0 := by
            have : q - pts b = (1 - t) • (pts a - pts b) := by
              dsimp only [q]; apply Prod.ext <;> simp <;> ring
            rw [← this, hqb, sub_self]
          exact hab (hgp.1 (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left
            (by linarith [hspec.2.1]))))
      · have hr_in : r ∈ interior (convexHull ℝ {pts b, pts a, pts d}) := by
          have hs'1 := hspec2.2.1
          have hs1 := hspec.2.2.2.1
          have ht0 := hspec.1
          have ht1 := hspec.2.1
          have h1s : 0 < 1 - s := by linarith
          have hr_comb : r = ((1 - s') / (1 - s) * t) • pts b +
              ((1 - s') / (1 - s) * (1 - t)) • pts a +
              (1 - (1 - s') / (1 - s)) • pts d := by
            have hq' : pts c = (1 / (1 - s)) • q - (s / (1 - s)) • pts d := by
              rw [hqeq]; apply Prod.ext <;> simp <;> field_simp [h1s.ne'] <;> ring
            dsimp only [r]
            rw [hq']
            dsimp only [q]
            apply Prod.ext <;> simp <;> field_simp [h1s.ne'] <;> ring
          have ⟨hb1, hb2, hb3⟩ := bary_unique h2.1.ne' (by ring) hr_comb.symm
          rw [(mem_triangle_iff_bary h2.1.ne').2, ← hb1, ← hb2, ← hb3]
          have hrat0 : 0 < (1 - s') / (1 - s) := div_pos (by linarith) h1s
          have hrat1 : (1 - s') / (1 - s) < 1 := (div_lt_one h1s).mpr (by linarith)
          exact ⟨by nlinarith, by nlinarith, by linarith⟩
        exact Set.eq_empty_iff_forall_notMem.mp (h2.no_edge_meets_interior hgp hT.prop hxy)
          r ⟨hr_xy, hr_in⟩
    intro u v x y huv hxy hcr_uv
    rcases huv.2 with ⟨huvT, huvne⟩ | huveq
    · rcases hxy.2 with ⟨hxyT, hxyne⟩ | hxyeq
      · exact hnc u v x y huvT hxyT hcr_uv
      · rcases Sym2.eq_iff.mp hxyeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcd_nc u v huvT huvne hcr_uv.symm
        · exact hcd_nc u v huvT huvne hcr_uv.symm.swap_left
    · rcases hxy.2 with ⟨hxyT, hxyne⟩ | hxyeq
      · rcases Sym2.eq_iff.mp huveq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcd_nc x y hxyT hxyne hcr_uv
        · exact hcd_nc x y hxyT hxyne hcr_uv.swap_left
      · rcases Sym2.eq_iff.mp huveq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp hxyeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr_uv.distinct.2.2.1 rfl
        · exact hcr_uv.distinct.2.2.2.1 rfl
        · exact hcr_uv.distinct.2.2.2.1 rfl
        · exact hcr_uv.distinct.2.2.1 rfl
  rw [isTriangulation_iff hgp]
  refine ⟨hnc', fun u v huv hna' => ?_⟩
  by_cases huv_ab : s(u, v) = s(a, b)
  · refine ⟨c, d, ⟨hcd, Or.inr rfl⟩, ?_⟩
    rcases Sym2.eq_iff.mp huv_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcr
    · exact hcr.swap_left
  · have huv_cd : s(u, v) ≠ s(c, d) := fun he => hna' ⟨huv, Or.inr he⟩
    have hnaT : ¬ T.Adj u v := fun h => hna' ⟨huv, Or.inl ⟨h, huv_ab⟩⟩
    obtain ⟨x, y, hxyT, hcr_uv⟩ := ((isTriangulation_iff hgp T).mp hT).2 u v huv hnaT
    by_cases hxy_ab : s(x, y) = s(a, b)
    · have hcr_ab : Crosses pts u v a b := by
        rcases Sym2.eq_iff.mp hxy_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcr_uv
        · exact hcr_uv.swap_right
      have hspec2 := crossParam_spec hcr_ab.1 hcr_ab.2
      set t2 := crossParam (pts a) (pts b) (pts u) (pts v)
      set s2 := crossParam (pts u) (pts v) (pts a) (pts b)
      let w := (1 - t2) • pts a + t2 • pts b
      have hw_uv : w ∈ segment ℝ (pts u) (pts v) :=
        ⟨1 - s2, s2, by linarith [hspec2.2.1], hspec2.1.le, by ring, hspec2.2.2.2.2⟩
      have hside : (0 < Orient pts a b u ∧ 0 < Orient pts b a v) ∨
          (0 < Orient pts a b v ∧ 0 < Orient pts b a u) := by
        rcases hcr_ab.1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact Or.inl ⟨hu, by rw [orient_swap_ab]; linarith⟩
        · exact Or.inr ⟨hv, by rw [orient_swap_ab]; linarith⟩
      have hexit_side : ∀ {p q r z0 : Fin i.1},
          EmptyTri pts T p q r → s(p, q) = s(a, b) →
          (z0 = u ∨ z0 = v) → 0 < Orient pts p q z0 → z0 ≠ r →
          ∃ e1 e2 : Fin i.1, T'.Adj e1 e2 ∧ Crosses pts u v e1 e2 := by
        intro p q r z0 htri hpq hz0 hz0o hz0r
        have hcr_pq : Crosses pts u v p q := by
          rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hcr_ab
          · exact hcr_ab.swap_right
        have hdisj := hcr_pq.distinct
        have hw_pq : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ w = (1 - α) • pts p + α • pts q := by
          rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨t2, hspec2.2.2.1, hspec2.2.2.2.1, rfl⟩
          · refine ⟨1 - t2, by linarith [hspec2.2.2.2.1], by linarith [hspec2.2.2.1], ?_⟩
            dsimp only [w]; rw [sub_sub_cancel, add_comm]
        obtain ⟨α, hα0, hα1, hwα⟩ := hw_pq
        have hprq : cross (pts r - pts p) (pts q - pts p) ≠ 0 := by
          have : cross (pts r - pts p) (pts q - pts p) = -Orient pts p q r := by
            simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
          rw [this]; linarith [htri.1]
        have hset_prq : ({pts p, pts r, pts q} : Set (ℝ × ℝ)) = {pts p, pts q, pts r} := by
          ext z; simp [or_comm]
        have hwb : bary1 (pts p) (pts r) (pts q) w = 1 - α ∧
            bary2 (pts p) (pts r) (pts q) w = 0 ∧ bary3 (pts p) (pts r) (pts q) w = α := by
          have hwc : (1 - α) • pts p + (0 : ℝ) • pts r + α • pts q = w := by simp [hwα]
          have := bary_unique hprq (by ring) hwc
          exact ⟨this.1.symm, this.2.1.symm, this.2.2.symm⟩
        have hz0b2 : 0 < bary2 (pts p) (pts r) (pts q) (pts z0) := by
          dsimp only [bary2]
          have hnum : cross (pts p - pts q) (pts z0 - pts q) = -Orient pts p q z0 := by
            simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
          have hden : cross (pts r - pts p) (pts q - pts p) = -Orient pts p q r := by
            simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
          rw [hnum, hden, neg_div_neg_eq]
          exact div_pos hz0o htri.1
        obtain ⟨z, hzwz0, _, hzedge⟩ := segment_exit_from_ac_edge hprq
          (by linarith : 0 < bary1 (pts p) (pts r) (pts q) w) hwb.2.1
          (by linarith : 0 < bary3 (pts p) (pts r) (pts q) w) hz0b2
          (hset_prq ▸ htri.2.2.2.2 z0)
        have hz_uv : z ∈ segment ℝ (pts u) (pts v) := by
          have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
          have hz0seg : pts z0 ∈ segment ℝ (pts u) (pts v) := by
            rcases hz0 with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          exact hconv.segment_subset hw_uv hz0seg hzwz0
        have hr_not_uv : r ≠ u ∧ r ≠ v := by
          have hother_neg : ∀ z1 : Fin i.1, (z1 = u ∨ z1 = v) → z1 ≠ z0 →
              Orient pts p q z1 < 0 := by
            intro z1 hz1 hne1
            rcases hz0 with rfl | rfl <;> rcases hz1 with rfl | rfl
            · exact (hne1 rfl).elim
            · rcases hcr_pq.1 with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith
            · rcases hcr_pq.1 with ⟨h', _⟩ | ⟨_, h'⟩ <;> linarith
            · exact (hne1 rfl).elim
          refine ⟨?_, ?_⟩
          · intro hru; subst r
            by_cases hzu : z0 = u
            · exact hz0r hzu
            · linarith [htri.1, hother_neg u (Or.inl rfl) (Ne.symm hzu)]
          · intro hrv; subst r
            by_cases hzv : z0 = v
            · exact hz0r hzv
            · linarith [htri.1, hother_neg v (Or.inr rfl) (Ne.symm hzv)]
        have hpr_ne : s(p, r) ≠ s(a, b) := by
          intro he
          rw [← hpq] at he
          rcases Sym2.eq_iff.mp he with ⟨_, hqr⟩ | ⟨hpq', _⟩
          · exact htri.distinct.2.1 hqr.symm
          · exact htri.distinct.1 hpq'
        have hqr_ne : s(r, q) ≠ s(a, b) := by
          intro he
          rw [← hpq] at he
          rcases Sym2.eq_iff.mp he with ⟨hrp, _⟩ | ⟨_, hqp⟩
          · exact htri.distinct.2.2 hrp.symm
          · exact htri.distinct.1 hqp.symm
        rcases hzedge with hzpr | hzrq
        · refine ⟨p, r, ⟨htri.distinct.2.2, Or.inl ⟨htri.2.2.2.1.symm, hpr_ne⟩⟩, ?_⟩
          exact (segment_inter_nonempty_iff_crosses hgp
            hdisj.2.2.1 hr_not_uv.1.symm hdisj.2.2.2.2.1 hr_not_uv.2.symm).mp ⟨z, hz_uv, hzpr⟩
        · refine ⟨r, q, ⟨htri.distinct.2.1.symm, Or.inl ⟨htri.2.2.1.symm, hqr_ne⟩⟩, ?_⟩
          exact (segment_inter_nonempty_iff_crosses hgp
            hr_not_uv.1.symm hdisj.2.2.2.1 hr_not_uv.2.symm hdisj.2.2.2.2.2).mp ⟨z, hz_uv, hzrq⟩
      rcases hside with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · by_cases huc : u = c
        · have hvd : v ≠ d := fun hvd => huv_cd (by subst huc hvd; rfl)
          exact hexit_side h2 Sym2.eq_swap (Or.inr rfl) hv hvd
        · exact hexit_side h1 rfl (Or.inl rfl) hu huc
      · by_cases hvc : v = c
        · have hud : u ≠ d := fun hud => huv_cd (by subst hvc hud; exact Sym2.eq_swap)
          exact hexit_side h2 Sym2.eq_swap (Or.inl rfl) hu hud
        · exact hexit_side h1 rfl (Or.inr rfl) hv hvc
    · exact ⟨x, y, ⟨T.ne_of_adj hxyT, Or.inl ⟨hxyT, hxy_ab⟩⟩, hcr_uv⟩

-- Flipping a strictly convex empty quadrilateral gives an edge in `flipGraph i`.
theorem flip_adj_flipGraph {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b c d : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T b a d)
    (hcr : Crosses (point (pointSet i)) a b c d) :
    (flipGraph i).Adj T (flipEdge T a b c d) := by
  have hT' := flip_isTriangulation hgp hT h1 h2 hcr
  have ⟨_, hcd, hac, _, hbc, _⟩ := hcr.distinct
  have hne_edges : s(c, d) ≠ s(a, b) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hca, _⟩ | ⟨hcb, _⟩
    · exact hac hca.symm
    · exact hbc hcb.symm
  have hflip : IsFlip T (flipEdge T a b c d) :=
    ⟨s(a, b), h1.2.1, s(c, d), hne_edges, flipEdge_edgeSet T hcd⟩
  have hneT : T ≠ flipEdge T a b c d := by
    intro he
    have hab' : (flipEdge T a b c d).Adj a b := he ▸ h1.2.1
    rcases hab'.2 with ⟨_, hne⟩ | heq
    · exact hne rfl
    · exact hne_edges heq.symm
  exact ⟨hneT, Or.inl ⟨hT, hT', hflip⟩⟩

-- The two new empty triangles created by flipping `ab` to `cd`.
theorem flip_emptyTri_new {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    {a b c d : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T b a d)
    (hcr : Crosses (point (pointSet i)) a b c d) :
    EmptyTri (point (pointSet i)) (flipEdge T a b c d) c d b ∧
      EmptyTri (point (pointSet i)) (flipEdge T a b c d) d c a := by
  set pts := point (pointSet i)
  have ⟨hcdb, hdca⟩ := quad_orient_flipped h1.1 h2.1 hcr
  have ⟨hab, hcd, hac, had, hbc, hbd⟩ := hcr.distinct
  have hne_ed : ∀ {x y : Fin i.1}, (x = a ∧ y = c ∨ x = b ∧ y = c ∨ x = a ∧ y = d ∨
      x = b ∧ y = d) → s(x, y) ≠ s(a, b) := by
    intro x y hw he
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases Sym2.eq_iff.mp he with ⟨_, hB⟩ | ⟨_, hB⟩ <;>
      first | exact hbc hB.symm | exact hac hB.symm | exact hbd hB.symm | exact had hB.symm
  have hu := quad_union_eq h1.1 h2.1 hcr
  have hempty : ∀ {p q r : Fin i.1},
      convexHull ℝ {pts p, pts q, pts r} ⊆
        convexHull ℝ {pts a, pts b, pts c} ∪ convexHull ℝ {pts b, pts a, pts d} →
      0 < Orient pts p q r →
      (p = c ∧ q = d ∧ r = b ∨ p = d ∧ q = c ∧ r = a) →
      ∀ w : Fin i.1, pts w ∉ interior (convexHull ℝ {pts p, pts q, pts r}) := by
    intro p q r hsub ho hwhich w hwin
    have hcl : pts w ∈ convexHull ℝ {pts a, pts b, pts c} ∪ convexHull ℝ {pts b, pts a, pts d} :=
      hsub (interior_subset hwin)
    have hnot_vert : w ≠ p ∧ w ≠ q ∧ w ≠ r := by
      have ⟨hb1, hb2, _⟩ := (mem_triangle_iff_bary ho.ne').2.mp hwin
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; rw [(bary_left ho.ne').2.1] at hb2; linarith
      · rintro rfl; rw [(bary_mid ho.ne').1] at hb1; linarith
      · rintro rfl; rw [(bary_right ho.ne').1] at hb1; linarith
    by_cases hwa : w = a
    · subst w
      rcases hwhich with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · subst p; subst q; subst r
        have hb3 := ((mem_triangle_iff_bary hcdb.ne').2.mp hwin).2.2
        have hneg : Orient pts c d a < 0 := by rw [orient_swap_ab] at hdca; linarith
        dsimp only [bary3] at hb3
        have := (div_pos_iff_of_pos_right hcdb).mp hb3
        dsimp only [Orient] at hneg; linarith
      · subst p; subst q; subst r
        exact hnot_vert.2.2 rfl
    by_cases hwb : w = b
    · subst w
      rcases hwhich with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · subst p; subst q; subst r
        exact hnot_vert.2.2 rfl
      · subst p; subst q; subst r
        have hb3 := ((mem_triangle_iff_bary hdca.ne').2.mp hwin).2.2
        have hneg : Orient pts d c b < 0 := by rw [orient_swap_ab]; linarith
        dsimp only [bary3] at hb3
        have := (div_pos_iff_of_pos_right hdca).mp hb3
        dsimp only [Orient] at hneg; linarith
    by_cases hwc : w = c
    · subst w
      rcases hwhich with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · subst p; subst q; subst r; exact hnot_vert.1 rfl
      · subst p; subst q; subst r; exact hnot_vert.2.1 rfl
    by_cases hwd : w = d
    · subst w
      rcases hwhich with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
      · subst p; subst q; subst r; exact hnot_vert.2.1 rfl
      · subst p; subst q; subst r; exact hnot_vert.1 rfl
    rcases hcl with hc1 | hc2
    · exact h1.not_mem_closed_of_ne hgp hwa hwb hwc hc1
    · exact h2.not_mem_closed_of_ne hgp hwb hwa hwd hc2
  have hdb_ne : s(d, b) ≠ s(a, b) := by
    rw [Sym2.eq_swap]; exact hne_ed (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hca_ne : s(c, a) ≠ s(a, b) := by
    rw [Sym2.eq_swap]; exact hne_ed (Or.inl ⟨rfl, rfl⟩)
  refine ⟨⟨hcdb, ⟨hcd, Or.inr rfl⟩,
      ⟨hbd.symm, Or.inl ⟨h2.2.2.2.1, hdb_ne⟩⟩,
      ⟨hbc, Or.inl ⟨h1.2.2.1, hne_ed (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩,
      hempty (hu ▸ Set.subset_union_left) hcdb (Or.inl ⟨rfl, rfl, rfl⟩)⟩,
    ⟨hdca, ⟨hcd.symm, Or.inr Sym2.eq_swap⟩,
      ⟨hac.symm, Or.inl ⟨h1.2.2.2.1, hca_ne⟩⟩,
      ⟨had, Or.inl ⟨h2.2.2.1, hne_ed (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩⟩,
      hempty (hu ▸ Set.subset_union_right) hdca (Or.inr ⟨rfl, rfl, rfl⟩)⟩⟩

-- Exact characterization of the empty triangles of `flipEdge T a b c d`.
theorem flip_emptyTri_iff {i : FlipDistancePointSetTriangulationInstance}
    (hgp : GeneralPosition (point (pointSet i))) {T : SimpleGraph (Fin i.1)}
    (hT : IsTriangulation i T) {a b c d x y z : Fin i.1}
    (h1 : EmptyTri (point (pointSet i)) T a b c)
    (h2 : EmptyTri (point (pointSet i)) T b a d)
    (hcr : Crosses (point (pointSet i)) a b c d) :
    EmptyTri (point (pointSet i)) (flipEdge T a b c d) x y z ↔
      (EmptyTri (point (pointSet i)) T x y z ∧
        ({x, y, z} : Finset (Fin i.1)) ≠ {a, b, c} ∧
        ({x, y, z} : Finset (Fin i.1)) ≠ {b, a, d}) ∨
      (0 < Orient (point (pointSet i)) x y z ∧
        (({x, y, z} : Finset (Fin i.1)) = {c, d, b} ∨
          ({x, y, z} : Finset (Fin i.1)) = {d, c, a})) := by
  set pts := point (pointSet i)
  set T' := flipEdge T a b c d
  have hT' := flip_isTriangulation hgp hT h1 h2 hcr
  have ⟨hnew1, hnew2⟩ := flip_emptyTri_new hgp h1 h2 hcr
  have hfin_eq : ∀ {p q r p' q' r' : Fin i.1},
      ({p, q, r} : Finset (Fin i.1)) = {p', q', r'} →
      ({pts p, pts q, pts r} : Set (ℝ × ℝ)) = {pts p', pts q', pts r'} := by
    intro p q r p' q' r' he
    ext u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl)
      · have : p ∈ ({p', q', r'} : Finset (Fin i.1)) := he ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
      · have : q ∈ ({p', q', r'} : Finset (Fin i.1)) := he ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
      · have : r ∈ ({p', q', r'} : Finset (Fin i.1)) := he ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl)
      · have : p' ∈ ({p, q, r} : Finset (Fin i.1)) := he.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
      · have : q' ∈ ({p, q, r} : Finset (Fin i.1)) := he.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
      · have : r' ∈ ({p, q, r} : Finset (Fin i.1)) := he.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> simp
  have hmatch_new : ∀ {p q r : Fin i.1}, EmptyTri pts T' p q r →
      s(p, q) = s(c, d) →
      ({p, q, r} : Finset (Fin i.1)) = {c, d, b} ∨ ({p, q, r} : Finset (Fin i.1)) = {d, c, a} := by
    intro p q r htri hpq
    rcases Sym2.eq_iff.mp hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have : r = b := htri.unique_left hgp hT'.prop hnew1
      subst this; exact Or.inl rfl
    · have : r = a := htri.unique_left hgp hT'.prop hnew2
      subst this; exact Or.inr rfl
  constructor
  · intro htri
    by_cases h1cd : s(x, y) = s(c, d)
    · exact Or.inr ⟨htri.1, hmatch_new htri h1cd⟩
    by_cases h2cd : s(y, z) = s(c, d)
    · refine Or.inr ⟨htri.1, ?_⟩
      have hset : ({x, y, z} : Finset (Fin i.1)) = {y, z, x} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]; exact hmatch_new htri.cyclic h2cd
    by_cases h3cd : s(z, x) = s(c, d)
    · refine Or.inr ⟨htri.1, ?_⟩
      have hset : ({x, y, z} : Finset (Fin i.1)) = {z, x, y} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [hset]; exact hmatch_new htri.cyclic.cyclic h3cd
    have hxyT : T.Adj x y ∧ s(x, y) ≠ s(a, b) := (htri.2.1.2).resolve_right h1cd
    have hyzT : T.Adj y z ∧ s(y, z) ≠ s(a, b) := (htri.2.2.1.2).resolve_right h2cd
    have hzxT : T.Adj z x ∧ s(z, x) ≠ s(a, b) := (htri.2.2.2.1.2).resolve_right h3cd
    have htriT : EmptyTri pts T x y z := ⟨htri.1, hxyT.1, hyzT.1, hzxT.1, htri.2.2.2.2⟩
    have hno_ab : a ∈ ({x, y, z} : Finset (Fin i.1)) →
        b ∈ ({x, y, z} : Finset (Fin i.1)) → False := by
      intro ha hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact h1.distinct.1 rfl
      · exact hxyT.2 rfl
      · exact hzxT.2 Sym2.eq_swap
      · exact hxyT.2 Sym2.eq_swap
      · exact h1.distinct.1 rfl
      · exact hyzT.2 rfl
      · exact hzxT.2 rfl
      · exact hyzT.2 Sym2.eq_swap
      · exact h1.distinct.1 rfl
    exact Or.inl ⟨htriT,
      fun he => hno_ab (he ▸ by simp) (he ▸ by simp),
      fun he => hno_ab (he ▸ by simp) (he ▸ by simp)⟩
  · rintro (⟨htriT, hne1, hne2⟩ | ⟨ho, hset⟩)
    · have hnot_ab : ∀ {p q r : Fin i.1}, EmptyTri pts T p q r →
          ({p, q, r} : Finset (Fin i.1)) ≠ {a, b, c} →
          ({p, q, r} : Finset (Fin i.1)) ≠ {b, a, d} → s(p, q) ≠ s(a, b) := by
        intro p q r ht h1' h2' he
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1' (by rw [ht.unique_left hgp hT.prop h1])
        · exact h2' (by rw [ht.unique_left hgp hT.prop h2])
      have hset1 : ({y, z, x} : Finset (Fin i.1)) = {x, y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have hset2 : ({z, x, y} : Finset (Fin i.1)) = {x, y, z} := by
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact ⟨htriT.1,
        ⟨htriT.distinct.1, Or.inl ⟨htriT.2.1, hnot_ab htriT hne1 hne2⟩⟩,
        ⟨htriT.distinct.2.1, Or.inl ⟨htriT.2.2.1,
          hnot_ab htriT.cyclic (hset1 ▸ hne1) (hset1 ▸ hne2)⟩⟩,
        ⟨htriT.distinct.2.2.symm, Or.inl ⟨htriT.2.2.2.1,
          hnot_ab htriT.cyclic.cyclic (hset2 ▸ hne1) (hset2 ▸ hne2)⟩⟩,
        htriT.2.2.2.2⟩
    · have hperm : ∀ {p q r : Fin i.1}, EmptyTri pts T' p q r →
          ({x, y, z} : Finset (Fin i.1)) = {p, q, r} → EmptyTri pts T' x y z := by
        intro p q r hbase hEq
        have hadj_all : ∀ u v : Fin i.1, u ∈ ({p, q, r} : Finset (Fin i.1)) →
            v ∈ ({p, q, r} : Finset (Fin i.1)) → u ≠ v → T'.Adj u v := by
          intro u v hu hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact (huv rfl).elim
          · exact hbase.2.1
          · exact hbase.2.2.2.1.symm
          · exact hbase.2.1.symm
          · exact (huv rfl).elim
          · exact hbase.2.2.1
          · exact hbase.2.2.2.1
          · exact hbase.2.2.1.symm
          · exact (huv rfl).elim
        have hx : x ∈ ({p, q, r} : Finset (Fin i.1)) := hEq ▸ by simp
        have hy : y ∈ ({p, q, r} : Finset (Fin i.1)) := hEq ▸ by simp
        have hz : z ∈ ({p, q, r} : Finset (Fin i.1)) := hEq ▸ by simp
        have hxy : x ≠ y := by rintro rfl; simp [Orient, cross] at ho
        have hyz : y ≠ z := by rintro rfl; simp [Orient, cross] at ho
        have hzx : z ≠ x := by rintro rfl; simp [Orient, cross] at ho
        exact ⟨ho, hadj_all x y hx hy hxy, hadj_all y z hy hz hyz, hadj_all z x hz hx hzx,
          by simpa [hfin_eq hEq] using hbase.2.2.2.2⟩
      rcases hset with hEq | hEq
      · exact hperm hnew1 hEq
      · exact hperm hnew2 hEq

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
