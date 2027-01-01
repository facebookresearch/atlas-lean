/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.Fan
public import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Empty triangles between consecutive neighbors

In a finite saturated drawing, sweep rays between two consecutive
neighbors separated by less than π. If one ray hits an edge, the
maximizing edge has nonnegative coordinates on both boundary rays.
It cannot hit either boundary before the neighbor. Its reciprocal
intersection parameter is affine along the opposite segment, so it
does not cut into the triangle. This closes the triangle and allows
the same sector to be read at each of its corners.
-/

@[expose] public noncomputable section

namespace SimpleGraph.PlanarGrid

open Set Filter Topology
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

variable {V : Type*} {G : SimpleGraph V} {p : V → Point} {v a b c x y : V}
  {o i j z : Point} {s t : ℝ}

/-- Interpolation with distinct endpoints is injective in the parameter,
by `AffineMap.lineMap_injective`. -/
theorem mix_inj (h : i ≠ j) : Function.Injective (mix i j) := by
  intro s t e
  apply AffineMap.lineMap_injective ℝ h
  simpa only [AffineMap.lineMap_apply_module', mix, ray, add_comm] using e

/-- Points on the open rays through the open opposite segment have
positive signed areas against the two sides of a positive sector. -/
theorem radial (e : 0 < turn o i j) (hs : s ∈ Ioo (0 : ℝ) 1) (ht : 0 < t) :
    0 < turn o i (mix o (mix i j s) t) ∧ 0 < turn o (mix o (mix i j s) t) j := by
  rw [turn_mix, turn_mix, turn_swap o (mix o (mix i j s) t) j, turn_mix, turn_mix, turn_swap o j i]
  have h0 (x) : turn o x o = 0 := by simp [turn]
  have h1 (x) : turn o x x = 0 := by simp [turn, mul_comm]
  simp only [h0, h1, mul_zero, zero_add, add_zero, mul_neg, neg_neg]
  exact ⟨mul_pos ht (mul_pos hs.1 e), mul_pos ht (mul_pos (sub_pos.mpr hs.2) e)⟩

/-- Every point strictly between the two rays of a positive sector has
a positive radial parameter through the open opposite segment. Its signed
area against the opposite side measures the distance in parameter from one. -/
theorem radial_coordinates (e : 0 < turn o i j) (h : 0 < turn o i z) (k : 0 < turn o z j) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ, 0 < t ∧ z = mix o (mix i j s) t ∧
      turn i j z = (1 - t) * turn o i j := by
  let l := left o i j (z - o)
  let r := right o i j (z - o)
  have hl : 0 < l := div_pos k e
  have hr : 0 < r := div_pos h e
  have hp := add_pos hl hr
  have he : z = mix o (mix i j (r / (l + r))) (l + r) := by
    have aux : (l + r) • (mix i j (r / (l + r)) - o) =
        l • (i - o) + r • (j - o) := by
      ext <;> simp [mix, ray] <;> field_simp <;> ring
    have f : l • (i - o) + r • (j - o) = z - o := resolve e.ne' _
    change z = o + (l + r) • (mix i j (r / (l + r)) - o)
    rw [aux, f, add_sub_cancel]
  refine ⟨_, ⟨div_pos hr hp, (div_lt_one hp).mpr (lt_add_of_pos_left _ hl)⟩,
    l+r, hp, he, ?_⟩
  have hz := turn_zero ((segment_iff (a := i) (b := j)).mpr
    ⟨r / (l+r), ⟨(div_pos hr hp).le, ((div_lt_one hp).mpr (lt_add_of_pos_left _ hl)).le⟩, rfl⟩)
  calc
    _ = turn i j (mix o (mix i j (r / (l+r))) (l+r)) := congrArg (turn i j) he
    _ = _ := by rw [turn_mix, hz, mul_zero, add_zero, ← turn_rot o i j]

open Saturated
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung (segment_comm)

private theorem end_bound (h : Saturated p G) (ha : G.Adj v a)
    (e : Screen p G v) (hf : fits e (p a - p v)) :
    value e (p a - p v) ≤ 1 ∧
      (value e (p a - p v) = 1 → a = e.val.1 ∨ a = e.val.2) := by
  let t := (value e (p a - p v))⁻¹
  obtain ⟨ht, hz⟩ := hit e.property.2.ne' (sub_ne_zero.mpr (h.inj.ne ha.ne.symm)) hf.1 hf.2
  have nz := e.property.2
  have ne : ({v, a} : Set V) ≠ {e.val.1, e.val.2} := by
    intro eq
    rcases pair_eq_pair_iff.mp eq with ⟨i, _⟩ | ⟨i, _⟩ <;> simp [i, turn] at nz
  change 0 < t at ht
  change mix (p v) (p a) t ∈ _ at hz
  constructor
  · by_contra! he
    have hu : t < 1 := inv_lt_one_of_one_lt₀ he
    have hk := (h.clear ha e.property.1 ne
      ⟨segment_iff.mpr ⟨t, ⟨ht.le, hu.le⟩, rfl⟩, hz⟩).1
    have hi := mix_inj (h.inj.ne ha.ne)
    rcases hk with k | k
    · exact ht.ne' (hi (show mix (p v) (p a) t = mix (p v) (p a) 0 by
        simpa [mix, ray] using k))
    · exact hu.ne (hi (show mix (p v) (p a) t = mix (p v) (p a) 1 by
        simpa [mix, ray] using (show mix (p v) (p a) t = p a from k)))
  intro he
  rw [show t = 1 by simp [t, he]] at hz
  apply h.endpoint e.property.1.ne
  simpa [mix, ray] using hz

private theorem affine_score (o x y i j : Point) (s : ℝ) :
    score o x y (mix i j s - o) = (1 - s) * score o x y (i - o) +
      s * score o x y (j - o) := by
  simp only [score, left, right, div_eq_mul_inv, det2, mix, ray,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  ring

private theorem bound_both {a b v s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ha : a ≤ 1) (hb : b ≤ 1) (he : v = (1 - s) * a + s * b) :
    v ≤ 1 ∧ (v = 1 → a = 1 ∧ b = 1) := by
  have ha' := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2.le)
  have hb' := mul_le_mul_of_nonneg_left hb hs.1.le
  refine ⟨by linarith, fun h => ⟨ha.eq_or_lt.resolve_right fun e => ?_,
    hb.eq_or_lt.resolve_right fun e => ?_⟩⟩
  · linarith [mul_lt_mul_of_pos_left e (sub_pos.mpr hs.2)]
  linarith [mul_lt_mul_of_pos_left e hs.1]

namespace Sector

private theorem avoids (f : Sector p G v a b) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : G.Adj v x) (ht : 0 < t) (he : mix (p v) (mix (p a) (p b) s) t = p x) :
    False := by
  obtain ⟨i, j⟩ := radial f.pos hs ht
  rw [he] at i j
  exact f.gap x hx i j

variable [Finite V]

private theorem bound (f : Sector p G v a b) (h : Saturated p G)
    (hs : s ∈ Ioo (0 : ℝ) 1) (e : Screen p G v) (he : fits e (mix (p a) (p b) s - p v)) :
    value e (mix (p a) (p b) s - p v) ≤ 1 ∧
      (value e (mix (p a) (p b) s - p v) = 1 → G.Adj a b) := by
  let r (t : ℝ) := mix (p a) (p b) t - p v
  let := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_Ioo (a := (0 : ℝ)) (b := 1))
  have hn (t : Ioo (0 : ℝ) 1) : r t ≠ 0 := by
    intro hz
    have hp := (radial f.pos t.property zero_lt_one).1
    rw [sub_eq_zero.mp hz] at hp
    simp [mix, ray, turn] at hp
  obtain ⟨m, hm⟩ := h.sweep (fun t : Ioo (0 : ℝ) 1 => r t)
    (by unfold r mix ray; fun_prop) hn
    (fun t _ hx _ ht => f.avoids t.property hx ht) ⟨s, hs⟩ ⟨e, he⟩
  have closed : IsClosed {t : ℝ | fits m (r t)} := by
    unfold fits
    rw [ofPred_and]
    apply IsClosed.inter <;> apply isClosed_le continuous_const <;>
      unfold r mix ray <;> first | unfold left det2; fun_prop | unfold right det2; fun_prop
  have all : Icc (0 : ℝ) 1 ⊆ {t | fits m (r t)} := by
    rw [← closure_Ioo zero_ne_one]
    exact closure_minimal (fun t ht => ⟨(hm ⟨t, ht⟩).1.1.le, (hm ⟨t, ht⟩).1.2.le⟩) closed
  have ha : fits m (p a - p v) := by
    simpa [r, mix, ray] using (show fits m (r 0) from all (left_mem_Icc.mpr zero_le_one))
  have hb : fits m (p b - p v) := by
    simpa [r, mix, ray] using (show fits m (r 1) from all (right_mem_Icc.mpr zero_le_one))
  obtain ⟨la, ea⟩ := end_bound h f.fst m ha
  obtain ⟨lb, eb⟩ := end_bound h f.snd m hb
  obtain ⟨le, eq⟩ := bound_both (v := value m (r s)) hs la lb
    (affine_score _ _ _ _ _ s)
  have he' : value e (r s) ≤ value m (r s) := (hm ⟨s, hs⟩).2 e he
  refine ⟨he'.trans le, fun hv => ?_⟩
  obtain ⟨ai, bj⟩ := eq (le.antisymm (hv ▸ he' : 1 ≤ value m (r s)))
  have ne : a ≠ b := by
    rintro rfl
    have hp := f.pos
    simp [turn, mul_comm] at hp
  rcases ea ai with i | i <;> rcases eb bj with j | j
  · exact (ne (i.trans j.symm)).elim
  · rw [i, j]; exact m.property.1
  · rw [i, j]; exact m.property.1.symm
  exact (ne (i.trans j.symm)).elim

end Sector

namespace Sector

private theorem no_incident (f : Sector p G v a b) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : G.Adj v x) (h : mix (p a) (p b) s ∈ Segment (p v) (p x)) : False := by
  obtain ⟨t, ⟨ht, _⟩, eq⟩ := segment_iff.mp h
  have he : 0 < turn (p v) (p a) (mix (p a) (p b) s) ∧
      0 < turn (p v) (mix (p a) (p b) s) (p b) := by
    simpa [mix, ray] using radial f.pos hs zero_lt_one
  rw [eq, turn_mix, turn_swap _ (mix _ _ _) _, turn_mix] at he
  simp only [show turn (p v) (p a) (p v) = 0 by simp [turn],
    show turn (p v) (p b) (p v) = 0 by simp [turn], mul_zero, zero_add,
    turn_swap (p v) (p b) (p x), mul_neg, neg_neg] at he
  exact f.gap _ hx (pos_of_mul_pos_right he.1 ht) (pos_of_mul_pos_right he.2 ht)

variable [Finite V]

/-- The opposite side of each consecutive sector in a finite saturated drawing is an edge. -/
theorem close (f : Sector p G v a b) (h : Saturated p G) : G.Adj a b := by
  by_contra hn
  have ne : a ≠ b := by
    rintro rfl
    have hp := f.pos
    simp [turn, mul_comm] at hp
  obtain ⟨x, y, he, _, _, _, _, s, hs, hz⟩ := h.block ne hn
  have vx : v ≠ x := by rintro rfl; exact f.no_incident hs he hz
  have vy : v ≠ y := by
    rintro rfl
    exact f.no_incident hs he.symm ((segment_comm _ _).subset hz)
  let r := mix (p a) (p b) s - p v
  have i : ray (p v) r 1 ∈ Segment (p x) (p y) := by simpa [ray, r] using hz
  obtain ⟨e, hf, eq⟩ := h.orient_block he vx vy zero_lt_one i
  exact hn ((f.bound h hs e hf).2 (by rwa [one_mul] at eq))

/-- No vertex lies strictly inside the triangle of a consecutive sector in a
finite saturated drawing. -/
theorem empty (f : Sector p G v a b) (h : Saturated p G)
    (i : 0 < turn (p v) (p a) (p x)) (j : 0 < turn (p v) (p x) (p b))
    (k : 0 < turn (p a) (p b) (p x)) : False := by
  obtain ⟨s, hs, t, ht, eq, he⟩ := radial_coordinates f.pos i j
  have ht' := sub_pos.mp (pos_of_mul_pos_left (he ▸ k : 0 < (1-t) * _) f.pos.le)
  have nr : mix (p a) (p b) s - p v ≠ 0 := by
    intro e
    rw [eq, sub_eq_zero.mp e] at i
    simp [mix, ray, turn] at i
  obtain ⟨e, hf, hlt⟩ := h.intercept nr ht eq.symm fun hx => f.gap x hx i j
  have hle := mul_le_mul_of_nonneg_left (f.bound h hs e hf).1 ht.le
  rw [mul_one] at hle
  exact hlt.not_ge (hle.trans ht'.le)

end Sector

namespace Sector

variable [Finite V]

/-- In a finite saturated drawing, a consecutive sector gives a consecutive
sector at the next corner in the same counterclockwise orientation. -/
theorem rotate (f : Sector p G v a b) (h : Saturated p G) : Sector p G a b v := by
  have e : 0 < turn (p a) (p b) (p v) := by rw [← turn_rot]; exact f.pos
  refine ⟨f.close h, f.fst.symm, e, ?_⟩
  intro x hx i j
  obtain ⟨s, hs, t, ht, eq, he⟩ := radial_coordinates e i j
  have hu : 1 ≤ t := by
    by_contra! ht'
    have k : 0 < turn (p b) (p v) (p x) := by rw [he]; exact mul_pos (sub_pos.mpr ht') e
    rw [turn_rot (p a) (p x), turn_rot (p x) (p v)] at j
    rw [turn_rot (p b) (p v)] at k
    exact f.empty h j k i
  have hit : mix (p b) (p v) s ∈ Segment (p a) (p x) := by
    refine segment_iff.mpr ⟨t⁻¹, ⟨(inv_pos.mpr ht).le, inv_le_one_of_one_le₀ hu⟩, ?_⟩
    rw [eq]
    unfold mix ray
    rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_sub_cancel]
  have ne : ({b, v} : Set V) ≠ {a, x} := fun heq => (pair_eq_pair_iff.mp heq).elim
    (fun h' => (f.close h).ne h'.1.symm) (fun h' => f.fst.ne h'.2)
  have hk := (h.clear f.snd.symm hx ne
    ⟨segment_iff.mpr ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩, hit⟩).1
  have hi := mix_inj (h.inj.ne f.snd.ne.symm)
  rcases hk with k | k
  · exact hs.1.ne' (hi (show mix (p b) (p v) s = mix (p b) (p v) 0 by
      simpa [mix, ray] using k))
  exact hs.2.ne (hi (show mix (p b) (p v) s = mix (p b) (p v) 1 by
    simpa [mix, ray] using (show mix (p b) (p v) s = p v from k)))

end Sector

/-- In a finite saturated drawing a directed edge has exactly one
consecutive sector on its left if some vertex is on that side. -/
theorem Saturated.incident [Finite V] (h : Saturated p G)
    (ha : G.Adj v a) (hx : 0 < turn (p v) (p a) (p x)) :
    ∃! b, Sector p G v a b := by
  obtain ⟨u, hu, hp⟩ := h.visible (w := x) (v := v) (d := p a - p v) hx
  obtain ⟨b, hb⟩ := sector_of_left (p := p) ha hu hp
  exact ⟨b, hb, fun _ k => k.unique hb h.toGeneral⟩

/-- At a surrounded vertex of a finite saturated drawing each incident
edge bounds exactly one consecutive sector on each side at that vertex. -/
theorem Surround.incident [Finite V] (s : Surround p G v)
    (h : Saturated p G) (ha : G.Adj v a) :
    (∃! b, Sector p G v a b) ∧ (∃! c, Sector p G v c a) := by
  have ne := sub_ne_zero.mpr (h.inj.ne ha.ne.symm)
  obtain ⟨b, _, hb⟩ := s _ ne
  obtain ⟨c, _, hc⟩ := s _ (neg_ne_zero.mpr ne)
  refine ⟨h.incident (x := b) ha hb, ?_⟩
  have e : 0 < turn (p a) (p v) (p c) := by
    rw [turn_rot, turn_swap]
    rw [det_neg] at hc
    exact hc
  obtain ⟨w, hw, _⟩ := h.incident ha.symm e
  exact ⟨w, hw.rotate h, fun _ k => k.unique_start (hw.rotate h) h.toGeneral⟩

/-- In a finite saturated framed drawing, an edge between corners has
exactly one incident sector on its left in the positive boundary
orientation and none on its right. -/
theorem Framed.boundary [Finite V] {p : WithFrame V → Point}
    {G : SimpleGraph (WithFrame V)} (h : Framed p) (hs : Saturated p G) (i : Fin 3) :
    (∃! b, Sector p G (.inr i) (.inr (i+1)) b) ∧
    ¬ ∃ b, Sector p G (.inr (i+1)) (.inr i) b := by
  have d : i ≠ i+1 := by fin_cases i <;> decide
  have d' : i ≠ i+2 := by fin_cases i <;> decide
  have d'' : i+1 ≠ i+2 := by fin_cases i <;> decide
  refine ⟨hs.incident (h.adjacent hs d) (h.left_side rfl (.inr (i+2))
    (fun e => d' (Sum.inr.inj e)) (fun e => d'' (Sum.inr.inj e))), ?_⟩
  rintro ⟨b, hb⟩
  have k := h.left_side (i := i) rfl b (hb.close hs).ne hb.snd.ne
  have e := hb.pos
  rw [turn_rot, turn_swap, neg_pos] at e
  exact e.not_ge k.le

/-- A strict change of sign in consecutive neighbors relative to the height
at `v`, allowing either direction. -/
def Changes (p : V → Point) (G : SimpleGraph V) (f : V → ℝ) (v : V) : Set (V × V) :=
  {e | Jump p G f v e.1 e.2 ∨ Jump p G (-f) v e.1 e.2}

/-- The two directions of strict sign change are disjoint. -/
theorem Jump.excludes {f : V → ℝ} (j : Jump p G f v a b) :
    ¬ Jump p G (-f) v a b := fun k => j.2.1.not_ge (neg_lt_neg_iff.mp k.2.1).le

/-- In a finite drawing in general position, if the height in a nonzero
direction separates all labels, it has exactly two strict sign changes
around each surrounded vertex. -/
theorem Surround.two_changes [Finite V] (hs : Surround p G v) (h : General p)
    (u : Point) (hu : u ≠ 0) (hi : Function.Injective (height p u)) :
    (Changes p G (height p u) v).ncard = 2 := by
  have hn : height p (-u) = -height p u := funext fun _ => det_neg _ _
  have hi' : Function.Injective (height p (-u)) := by
    rw [hn]
    exact fun _ _ e => hi (neg_injective e)
  obtain ⟨a, ha, ma⟩ := hs.one_jump h u hu hi
  have hj := hs.one_jump h (-u) (neg_ne_zero.mpr hu) hi'
  rw [hn] at hj
  obtain ⟨b, hb, mb⟩ := hj
  refine Set.ncard_eq_two.mpr ⟨a, b, fun e => ha.excludes (e.symm ▸ hb), ?_⟩
  ext x
  simp only [Changes, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · exact Or.imp (ma x) (mb x)
  rintro (rfl | rfl)
  · exact .inl ha
  exact .inr hb

end SimpleGraph.PlanarGrid
