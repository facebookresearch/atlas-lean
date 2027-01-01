/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersectionDefs
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Complexity.NPComplete.GraphColoringBZeroVPGHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Analysis.Convex.Segment
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to three-colorability of segment intersection graphs

The grid representation supplied by `GraphColoringBZeroVPG.exists_poly_gridDrawing` allows
repetitions and single points. Scale the grid by one more than the number of segments, then
extend segment `i` by `i + 1` along its axis. This distinguishes equal segments without
reaching the next grid line, so the intersection graph stays the same.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection

open SegmentIntersectionClique (IntPoint Seg segPoints toPoint)
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Grid := (ℕ × ℕ) × (ℕ × ℕ)

private def Straight (s : Grid) := s.1 ≤ s.2 ∧ (s.1.1 = s.2.1 ∨ s.1.2 = s.2.2)

private def scale (m : ℕ) (p : ℕ × ℕ) := (m * p.1, m * p.2)

private def tip (m i : ℕ) (s : Grid) :=
  if s.1.2 = s.2.2 then (m * s.2.1 + (i + 1), m * s.2.2)
  else (m * s.2.1, m * s.2.2 + (i + 1))

private def point (p : ℕ × ℕ) : IntPoint := ((p.1, 0), (p.2, 0))

private def extend (m i : ℕ) (s : Grid) : Seg := (point (scale m s.1), point (tip m i s))

private def separate (l : List Grid) := l.zipIdx.map fun e => extend (l.length + 1) e.2 e.1

private theorem point_eq (p : ℕ × ℕ) : toPoint (point p) = ((p.1 : ℝ), (p.2 : ℝ)) := by
  simp [toPoint, point, RayIntersectionClique.toInt]

private theorem point_inj {p q : ℕ × ℕ} : toPoint (point p) = toPoint (point q) ↔ p = q := by
  simp [point_eq, Prod.ext_iff]

-- No extension reaches the next grid line.
private theorem scaled_le {m d : ℕ} (hd : d < m) (x y : ℕ) :
    m * x ≤ m * y + d ↔ x ≤ y := by
  refine ⟨fun h => le_of_not_gt fun hgt => ?_, fun h => (Nat.mul_le_mul_left m h).trans
    (Nat.le_add_right _ _)⟩
  have := Nat.mul_le_mul_left m hgt
  rw [Nat.mul_succ] at this
  omega

private theorem below {m i : ℕ} (hi : i + 1 < m) (s t : Grid) (j : ℕ) :
    toPoint (extend m j s).1 ≤ toPoint (extend m i t).2 ↔ s.1 ≤ t.2 := by
  have h (x y : ℕ) : m * x ≤ m * y ↔ x ≤ y := by
    simpa using scaled_le (show 0 < m by omega) x y
  simp only [extend, point_eq, Prod.le_def, Nat.cast_le, scale, tip]
  split <;> simp only [scaled_le hi, h]

private theorem points {m i : ℕ} {s : Grid} (hi : i + 1 < m) (hs : Straight s) :
    segPoints (extend m i s) = Set.Icc (toPoint (extend m i s).1) (toPoint (extend m i s).2) := by
  have h := (below hi s s i).2 hs.1
  rw [segPoints, FlipDistancePointSetTriangulation.Internal.Geometry.segment_eq_segment,
    Set.Icc_prod_eq]
  generalize ha : toPoint (extend m i s).1 = a at *
  generalize hb : toPoint (extend m i s).2 = b at *
  have hor : a.1 = b.1 ∨ a.2 = b.2 := by
    rw [← ha, ← hb]
    by_cases he : s.1.2 = s.2.2
    · right; simp [extend, point_eq, scale, tip, he]
    · left; simp [extend, point_eq, scale, tip, he, hs.2.resolve_right he]
  obtain ⟨x, y⟩ := a
  obtain ⟨z, w⟩ := b
  dsimp only at hor ⊢
  rcases hor with rfl | rfl
  · rw [Set.Icc_self, Set.singleton_prod, ← Prod.image_mk_segment_right, segment_eq_Icc h.2]
  · rw [Set.Icc_self, Set.prod_singleton, ← Prod.image_mk_segment_left, segment_eq_Icc h.1]

private theorem meets {m i j : ℕ} {s t : Grid} (hi : i + 1 < m) (hj : j + 1 < m)
    (hs : Straight s) (ht : Straight t) :
    (segPoints (extend m i s) ∩ segPoints (extend m j t)).Nonempty ↔
      (Set.Icc s.1 s.2 ∩ Set.Icc t.1 t.2).Nonempty := by
  rw [points hi hs, points hj ht, Set.Icc_inter_Icc, Set.nonempty_Icc,
    Set.Icc_inter_Icc, Set.nonempty_Icc]
  simp only [sup_le_iff, le_inf_iff, below hi, below hj]

-- The residue of the sum of the tip coordinates recovers the index, even for a point.
private theorem tag {m i : ℕ} (hi : i + 1 < m) (s : Grid) :
    ((tip m i s).1 + (tip m i s).2) % m = i + 1 := by
  unfold tip
  split
  · simp only [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  · simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private theorem wellFormed {l : List Grid} (hl : ∀ s ∈ l, Straight s) :
    WellFormed (separate l) := by
  constructor
  · intro σ hσ
    obtain ⟨⟨s, i⟩, hi, rfl⟩ := List.mem_map.mp hσ
    have hi' : i < l.length := by simpa using (List.mem_zipIdx hi).2.1
    intro he
    have h := tag (Nat.succ_lt_succ hi') s
    rw [← point_inj.mp he] at h
    simp [scale, ← Nat.mul_add] at h
  · rw [List.nodup_iff_injective_get]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ he
    simp only [separate, List.length_map, List.length_zipIdx] at hi hj
    simp only [separate, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx,
      Nat.zero_add] at he
    have si := hl l[i] (List.getElem_mem _)
    have sj := hl l[j] (List.getElem_mem _)
    rw [points (Nat.succ_lt_succ hi) si, points (Nat.succ_lt_succ hj) sj,
      Set.Icc_eq_Icc_iff ((below (Nat.succ_lt_succ hi) _ _ i).2 si.1)] at he
    have h := tag (Nat.succ_lt_succ hi) l[i]
    rw [point_inj.mp he.2, tag (Nat.succ_lt_succ hj)] at h
    exact Fin.ext (Nat.succ.inj h.symm)

private theorem colorable {l : List Grid} (hl : ∀ s ∈ l, Straight s) :
    (SimpleGraph.fromRel fun i j : Fin l.length =>
      (Set.Icc (l.get i).1 (l.get i).2 ∩ Set.Icc (l.get j).1 (l.get j).2).Nonempty).Colorable 3 ↔
      ThreeColorabilitySegmentIntersectionFeasible (separate l) := by
  have len : l.length = (separate l).length := by simp [separate]
  unfold ThreeColorabilitySegmentIntersectionFeasible Graph SegmentIntersectionClique.Graph
  refine SimpleGraph.colorable_congr ⟨finCongr len, ?_⟩
  intro i j
  rw [SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, (finCongr len).injective.ne_iff]
  have get (u : Fin l.length) :
      (separate l).get (finCongr len u) = extend (l.length + 1) u.val (l.get u) := by
    simp [separate, List.getElem_zipIdx]
    rfl
  have h (u v : Fin l.length) := meets (Nat.succ_lt_succ u.isLt) (Nat.succ_lt_succ v.isLt)
    (hl _ (List.get_mem l u)) (hl _ (List.get_mem l v))
  rw [get, get, h, h]

open PolyRaw in
private theorem poly_separate : PolyRaw separate := by
  let A := List Grid × (Grid × ℕ)
  have hm : PolyRaw (fun p : A => p.1.length + 1) := (fst.comp length).comp succ
  have hi : PolyRaw (fun p : A => p.2.2 + 1) := snd_snd.comp succ
  have ha : PolyRaw (fun p : A => p.2.1.1) := snd_fst.comp fst
  have hb : PolyRaw (fun p : A => p.2.1.2) := snd_fst.comp snd
  have hx := hm.natMul (hb.comp fst)
  have hy := hm.natMul (hb.comp snd)
  have hp : PolyRaw (fun p : A => tip (p.1.length + 1) p.2.2 p.2.1) := by
    refine (PolyRaw.ite (((ha.comp snd).pair (hb.comp snd)).comp natEq)
      ((hx.natAdd hi).pair hy) (hx.pair (hy.natAdd hi))).congr fun p => ?_
    simp [tip]
  have pt {f : A → ℕ × ℕ} (hf : PolyRaw f) : PolyRaw (fun p => point (f p)) :=
    ((hf.comp fst).pair (const 0)).pair ((hf.comp snd).pair (const 0))
  exact listMapIdx (h := fun l : List Grid => l)
    (f := fun l e => extend (l.length + 1) e.2 e.1) PolyRaw.id
    ((pt ((hm.natMul (ha.comp fst)).pair (hm.natMul (ha.comp snd)))).pair (pt hp))

/-- **SAT reduces to GRAPH 3-COLORABILITY of segment intersection graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Ehrlich, Even and Tarjan
(1976); Ossona de Mendez (1999). -/
public theorem satDec_polyManyOneRed_threeColorabilitySegmentIntersection :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilitySegmentIntersectionDec := by
  obtain ⟨F, hF, h⟩ := GraphColoringBZeroVPG.exists_poly_gridDrawing
  obtain ⟨G, hG, hg⟩ := poly_separate
  refine ⟨G ∘ F, hF.comp hG, fun x => Bool.eq_iff_iff.mpr ?_⟩
  obtain ⟨l, he, hl, hc⟩ := h x
  simp only [Function.comp_apply, he, hg, threeColorabilitySegmentIntersectionDec,
    bitDecode_bitEncode, decide_eq_true_eq, wellFormed hl, true_and]
  exact hc.trans (colorable hl)

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilitySegmentIntersection
