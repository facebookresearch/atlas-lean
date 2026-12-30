/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal.Grid
public import CSLibExt.Complexity.NPComplete.PureKDirGraphRecognitionDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-!
# A segment representation of the clause grid

Every node of the grid is drawn as a closed segment with integer endpoints and slope `0`, `1`
or `-1`. The node `(I, K, t)` is the segment of shape `t` translated by
`(24 K, -24 I - 4 K)`. Two segments of nodes whose rows or columns differ by at least two lie in
disjoint boxes; for the finitely many relative positions of nearer nodes a kernel computation
checks that the segments meet exactly when the nodes are adjacent, giving a crossing point in
that case and a separating direction otherwise. Hence the grid is a PURE-3-DIR graph.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal

open PureKDirGraphRecognition

private abbrev IPt := ℤ × ℤ

/-- The translation vector of the node in row `I` and column `K`. -/
private def base (I K : ℕ) : IPt := (24 * (K : ℤ), -24 * (I : ℤ) - 4 * (K : ℤ))

/-- The segment drawn for slot `t`, before translation. -/
private def shape : ℕ → IPt × IPt
  | 0 => ((11, -13), (25, 1))
  | 1 => ((-5, 0), (25, 0))
  | 2 => ((-3, 3), (13, -13))
  | 3 => ((-1, 1), (13, -13))
  | 4 => ((1, -15), (15, -1))
  | 5 => ((1, 11), (15, -3))
  | 6 => ((-5, 0), (-3, 0))
  | _ => ((1, -14), (31, -14))

/-- The direction class of slot `t`: `0` horizontal, `1` slope one, `2` slope minus one. -/
private def dirOf : ℕ → Fin 3
  | 0 | 4 => 1
  | 2 | 3 | 5 => 2
  | _ => 0

private def slopeZ : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

private def shift (s : IPt × IPt) (d : IPt) : IPt × IPt := (s.1 + d, s.2 + d)

private def crossZ (u v : IPt) : ℤ := u.1 * v.2 - u.2 * v.1

private def okParams (den tn un : ℤ) : Bool :=
  decide (0 < den ∧ 0 ≤ tn ∧ tn ≤ den ∧ 0 ≤ un ∧ un ≤ den) ||
    decide (den < 0 ∧ tn ≤ 0 ∧ den ≤ tn ∧ un ≤ 0 ∧ den ≤ un)

/-- A crossing point of two segments, given by Cramer's rule, lies on both of them. -/
private def crossOK (s r : IPt × IPt) : Bool :=
  okParams (crossZ (s.2 - s.1) (r.2 - r.1)) (crossZ (r.1 - s.1) (r.2 - r.1))
    (crossZ (r.1 - s.1) (s.2 - s.1))

private def proj (v p : IPt) : ℤ := v.1 * p.1 + v.2 * p.2

private def apartAlong (v : IPt) (s r : IPt × IPt) : Bool :=
  decide (max (proj v s.1) (proj v s.2) < min (proj v r.1) (proj v r.2)) ||
    decide (max (proj v r.1) (proj v r.2) < min (proj v s.1) (proj v s.2))

/-- Two segments are separated along one of four directions. -/
private def sepOK (s r : IPt × IPt) : Bool :=
  apartAlong (1, 0) s r || apartAlong (0, 1) s r || apartAlong (1, 1) s r ||
    apartAlong (1, -1) s r

/-- The relative position of two nodes in a row-and-column offset `dI - 1`, `dK - 1`. -/
private def vec (dI dK : ℕ) : IPt := base dI dK - base 1 1

/-- Adjacency read off the table for two slots at a given relative position. -/
private def localAdj (t u dI dK : ℕ) : Bool :=
  entries.contains (t, u, dI, dK) || entries.contains (u, t, 2 - dI, 2 - dK)

/-- The test of one relative position of two slots. -/
private def nearTest (t u dI dK : ℕ) : Bool :=
  (dI == 1 && dK == 1 && (t == u || clash t u)) ||
    (if localAdj t u dI dK then
      crossOK (shape t) (shift (shape u) (vec dI dK)) && decide (dirOf t ≠ dirOf u)
    else sepOK (shape t) (shift (shape u) (vec dI dK)))

private theorem near_all : ((List.range 8).all fun t => (List.range 8).all fun u =>
    (List.range 3).all fun dI => (List.range 3).all fun dK => nearTest t u dI dK) = true := by
  decide +kernel

private theorem near_check {t u dI dK : ℕ} (ht : t < 8) (hu : u < 8) (hI : dI < 3) (hK : dK < 3)
    (hne : ¬(dI = 1 ∧ dK = 1 ∧ (t = u ∨ clash t u = true))) :
    (localAdj t u dI dK = true → crossOK (shape t) (shift (shape u) (vec dI dK)) = true ∧
        dirOf t ≠ dirOf u) ∧
      (localAdj t u dI dK = false → sepOK (shape t) (shift (shape u) (vec dI dK)) = true) := by
  have h := near_all
  simp only [List.all_eq_true, List.mem_range] at h
  have h1 := h t ht u hu dI hI dK hK
  simp only [nearTest, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with ⟨⟨h1, h2⟩, h3⟩ | h1
  · exact absurd ⟨h1, h2, h3⟩ hne
  · constructor
    · intro hl
      simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1
    · intro hl
      simpa [hl] using h1

private theorem shape_check {t : ℕ} (ht : t < 8) : (shape t).1.1 < (shape t).2.1 ∧
    (shape t).2.2 - (shape t).1.2 = slopeZ (dirOf t) * ((shape t).2.1 - (shape t).1.1) ∧
    -5 ≤ (shape t).1.1 ∧ (shape t).2.1 ≤ 31 ∧ -15 ≤ (shape t).1.2 ∧ (shape t).1.2 ≤ 11 ∧
    -15 ≤ (shape t).2.2 ∧ (shape t).2.2 ≤ 11 := by
  interval_cases t <;> decide

/-! ### Real segments -/

private def toR (p : IPt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private def realSeg (s : IPt × IPt) : Set (ℝ × ℝ) := SimpleGraph.Segment (toR s.1) (toR s.2)

private theorem okParams_spec {den tn un : ℤ} (h : okParams den tn un = true) :
    (den : ℝ) ≠ 0 ∧ (0 ≤ (tn : ℝ) / den ∧ (tn : ℝ) / den ≤ 1) ∧
      (0 ≤ (un : ℝ) / den ∧ (un : ℝ) / den ≤ 1) := by
  simp only [okParams, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩ | ⟨h0, h1, h2, h3, h4⟩
  · have hd : (0 : ℝ) < den := by exact_mod_cast h0
    refine ⟨hd.ne', ⟨div_nonneg (by exact_mod_cast h1) hd.le, ?_⟩,
      ⟨div_nonneg (by exact_mod_cast h3) hd.le, ?_⟩⟩
    · rw [div_le_one hd]; exact_mod_cast h2
    · rw [div_le_one hd]; exact_mod_cast h4
  · have hd : (den : ℝ) < 0 := by exact_mod_cast h0
    refine ⟨hd.ne, ⟨div_nonneg_of_nonpos (by exact_mod_cast h1) hd.le, ?_⟩,
      ⟨div_nonneg_of_nonpos (by exact_mod_cast h3) hd.le, ?_⟩⟩
    · rw [div_le_one_of_neg hd]; exact_mod_cast h2
    · rw [div_le_one_of_neg hd]; exact_mod_cast h4

private theorem cramer (A1 A2 B1 B2 C1 C2 D1 D2 : ℝ)
    (h : (B1 - A1) * (D2 - C2) - (B2 - A2) * (D1 - C1) ≠ 0) :
    A1 + ((C1 - A1) * (D2 - C2) - (C2 - A2) * (D1 - C1)) /
        ((B1 - A1) * (D2 - C2) - (B2 - A2) * (D1 - C1)) * (B1 - A1) =
      C1 + ((C1 - A1) * (B2 - A2) - (C2 - A2) * (B1 - A1)) /
        ((B1 - A1) * (D2 - C2) - (B2 - A2) * (D1 - C1)) * (D1 - C1) ∧
    A2 + ((C1 - A1) * (D2 - C2) - (C2 - A2) * (D1 - C1)) /
        ((B1 - A1) * (D2 - C2) - (B2 - A2) * (D1 - C1)) * (B2 - A2) =
      C2 + ((C1 - A1) * (B2 - A2) - (C2 - A2) * (B1 - A1)) /
        ((B1 - A1) * (D2 - C2) - (B2 - A2) * (D1 - C1)) * (D2 - C2) := by
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div' _ _ _ h, add_div' _ _ _ h]
    congr 1
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, add_div' _ _ _ h, add_div' _ _ _ h]
    congr 1
    ring

private theorem crossOK_meet {s r : IPt × IPt} (h : crossOK s r = true) :
    (realSeg s ∩ realSeg r).Nonempty := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := s
  obtain ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ := r
  obtain ⟨hne, ht, hu⟩ := okParams_spec h
  simp only [crossZ, Prod.fst_sub, Prod.snd_sub] at hne ht hu
  push_cast at hne ht hu
  obtain ⟨e1, e2⟩ := cramer _ _ _ _ _ _ _ _ hne
  refine ⟨(_, _), ⟨_, ht.1, ht.2, rfl, rfl⟩, ⟨_, hu.1, hu.2, ?_, ?_⟩⟩
  · exact e1
  · exact e2

private theorem proj_mem {v : IPt} {a b : IPt} {p : ℝ × ℝ}
    (hp : p ∈ SimpleGraph.Segment (toR a) (toR b)) :
    (min (proj v a) (proj v b) : ℝ) ≤ v.1 * p.1 + v.2 * p.2 ∧
      v.1 * p.1 + v.2 * p.2 ≤ (max (proj v a) (proj v b) : ℝ) := by
  obtain ⟨t, h0, h1, hx, hy⟩ := hp
  have e : (v.1 : ℝ) * p.1 + v.2 * p.2 = (1 - t) * (proj v a : ℝ) + t * (proj v b : ℝ) := by
    rw [hx, hy]; simp only [toR, proj]; push_cast; ring
  rw [e]
  constructor
  · nlinarith [min_le_left (proj v a : ℝ) (proj v b), min_le_right (proj v a : ℝ) (proj v b)]
  · nlinarith [le_max_left (proj v a : ℝ) (proj v b), le_max_right (proj v a : ℝ) (proj v b)]

private theorem apart_empty {v : IPt} {s r : IPt × IPt} (h : apartAlong v s r = true) :
    realSeg s ∩ realSeg r = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hs hr
  have h1 := proj_mem (v := v) hs
  have h2 := proj_mem (v := v) hr
  simp only [apartAlong, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · have : max (proj v s.1 : ℝ) (proj v s.2) < min (proj v r.1 : ℝ) (proj v r.2) := by
      exact_mod_cast h
    linarith [h1.2, h2.1]
  · have : max (proj v r.1 : ℝ) (proj v r.2) < min (proj v s.1 : ℝ) (proj v s.2) := by
      exact_mod_cast h
    linarith [h1.1, h2.2]

private theorem sepOK_empty {s r : IPt × IPt} (h : sepOK s r = true) :
    realSeg s ∩ realSeg r = ∅ := by
  simp only [sepOK, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> exact apart_empty h

private theorem crossOK_shift (s r : IPt × IPt) (d : IPt) :
    crossOK (shift s d) (shift r d) = crossOK s r := by
  simp only [crossOK, shift, add_sub_add_right_eq_sub]

private theorem sepOK_shift (s r : IPt × IPt) (d : IPt) :
    sepOK (shift s d) (shift r d) = sepOK s r := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := s
  obtain ⟨⟨c1, c2⟩, ⟨e1, e2⟩⟩ := r
  obtain ⟨d1, d2⟩ := d
  simp only [sepOK, apartAlong, shift, proj, Prod.mk_add_mk]
  congr 1
  · congr 1
    · congr 1
      · congr 1 <;> apply decide_eq_decide.mpr <;> omega
      · congr 1 <;> apply decide_eq_decide.mpr <;> omega
    · congr 1 <;> apply decide_eq_decide.mpr <;> omega
  · congr 1 <;> apply decide_eq_decide.mpr <;> omega

/-! ### The drawing of the grid -/

/-- The segment of a node. -/
private def segOf (a : Node) : IPt × IPt := shift (shape a.2.2) (base a.1 a.2.1)

private theorem near_comm (p q : Node) : near p q = near q p := by
  simp only [near]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private theorem adj_local {p q : Node} (h : near p q = true) :
    adj p q = localAdj p.2.2 q.2.2 (q.1 + 1 - p.1) (q.2.1 + 1 - p.2.1) := by
  have h' : near q p = true := by rw [near_comm]; exact h
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at h
  have e1 : 2 - (q.1 + 1 - p.1) = p.1 + 1 - q.1 := by omega
  have e2 : 2 - (q.2.1 + 1 - p.2.1) = p.2.1 + 1 - q.2.1 := by omega
  simp only [adj, link, localAdj, e1, e2, h', Bool.true_and]
  have h'' : near p q = true := by simp only [near, Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [h'', Bool.true_and]

private theorem seg_rel {p q : Node} (h : near p q = true) :
    segOf q = shift (shift (shape q.2.2) (vec (q.1 + 1 - p.1) (q.2.1 + 1 - p.2.1)))
      (base p.1 p.2.1) := by
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [segOf, shift, vec, base, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub]
  omega

private theorem near_geom {p q : Node} (hp : p.2.2 < 8) (hq : q.2.2 < 8) (h : near p q = true)
    (hne : ¬(p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2 = q.2.2 ∨ clash p.2.2 q.2.2 = true))) :
    (adj p q = true → (realSeg (segOf p) ∩ realSeg (segOf q)).Nonempty ∧
        dirOf p.2.2 ≠ dirOf q.2.2) ∧
      (adj p q = false → realSeg (segOf p) ∩ realSeg (segOf q) = ∅) := by
  have hn := h
  simp only [near, Bool.and_eq_true, decide_eq_true_eq] at hn
  have hc := near_check hp hq (show q.1 + 1 - p.1 < 3 by omega)
    (show q.2.1 + 1 - p.2.1 < 3 by omega) (by
      rintro ⟨h1, h2, h3⟩
      exact hne ⟨by omega, by omega, h3⟩)
  rw [adj_local h, seg_rel h]
  have e : segOf p = shift (shape p.2.2) (base p.1 p.2.1) := rfl
  rw [e]
  constructor
  · intro hl
    obtain ⟨h1, h2⟩ := hc.1 hl
    refine ⟨crossOK_meet ?_, h2⟩
    rw [crossOK_shift]
    exact h1
  · intro hl
    apply sepOK_empty
    rw [sepOK_shift]
    exact hc.2 hl

private theorem far_geom {p q : Node} (hp : p.2.2 < 8) (hq : q.2.2 < 8) (h : near p q = false) :
    realSeg (segOf p) ∩ realSeg (segOf q) = ∅ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := shape_check hp
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := shape_check hq
  simp only [near, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  by_cases hK : p.2.1 + 2 ≤ q.2.1 ∨ q.2.1 + 2 ≤ p.2.1
  · apply apart_empty (v := (1, 0))
    simp only [apartAlong, proj, segOf, shift, base, Prod.fst_add, Prod.snd_add, one_mul,
      zero_mul, add_zero, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · apply apart_empty (v := (0, 1))
    simp only [apartAlong, proj, segOf, shift, base, Prod.fst_add, Prod.snd_add, one_mul,
      zero_mul, zero_add, Bool.or_eq_true, decide_eq_true_eq]
    omega

private theorem meet_iff {p q : Node} (hp : p.2.2 < 8) (hq : q.2.2 < 8) (hpq : p ≠ q)
    (hcl : p.1 = q.1 → p.2.1 = q.2.1 → clash p.2.2 q.2.2 = false) :
    ((realSeg (segOf p) ∩ realSeg (segOf q)).Nonempty ↔ adj p q = true) ∧
      (adj p q = true → dirOf p.2.2 ≠ dirOf q.2.2) := by
  cases hn : near p q
  · have ha : adj p q = false := by
      simp only [adj, link, hn, Bool.false_and, Bool.false_or]
      rw [near_comm, hn, Bool.false_and]
    rw [far_geom hp hq hn, ha]
    simp
  · have hne : ¬(p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ (p.2.2 = q.2.2 ∨ clash p.2.2 q.2.2 = true)) := by
      rintro ⟨h1, h2, h3 | h3⟩
      · exact hpq (Prod.ext h1 (Prod.ext h2 h3))
      · rw [hcl h1 h2] at h3; exact Bool.false_ne_true h3
    have hg := near_geom hp hq hn hne
    refine ⟨⟨fun hm => ?_, fun ha => (hg.1 ha).1⟩, fun ha => (hg.1 ha).2⟩
    by_contra ha
    rw [hg.2 (by simpa using ha)] at hm
    exact Set.not_nonempty_empty hm

private theorem slopeZ_inj {c d : Fin 3} (h : (slopeZ c : ℝ) = slopeZ d) : c = d := by
  have h' : slopeZ c = slopeZ d := by exact_mod_cast h
  have key : ∀ c d : Fin 3, slopeZ c = slopeZ d → c = d := by decide
  exact key c d h'

/-- The grid drawn by `segOf` is a PURE-3-DIR graph. -/
theorem isPureKDirGraph_of_nodes {v : List Node} (hd : v.Nodup) (hs : ∀ a ∈ v, a.2.2 < 8)
    (hc : ∀ a ∈ v, ∀ c ∈ v, a.1 = c.1 → a.2.1 = c.2.1 → clash a.2.2 c.2.2 = false)
    (G : SimpleGraph (Fin v.length)) (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ adj v[i] v[j] = true) :
    IsPureKDirGraph 3 G := by
  have hne : ∀ i j : Fin v.length, i ≠ j → v[i] ≠ v[j] := fun i j hij h =>
    hij (Fin.ext ((List.Nodup.getElem_inj_iff hd).mp h))
  have hmem : ∀ i : Fin v.length, v[i] ∈ v := fun i => List.getElem_mem i.isLt
  refine ⟨fun c => (slopeZ c : ℝ), fun i => toR (segOf v[i]).1, fun i => toR (segOf v[i]).2,
    fun i => dirOf v[i].2.2, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨h1, h2, -⟩ := shape_check (hs _ (hmem i))
    simp only [toR, segOf, shift, Prod.fst_add, Prod.snd_add]
    constructor
    · exact_mod_cast (by omega : (shape v[i].2.2).1.1 + (base v[i].1 v[i].2.1).1 <
        (shape v[i].2.2).2.1 + (base v[i].1 v[i].2.1).1)
    · push_cast
      have h2' : ((shape v[i].2.2).2.2 : ℝ) - (shape v[i].2.2).1.2 =
          slopeZ (dirOf v[i].2.2) * ((shape v[i].2.2).2.1 - (shape v[i].2.2).1.1) := by
        exact_mod_cast h2
      linarith
  · intro i j hij hsl
    have hdir := slopeZ_inj hsl
    obtain ⟨hm, hd'⟩ := meet_iff (hs _ (hmem i)) (hs _ (hmem j))
      (hne i j hij) (hc _ (hmem i) _ (hmem j))
    by_contra hx
    have hx' : (realSeg (segOf v[i]) ∩ realSeg (segOf v[j])).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hx
    exact hd' (hm.mp hx') hdir
  · intro i j hij
    rw [hG]
    obtain ⟨hm, -⟩ := meet_iff (hs _ (hmem i)) (hs _ (hmem j))
      (hne i j hij) (hc _ (hmem i) _ (hmem j))
    exact ⟨fun h => hm.mpr h.2, fun h => ⟨hij, hm.mp h⟩⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPureThreeDir.Internal
