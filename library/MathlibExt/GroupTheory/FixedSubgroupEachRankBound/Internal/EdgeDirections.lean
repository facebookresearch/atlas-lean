/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Directions
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.IllegalTurns

/-!
# Directions towards edges

Every vertex of a tree sees every edge in one direction. The vertices strictly between two edges
are those that see them in different directions.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

variable {G : Type} [Group G]

namespace Tree

variable {V J : Type} [MulAction G V] (T : Tree G V J)

/-- The end of an edge which is farther from a vertex. -/
@[expose] public def far (v : V) (e : G × J) : V := if T.sd e v then T.src e else T.tgt e

-- An edge separates a vertex from the far end of the edge.
public theorem mem_sep_far (v : V) (e : G × J) : e ∈ T.sep v (T.far v e) := by
  rw [mem_sep, far]
  cases h : T.sd e v
  · rw [ite_eq_right (by simp), sd_tgt]; decide
  · rw [ite_eq_left rfl, sd_src]; decide

-- The far end of an edge is an end of the edge.
public theorem at_far (v : V) (e : G × J) : T.At e (T.far v e) := by
  unfold far; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {T}

-- The far end is the end separated by the edge.
public theorem far_eq {v x : V} {e : G × J} (hx : T.At e x) (h : e ∈ T.sep v x) :
    T.far v e = x := by
  unfold far
  rw [mem_sep] at h
  rcases hx with rfl | rfl
  · rw [sd_src] at h
    rw [ite_eq_left (by cases h' : T.sd e v <;> simp_all)]
  · rw [sd_tgt] at h
    rw [ite_eq_right (by cases h' : T.sd e v <;> simp_all)]

variable (T) in
/-- The direction of an edge seen from a vertex. -/
public noncomputable def dirE (v : V) (e : G × J) : G × J :=
  (T.exists_dir (z := v) (w := T.far v e) (fun h => by
    have := T.mem_sep_far v e
    rw [← h, sep_self] at this; exact this)).choose

-- The direction towards an edge is the direction towards its far end.
public theorem dir_far (v : V) (e : G × J) : T.Dir v (T.far v e) (T.dirE v e) :=
  (T.exists_dir (z := v) (w := T.far v e) (fun h => by
    have := T.mem_sep_far v e
    rw [← h, sep_self] at this; exact this)).choose_spec

-- The direction towards an edge is an edge at the vertex.
public theorem dirE_at (v : V) (e : G × J) : T.At (T.dirE v e) v := (dir_far v e).1

-- The far end of an edge of a path is on the path.
public theorem btw_far {v w : V} {e : G × J} (h : e ∈ T.sep v w) : T.Btw v (T.far v e) w := by
  obtain ⟨u, u', hj, h1, -, -, h4⟩ := exists_ends h
  have : e ∈ T.sep v u' := by rw [h1.sep_eq]; exact Or.inr (by rw [hj.sep]; rfl)
  rw [far_eq hj.symm.at_left this]; exact h4

-- A vertex is never the far end of an edge seen from it.
public theorem far_ne (v : V) (e : G × J) : T.far v e ≠ v := (dir_far v e).ne.symm

-- The direction of an edge on a path from `v` is the first edge of the path.
public theorem dirE_of_mem {v w : V} {e a : G × J} (h : e ∈ T.sep v w) (ha : T.Dir v w a) :
    T.dirE v e = a := (dir_far v e).unique (ha.of_btw (btw_far h) (far_ne v e))

private theorem dir_of_mem {v w : V} {e : G × J} (h : e ∈ T.sep v w) : T.Dir v w (T.dirE v e) :=
  (dir_far v e).to_btw (btw_far h)

-- An edge at a vertex is its own direction.
public theorem dirE_self {v : V} {e : G × J} (h : T.At e v) : T.dirE v e = e := by
  obtain ⟨y, hy⟩ := h.exists_joins
  exact dirE_of_mem (w := y) (by rw [hy.sep]; rfl) ⟨h, by rw [hy.sep]; rfl⟩

-- The far end of a translated edge is the translated far end.
public theorem far_smul (g : G) (v : V) (e : G × J) :
    T.far (g • v) (g * e.1, e.2) = g • T.far v e := by
  refine far_eq ((T.at_far v e).smul g) ?_
  rw [mem_sep_smul]; simpa using T.mem_sep_far v e

variable (T) in
/-- The vertices strictly between two edges. -/
@[expose] public def mid (a b : G × J) : Set V := {v | T.dirE v a ≠ T.dirE v b}

-- The vertices between two edges are those that see them in different directions.
public theorem mem_mid {a b : G × J} {v : V} : v ∈ T.mid a b ↔ T.dirE v a ≠ T.dirE v b := Iff.rfl

-- The vertices between two edges do not depend on the order of the edges.
public theorem mid_comm (a b : G × J) : T.mid a b = T.mid b a := by
  ext v; exact ne_comm

-- No vertex is strictly between an edge and itself.
public theorem mid_self (a : G × J) : T.mid a a = ∅ := by
  ext v; simp [mem_mid]

-- An inner vertex of a path sees its first and last edges in the directions of the ends.
public theorem Inner.dirs {x v y : V} {a b : G × J} (hv : T.Inner x v y) (ha : T.Dir x y a)
    (hb : T.Dir y x b) : T.Dir v x (T.dirE v a) ∧ T.Dir v y (T.dirE v b) := by
  constructor
  · refine dir_of_mem ?_
    rw [sep_comm]; exact (ha.of_btw hv.1 hv.2.1).2
  · refine dir_of_mem ?_
    rw [sep_comm]; exact (hb.of_btw hv.1.symm hv.2.2).2

private theorem far_eq_of_mid {a b : G × J} {x y v : V} (h1 : T.Dir x y a) (h2 : T.Dir y x b)
    (hv : T.dirE v a ≠ T.dirE v b) : T.far v a = x := by
  have hab : a ≠ b := by rintro rfl; exact hv rfl
  refine far_eq h1.1 ?_
  by_contra hax
  have hay : a ∈ T.sep v y := by
    have := h1.2
    rw [mem_sep, not_not] at hax
    rw [mem_sep] at this ⊢
    rwa [hax]
  have hby : b ∈ T.sep v y := by
    by_contra hby
    have hbx : b ∈ T.sep x v := by
      have := h2.2
      rw [mem_sep, not_not] at hby
      rw [mem_sep] at this ⊢
      rw [hby]; exact this.symm
    have h3 := dirE_of_mem (v := x) (by rw [sep_comm]; exact h2.2) h1
    have h4 := (dir_of_mem hbx).2
    rw [h3, sep_comm] at h4
    exact hax h4
  exact hv ((dirE_of_mem hay (dir_of_mem hay)).trans
    ((dir_of_mem hay).unique (dir_of_mem hby)))

-- The vertices strictly between the first and the last edge of a path are its inner vertices.
public theorem mid_iff {a b : G × J} {x y v : V} (h1 : T.Dir x y a) (h2 : T.Dir y x b) :
    v ∈ T.mid a b ↔ T.Inner x v y := by
  constructor
  · intro hv
    have h5 := dir_far (T := T) v a
    have h6 := dir_far (T := T) v b
    rw [far_eq_of_mid h1 h2 hv] at h5
    rw [far_eq_of_mid h2 h1 (Ne.symm hv)] at h6
    exact (inner_iff h5 h6).2 hv
  · intro hv
    obtain ⟨h3, h4⟩ := hv.dirs h1 h2
    exact h3.ne_of_btw h4 hv.1

-- Two edges are the first and the last edge of a path.
public theorem exists_window (T : Tree G V J) (a b : G × J) :
    ∃ x y, T.Dir x y a ∧ T.Dir y x b := by
  by_cases hab : a = b
  · subst hab
    have hj : T.Joins a (T.src a) (T.tgt a) := Or.inl ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨hj.at_left, by rw [hj.sep]; rfl⟩, ⟨hj.symm.at_left, by rw [hj.symm.sep]; rfl⟩⟩
  · have hsa : ∀ {a b : G × J}, a ≠ b → ∀ p, T.At b p → a ∈ T.sep p (T.far (T.src b) a) := by
      intro a b hab p hp
      have h1 := T.mem_sep_far (T.src b) a
      have h2 := T.sd_eq (e := a) (e' := b) (Ne.symm hab)
      rw [mem_sep] at h1 ⊢
      rcases hp with rfl | rfl
      · exact h1
      · rwa [← h2]
    have hya : T.At b (T.far (T.src a) b) := T.at_far _ _
    have hxa : T.At a (T.far (T.src b) a) := T.at_far _ _
    exact ⟨_, _, ⟨hxa, by rw [sep_comm]; exact hsa hab _ hya⟩,
      ⟨hya, by rw [sep_comm]; exact hsa (Ne.symm hab) _ hxa⟩⟩

-- Let `v` be a vertex between `a` and `b`, and let `c` be an edge on the path from `v` to the far
-- end of `b`. Every vertex between the direction of `b` at `v` and `c` is another vertex between
-- `a` and `b`. It sees that direction in the same direction as `a`, and `c` in the same direction
-- as `b`.
public theorem mid_sub {a b c : G × J} {v w : V} (hv : v ∈ T.mid a b)
    (hc : c ∈ T.sep v (T.far v b)) (hw : w ∈ T.mid (T.dirE v b) c) :
    w ∈ T.mid a b ∧ T.dirE w (T.dirE v b) = T.dirE w a ∧ T.dirE w c = T.dirE w b ∧ w ≠ v := by
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  have hin := (mid_iff h1 h2).1 hv
  have hyv : T.far v b = y := far_eq_of_mid h2 h1 (Ne.symm hv)
  obtain ⟨hvx, hvy⟩ := hin.dirs h1 h2
  rw [hyv] at hc
  have hu := btw_far hc
  have hcv : T.Dir (T.far v c) v c := ⟨T.at_far v c, by rw [sep_comm]; exact T.mem_sep_far v c⟩
  have hBv : T.Dir v (T.far v c) (T.dirE v b) := hvy.of_btw hu (far_ne v c)
  have hw' := (mid_iff hBv hcv).1 hw
  obtain ⟨h3, h4⟩ := hw'.dirs hBv hcv
  obtain ⟨h5, h6⟩ := hw'.extend_right hu
  obtain ⟨h7, h8⟩ := h5.extend_left hin.1
  obtain ⟨h9, h10⟩ := h7.dirs h1 h2
  have e1 : T.dirE w (T.dirE v b) = T.dirE w a := (h3.to_btw h8.symm).unique h9
  have e2 : T.dirE w c = T.dirE w b := (h4.to_btw h6).unique h10
  exact ⟨(mid_iff h1 h2).2 h7, e1, e2, hw'.2.1⟩

-- There are finitely many vertices between two edges.
public theorem mid_finite (a b : G × J) : (T.mid a b).Finite := by
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  exact (T.finite_btw x y).subset fun v hv => ((mid_iff h1 h2).1 hv).1

end Tree

end MetaMathlibExt.FreeSplitting.Internal
