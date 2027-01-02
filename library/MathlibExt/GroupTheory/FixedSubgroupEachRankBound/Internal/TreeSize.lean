/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Registers
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls

/-!
# The size of a tree with an action of a free group

The edges of the path between two edges, and trees of the free group of rank `n` in which the
paths between the edges `(1, j)` and `(s, j')`, for `s` of length at most one, stay near `1`.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Tree

section General

variable {G : Type} [Group G] {V J : Type} [MulAction G V] (T : Tree G V J)

/-- The edges of the path between two edges, both included. -/
@[expose] public def pth (a b : G × J) : Set (G × J) :=
  {e | e = a ∨ e = b ∨ T.sd e (T.src a) ≠ T.sd e (T.src b)}

variable {T}

-- The path between two edges contains the first edge.
public theorem left_mem_pth (a b : G × J) : a ∈ T.pth a b := Or.inl rfl

-- The path between two edges contains the last edge.
public theorem right_mem_pth (a b : G × J) : b ∈ T.pth a b := Or.inr (Or.inl rfl)

-- All ends of another edge lie on the same side of an edge.
public theorem sd_at {e a : G × J} {x : V} (h : T.At a x) (hne : a ≠ e) :
    T.sd e x = T.sd e (T.src a) := by
  rcases h with h | h
  · rw [h]
  · rw [← h, T.sd_eq hne]

-- The path between the first and the last edge of a path consists of the edges of the path.
public theorem pth_eq {a b : G × J} {x y : V} (h1 : T.Dir x y a) (h2 : T.Dir y x b) :
    T.pth a b = T.sep x y := by
  ext e
  simp only [pth, Set.mem_ofPred_eq]
  by_cases ha : e = a
  · subst ha; exact iff_of_true (Or.inl rfl) h1.2
  by_cases hb : e = b
  · subst hb; exact iff_of_true (Or.inr (Or.inl rfl)) (by rw [T.sep_comm]; exact h2.2)
  rw [T.mem_sep, sd_at h1.1 (Ne.symm ha), sd_at h2.1 (Ne.symm hb)]
  simp [ha, hb]

-- The path between two edges does not depend on their order.
public theorem pth_comm (a b : G × J) : T.pth a b = T.pth b a := by
  ext e; simp only [pth, Set.mem_ofPred_eq, ne_comm]; tauto

-- The path between two edges is contained in the paths from them to a third edge.
public theorem pth_triangle (a b c : G × J) : T.pth a c ⊆ T.pth a b ∪ T.pth b c := by
  intro e he
  simp only [pth, Set.mem_union, Set.mem_ofPred_eq] at he ⊢
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨h1, h2, h3⟩, -, h5, h6⟩ := hcon
  rcases he with he | he | he
  · exact h1 he
  · exact h5 he
  · exact he (h3.trans h6)

private theorem mem_pth_smul (g : G) (a b e : G × J) :
    (g * e.1, e.2) ∈ T.pth (g * a.1, a.2) (g * b.1, b.2) ↔ e ∈ T.pth a b := by
  simp only [pth, Set.mem_ofPred_eq, src_smul, sd_smul, Prod.ext_iff, mul_right_inj]

-- There are finitely many edges on the path between two edges.
public theorem pth_finite (a b : G × J) : (T.pth a b).Finite := by
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  rw [pth_eq h1 h2]; exact T.sep_finite x y

-- A vertex between two edges sees the first one in the direction of an edge between them.
public theorem dirE_mem_pth {a b : G × J} {v : V} (h : v ∈ T.mid a b) :
    T.dirE v a ∈ T.pth a b := by
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  have hv := (mid_iff h1 h2).1 h
  have hd := hv.dirs h1 h2
  rw [pth_eq h1 h2]
  have := hv.1 (by rw [T.sep_comm]; exact hd.1.2 : T.dirE v a ∈ T.sep x v)
  exact this

-- A vertex between two edges sees the second one in the direction of an edge between them.
public theorem dirE_mem_pth' {a b : G × J} {v : V} (h : v ∈ T.mid a b) :
    T.dirE v b ∈ T.pth a b := by
  rw [pth_comm]; exact dirE_mem_pth (by rwa [mid_comm])

-- Two edges have at most as many vertices between them as edges on their path.
public theorem ncard_mid_le (a b : G × J) : (T.mid a b).ncard ≤ (T.pth a b).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun v => T.dirE v b) (fun v hv => dirE_mem_pth' hv) ?_
    (pth_finite a b)
  intro v hv w hw hvw
  simp only at hvw
  obtain ⟨x, y, h1, h2⟩ := T.exists_window a b
  have hv1 := (mid_iff h1 h2).1 hv
  have hw1 := (mid_iff h1 h2).1 hw
  have hv2 := (hv1.dirs h1 h2).2
  have hw2 := (hw1.dirs h1 h2).2
  rw [← hvw] at hw2
  by_contra hne
  rcases btw_total hv1.1 hw1.1 with h | h
  · -- `v` is before `w`
    have h3 : T.Btw v w y := Btw.right_of_left hw1.1 h
    have h4 := hv2.of_btw h3 (Ne.symm hne)
    exact Set.disjoint_left.1 h3.disjoint h4.2 hw2.2
  · have h3 : T.Btw w v y := Btw.right_of_left hv1.1 h
    have h4 := hw2.of_btw h3 hne
    exact Set.disjoint_left.1 h3.disjoint h4.2 hv2.2

end General

section Free

variable {n : ℕ} {V J : Type} [MulAction (FreeGroup (Fin n)) V] (T : Tree (FreeGroup (Fin n)) V J)

/-- The edges on the paths from `(1, j)` to `(s, j')`, for `s` of length at most one, have group
elements of length at most `N`. -/
@[expose] public def Size (N : ℕ) : Prop :=
  ∀ (j j' : J) (s : FreeGroup (Fin n)), s.norm ≤ 1 → ∀ e ∈ T.pth (1, j) (s, j'), e.1.norm ≤ N

variable {T} {N : ℕ}

private theorem Size.aux (h : T.Size N) (k : ℕ) : ∀ x : FreeGroup (Fin n), x.norm ≤ k →
    ∀ (j j' : J), ∀ e ∈ T.pth (1, j) (x, j'), e.1.norm ≤ N + k := by
  induction k with
  | zero => intro x hx j j' e he; exact h j j' x (by omega) e he
  | succ k ih =>
    intro x hx j j' e he
    rcases List.eq_nil_or_concat x.toWord with h0 | ⟨L, y, hL⟩
    · have : x = 1 := by rw [← FreeGroup.mk_toWord (x := x), h0]; rfl
      subst this
      exact (h j j' 1 (by simp) e he).trans (by omega)
    · have hx1 : x = FreeGroup.mk L * FreeGroup.mk [y] := by
        rw [← FreeGroup.mk_toWord (x := x), hL, List.concat_eq_append, FreeGroup.mul_mk]
      have hL1 : (FreeGroup.mk L).norm ≤ k := by
        have h1 : L.length + 1 = x.norm := by rw [FreeGroup.norm, hL]; simp
        have h2 := norm_mk_le (L₁ := L)
        omega
      have hy : (FreeGroup.mk [y]).norm ≤ 1 := by simpa using norm_mk_le (L₁ := [y])
      rcases T.pth_triangle (1, j) (FreeGroup.mk L, j) (x, j') he with h1 | h1
      · exact (ih _ hL1 _ _ e h1).trans (by omega)
      · have h2 := (T.mem_pth_smul (FreeGroup.mk L)⁻¹ (FreeGroup.mk L, j) (x, j') e).2 h1
        simp only [inv_mul_cancel, hx1, inv_mul_cancel_left] at h2
        have h3 := h _ _ _ hy _ h2
        have h4 := norm_mul_le (FreeGroup.mk L) ((FreeGroup.mk L)⁻¹ * e.1)
        rw [mul_inv_cancel_left] at h4
        simp only at h3
        omega

-- If `T.Size N` holds, the distance in the group from the first edge of a path to any of its edges
-- is at most `N` plus the distance to the last edge.
public theorem Size.norm_le (h : T.Size N) {a b e : FreeGroup (Fin n) × J} (he : e ∈ T.pth a b) :
    (a.1⁻¹ * e.1).norm ≤ N + (a.1⁻¹ * b.1).norm := by
  have h2 := (T.mem_pth_smul a.1⁻¹ a b e).2 he
  rw [inv_mul_cancel] at h2
  exact h.aux _ _ le_rfl _ _ _ h2

-- If `T.Size N` holds, the registers between two edges are at most twice the sum of `N` and the
-- distance of these edges in the group.
public theorem Size.regE_le (h : T.Size N) (v : V) (a b : FreeGroup (Fin n) × J) :
    T.regE v a b ≤ 2 * (N + (a.1⁻¹ * b.1).norm) := by
  by_cases hv : v ∈ T.mid a b
  · have h1 := h.norm_le (dirE_mem_pth hv)
    have h2 := h.norm_le (dirE_mem_pth' hv)
    have h3 := norm_mul_le ((a.1⁻¹ * (T.dirE v a).1)⁻¹) (a.1⁻¹ * (T.dirE v b).1)
    rw [norm_inv_eq] at h3
    have h4 : (a.1⁻¹ * (T.dirE v a).1)⁻¹ * (a.1⁻¹ * (T.dirE v b).1) =
      (T.dirE v a).1⁻¹ * (T.dirE v b).1 := by group
    rw [h4] at h3
    unfold regE
    omega
  · rw [regE_eq_zero (by simpa [mem_mid] using hv)]; omega

-- If `T.Size N` holds with finitely many orbits of edges, the number of edges on the path between
-- two edges is bounded in terms of `N`, the number of orbits and the distance of the two edges in
-- the group.
public theorem Size.ncard_pth_le [Fintype J] (h : T.Size N) {a b : FreeGroup (Fin n) × J} {k : ℕ}
    (hk : (a.1⁻¹ * b.1).norm ≤ k) :
    (T.pth a b).ncard ≤ (2 * n + 1) ^ (N + k) * Fintype.card J := by
  classical
  have hf := MetaMathlibExt.FreeGroupBall.Internal.ball_finite n (N + k)
  have h1 : (T.pth a b).ncard ≤ ({g : FreeGroup (Fin n) | g.norm ≤ N + k} ×ˢ
      (Set.univ : Set J)).ncard := by
    refine Set.ncard_le_ncard_of_injOn (fun e => (a.1⁻¹ * e.1, e.2)) (fun e he => ?_) ?_
      (hf.prod Set.finite_univ)
    · exact ⟨(h.norm_le he).trans (by omega), trivial⟩
    · intro e _ e' _ hee
      simp only [Prod.mk.injEq, mul_right_inj] at hee
      exact Prod.ext hee.1 hee.2
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card] at h1
  exact h1.trans (Nat.mul_le_mul_right _ (MetaMathlibExt.FreeGroupBall.Internal.ncard_norm_le _ _))

end Free

end Tree

end MetaMathlibExt.FreeSplitting.Internal
