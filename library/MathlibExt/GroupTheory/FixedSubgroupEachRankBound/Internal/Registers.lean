/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeImages
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Balls

/-!
# Registers of turns in trees with an action of a free group

The register at a vertex between two edges is the distance, in the word metric, between the group
elements that carry representatives to the directions of these edges. Let `r` be a train track
representative with `r.Bounded N`. The register at a vertex `z` between edges on the images of `a`
and `b` is bounded in terms of `N`, the number of vertices between `a` and `b`, and a bound for the
registers at those of these vertices that are mapped to `z`. Conversely, `regE_le_image` bounds the
register at a vertex between `a` and `b`.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

variable {n : ℕ}

namespace Tree

variable {V J : Type} [MulAction (FreeGroup (Fin n)) V] (T : Tree (FreeGroup (Fin n)) V J)

/-- The register at the vertex `v` between the edges `a` and `b`. -/
@[expose] public noncomputable def regE (v : V) (a b : FreeGroup (Fin n) × J) : ℕ :=
  ((T.dirE v a).1⁻¹ * (T.dirE v b).1).norm

variable {T}

-- The register between edges in the same direction is zero.
public theorem regE_eq_zero {v : V} {a b : FreeGroup (Fin n) × J}
    (h : T.dirE v a = T.dirE v b) : T.regE v a b = 0 := by
  rw [regE, h, inv_mul_cancel, FreeGroup.norm_one]

-- The register does not depend on the order of the edges.
public theorem regE_comm (v : V) (a b : FreeGroup (Fin n) × J) : T.regE v a b = T.regE v b a := by
  rw [regE, ← norm_inv_eq, mul_inv_rev, inv_inv]; rfl

-- Registers at a vertex satisfy the triangle inequality.
public theorem regE_triangle (v : V) (a b c : FreeGroup (Fin n) × J) :
    T.regE v a c ≤ T.regE v a b + T.regE v b c := by
  have : (T.dirE v a).1⁻¹ * (T.dirE v c).1 =
      ((T.dirE v a).1⁻¹ * (T.dirE v b).1) * ((T.dirE v b).1⁻¹ * (T.dirE v c).1) := by group
  rw [regE, this]
  exact FreeGroup.norm_mul_le _ _

-- Registers depend only on the directions of the edges.
public theorem regE_congr {v : V} {a b a' b' : FreeGroup (Fin n) × J}
    (ha : T.dirE v a = T.dirE v a') (hb : T.dirE v b = T.dirE v b') :
    T.regE v a b = T.regE v a' b' := by rw [regE, regE, ha, hb]

end Tree

namespace Rep

variable {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} {r : Rep φ J}

/-- The number `N` bounds the lengths of the images of the generators under the automorphism and its
inverse, and the distance from `φ e.1` to the edges on the image of an edge `e`. -/
public structure Bounded (r : Rep φ J) (N : ℕ) : Prop where
  img : ∀ i, (φ (of i)).norm ≤ N
  inv : ∀ i, (φ.symm (of i)).norm ≤ N
  frame : ∀ e, ∀ d ∈ r.im e, ((φ e.1)⁻¹ * d.1).norm ≤ N

-- If `A` bounds the lengths of the images of the generators, then the automorphism lengthens
-- elements at most by the factor `A + 1`.
public theorem norm_apply_le {ψ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {A : ℕ}
    (hA : ∀ i, (ψ (of i)).norm ≤ A) (x : FreeGroup (Fin n)) :
    (ψ x).norm ≤ (A + 1) * x.norm :=
  (MetaMathlibExt.FreeGroupBall.Internal.norm_hom_le ψ.toMonoidHom hA x).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ A))

namespace Bounded

-- In this namespace `r.Bounded N` holds.
variable {N : ℕ} (hN : r.Bounded N)
include hN

private theorem norm_le_of_mem {e a b : FreeGroup (Fin n) × J} (ha : a ∈ r.im e)
    (hb : b ∈ r.im e) : (a.1⁻¹ * b.1).norm ≤ 2 * N := by
  have h1 := hN.frame e a ha
  have h2 := hN.frame e b hb
  have h3 : a.1⁻¹ * b.1 = ((φ e.1)⁻¹ * a.1)⁻¹ * ((φ e.1)⁻¹ * b.1) := by group
  rw [h3]
  refine (FreeGroup.norm_mul_le _ _).trans ?_
  rw [norm_inv_eq]; omega

-- The register between two edges on the image of one edge is at most `2 * N` at every vertex.
private theorem regE_edge_le {e a b : FreeGroup (Fin n) × J} (ha : a ∈ r.im e) (hb : b ∈ r.im e)
    (z : r.V) : r.T.regE z a b ≤ 2 * N := by
  by_cases h : r.T.dirE z a = r.T.dirE z b
  · rw [Tree.regE_eq_zero h]; exact Nat.zero_le _
  · -- `z` lies between the two edges, on the image of `e`
    obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
    have hz := (Tree.mid_iff h1 h2).1 h
    obtain ⟨h3, h4⟩ := hz.dirs h1 h2
    have hx := btw_of_at ha h1.1
    have hy := btw_of_at hb h2.1
    have hsub : r.T.sep x y ⊆ r.im e := by
      rcases Tree.btw_total hx hy with h5 | h5
      · rw [h5.sep_right]; exact Set.sdiff_subset.trans hy
      · rw [r.T.sep_comm, h5.sep_right]; exact Set.sdiff_subset.trans hx
    refine hN.norm_le_of_mem (e := e) (hsub ?_) (hsub ?_)
    · rw [hz.1.sep_eq, r.T.sep_comm x z]; exact Or.inl h3.2
    · rw [hz.1.sep_eq]; exact Or.inr h4.2

-- Let `c'` lie on the image of an edge `c` at `v`. At a vertex other than `r.f v`, the directions
-- of `c'` and of `r.f v` have distance at most `2 * N` in the group.
private theorem norm_dir_le {c c' d : FreeGroup (Fin n) × J} {v z : r.V} (hc : r.T.At c v)
    (hc' : c' ∈ r.im c) (hd : r.T.Dir z (r.f v) d) :
    ((r.T.dirE z c').1⁻¹ * d.1).norm ≤ 2 * N := by
  rw [im_eq hc.joins_far] at hc'
  by_cases hv : r.T.Btw (r.f v) z (r.f (r.T.far v c))
  · have hzd : d ∈ r.im c := by
      rw [im_eq hc.joins_far]
      exact hv (by rw [r.T.sep_comm]; exact hd.2)
    obtain ⟨u, u', hj, -, -, h1, h2⟩ := Tree.exists_ends hc'
    have hfar : r.T.dirE z c' ∈ r.im c := by
      have h3 := r.T.at_far z c'
      have h4 : r.T.Btw (r.f v) (r.T.far z c') (r.f (r.T.far v c)) := btw_of_at hc' h3
      have h5 := Tree.dir_far (T := r.T) z c'
      rw [im_eq hc.joins_far]
      rcases Tree.btw_total hv h4 with h6 | h6
      · have := h5.2
        rw [h6.sep_right] at this
        exact h4 this.1
      · have := h5.2
        rw [r.T.sep_comm, h6.sep_right] at this
        exact hv this.1
    exact hN.norm_le_of_mem hfar hzd
  · have := (Tree.dirE_of_not_btw hv hc').unique hd
    rw [this, inv_mul_cancel, FreeGroup.norm_one]; exact Nat.zero_le _

omit hN in
private theorem frame_drv {v : r.V} {a b : FreeGroup (Fin n) × J} :
    (r.drv v a).1⁻¹ * (r.drv v b).1 = ((φ a.1)⁻¹ * (r.drv v a).1)⁻¹ *
      (φ (a.1⁻¹ * b.1) * ((φ b.1)⁻¹ * (r.drv v b).1)) := by
  rw [_root_.map_mul, _root_.map_inv]; group

-- For a train track map, the register of the derivatives of two edges at a vertex is bounded in
-- terms of `N` and that of the edges.
public theorem norm_drv_le (h : r.IsTrainTrack) {v : r.V} {a b : FreeGroup (Fin n) × J}
    (ha : r.T.At a v) (hb : r.T.At b v) :
    ((r.drv v a).1⁻¹ * (r.drv v b).1).norm ≤ 2 * N + (N + 1) * (a.1⁻¹ * b.1).norm := by
  have h1 := hN.frame a _ (h.drv_mem ha)
  have h2 := hN.frame b _ (h.drv_mem hb)
  have h3 := norm_apply_le (ψ := φ) hN.img (a.1⁻¹ * b.1)
  rw [frame_drv]
  refine (FreeGroup.norm_mul_le _ _).trans ?_
  rw [norm_inv_eq]
  have := FreeGroup.norm_mul_le (φ (a.1⁻¹ * b.1)) ((φ b.1)⁻¹ * (r.drv v b).1)
  omega

-- For a train track map, the register of two edges at a vertex is bounded in terms of `N` and that
-- of their derivatives.
public theorem norm_le_drv (h : r.IsTrainTrack) {v : r.V} {a b : FreeGroup (Fin n) × J}
    (ha : r.T.At a v) (hb : r.T.At b v) :
    (a.1⁻¹ * b.1).norm ≤ (N + 1) * (2 * N + ((r.drv v a).1⁻¹ * (r.drv v b).1).norm) := by
  have h1 := hN.frame a _ (h.drv_mem ha)
  have h2 := hN.frame b _ (h.drv_mem hb)
  have h4 : φ (a.1⁻¹ * b.1) = ((φ a.1)⁻¹ * (r.drv v a).1) *
      (((r.drv v a).1⁻¹ * (r.drv v b).1) * ((φ b.1)⁻¹ * (r.drv v b).1)⁻¹) := by
    rw [_root_.map_mul, _root_.map_inv]; group
  have h3 := norm_apply_le (ψ := φ.symm) hN.inv (φ (a.1⁻¹ * b.1))
  rw [φ.symm_apply_apply] at h3
  refine h3.trans (Nat.mul_le_mul_left _ ?_)
  rw [h4]
  refine (FreeGroup.norm_mul_le _ _).trans ?_
  have h5 := FreeGroup.norm_mul_le ((r.drv v a).1⁻¹ * (r.drv v b).1)
    ((φ b.1)⁻¹ * (r.drv v b).1)⁻¹
  rw [norm_inv_eq] at h5
  omega

-- Let `a` and `b` be edges at `v`, and let `K` bound their register in case `v` is mapped to `z`.
-- For a train track map, edges on the images of `a` and `b` have register at most
-- `4 * N + (N + 1) * K` at `z`.
private theorem regE_turn_le (h : r.IsTrainTrack) {v z : r.V} {a b a' b' : FreeGroup (Fin n) × J}
    {K : ℕ} (ha : r.T.At a v) (hb : r.T.At b v) (ha' : a' ∈ r.im a) (hb' : b' ∈ r.im b)
    (hK : r.f v = z → (a.1⁻¹ * b.1).norm ≤ K) :
    r.T.regE z a' b' ≤ 4 * N + (N + 1) * K := by
  by_cases hz : r.f v = z
  · subst hz
    rw [Tree.regE, h.dirE_drv ha ha', h.dirE_drv hb hb']
    have h1 := hN.norm_drv_le h ha hb
    have h2 := Nat.mul_le_mul_left (N + 1) (hK rfl)
    omega
  · obtain ⟨d, hd⟩ := r.T.exists_dir (Ne.symm hz)
    have h1 := hN.norm_dir_le ha ha' hd
    have h2 := hN.norm_dir_le hb hb' hd
    have h3 : (r.T.dirE z a').1⁻¹ * (r.T.dirE z b').1 =
        ((r.T.dirE z a').1⁻¹ * d.1) * ((r.T.dirE z b').1⁻¹ * d.1)⁻¹ := by group
    rw [Tree.regE, h3]
    refine (FreeGroup.norm_mul_le _ _).trans ?_
    rw [norm_inv_eq]; omega

-- For a train track map, the register at `z` between edges on the images of `a` and `b` is bounded
-- in terms of `N`, the number of vertices between `a` and `b`, and a bound `K` for the registers at
-- those of these vertices that are mapped to `z`.
public theorem regE_image_le (h : r.IsTrainTrack) {z : r.V} {K : ℕ}
    {a b a' b' : FreeGroup (Fin n) × J} (ha' : a' ∈ r.im a) (hb' : b' ∈ r.im b)
    (hK : ∀ v ∈ r.T.mid a b, r.f v = z → r.T.regE v a b ≤ K) :
    r.T.regE z a' b' ≤ 2 * N + (r.T.mid a b).ncard * (4 * N + (N + 1) * K) := by
  generalize hm : (r.T.mid a b).ncard = m
  induction m using Nat.strong_induction_on generalizing a a' with
  | _ m ih =>
    by_cases hab : a = b
    · subst hab
      exact (hN.regE_edge_le ha' hb' z).trans (Nat.le_add_right _ _)
    obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
    set x₁ := r.T.far x a with hx₁
    have hj : r.T.Joins a x x₁ := h1.1.joins_far
    have hx₁y : x₁ ≠ y := by
      intro h'
      apply hab
      have h3 : r.T.Dir y x a := ⟨h' ▸ hj.symm.at_left, by
        rw [← h', hj.symm.sep]; rfl⟩
      exact h3.unique h2
    have hin : r.T.Inner x x₁ y := ⟨hj.btw_of_dir h1, hj.ne.symm, hx₁y⟩
    have hmid : x₁ ∈ r.T.mid a b := (Tree.mid_iff h1 h2).2 hin
    have e1 : r.T.dirE x₁ a = a := Tree.dirE_self hj.symm.at_left
    set c := r.T.dirE x₁ b with hc
    have hcat : r.T.At c x₁ := Tree.dirE_at _ _
    have hsub : r.T.mid c b ⊆ r.T.mid a b \ {x₁} := by
      intro w hw
      obtain ⟨h3, -, -, h4⟩ := Tree.mid_sub hmid (r.T.mem_sep_far x₁ b) hw
      exact ⟨h3, h4⟩
    have hcard : (r.T.mid c b).ncard + 1 ≤ m := by
      have h3 := Set.ncard_le_ncard hsub ((Tree.mid_finite a b).subset Set.sdiff_subset)
      have h4 := Set.ncard_sdiff_singleton_add_one hmid (Tree.mid_finite a b)
      omega
    have h3 := ih _ (by omega) (a := c) (h.drv_mem hcat) (fun v hv hvz => by
      obtain ⟨h3, h4, -, -⟩ := Tree.mid_sub hmid (r.T.mem_sep_far x₁ b) hv
      rw [Tree.regE_congr h4 rfl]
      exact hK v h3 hvz) rfl
    have h4 := hN.regE_turn_le h (z := z) (K := K) hj.symm.at_left hcat ha' (h.drv_mem hcat)
      (fun h' => by
        have := hK x₁ hmid h'
        rwa [Tree.regE, e1] at this)
    have h5 := Tree.regE_triangle (T := r.T) z a' (r.drv x₁ c) b'
    have h6 : ((r.T.mid c b).ncard + 1) * (4 * N + (N + 1) * K) ≤ m * (4 * N + (N + 1) * K) :=
      Nat.mul_le_mul_right _ hcard
    rw [Nat.succ_mul] at h6
    omega

-- For a train track map, the register at a vertex `w` between `a` and `b` is bounded in terms of
-- `N`, the number of vertices between `a` and `b`, the register at `r.f w` between edges on the
-- images of `a` and `b`, and a bound `K` for the registers at the other vertices between `a` and
-- `b` with the same image as `w`.
public theorem regE_le_image (h : r.IsTrainTrack) {w : r.V} {K : ℕ}
    {a b a' b' : FreeGroup (Fin n) × J} (hw : w ∈ r.T.mid a b) (ha' : a' ∈ r.im a)
    (hb' : b' ∈ r.im b)
    (hK : ∀ v ∈ r.T.mid a b, v ≠ w → r.f v = r.f w → r.T.regE v a b ≤ K) :
    r.T.regE w a b ≤ (N + 1) * (2 * N + (2 * (2 * N + (r.T.mid a b).ncard *
      (4 * N + (N + 1) * K)) + r.T.regE (r.f w) a' b')) := by
  have key : ∀ {a b a' : FreeGroup (Fin n) × J}, w ∈ r.T.mid a b → a' ∈ r.im a →
      (∀ v ∈ r.T.mid a b, v ≠ w → r.f v = r.f w → r.T.regE v a b ≤ K) →
      r.T.regE (r.f w) (r.drv w (r.T.dirE w a)) a' ≤
        2 * N + (r.T.mid a b).ncard * (4 * N + (N + 1) * K) := by
    intro a b a' hw ha' hK
    have hw' : w ∈ r.T.mid b a := by rwa [Tree.mid_comm]
    have hsub : ∀ v ∈ r.T.mid (r.T.dirE w a) a, v ∈ r.T.mid a b ∧ v ≠ w ∧
        r.T.regE v (r.T.dirE w a) a = r.T.regE v a b := by
      intro v hv
      obtain ⟨h1, h2, -, h3⟩ := Tree.mid_sub hw' (r.T.mem_sep_far w a) hv
      rw [Tree.mid_comm] at h1
      exact ⟨h1, h3, by rw [Tree.regE_congr h2 rfl, Tree.regE_comm]⟩
    have h1 := hN.regE_image_le h (z := r.f w) (K := K) (h.drv_mem (Tree.dirE_at w a)) ha'
      (fun v hv hvz => by
        obtain ⟨h1, h2, h3⟩ := hsub v hv
        rw [h3]; exact hK v h1 h2 hvz)
    refine h1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact Set.ncard_le_ncard (fun v hv => (hsub v hv).1) (Tree.mid_finite a b)
  have hA := Tree.dirE_at (T := r.T) w a
  have hB := Tree.dirE_at (T := r.T) w b
  have h1 := key hw ha' hK
  have h2 := key (a := b) (b := a) (by rwa [Tree.mid_comm]) hb' (fun v hv => by
    rw [Tree.mid_comm] at hv
    rw [Tree.regE_comm]; exact hK v hv)
  rw [Tree.mid_comm b a] at h2
  have h3 := hN.norm_le_drv h hA hB
  have h4 : r.T.regE (r.f w) (r.drv w (r.T.dirE w a)) (r.drv w (r.T.dirE w b)) =
      ((r.drv w (r.T.dirE w a)).1⁻¹ * (r.drv w (r.T.dirE w b)).1).norm := by
    rw [Tree.regE, Tree.dirE_self (h.drv_at hA), Tree.dirE_self (h.drv_at hB)]
  have h5 := Tree.regE_triangle (T := r.T) (r.f w) (r.drv w (r.T.dirE w a)) a'
    (r.drv w (r.T.dirE w b))
  have h6 := Tree.regE_triangle (T := r.T) (r.f w) a' b' (r.drv w (r.T.dirE w b))
  rw [Tree.regE_comm _ b'] at h6
  refine h3.trans (Nat.mul_le_mul_left _ ?_)
  omega

end Bounded

end Rep

end MetaMathlibExt.FreeSplitting.Internal
