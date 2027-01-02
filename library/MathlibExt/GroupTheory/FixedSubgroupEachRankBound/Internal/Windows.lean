/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.TreeSize
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.EdgeOrder
import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.Runs

/-!
# Paths that are nearly preserved by a map

Suppose that the image of the first edge of a path under a train track map contains an edge
separated from the first edge by at most `C` vertices, and likewise for the last edge. If the image
of an edge of the path contains an edge of the path, there are at most `C` illegal turns between
these two edges.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Rep

section Count

variable {G : Type} [Group G] {α : G ≃* G} {J : Type} {r : Rep α J}

/-- A symmetric count for pairs of edges that is superadditive along paths, changes at most by the
number of vertices passed and does not increase under the map. -/
public structure IsCount (r : Rep α J) (W : G × J → G × J → ℕ) : Prop where
  comm : ∀ a b, W a b = W b a
  add : ∀ s e a, a ∈ r.T.pth s e → W s a + W a e ≤ W s e
  tri : ∀ a b c, W a c ≤ W b c + (r.T.mid a b).ncard
  im : ∀ a b a' b', a' ∈ r.im a → b' ∈ r.im b → W a' b' ≤ W a b

-- Let `W` satisfy `IsCount`. Suppose that the image of the first edge of a path contains an edge
-- separated from the first edge by at most `C` vertices, and likewise for the last edge. If the
-- image of the edge `a` of the path contains the edge `e` of the path, then `W a e ≤ C`.
public theorem IsCount.le {W : G × J → G × J → ℕ} (hW : r.IsCount W) {s t s' t' a e : G × J}
    {C : ℕ} (hs : s' ∈ r.im s) (ht : t' ∈ r.im t) (hsC : (r.T.mid s s').ncard ≤ C)
    (htC : (r.T.mid t t').ncard ≤ C) (ha : a ∈ r.T.pth s t) (he : e ∈ r.T.pth s t)
    (hea : e ∈ r.im a) : W a e ≤ C := by
  rcases Tree.pth_total ha he with h | h
  · have h1 := hW.add s e a h
    have h2 := hW.tri s s' e
    have h3 := hW.im s a s' e hs hea
    omega
  · have h0 := (Tree.pth_trans ha h).2
    have h1 := hW.add e t a h0
    have h2 := hW.tri t t' e
    have h3 := hW.im t a t' e ht hea
    have h4 := hW.comm e t
    have h5 := hW.comm a t
    have h6 := hW.comm a e
    omega

-- There are finitely many illegal turns between two edges.
public theorem illE_set_finite (r : Rep α J) (a b : G × J) : {v | v ∈ r.T.mid a b ∧
    ¬ r.LegalTurn v (r.T.dirE v a) (r.T.dirE v b)}.Finite :=
  (r.T.mid_finite a b).subset fun _ hv => hv.1

-- For a train track map, the numbers of illegal turns between two edges satisfy `IsCount`.
public theorem IsTrainTrack.isCount_illE (h : r.IsTrainTrack) : r.IsCount r.illE where
  comm := illE_comm
  add s e a ha := by
    have hd := Tree.dirE_of_mem_pth ha
    unfold illE
    rw [← Set.ncard_union_eq ?_ (r.illE_set_finite s a) (r.illE_set_finite a e)]
    · refine Set.ncard_le_ncard ?_ (r.illE_set_finite s e)
      rintro v (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · have h3 := (hd v).resolve_left (Ne.symm h1)
        rw [Tree.mem_mid] at h1
        exact ⟨by rw [Tree.mem_mid, ← h3]; exact h1, by rw [← h3]; exact h2⟩
      · have h3 := (hd v).resolve_right h1
        rw [Tree.mem_mid] at h1
        exact ⟨by rw [Tree.mem_mid, ← h3]; exact h1, by rw [← h3]; exact h2⟩
    · rw [Set.disjoint_left]
      rintro v ⟨h1, -⟩ ⟨h2, -⟩
      rcases hd v with h3 | h3
      · exact h1 h3.symm
      · exact h2 h3
  tri a b c := by
    unfold illE
    refine (Set.ncard_le_ncard (t := {v | v ∈ r.T.mid b c ∧
      ¬ r.LegalTurn v (r.T.dirE v b) (r.T.dirE v c)} ∪ r.T.mid a b) ?_
      ((r.illE_set_finite b c).union (r.T.mid_finite a b))).trans (Set.ncard_union_le _ _)
    rintro v ⟨h1, h2⟩
    by_cases h3 : v ∈ r.T.mid a b
    · exact Or.inr h3
    · rw [Tree.mem_mid, not_not] at h3
      rw [Tree.mem_mid] at h1
      exact Or.inl ⟨by rw [Tree.mem_mid, ← h3]; exact h1, by rw [← h3]; exact h2⟩
  im a b a' b' ha hb := h.illE_image_le ha hb

-- If a train track map sends edges to edges, a vertex between two image edges is the image of a
-- vertex between the edges.
private theorem IsTrainTrack.exists_of_mem_mid (h : r.IsTrainTrack)
    (hi : ∀ e, (r.im e).Subsingleton)
    {a b a' b' : G × J} (ha : a' ∈ r.im a) (hb : b' ∈ r.im b) {z : r.V}
    (hz : z ∈ r.T.mid a' b') : ∃ v ∈ r.T.mid a b, r.f v = z := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, y, h1, h2⟩ := r.T.exists_window a b
  have hat : ∀ {c c' : G × J} {u u' : r.V}, r.T.Joins c u u' → c' ∈ r.im c →
      r.T.At c' (r.f u) := by
    intro c c' u u' hj hc
    obtain ⟨d, hd⟩ := Tree.exists_dir (T := r.T) (h.ne hj)
    have hcd : c' = d := hi c hc (by rw [im_eq hj]; exact hd.2)
    rw [hcd]; exact hd.1
  have hab : a ≠ b := by
    rintro rfl
    rw [hi a ha hb, Tree.mid_self] at hz
    exact hz
  have hja := h1.1.joins_far
  have hjb := h2.1.joins_far
  set p := r.T.far x a
  set q := r.T.far y b
  have hpa : p ∈ r.T.mid a b := by
    refine (Tree.mid_iff h1 h2).2 ⟨hja.btw_of_dir h1, hja.ne.symm, ?_⟩
    intro hpy
    have h3 := hja.sep
    rw [hpy] at h3
    have h4 : b ∈ r.T.sep x y := by rw [r.T.sep_comm]; exact h2.2
    rw [h3] at h4
    exact hab h4.symm
  have hqb : q ∈ r.T.mid a b := by
    refine (Tree.mid_iff h1 h2).2 (Tree.Inner.symm ⟨hjb.btw_of_dir h2, hjb.ne.symm, ?_⟩)
    intro hpy
    have h3 := hjb.sep
    rw [hpy, r.T.sep_comm] at h3
    have h4 : a ∈ r.T.sep x y := h1.2
    rw [h3] at h4
    exact hab h4
  have hp1 := Tree.dir_of_at (Ne.symm (hcon p hpa)) (hat hja.symm ha)
  have hq1 := Tree.dir_of_at (Ne.symm (hcon q hqb)) (hat hjb.symm hb)
  have key : ∀ v, v ∈ r.T.mid a b → r.T.Dir z (r.f v) (r.T.dirE z b') := by
    refine r.path_induction r.T y (fun v => v ∈ r.T.mid a b → r.T.Dir z (r.f v) (r.T.dirE z b')) ?_
        ?_
    · intro hy
      exact absurd rfl ((Tree.mid_iff h1 h2).1 hy).2.2
    · intro v v' c hj hc ih hv
      have hv1 := (Tree.mid_iff h1 h2).1 hv
      have hbt : r.T.Btw v v' y := hj.btw_of_dir ⟨hj.at_left, hc⟩
      by_cases hv' : v' ∈ r.T.mid a b
      · have h3 := ih hv'
        refine ⟨h3.1, ?_⟩
        by_contra h4
        have h5 : r.T.dirE z b' ∈ r.T.sep (r.f v) (r.f v') := by
          have h6 := h3.2
          rw [Tree.mem_sep] at h4 h6 ⊢
          rw [not_not] at h4
          rwa [← h4]
        have h6 : r.T.dirE z b' ∈ r.im c := by rw [im_eq hj]; exact h5
        have h7 := hat hj h6
        have h8 := hat hj.symm h6
        have h9 := h3.1
        have h10 := h.ne hj
        have h11 := hcon v hv
        have h12 := hcon v' hv'
        rcases h7 with h7 | h7 <;> rcases h8 with h8 | h8 <;> rcases h9 with h9 | h9
        · exact h10 (h7.symm.trans h8)
        · exact h10 (h7.symm.trans h8)
        · exact h11 (h7.symm.trans h9)
        · exact h12 (h8.symm.trans h9)
        · exact h12 (h8.symm.trans h9)
        · exact h11 (h7.symm.trans h9)
        · exact h10 (h7.symm.trans h8)
        · exact h10 (h7.symm.trans h8)
      · have h3 : v' = y := by
          by_contra h4
          refine hv' ((Tree.mid_iff h1 h2).2 ⟨(hv1.symm.1.trans_left hbt.symm).symm, ?_, h4⟩)
          rintro rfl
          exact hv1.2.1 (Tree.Btw.antisymm hv1.1.symm hbt.symm)
        subst h3
        have h4 : c = b := by
          have h5 : r.T.Dir v' v c := ⟨hj.symm.at_left, by rw [r.T.sep_comm]; exact hc⟩
          exact (h5.to_btw hv1.symm.1).unique h2
        subst h4
        have h5 : v = q := hj.symm.right_unique hjb
        rw [h5]; exact hq1
  exact hz (hp1.unique (key p hpa))

-- If a train track map sends edges to edges, the numbers of vertices between two edges satisfy
-- `IsCount`.
public theorem IsTrainTrack.isCount_mid (h : r.IsTrainTrack) (hi : ∀ e, (r.im e).Subsingleton) :
    r.IsCount fun a b => (r.T.mid a b).ncard where
  comm a b := by simp only [Tree.mid_comm]
  add s e a ha := Tree.ncard_mid_add ha
  tri a b c := by
    refine (Set.ncard_le_ncard (t := r.T.mid b c ∪ r.T.mid a b) ?_
      ((r.T.mid_finite b c).union (r.T.mid_finite a b))).trans (Set.ncard_union_le _ _)
    intro v h1
    by_cases h3 : v ∈ r.T.mid a b
    · exact Or.inr h3
    · rw [Tree.mem_mid, not_not] at h3
      rw [Tree.mem_mid] at h1
      exact Or.inl (by rw [Tree.mem_mid, ← h3]; exact h1)
  im a b a' b' ha hb := by
    refine (Set.ncard_le_ncard (t := r.f '' r.T.mid a b) ?_
      ((r.T.mid_finite a b).image _)).trans (Set.ncard_image_le (r.T.mid_finite a b))
    intro z hz
    obtain ⟨v, hv, hvz⟩ := h.exists_of_mem_mid hi ha hb hz
    exact ⟨v, hv, hvz⟩

-- Let `d` be the direction from `z` to the image of `w`. If the image of the edge `a` contains an
-- edge which `z` does not see in the direction `d`, then the image of some edge on the path from
-- `w` to the far end of `a` contains `d`.
private theorem exists_hit {a a' : G × J} (ha : a' ∈ r.im a) {z w : r.V} {d : G × J}
    (hd : r.T.Dir z (r.f w) d) (hne : d ≠ r.T.dirE z a') :
    ∃ c ∈ r.T.sep w (r.T.far w a), d ∈ r.im c := by
  obtain ⟨p, hj, h1, -, h2, -⟩ := Tree.ends_far (r.T.mem_sep_far w a)
  set x := r.T.far w a
  by_cases h3 : d ∈ r.T.sep (r.f w) (r.f x)
  · exact exists_im h3
  by_cases h4 : d ∈ r.T.sep (r.f w) (r.f p)
  · obtain ⟨c, hc, hcd⟩ := exists_im h4
    exact ⟨c, h2 hc, hcd⟩
  exfalso
  rw [im_eq hj] at ha
  obtain ⟨u, hju, -, -, hu, -⟩ := Tree.ends_far ha
  have h5 : d ∉ r.T.sep z u := by
    intro h6
    have hzu : z ≠ u := by
      rintro rfl; rw [r.T.sep_self] at h6; exact h6
    exact hne ((Tree.Dir.unique (T := r.T) ⟨hd.1, h6⟩ (Tree.dir_of_at hzu hju.at_left)))
  have h6 : d ∉ r.T.sep (r.f p) u := by
    intro h7
    have h8 := hu h7
    rw [Tree.mem_sep] at h3 h4 h8
    rw [not_not] at h3 h4
    exact h8 (h4.symm.trans h3)
  have h7 := hd.2
  rw [Tree.mem_sep] at h4 h5 h6 h7
  rw [not_not] at h4 h5 h6
  exact h7 (h5.trans (h6.symm.trans h4.symm))

end Count

section Free

variable {n : ℕ} {φ : FreeGroup (Fin n) ≃* FreeGroup (Fin n)} {J : Type} {r : Rep φ J} {N : ℕ}

/-- The bound for the distance of two edges whose images contain edges at distance `κ`. -/
@[expose] public def clsB (N κ : ℕ) : ℕ := (N + 1) * (2 * N + κ)

namespace Bounded

-- In this namespace `r.Bounded N` holds.
variable (hN : r.Bounded N)
include hN

-- If the images of two edges contain edges at distance at most `κ` in the group, the two edges have
-- distance at most `clsB N κ`.
public theorem close {c₁ c₂ d₁ d₂ : FreeGroup (Fin n) × J} (h1 : d₁ ∈ r.im c₁)
    (h2 : d₂ ∈ r.im c₂) {κ : ℕ} (hκ : (d₁.1⁻¹ * d₂.1).norm ≤ κ) :
    (c₁.1⁻¹ * c₂.1).norm ≤ clsB N κ := by
  have h3 := hN.frame c₁ d₁ h1
  have h4 := hN.frame c₂ d₂ h2
  have h5 : φ (c₁.1⁻¹ * c₂.1) = ((φ c₁.1)⁻¹ * d₁.1) * (d₁.1⁻¹ * d₂.1) * ((φ c₂.1)⁻¹ * d₂.1)⁻¹ := by
    rw [_root_.map_mul, _root_.map_inv]; group
  have h6 : (φ (c₁.1⁻¹ * c₂.1)).norm ≤ 2 * N + κ := by
    rw [h5]
    have h7 := FreeGroup.norm_mul_le ((φ c₁.1)⁻¹ * d₁.1 * (d₁.1⁻¹ * d₂.1)) ((φ c₂.1)⁻¹ * d₂.1)⁻¹
    have h8 := FreeGroup.norm_mul_le ((φ c₁.1)⁻¹ * d₁.1) (d₁.1⁻¹ * d₂.1)
    rw [norm_inv_eq] at h7
    omega
  have h9 := norm_apply_le (ψ := φ.symm) hN.inv (φ (c₁.1⁻¹ * c₂.1))
  rw [MulEquiv.symm_apply_apply] at h9
  exact h9.trans (Nat.mul_le_mul_left _ h6)

-- Edges on the images of two edges at distance at most `κ` in the group have distance at most
-- `clsB N κ`.
public theorem image_close {c₁ c₂ d₁ d₂ : FreeGroup (Fin n) × J} (h1 : d₁ ∈ r.im c₁)
    (h2 : d₂ ∈ r.im c₂) {κ : ℕ} (hκ : (c₁.1⁻¹ * c₂.1).norm ≤ κ) :
    (d₁.1⁻¹ * d₂.1).norm ≤ clsB N κ := by
  have h3 := hN.frame c₁ d₁ h1
  have h4 := hN.frame c₂ d₂ h2
  have h5 : d₁.1⁻¹ * d₂.1 = ((φ c₁.1)⁻¹ * d₁.1)⁻¹ * φ (c₁.1⁻¹ * c₂.1) * ((φ c₂.1)⁻¹ * d₂.1) := by
    rw [_root_.map_mul, _root_.map_inv]; group
  have h9 := norm_apply_le (ψ := φ) hN.img (c₁.1⁻¹ * c₂.1)
  have h7 := FreeGroup.norm_mul_le (((φ c₁.1)⁻¹ * d₁.1)⁻¹ * φ (c₁.1⁻¹ * c₂.1)) ((φ c₂.1)⁻¹ * d₂.1)
  have h8 := FreeGroup.norm_mul_le ((φ c₁.1)⁻¹ * d₁.1)⁻¹ (φ (c₁.1⁻¹ * c₂.1))
  rw [norm_inv_eq] at h8
  rw [h5]
  have h10 : (N + 1) * (c₁.1⁻¹ * c₂.1).norm ≤ (N + 1) * κ := Nat.mul_le_mul_left _ hκ
  have h11 : clsB N κ = 2 * N + (N + 1) * κ + N * (2 * N) := by unfold clsB; ring
  omega

-- Let `r.T.Size N` hold, and let `z` be a vertex between two edges `a'` and `b'` on the images of
-- `a` and `b`, which have distance at most `κ` in the group from their directions at `z`. Every
-- vertex that is not mapped to `z` has register at most `2 * (N + clsB N κ)` between `a` and `b`.
public theorem sink (hS : r.T.Size N) {a b a' b' : FreeGroup (Fin n) × J} (ha : a' ∈ r.im a)
    (hb : b' ∈ r.im b) {z w : r.V} {κ : ℕ} (hz : z ∈ r.T.mid a' b')
    (hκa : ((r.T.dirE z a').1⁻¹ * a'.1).norm ≤ κ) (hκb : ((r.T.dirE z b').1⁻¹ * b'.1).norm ≤ κ)
    (hwz : r.f w ≠ z) : r.T.regE w a b ≤ 2 * (N + clsB N κ) := by
  obtain ⟨d, hd⟩ := Tree.exists_dir (T := r.T) (Ne.symm hwz)
  have hmono : clsB N 0 ≤ clsB N κ := Nat.mul_le_mul_left _ (by omega)
  have key : ∀ {c₁ c₂ : FreeGroup (Fin n) × J}, r.T.dirE w c₁ = r.T.dirE w a →
      r.T.dirE w c₂ = r.T.dirE w b → (c₁.1⁻¹ * c₂.1).norm ≤ clsB N κ →
      r.T.regE w a b ≤ 2 * (N + clsB N κ) := by
    intro c₁ c₂ h1 h2 h3
    rw [Tree.regE_congr h1.symm h2.symm]
    exact (hS.regE_le w c₁ c₂).trans (by omega)
  have hdir : ∀ {c e : FreeGroup (Fin n) × J}, c ∈ r.T.sep w (r.T.far w e) →
      r.T.dirE w c = r.T.dirE w e := fun hc => Tree.dirE_of_mem hc (Tree.dir_far _ _)
  by_cases h1 : d = r.T.dirE z a'
  · have h2 : d ≠ r.T.dirE z b' := by rw [h1]; exact hz
    obtain ⟨c, hc, hcd⟩ := exists_hit hb hd h2
    refine key rfl (hdir hc) (hN.close ha hcd ?_)
    have h3 : (a'.1⁻¹ * d.1) = ((r.T.dirE z a').1⁻¹ * a'.1)⁻¹ := by rw [h1]; group
    rw [h3, norm_inv_eq]; exact hκa
  · obtain ⟨c, hc, hcd⟩ := exists_hit ha hd h1
    by_cases h2 : d = r.T.dirE z b'
    · refine key (hdir hc) rfl (hN.close hcd hb ?_)
      rw [h2]; exact hκb
    · obtain ⟨c', hc', hcd'⟩ := exists_hit hb hd h2
      refine key (hdir hc) (hdir hc') (hN.close hcd hcd' ?_)
      simp

end Bounded

end Free

end Rep

end MetaMathlibExt.FreeSplitting.Internal
