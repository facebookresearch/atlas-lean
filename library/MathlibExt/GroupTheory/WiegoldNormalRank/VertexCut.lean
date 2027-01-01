/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.GenusZero
public import MathlibExt.GroupTheory.WiegoldNormalRank.MinimalFactors
import MathlibExt.GroupTheory.WiegoldNormalRank.SewnPerimeters

/-!
# Cutting at a common boundary vertex

A cut at two corners of the same vertex but different boundary circuits joins the boundary
circuits and splits the vertex. The edge set and its labels do not change. This is not deletion
of an edge between interior faces. Genus zero and connectedness are preserved, and the new
boundary word is exactly the concatenation of the old words at these corners.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

variable {D G : Type*} [Fintype D] [Nonempty D] [DecidableEq D] [Group G]

omit [Nonempty D] in
private theorem merge_corner {x y : D} {u v : List D} {r : List (List D)}
    (hf : FaceList ((x :: u) :: (y :: v) :: r)) (es : List (Band D))
    (hc : (sew (disks (facePerm ((x :: u) :: (y :: v) :: r))) es).cc = ⊤)
    (he : cycleQuotientCount (pairing es * facePerm ((x :: u) :: (y :: v) :: r)) +
      r.length + 2 = es.length + 2)
    (ht : (pairing es * facePerm ((x :: u) :: (y :: v) :: r)).SameCycle
      (pairing es x) (pairing es y)) :
    let gs := ((x :: u) ++ (y :: v)) :: r
    FaceList gs ∧ (sew (disks (facePerm gs)) es).cc = ⊤ ∧
      cycleQuotientCount (pairing es * facePerm gs) + gs.length = es.length + 2 := by
  let f := x :: u
  let g := y :: v
  let p := facePerm (f :: g :: r)
  let q := facePerm ((f ++ g) :: r)
  have hd : f.Disjoint g := (List.pairwise_cons.mp (List.nodup_flatten.mp hf.nodup).2).1 g
    List.mem_cons_self
  have hy : y ∉ f := fun h ↦ List.disjoint_left.mp hd h List.mem_cons_self
  have hxy : x ≠ y := fun h ↦ hy (h ▸ List.mem_cons_self)
  have eq : q = swap x y * p := by
    change (f ++ g).formPerm * facePerm r = swap x y * (f.formPerm * (g.formPerm * facePerm r))
    rw [← mul_assoc f.formPerm, ← mul_assoc, ← split_perimeter x y u v hy, ← mul_assoc,
      swap_mul_self, one_mul]
  have hgs : FaceList ((f ++ g) :: r) := by
    refine ⟨by simpa [List.append_assoc, f, g] using hf.nodup, fun d ↦ ?_, fun a ha ↦ ?_⟩
    · simpa [List.append_assoc, f, g] using hf.covers d
    · rcases List.mem_cons.mp ha with rfl | h
      · exact List.cons_ne_nil _ _
      · exact hf.nonempty _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have different : ¬p.SameCycle x y := by
    let t := Setoid.ker (fun d : D ↦ decide (d ∈ f))
    have hle : SameCycle.setoid p ≤ t := sameCycle_setoid_le_iff.mpr fun d ↦
      decide_eq_decide.mpr (head_iff_for_join hf (z := d)).symm
    intro h
    have e : decide (x ∈ f) = decide (y ∈ f) := hle h
    simp [hy, f] at e
  have leQ : SameCycle.setoid p ≤ SameCycle.setoid q := by
    rw [eq, sameCycle_setoid_swap_mul_of_not_sameCycle different]
    exact le_sup_left
  have conn : (sew (disks q) es).cc = ⊤ := by
    obtain ⟨hp, hs⟩ := (sew_cc_le (S := disks q) (es := es)).mp le_rfl
    have hle : (sew (disks p) es).cc ≤ _ := sew_cc_le.mpr ⟨leQ.trans hp, hs⟩
    exact top_unique (hc ▸ hle)
  refine ⟨hgs, conn, ?_⟩
  have vEq : pairing es * q = swap (pairing es x) (pairing es y) * (pairing es * p) := by
    rw [eq, ← mul_assoc, mul_swap_eq_swap_mul, mul_assoc]
  have plus := cycleQuotientCount_swap_mul_of_sameCycle ((pairing es).injective.ne hxy) ht
  change cycleQuotientCount (pairing es * q) + (r.length + 1) = _
  rw [vEq, plus]
  omega

private theorem conjugates_to_factors (w : G) {l : List G} {a : G} (h : ConjProduct l a)
    (hl : ∀ g ∈ l, ∃ n : ℤ, IsConj (w ^ n) g) :
    ∃ ds : List (ConjugateFactor G), ds.length ≤ l.length ∧ (ds.map (factorValue w)).prod = a := by
  induction h with
  | nil => exact ⟨[], le_rfl, rfl⟩
  | @cons g h a gs hc _ ih =>
    obtain ⟨ds, hd, he⟩ := ih (fun t ht ↦ hl t (List.mem_cons_of_mem _ ht))
    obtain ⟨n, hn⟩ := hl g List.mem_cons_self
    obtain ⟨t, ht⟩ := isConj_iff.mp (hn.trans hc)
    by_cases nz : n = 0
    · have h₁ : h = 1 := by simpa [nz] using ht.symm
      exact ⟨ds, hd.trans (Nat.le_succ _), by simpa [h₁] using he⟩
    · refine ⟨(t, ⟨n, nz⟩) :: ds, Nat.succ_le_succ hd, ?_⟩
      change (t * w ^ n * t⁻¹) * (ds.map (factorValue w)).prod = _
      rw [ht, he]

/-- Two powers at a common vertex and based on the same cyclic conjugate of the relator can be
replaced by a single power (or removed when their exponents sum to zero). The cut produces a
shorter expression for the distinguished boundary, without assuming equality of prefixes across
any previously sewn stem. -/
public theorem shorten_at_vertex (w w₀ : G) (hw : IsConj w w₀) (i j : ℤ) (x y : D)
    (u v : List D) (inside : List (List D)) (outer : List D) (holes : List (List D))
    (es : List (Band D)) (lab : D → G) (r : List (List D)) (hr : r = inside ++ outer :: holes)
    (fs : List (List D)) (hfs : fs = (x :: u) :: (y :: v) :: r) (hf : FaceList fs)
    (hd : Separate es) (hpair : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1)
    (hgap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1) (hc : (sew (disks (facePerm fs)) es).cc = ⊤)
    (he : cycleQuotientCount (pairing es * facePerm fs) + fs.length = es.length + 2)
    (ht : (pairing es * facePerm fs).SameCycle (pairing es x) (pairing es y))
    (h₁ : wordValue lab (x :: u) = w₀ ^ i) (h₂ : wordValue lab (y :: v) = w₀ ^ j)
    (hi : ∀ f ∈ inside, wordValue lab f = 1)
    (hh : ∀ b ∈ holes, ∃ k : ℤ, IsConj (w ^ k) (wordValue lab b)) :
    ∃ ds : List (ConjugateFactor G), ds.length < holes.length + 2 ∧
      (ds.map (factorValue w)).prod = (wordValue lab outer)⁻¹ := by
  subst fs
  obtain ⟨hne, hc', he'⟩ := merge_corner hf es hc (by simpa [Nat.add_assoc] using he) ht
  let m := (x :: u) ++ (y :: v)
  subst r
  have perm : (inside ++ outer :: m :: holes).Perm (m :: (inside ++ outer :: holes)) := by
    simpa only [List.append_assoc, List.singleton_append] using
      (List.perm_middle (l₁ := inside ++ [outer]) (l₂ := holes) (a := m))
  have hff := hne.perm perm.symm
  have hv := facePerm_perm hff.nodup perm
  have vals := genus_zero_boundary_product inside outer (m :: holes) es lab hff hd hpair hgap
    (by rw [hv]; exact hc') (by rw [hv, perm.length_eq]; exact he') hi
  have combined : wordValue lab m = w₀ ^ (i + j) := by
    change ((List.map lab ((x :: u) ++ y :: v)).prod) = _
    rw [List.map_append, List.prod_append, zpow_add]
    exact congrArg₂ _ h₁ h₂
  obtain ⟨ds, hlen, hval⟩ := conjugates_to_factors w vals (fun g hg ↦ by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hg
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨t, ht⟩ := isConj_iff.mp hw
      exact ⟨i + j, isConj_iff.mpr ⟨t, combined.symm ▸ (map_zpow (MulAut.conj t) w (i + j)).trans
        (congrArg (· ^ (i + j)) ht)⟩⟩
    · exact hh b hb)
  refine ⟨ds, ?_, hval⟩
  simpa only [List.length_map, List.length_cons] using hlen.trans_lt (Nat.lt_succ_self _)

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
