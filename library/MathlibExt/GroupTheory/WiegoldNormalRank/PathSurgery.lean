/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.NeutralContraction
public import MathlibExt.GroupTheory.WiegoldNormalRank.VertexCut

/-!
# Shortening along a neutral path between boundary corners

Choose the corner at the beginning of a boundary word by its predecessor dart in the face
permutation. This name is unchanged by edge contraction. Once a neutral path is contracted,
the two corners belong to the same vertex and the genus-zero boundary product applies.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt

/-- Matched cyclic conjugates on distinct boundary circuits cannot be joined by a neutral path
in a diagram with a minimal number of relator boundaries: the path gives a shorter expression.
The path has to exist in the labelled map, not just between the same two points in its drawing. -/
public theorem shorten_along_neutral_path {D G : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    [Group G] (w w₀ : G) (hw : IsConj w w₀) (i j : ℤ) (x y : D) (u v : List D)
    (inside : List (List D)) (outer : List D) (holes : List (List D)) (es : List (Band D))
    (lab : D → G) (fs : List (List D))
    (hfs : fs = (x :: u) :: (y :: v) :: (inside ++ outer :: holes))
    (hf : FaceList fs) (hd : Separate es) (hp : ∀ e ∈ es, lab e.1.1 * lab e.1.2 = 1)
    (hg : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1) (hc : (sew (disks (facePerm fs)) es).cc = ⊤)
    (he : cycleQuotientCount (pairing es * facePerm fs) + fs.length = es.length + 2)
    (path : NeutralPath (facePerm fs) es lab ((facePerm fs)⁻¹ x) ((facePerm fs)⁻¹ y))
    (hx : wordValue lab (x :: u) = w₀ ^ i) (hy : wordValue lab (y :: v) = w₀ ^ j)
    (hi : ∀ f ∈ inside, wordValue lab f = 1)
    (hh : ∀ b ∈ holes, ∃ n : ℤ, IsConj (w ^ n) (wordValue lab b)) :
    ∃ ds : List (ConjugateFactor G), ds.length < holes.length + 2 ∧
      (ds.map (factorValue w)).prod = (wordValue lab outer)⁻¹ := by
  obtain ⟨r, hdis, hpr, hgr, hcr, hχ, hpath⟩ := contract_neutral _ es hd lab hp hg
  have ht := (hpath _ _ path).apply_left.apply_right
  have hfinal : (pairing r * facePerm fs).SameCycle (pairing r x) (pairing r y) := by
    simpa [Perm.mul_apply] using ht
  exact shorten_at_vertex w w₀ hw i j x y u v inside outer holes r lab _ rfl fs hfs hf hdis hpr
    hgr (hcr.trans hc) (by omega) hfinal hx hy hi hh

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
