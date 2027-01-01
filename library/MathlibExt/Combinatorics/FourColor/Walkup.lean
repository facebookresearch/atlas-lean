/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`theories/proof/walkup.v` (math-comp/fourcolor):
Copyright (c) 2006-2018 Microsoft Corporation and Inria.
Distributed under the terms of the CeCILL-B license.
Authors: Georges Gonthier
-/

module

public import MathlibExt.Combinatorics.FourColor.Hypermap

/-!
# The Walkup transforms

Ported from G. Gonthier's formal proof of the four colour theorem (math-comp/fourcolor, file
`walkup.v`).

The Walkup construction (as described by Stahl) removes a dart `z` from a hypermap, suppressing
it from two of the three permutations; the third is then adjusted to restore the identity
`node (face (edge x)) = x`. `WalkupE z` skips `z` in `node` and `face`, `WalkupN z` in `edge`
and `face`, and `WalkupF z` in `edge` and `node`.

## Main definitions and results

* `Hypermap.WalkupE`, `Hypermap.WalkupN`, `Hypermap.WalkupF`.
* `Hypermap.card_S_Walkup`: the transforms remove exactly one dart.
* `Hypermap.planar_WalkupE`, `Hypermap.planar_WalkupN`, `Hypermap.planar_WalkupF`: the transforms
  preserve planarity. Here this is proved by realizing `WalkupE z` (plus the isolated dart `z`)
  through two `swapMove`s, which do not increase the genus.

## References

* math-comp/fourcolor, `theories/proof/walkup.v`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Hypermap

-- `σ.deletePoint z` acts as `swap z (σ z) * σ` on the darts other than `z`.
private lemma deletePoint_val {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (z : α)
    (u : {x // x ≠ z}) : (σ.deletePoint z u : α) = (Equiv.swap z (σ z) * σ) u := by
  rw [Equiv.Perm.deletePoint_apply, Equiv.Perm.mul_apply]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left]
  · exact (Equiv.swap_apply_of_ne_of_ne h fun h' => u.2 (σ.injective h')).symm

variable (G : Hypermap) (z : G.Dart)

/-- Gonthier's `WalkupE z`: the hypermap on the darts other than `z` whose node and face
permutations skip `z` (`Equiv.Perm.deletePoint`), and whose edge permutation is determined by the
identity `node (face (edge u)) = u`, i.e. `edge = (node * face)⁻¹`. -/
noncomputable abbrev WalkupE : Hypermap where
  Dart := {x : G.Dart // x ≠ z}
  edge := ⇑((Equiv.Perm.deletePoint G.nodePerm z * Equiv.Perm.deletePoint G.facePerm z)⁻¹)
  node := ⇑(Equiv.Perm.deletePoint G.nodePerm z)
  face := ⇑(Equiv.Perm.deletePoint G.facePerm z)
  node_face_edge u := by
    change (Equiv.Perm.deletePoint G.nodePerm z * Equiv.Perm.deletePoint G.facePerm z)
      ((Equiv.Perm.deletePoint G.nodePerm z * Equiv.Perm.deletePoint G.facePerm z)⁻¹ u) = u
    simp

/-- Gonthier's `WalkupI u x`: the dart `x` of `WalkupE z` when `x ≠ z`, and `u` otherwise. -/
def WalkupI (u : (G.WalkupE z).Dart) (x : G.Dart) : (G.WalkupE z).Dart :=
  if h : x = z then u else ⟨x, h⟩

lemma WalkupI_eq (u : (G.WalkupE z).Dart) (x : G.Dart) :
    (G.WalkupI z u x : G.Dart) = if z = x then (u : G.Dart) else x := by
  unfold WalkupI
  by_cases h : x = z
  · simp [h]
  · simp [h, Ne.symm h]

lemma WalkupE_node_val (u : (G.WalkupE z).Dart) :
    ((G.WalkupE z).node u : G.Dart) = if G.node u = z then G.node z else G.node u :=
  Equiv.Perm.deletePoint_apply G.nodePerm z u

lemma WalkupE_face_val (u : (G.WalkupE z).Dart) :
    ((G.WalkupE z).face u : G.Dart) = if G.face u = z then G.face z else G.face u :=
  Equiv.Perm.deletePoint_apply G.facePerm z u

/-- The `WalkupE` transform removes exactly one dart (Gonthier's `card_S_Walkup`). -/
lemma card_S_Walkup : Fintype.card G.Dart = Fintype.card (G.WalkupE z).Dart + 1 := by
  rw [← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe z).symm

/-- Gonthier's `card_Walkup`. -/
lemma card_Walkup : Fintype.card (G.WalkupE z).Dart = Fintype.card G.Dart - 1 := by
  rw [G.card_S_Walkup z]
  rfl

/-- Gonthier's `valE_skip`, for the node permutation. -/
lemma WalkupE_node_eq_of_val {u v : (G.WalkupE z).Dart} (h : (v : G.Dart) = G.node u) :
    v = (G.WalkupE z).node u := by
  apply Subtype.ext
  rw [WalkupE_node_val, ← h]
  simp [v.2]

/-- Gonthier's `valE_skip`, for the face permutation. -/
lemma WalkupE_face_eq_of_val {u v : (G.WalkupE z).Dart} (h : (v : G.Dart) = G.face u) :
    v = (G.WalkupE z).face u := by
  apply Subtype.ext
  rw [WalkupE_face_val, ← h]
  simp [v.2]

/-- Gonthier's `fconnect_skip`, for the node permutation. -/
lemma WalkupE_cnode (u v : (G.WalkupE z).Dart) : (G.WalkupE z).cnode u v ↔ G.cnode u v := by
  change (G.WalkupE z).nodePerm.SameCycle u v ↔ _
  have : (G.WalkupE z).nodePerm = Equiv.Perm.deletePoint G.nodePerm z := by ext; rfl
  rw [this]
  exact sameCycle_skipPerm G.nodePerm z u v

/-- Gonthier's `fconnect_skip`, for the face permutation. -/
lemma WalkupE_cface (u v : (G.WalkupE z).Dart) : (G.WalkupE z).cface u v ↔ G.cface u v := by
  change (G.WalkupE z).facePerm.SameCycle u v ↔ _
  have : (G.WalkupE z).facePerm = Equiv.Perm.deletePoint G.facePerm z := by ext; rfl
  rw [this]
  exact sameCycle_skipPerm G.facePerm z u v

/-! ### Planarity of the Walkup transforms -/

/-- The hypermap on the darts of `G` that agrees with `WalkupE z` away from `z` and fixes `z`:
`node₁ = swap z (node z) * node`, `face₁ = face * swap z (face⁻¹ z)`. It is obtained from `G`
by two swap moves. -/
private noncomputable abbrev isolate : Hypermap :=
  ((G.permN.swapMove z (G.node z)).permF).swapMove z (G.facePerm.symm z)

private lemma isolate_node (x : G.Dart) :
    (G.isolate z).node x = Equiv.swap z (G.node z) (G.node x) := rfl

private lemma isolate_face (x : G.Dart) :
    (G.isolate z).face x = G.face (Equiv.swap z (G.facePerm.symm z) x) := rfl

private lemma genus_isolate_le : (G.isolate z).genus ≤ G.genus := by
  have h1 : (G.permN.swapMove z (G.node z)).genus ≤ G.permN.genus :=
    G.permN.genus_swapMove_le (Or.inl ((Equiv.Perm.SameCycle.refl _ z).apply_right))
  have h2 : (G.isolate z).genus ≤ (G.permN.swapMove z (G.node z)).permF.genus := by
    refine Hypermap.genus_swapMove_le _ (Or.inr ?_)
    have : ((G.permN.swapMove z (G.node z)).permF).facePerm = G.facePerm := by ext; rfl
    rw [this]
    exact ⟨-1, by simp⟩
  rw [genus_permF, genus_permN] at *
  omega

/-- The dart equivalence `G.Dart ≃ {x // x ≠ z} ⊕ Unit` sending `z` to the extra point. -/
private noncomputable def isolateEquiv : G.Dart ≃ (G.WalkupE z).Dart ⊕ Unit :=
  (Equiv.optionSubtypeNe z).symm.trans (Equiv.optionEquivSumPUnit _)

private lemma isolateEquiv_self : G.isolateEquiv z z = Sum.inr () := by
  simp [isolateEquiv]

private lemma isolateEquiv_of_ne {x : G.Dart} (hx : x ≠ z) :
    G.isolateEquiv z x = Sum.inl ⟨x, hx⟩ := by
  have : (Equiv.optionSubtypeNe z).symm x = some ⟨x, hx⟩ := by
    rw [Equiv.symm_apply_eq]
    rfl
  simp [isolateEquiv, this]

/-- `isolate z` is `WalkupE z` together with the isolated dart `z`. -/
private noncomputable def isolateIso : (G.isolate z).Iso ((G.WalkupE z).sum (trivialOn Unit)) :=
  Iso.mk' (G.isolateEquiv z)
    (fun x => by
      by_cases hx : x = z
      · rw [hx]
        have : (G.isolate z).node z = z := by simp
        rw [this, isolateEquiv_self]
        rfl
      · have hnx : (G.isolate z).node x ≠ z := by
          rw [isolate_node]
          intro h
          rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h
          exact hx (G.node_injective h)
        rw [isolateEquiv_of_ne G z hnx, isolateEquiv_of_ne G z hx]
        exact congrArg Sum.inl (Subtype.ext (deletePoint_val G.nodePerm z ⟨x, hx⟩).symm))
    (fun x => by
      by_cases hx : x = z
      · rw [hx]
        have : (G.isolate z).face z = z := by
          rw [isolate_face, Equiv.swap_apply_left]
          exact Equiv.apply_symm_apply G.facePerm z
        rw [this, isolateEquiv_self]
        rfl
      · have key : (G.isolate z).face x = if G.face x = z then G.face z else G.face x := by
          rw [isolate_face]
          by_cases hfx : G.face x = z
          · have : x = G.facePerm.symm z := by rw [← hfx]; exact (Equiv.symm_apply_apply _ _).symm
            simp only [hfx, ↓reduceIte]
            rw [this, Equiv.swap_apply_right]
          · have hx' : x ≠ G.facePerm.symm z := by
              intro h
              apply hfx
              rw [h]
              exact Equiv.apply_symm_apply G.facePerm z
            simp only [hfx, ↓reduceIte]
            rw [Equiv.swap_apply_of_ne_of_ne hx hx']
        have hfx' : (G.isolate z).face x ≠ z := by
          rw [key]
          split_ifs with h
          · intro h'
            exact hx (G.face_injective (h.trans h'.symm))
          · exact h
        rw [isolateEquiv_of_ne G z hfx', isolateEquiv_of_ne G z hx]
        change Sum.inl _ = Sum.inl (Equiv.Perm.deletePoint G.facePerm z ⟨x, hx⟩)
        congr 1
        apply Subtype.ext
        rw [Equiv.Perm.deletePoint_apply]
        exact key)

private lemma isolate_edge (x : G.Dart) : (G.isolate z).edge x =
    Equiv.swap z (G.facePerm.symm z) (G.edge (Equiv.swap z (G.node z) x)) := rfl

/-- The edge permutation of `WalkupE z`, read in `G`:
`edge' u = swap z (face⁻¹ z) (edge (swap z (node z) u))`. -/
lemma WalkupE_edge_val (u : (G.WalkupE z).Dart) : ((G.WalkupE z).edge u : G.Dart) =
    Equiv.swap z (G.facePerm.symm z) (G.edge (Equiv.swap z (G.node z) u)) := by
  have h := (G.isolateIso z).edge_comm u
  change G.isolateEquiv z ((G.isolate z).edge u) =
    ((G.WalkupE z).sum (trivialOn Unit)).edge (G.isolateEquiv z u) at h
  rw [isolateEquiv_of_ne G z u.2] at h
  by_cases hy : (G.isolate z).edge u = z
  · rw [hy, isolateEquiv_self] at h
    exact absurd h (by simp)
  · rw [isolateEquiv_of_ne G z hy] at h
    have h' := congrArg Subtype.val (Sum.inl.inj h)
    rw [← isolate_edge]
    exact h'.symm

/-- The permutation `swap (edge z) (face⁻¹ z) * edge`, of which the edge permutation of
`WalkupE z` skips `z`. -/
noncomputable abbrev walkupEdgeAux : Equiv.Perm G.Dart :=
  Equiv.swap (G.edge z) (G.facePerm.symm z) * G.edgePerm

lemma WalkupE_edgePerm : (G.WalkupE z).edgePerm = Equiv.Perm.deletePoint (G.walkupEdgeAux z) z := by
  ext u
  rw [edgePerm_apply, WalkupE_edge_val]
  rw [deletePoint_val]
  have hτz : G.walkupEdgeAux z z = G.facePerm.symm z := by
    simp [walkupEdgeAux]
  have hm : G.edge (G.node z) = G.facePerm.symm z := (G.facePerm_symm_apply z).symm
  rw [hτz, Equiv.Perm.mul_apply, walkupEdgeAux, Equiv.Perm.mul_apply, edgePerm_apply]
  congr 1
  have := Equiv.mul_swap_eq_swap_mul G.edgePerm z (G.node z)
  rw [edgePerm_apply, edgePerm_apply, hm] at this
  exact congrArg (fun σ : Equiv.Perm G.Dart => σ u) this

/-- Edge connectivity in `WalkupE z`, read in `G`. -/
lemma WalkupE_cedge (u v : (G.WalkupE z).Dart) :
    (G.WalkupE z).cedge u v ↔ (G.walkupEdgeAux z).SameCycle u v := by
  change (G.WalkupE z).edgePerm.SameCycle u v ↔ _
  rw [WalkupE_edgePerm]
  exact sameCycle_skipPerm _ z u v

/-- Gonthier's `cross_edge z`: `z` and `node z` lie on the same edge cycle. -/
def crossEdge : Prop := G.cedge z (G.node z)

/-- Gonthier's `skip_edge_domain z`: the darts on the edge cycles of `z` and `node z`. -/
def skipEdgeDomain (x : G.Dart) : Prop := G.cedge x z ∨ G.cedge x (G.node z)

private lemma cedge_facePerm_symm (x : G.Dart) :
    G.edgePerm.SameCycle x (G.facePerm.symm z) ↔ G.cedge x (G.node z) := by
  rw [facePerm_symm_apply, ← edgePerm_apply, Equiv.Perm.sameCycle_apply_right]
  rfl

/-- Gonthier's `same_cskip_edge`: away from the edge cycles of `z` and `node z`, the edge cycles
of `WalkupE z` are those of `G`. -/
theorem same_cskip_edge {u : (G.WalkupE z).Dart} (hu : ¬ G.skipEdgeDomain z u)
    (v : (G.WalkupE z).Dart) : (G.WalkupE z).cedge u v ↔ G.cedge u v := by
  rw [WalkupE_cedge, walkupEdgeAux]
  simp only [skipEdgeDomain, not_or] at hu
  exact sameCycle_swap_mul_of_not_sameCycle (σ := G.edgePerm) (by
      rw [← edgePerm_apply, Equiv.Perm.sameCycle_apply_right]
      exact hu.1) (by
      rw [cedge_facePerm_symm]
      exact hu.2) v

/-- Gonthier's `cskip_edge_merge`: when `z` and `node z` lie on different edge cycles, their
edge cycles merge in `WalkupE z`. -/
theorem cskip_edge_merge (hz : ¬ G.crossEdge z) {u : (G.WalkupE z).Dart}
    (hu : G.skipEdgeDomain z u) (v : (G.WalkupE z).Dart) :
    (G.WalkupE z).cedge u v ↔ G.skipEdgeDomain z v := by
  have hdiff : ¬ G.edgePerm.SameCycle (G.edge z) (G.facePerm.symm z) := by
    rw [cedge_facePerm_symm, ← edgePerm_apply]
    change ¬ G.edgePerm.SameCycle (G.edgePerm z) (G.node z)
    rw [Equiv.Perm.sameCycle_apply_left]
    exact hz
  have hez : ∀ x, G.edgePerm.SameCycle x (G.edge z) ↔ G.cedge x z := fun x => by
    rw [← edgePerm_apply, Equiv.Perm.sameCycle_apply_right]
    rfl
  rw [WalkupE_cedge, sameCycle_swap_mul_iff hdiff, hez, hez, cedge_facePerm_symm,
    cedge_facePerm_symm]
  change G.cedge u v ∨ (G.skipEdgeDomain z u ∧ G.skipEdgeDomain z v) ↔ _
  constructor
  · rintro (h | ⟨_, h⟩)
    · rcases hu with hu | hu
      · exact Or.inl (Equiv.Perm.SameCycle.trans h.symm hu)
      · exact Or.inr (Equiv.Perm.SameCycle.trans h.symm hu)
    · exact h
  · exact fun h => Or.inr ⟨hu, h⟩

/-- Gonthier's `glink_fp_skip_edge`: if `z` is fixed by one of the three permutations, the edge
permutation of `WalkupE z` skips `z` in `edge`. -/
theorem glink_fp_skip_edge (h : G.glink z z) (u : (G.WalkupE z).Dart) :
    (G.WalkupE z).edge u = Equiv.Perm.deletePoint G.edgePerm z u := by
  apply Subtype.ext
  have hu := u.2
  change ((G.WalkupE z).edgePerm u : G.Dart) = _
  rw [WalkupE_edgePerm, Equiv.Perm.deletePoint_apply, Equiv.Perm.deletePoint_apply]
  have hm : G.edge (G.node z) = G.facePerm.symm z := (G.facePerm_symm_apply z).symm
  simp only [walkupEdgeAux, Equiv.Perm.mul_apply, edgePerm_apply]
  rcases h with h | h | h
  · -- `edge z = z`
    have hu' : G.edge u ≠ z := fun e => hu (G.edge_injective (e.trans h.symm))
    simp only [h, hu', ↓reduceIte]
    rw [← hm]
    by_cases hw : G.edge u = G.edge (G.node z)
    · simp [hw]
    · rw [Equiv.swap_apply_of_ne_of_ne hu' hw]
      simp [hu']
  · -- `node z = z`
    rw [h] at hm
    simp [hm]
  · -- `face z = z`
    have hw : G.facePerm.symm z = z := by
      rw [Equiv.symm_apply_eq]
      exact h.symm
    have hne : G.edge u ≠ G.edge z := fun e => hu (G.edge_injective e)
    simp only [hw]
    by_cases hez : G.edge u = z
    · have : G.edge z ≠ z := fun e => hu (G.edge_injective (hez.trans e.symm))
      simp [hez, this]
    · simp [Equiv.swap_apply_of_ne_of_ne hne hez, hez]

/-- The `WalkupE` transform does not increase the genus. -/
theorem genus_WalkupE_le : (G.WalkupE z).genus ≤ G.genus := by
  have := (G.isolateIso z).genus_eq
  rw [genus_sum_trivialOn] at this
  rw [← this]
  exact G.genus_isolate_le z

/-- `WalkupE z` of a planar hypermap is planar. -/
theorem planar_WalkupE (h : G.Planar) : (G.WalkupE z).Planar := by
  have := G.genus_WalkupE_le z
  rw [Planar] at h ⊢
  omega

/-- Gonthier's `WalkupN z`: skip `z` in `edge` and `face`. -/
noncomputable abbrev WalkupN : Hypermap := (G.permN.WalkupE z).permF

/-- Gonthier's `WalkupF z`: skip `z` in `edge` and `node`. -/
noncomputable abbrev WalkupF : Hypermap := (G.permF.WalkupE z).permN

/-- `WalkupN z` of a planar hypermap is planar. -/
theorem planar_WalkupN (h : G.Planar) : (G.WalkupN z).Planar :=
  (planar_permF _).mpr (planar_WalkupE G.permN z ((planar_permN G).mpr h))

/-- `WalkupF z` of a planar hypermap is planar. -/
theorem planar_WalkupF (h : G.Planar) : (G.WalkupF z).Planar :=
  (planar_permN _).mpr (planar_WalkupE G.permF z ((planar_permF G).mpr h))

end Hypermap

end MetaMathlibExt.FourColor
