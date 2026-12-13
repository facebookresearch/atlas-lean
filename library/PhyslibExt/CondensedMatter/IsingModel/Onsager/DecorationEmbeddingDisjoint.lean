/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.DecorationEmbedding

/-!

# Disjointness of embedded decorated walks

Images of vertex-disjoint decorated walks in the finer torus are disjoint.

## i. Overview

Routes of distinct decorated edges have disjoint interiors and meet only at shared endpoints. So the
images of two decorated walks with disjoint vertex sets have disjoint supports in the finer torus;
in particular this holds for two cycles of a decorated even subgraph.

## ii. Key results

- `ons_decEmbedWalk_support_disjoint` : vertex-disjoint walks have disjoint images
- `ons_decEmbedWalk_support_disjoint_of_toSubgraph` : the same stated through subgraphs

## iii. Table of contents

- A. Disjoint images

## iv. References

- None; the material is standard.

-/

@[expose] public section

namespace StatMech.Onsager

/-! ## A. Disjoint images -/

/-- Assume `2 < L`. If the dart `w` is absent from the support of a decorated walk `r`,
then its image is absent from the tail of the support of the embedded walk. -/
private lemma ons_decEmbedVertex_not_mem_embedWalk_tail
    (L : ℕ) [Fact (2 < L)] {x y : ons_Dart L} (w : ons_Dart L)
    (r : (ons_decGraph L).Walk x y) (hw : w ∉ r.support) :
    ons_decEmbedVertex L w ∉ (ons_decEmbedWalk L r).support.tail := by
  rw [ons_decEmbedWalk_tail_support, List.mem_flatMap]
  rintro ⟨b, hb, hwb⟩
  rw [ons_mem_decDartSegment_iff] at hwb
  rcases hwb with hwb | hwb
  · exact ons_decEmbedVertex_not_mem_route_interior L w b.fst b.snd b.adj hwb
  · rw [ons_decEmbedVertex_injective L hwb] at hw
    exact hw (r.dart_snd_mem_support_of_mem_darts hb)

lemma ons_decEmbedWalk_support_disjoint
    (L : ℕ) [Fact (2 < L)]
    {u v x y : ons_Dart L}
    (p : (ons_decGraph L).Walk u v)
    (r : (ons_decGraph L).Walk x y)
    (hdisj : List.Disjoint p.support r.support) :
    List.Disjoint (ons_decEmbedWalk L p).support
      (ons_decEmbedWalk L r).support := by
  have hne {a b : ons_Dart L} (ha : a ∈ p.support) (hb : b ∈ r.support) :
      a ≠ b := by
    intro hab
    subst b
    exact (List.disjoint_left.mp hdisj) ha hb
  have hsnd (a : (ons_decGraph L).Dart) (ha : a ∈ p.darts)
      (b : (ons_decGraph L).Dart) (hb : b ∈ r.darts) :
      a.snd ≠ b.snd :=
    hne (p.dart_snd_mem_support_of_mem_darts ha)
      (r.dart_snd_mem_support_of_mem_darts hb)
  have hedge (a : (ons_decGraph L).Dart) (ha : a ∈ p.darts)
      (b : (ons_decGraph L).Dart) (hb : b ∈ r.darts) :
      a.edge ≠ b.edge := by
    intro hab
    change s(a.fst, a.snd) = s(b.fst, b.snd) at hab
    rcases Sym2.eq_iff.mp hab with hab | hab
    · exact hne (p.dart_fst_mem_support_of_mem_darts ha)
        (r.dart_fst_mem_support_of_mem_darts hb) hab.1
    · exact hne (p.dart_fst_mem_support_of_mem_darts ha)
        (r.dart_snd_mem_support_of_mem_darts hb) hab.1
  rw [List.disjoint_left]
  intro z hzp hzr
  rw [SimpleGraph.Walk.mem_support_iff] at hzp hzr
  rcases hzp with hzp | hzp <;> rcases hzr with hzr | hzr
  · apply hne p.start_mem_support r.start_mem_support
    exact ons_decEmbedVertex_injective L (hzp.symm.trans hzr)
  · exact ons_decEmbedVertex_not_mem_embedWalk_tail L u r
      (fun hu => hne p.start_mem_support hu rfl) (hzp ▸ hzr)
  · exact ons_decEmbedVertex_not_mem_embedWalk_tail L x p
      (fun hx => hne hx r.start_mem_support rfl) (hzr ▸ hzp)
  · rw [ons_decEmbedWalk_tail_support, List.mem_flatMap] at hzp hzr
    rcases hzp with ⟨a, ha, hza⟩
    rcases hzr with ⟨b, hb, hzb⟩
    exact (List.disjoint_left.mp
      (ons_decDartSegment_disjoint L a b
        (hedge a ha b hb) (hsnd a ha b hb))) hza hzb

lemma ons_decEmbedWalk_support_disjoint_of_toSubgraph
    (L : ℕ) [Fact (2 < L)]
    {u v x y : ons_Dart L}
    (p : (ons_decGraph L).Walk u v)
    (r : (ons_decGraph L).Walk x y)
    (hdisj : Disjoint p.toSubgraph.verts r.toSubgraph.verts) :
    List.Disjoint (ons_decEmbedWalk L p).support
      (ons_decEmbedWalk L r).support := by
  apply ons_decEmbedWalk_support_disjoint L p r
  rw [List.disjoint_left]
  intro z hzp hzr
  exact Set.disjoint_left.mp hdisj
    ((p.mem_verts_toSubgraph).mpr hzp)
    ((r.mem_verts_toSubgraph).mpr hzr)

end StatMech.Onsager
