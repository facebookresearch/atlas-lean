/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Edges

/-!
# Charging a walk for removing and restoring edges

A single flip changes at most one edge of any fixed triangulation, since the removed
and inserted edges must cross. Charge a set of edges common to both endpoints twice
if each is absent at some intermediate state. The states witnessing absence may differ.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {I : Instance} {G H T : Graph I}

private theorem no_exchange (gp : GeneralPosition (pts I)) (ht : IsTriangulation I T)
    (f : (flipGraph I).Adj G H) {e d : Sym2 (Fin I.1)} (he : e ∈ T.edgeSet) (hd : d ∈ T.edgeSet)
    (hu : e ∈ G.edgeSet) (hu' : e ∉ H.edgeSet) (hv : d ∈ H.edgeSet) (hv' : d ∉ G.edgeSet) :
    False := by
  induction e using Sym2.inductionOn with
  | _ a b =>
    have ha : G.Adj a b := G.mem_edgeSet.mp hu
    obtain ⟨_,hh⟩ := triangulations f
    obtain ⟨x,y,hxy,hc⟩ := ((isTriangulation_iff gp H).mp hh).2 a b ha.ne hu'
    have hn : ¬ G.Adj x y := fun h =>
      ((isTriangulation_iff gp G).mp (triangulations f).1).1 _ _ _ _ ha h hc
    have heq := lost_unique f.symm hv hv' (H.mem_edgeSet.mpr hxy) hn
    subst d
    exact ((isTriangulation_iff gp T).mp ht).1 _ _ _ _ he hd hc

/-- For a walk starting at a triangulation in general position, any finite family of
edges present at both ends but individually absent somewhere along the walk contributes
a lower bound of twice its cardinality to the number of flips. -/
theorem round_trips (gp : GeneralPosition (pts I)) (hg : IsTriangulation I G)
    (w : (flipGraph I).Walk G H) (B : Finset (Sym2 (Fin I.1)))
    (hs : ∀ e ∈ B, e ∈ G.edgeSet) (hf : ∀ e ∈ B, e ∈ H.edgeSet)
    (hm : ∀ e ∈ B, ∃ U ∈ w.support, e ∉ U.edgeSet) : 2 * B.card ≤ w.length := by
  classical
  let D (U : Graph I) := B.filter (· ∈ U.edgeSet)
  let K (l : List (Graph I)) := B.filter fun e => ∀ U ∈ l, e ∈ U.edgeSet
  have loss {U V : Graph I} (f : (flipGraph I).Adj U V) : (D U \ D V).card ≤ 1 := by
    have diff {e} (h : e ∈ D U \ D V) : e ∈ U.edgeSet ∧ e ∉ V.edgeSet := by
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp h
      obtain ⟨hb,hu⟩ := Finset.mem_filter.mp he
      exact ⟨hu,fun hv => hn (Finset.mem_filter.mpr ⟨hb,hv⟩)⟩
    exact Finset.card_le_one.mpr fun _ he _ hd =>
      lost_unique f (diff he).1 (diff he).2 (diff hd).1 (diff hd).2
  have cost {U V : Graph I} (q : (flipGraph I).Walk U V) :
      (D U).card + (D V).card ≤ q.length + 2 * (K q.support).card := by
    induction q with
    | nil => simp [K, D, two_mul]
    | @cons U A V f p ih =>
      have drops : K p.support \ K (U :: p.support) ⊆ D A \ D U := by
        intro e he
        obtain ⟨hk,hn⟩ := Finset.mem_sdiff.mp he
        obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hk
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hb,ha _ p.start_mem_support⟩, ?_⟩
        intro hu
        exact hn (Finset.mem_filter.mpr ⟨hb,by
          intro X hX
          rcases List.mem_cons.mp hX with rfl | h
          · exact (Finset.mem_filter.mp hu).2
          · exact ha _ h⟩)
      have dk := (Finset.le_card_sdiff _ _).trans (Finset.card_le_card drops)
      have hl := (Finset.le_card_sdiff _ _).trans (loss f)
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.support_cons]
      by_cases ha : D A ⊆ D U
      · rw [Finset.sdiff_eq_empty_iff_subset.mpr ha, Finset.card_empty] at dk
        omega
      · obtain ⟨d,hd,hdu⟩ := Finset.not_subset.mp ha
        obtain ⟨hb,hv⟩ := Finset.mem_filter.mp hd
        have sub : D U ⊆ D A := by
          intro e he
          obtain ⟨he',hu⟩ := Finset.mem_filter.mp he
          refine Finset.mem_filter.mpr ⟨he',?_⟩
          by_contra hn
          exact no_exchange gp hg f (hs _ he') (hs _ hb) hu hn hv
            (fun h => hdu (Finset.mem_filter.mpr ⟨hb,h⟩))
        have eq := Finset.card_sdiff_add_card_eq_card sub
        have ht := loss f.symm
        omega
  have hk : K w.support = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hb,ha⟩ := Finset.mem_filter.mp he
    obtain ⟨U,hu,hn⟩ := hm e hb
    exact hn (ha U hu)
  have h := cost w
  rw [hk, Finset.card_empty, show D G = B from Finset.filter_true_of_mem hs,
    show D H = B from Finset.filter_true_of_mem hf] at h
  omega

/-- Every state visited by a walk starting at a triangulation is a triangulation. -/
theorem state_tri (hg : IsTriangulation I G) (w : (flipGraph I).Walk G H)
    (ht : T ∈ w.support) : IsTriangulation I T := by
  induction w with
  | nil => obtain rfl := List.mem_singleton.mp ht; exact hg
  | cons f p ih =>
    rcases List.mem_cons.mp ht with rfl | h
    · exact hg
    · exact ih (triangulations f).2 h

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
