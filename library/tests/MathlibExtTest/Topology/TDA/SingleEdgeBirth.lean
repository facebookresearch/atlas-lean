/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TDA.SingleEdgeBirth
import Mathlib.Topology.Instances.Real.Lemmas

open MathlibExt.Topology.TDA MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open Finset Matrix

-- A genuine positive birth: add the last edge of an unfilled triangular circuit.
private def circuit := ({0, 1, 2} : Finset ℕ).powerset.filter (fun t ↦ t.card ≤ 2)
private def lastEdge : facesOfCard circuit 2 := ⟨{0, 1}, by decide⟩
private def chain (e : facesOfCard circuit 2) : ℚ := if e.val = {0, 2} then -1 else 1

example : oneBirthMultiplicity (circuit.erase lastEdge.val) circuit = 1 := by
  have hc : IsSimplicialComplex circuit := by
    intro s hs t ht
    obtain ⟨hs, hc⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs)),
      (Finset.card_le_card ht).trans hc⟩
  have he (e : facesOfCard circuit 2) : e.val ∉ circuit.erase lastEdge.val ↔ e = lastEdge := by
    have hm : e.val ∈ circuit := (Finset.mem_filter.mp e.2).1
    rw [Finset.mem_erase, and_iff_left hm, not_not, Subtype.ext_iff]
  apply (oneBirthMultiplicity_single_edge hc lastEdge he).2.mpr
  have hchain : chain ∈ LinearMap.ker (boundaryMatrix circuit 1).mulVecLin := by
    apply LinearMap.mem_ker.mpr
    exact funext (show ∀ i : facesOfCard circuit 1, ((boundaryMatrix circuit 1) *ᵥ chain) i = 0
      by decide +kernel)
  exact ⟨⟨⟨chain, hchain⟩, show chain lastEdge ≠ 0 by decide⟩, by decide⟩

-- In the filled triangle, the same new edge produces no birth.
private def filled := ({0, 1, 2} : Finset ℕ).powerset
private def filledEdge : facesOfCard filled 2 := ⟨{0, 1}, by decide⟩

example : oneBirthMultiplicity (circuit.erase lastEdge.val) filled = 0 := by
  have hc : IsSimplicialComplex filled := fun _ hs _ ht ↦
    Finset.mem_powerset.mpr (ht.trans (Finset.mem_powerset.mp hs))
  have he (e : facesOfCard filled 2) : e.val ∉ circuit.erase lastEdge.val ↔ e = filledEdge := by
    have hmem : e.val ∈ circuit := Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp e.2).1, ((Finset.mem_filter.mp e.2).2).le⟩
    change e.val ∉ circuit.erase filledEdge.val ↔ e = filledEdge
    rw [Finset.mem_erase, and_iff_left hmem, not_not, Subtype.ext_iff]
  obtain ⟨hl, h⟩ := oneBirthMultiplicity_single_edge hc filledEdge he
  let t : facesOfCard filled 3 := ⟨{0, 1, 2}, by decide⟩
  have hn : oneBirthMultiplicity (circuit.erase lastEdge.val) filled ≠ 1 :=
    fun hh ↦ ((h.mp hh).2 t) (by change ({0,1} : Finset ℕ) ⊆ {0,1,2}; decide)
  omega

-- In a strictly increasing real cloud, any intermediate index suppresses the birth on that edge.
example {n : ℕ} (p : Fin n ↪ ℝ) (hm : StrictMono p)
    (hd : Set.InjOn (fun e : Fin n × Fin n ↦ dist (p e.1) (p e.2)) {e | e.1 < e.2})
    {a b c : Fin n} (hac : a < c) (hcb : c < b) :
    let r := dist (p a) (p b)
    oneBirthMultiplicity (flagFaces (strictRipsGraph p r))
      (flagFaces ((ripsGraph r : SimpleGraph ℝ).comap p)) = 0 := by
  apply (oneBirthMultiplicity_rips_single_distance p hd (hac.trans hcb)).2
  refine ⟨c, ?_, ?_⟩ <;> simp only [Real.dist_eq]
  · rw [abs_of_neg (sub_neg.mpr (hm hac)), abs_of_neg (sub_neg.mpr (hm (hac.trans hcb)))]
    linarith [hm hcb]
  · rw [abs_of_pos (sub_pos.mpr (hm hcb)), abs_of_neg (sub_neg.mpr (hm (hac.trans hcb)))]
    linarith [hm hac]
