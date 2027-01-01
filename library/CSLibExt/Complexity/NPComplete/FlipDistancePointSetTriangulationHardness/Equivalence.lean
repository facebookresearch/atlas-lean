/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Lists

/-!
# Correctness on well-sized inputs

Both edge lists use the same regular core. Its existence and integer characterization
justify the computation of the lists; we never search for a cover or for a walk.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open ConstrainedTriangulation (coord point)

variable {n k : ℕ} {t : Coeff n} {b : Slot n → Bool}

/-- The frozen decision procedure on the canonical encoding tests well-formedness and
existence of a walk together, by `bitDecode_bitEncode`. -/
theorem accept (I : Instance) : flipDistancePointSetTriangulationDec (bitEncode I) = true ↔
    WellFormed I ∧ FlipDistancePointSetTriangulationFeasible I := by
  simp only [flipDistancePointSetTriangulationDec,bitDecode_bitEncode,decide_eq_true_eq]

private theorem recover_lists (C : Core (model t k b) none) {G : Graph C.small}
    (ha : ∀ x y, (G.map C.embed).Adj ((model t k b).idx x) ((model t k b).idx y) ↔ BaseEdge t x y)
    (c : Slot n → Bool) :
    edgeGraph (count n) (edgeList (count n) (numbered t c)) = C.stage G c := by
  apply graph_eq
  intro i j
  obtain ⟨x,rfl⟩ := (number n).surjective i
  obtain ⟨y,rfl⟩ := (number n).surjective j
  rw [numbered, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact (model t k b).output_iff c x y ha

/-- On at least two source vertices with `k ≤ n`, the encoded instance at clean
coefficients is accepted if and only if the active pairs admit a cover of size at most `k`. -/
theorem instance_iff (ht : Clean t) (hn : 2 ≤ n) (hk : k ≤ n) (b : Slot n → Bool) :
    flipDistancePointSetTriangulationDec (bitEncode (instanceOf t k b)) = true ↔
      ∃ S : Finset (Fin n), S.card ≤ k ∧ ∀ e, b e = true → e.lo ∈ S ∨ e.hi ∈ S := by
  let J := instanceOf t k b
  let M := model t k b
  obtain ⟨C⟩ := M.has_core none hn
  obtain ⟨G,hG,hr,ha⟩ := C.canonical ht
  let b₀ : Slot n → Bool := fun _ => false
  have h₁ : T₁ J = C.stage G b₀ := recover_lists C ha b₀
  have h₂ : T₂ J = C.stage G b := recover_lists C ha b
  have gp := M.gp ht C.three_full
  have tri (c) : IsTriangulation J (C.stage G c) := C.triangulation ht _ _ hG hr
  have wf : WellFormed J := by
    refine ⟨List.length_ofFn,?_,gp.2,normalized _ (numbered t b₀),normalized _ (numbered t b),
      h₁.symm ▸ tri b₀,h₂.symm ▸ tri b,allowance_pos n k⟩
    intro x y he
    apply gp.1
    change point (pointSet J) x = point (pointSet J) y
    rw [point,point,he]
  rw [accept, and_iff_right wf]
  change Moves J (T₁ J) (T₂ J) (allowance n k) ↔ _
  rw [h₁,h₂]
  constructor
  · rintro ⟨p,hp⟩
    apply M.cover ht C.three_full hk (fun e => b e = true) (tri b₀) (C.closed G b₀)
      (C.closed G b) (C.extreme_bridge ht G b₀) _ p hp
    intro e he
    have h := C.extreme_bridge ht G b e
    rwa [he] at h
  · rintro ⟨S,hS,hs⟩
    exact C.route ht hn hG hr b S hS hs

/-- With clean coefficients the construction agrees with the Karp vertex-cover decision
on a full pair word with at least two source vertices and requested size at most `n`. -/
theorem correct (ht : Clean t) (hn : 2 ≤ n) (hk : k ≤ n) (bits : List Bool)
    (hb : bits.length = pairsCount n) :
    vertexCoverDec (encodeKG k n bits) = flipDistancePointSetTriangulationDec
      (bitEncode (instanceOf t k (fun e => bits.getD e.val false))) := by
  apply Bool.eq_iff_iff.mpr
  rw [cover_iff hb hk,instance_iff ht hn hk]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
