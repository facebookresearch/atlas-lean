/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Local restriction of a contraction fixing its endpoint

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Chapter 0, Exercise 5, printed p. 18.
-/

public section

open Set Topology ContinuousMap
open scoped unitInterval

namespace ContinuousMap.HomotopyRel

variable {X : Type*} [TopologicalSpace X] {p : X}

/-- **A contraction fixing a point restricts to smaller neighborhoods.**
Suppose the identity of a space is homotopic to the constant map at $p$ through maps fixing
$p$. In every neighborhood $U$ of $p$ there is an open neighborhood $V\subseteq U$ such
that the inclusion of $V$ in $U$ contracts to $p$ through maps into $U$ fixing $p$.
Neither the ambient space nor the neighborhoods need satisfy a separation axiom.

Source: The nullhomotopic neighborhood inclusion is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 5, p. 18. The open choice of $V$ and stationary local homotopy are
derived here. -/
theorem exists_local_pointed_contraction
    (H : (ContinuousMap.id X).HomotopyRel (ContinuousMap.const X p) {p})
    (U : Set X) (hU : U ∈ 𝓝 p) :
    ∃ (V : Set X) (hp : p ∈ V) (hVU : V ⊆ U), IsOpen V ∧
      (ContinuousMap.inclusion hVU).HomotopicRel (ContinuousMap.const V ⟨p, hVU hp⟩)
        {⟨p, hp⟩} := by
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.mp hU
  have sub : (univ : Set I) ×ˢ {p} ⊆ H ⁻¹' O := by
    rintro ⟨t, x⟩ ⟨_, hx⟩
    have h : x = p := hx
    change H (t, x) ∈ O; rw [h, H.eq_fst t (mem_singleton p)]; exact hpO
  obtain ⟨T, V, _, ho, hT, hV, hTV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hO.preimage H.continuous) sub
  have mem (t : I) {x : X} (hx : x ∈ V) : H (t, x) ∈ U := hOU (hTV ⟨hT (mem_univ t), hx⟩)
  have hVU : V ⊆ U := by
    intro x hx; have e := mem 0 hx; rw [H.apply_zero] at e; exact e
  have hpV := hV (mem_singleton p)
  refine ⟨V, hpV, hVU, ho, ⟨?_, ?_⟩⟩
  · exact { toFun := fun z => ⟨H (z.1, z.2.val), mem z.1 z.2.property⟩
            continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
            map_one_left := fun x => Subtype.ext (H.apply_one x.val) }
  · intro t x hx; obtain rfl := hx; exact Subtype.ext (H.eq_fst t (mem_singleton p))

/-- **Neighborhood inclusions at a point of deformation retraction.**
If a space deformation retracts onto a point $p$, every neighborhood of $p$ contains a
neighborhood of $p$ whose inclusion into the first is nullhomotopic.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
Chapter 0, Exercise 5, p. 18. -/
theorem exists_nullhomotopic_neighborhood_inclusion
    (H : (ContinuousMap.id X).HomotopyRel (ContinuousMap.const X p) {p})
    (U : Set X) (hU : U ∈ 𝓝 p) :
    ∃ (V : Set X) (hVU : V ⊆ U), V ∈ 𝓝 p ∧ (ContinuousMap.inclusion hVU).Nullhomotopic := by
  obtain ⟨V, hp, sub, ho, h⟩ := H.exists_local_pointed_contraction U hU
  exact ⟨V, sub, ho.mem_nhds hp, _, h.homotopic⟩

end ContinuousMap.HomotopyRel
