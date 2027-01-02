/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Connected.LocallyPathConnected
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
import MathlibExt.Topology.Covering.Lemmas
import MathlibExt.Topology.Covering.LiftingCriterion

/-!
# Based isomorphisms between connected covering spaces

For two path-connected covering spaces of a locally path-connected space, an isomorphism over
the base taking one chosen point to the other exists exactly when the induced fundamental groups
have equal images. Local path-connectedness is required only on the base; it passes to the total
spaces. As a consequence, two simply connected covering spaces over a path-connected, locally
path-connected base are isomorphic. Neither result assumes semilocal simple connectivity of the
base: the two covers are already given.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §1.3,
  p. 63, Proposition 1.37, p. 67, and the paragraph after Theorem 1.38 on p. 68. Page numbers
  here are those of that edition.
-/

public section

open Topology Filter Set Function FundamentalGroup

namespace IsCoveringMap

variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]
  {p : E → X} {q : F → X}

/-- **Local path-connectedness lifts to a cover.** If $p:E\to X$ is a covering map and $X$
is locally path-connected, then $E$ is locally path-connected: at every point of $E$,
path-connected neighbourhoods form a neighbourhood basis.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=72),
online edition, §1.3, p. 63, in the discussion of locally path-connected base spaces. -/
theorem locallyPathConnectedSpace (hp : IsCoveringMap p) [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace E := by
  constructor
  intro x
  rw [hasBasis_self]
  intro U hxU
  obtain ⟨φ, hx, _⟩ := hp.isLocalHomeomorph x
  have := φ.open_target.locallyPathConnectedSpace
  have := φ.toHomeomorphSourceTarget.symm.locallyPathConnectedSpace
  let x' : φ.source := ⟨x, hx⟩
  obtain ⟨s, ⟨hs, hpc⟩, hsub⟩ := (path_connected_basis x').mem_iff.mp
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hxU)
  exact ⟨Subtype.val '' s, φ.open_source.isOpenMap_subtype_val.image_mem_nhds hs,
    hpc.image continuous_subtype_val, image_subset_iff.mpr hsub⟩

/-- Let `p : E → X` and `q : F → X` be covering maps with `E` path-connected and locally
path-connected. For points `e` and `f` over the same `x : X`, `p` lifts through `q` taking `e`
to `f` exactly when the image of `π₁(E, e)` in `π₁(X, x)` lies in the image of `π₁(F, f)`. -/
private lemma exists_based_lift_iff_range_le [hE : PathConnectedSpace E]
    [hloc : LocallyPathConnectedSpace E] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    (∃ H : C(E, F), H e = f ∧ q ∘ H = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range ≤ (mapOfEq ⟨q, hq.continuous⟩ f.2).range := by
  obtain ⟨a, rfl⟩ := e
  rw [FundamentalGroup.mapOfEq_rfl]
  exact hq.exists_lift_iff_range_map_le (f := ⟨p, hp.continuous⟩) (a₀ := a) f.2

/-- **Based isomorphism criterion for covering spaces.** Let $p:E\to X$ and $q:F\to X$ be
covering maps over a locally path-connected space $X$, with $E$ and $F$ path-connected. Choose
$x\in X$, $e\in p^{-1}(x)$ and $f\in q^{-1}(x)$. There is a homeomorphism $H:E\to F$ with
$q\circ H=p$ and $H(e)=f$ if and only if the images of the two induced homomorphisms coincide
as subgroups of $\pi_1(X,x)$:

$$
p_*\pi_1(E,e)=q_*\pi_1(F,f).
$$

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=76),
online edition, §1.3, Proposition 1.37, p. 67, stated there for a path-connected base. -/
theorem exists_based_homeomorph_iff_range_eq [LocallyPathConnectedSpace X]
    [PathConnectedSpace E] [PathConnectedSpace F] (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    {x : X} (e : p ⁻¹' {x}) (f : q ⁻¹' {x}) :
    (∃ H : E ≃ₜ F, H e = f ∧ q ∘ H = p) ↔
      (mapOfEq ⟨p, hp.continuous⟩ e.2).range = (mapOfEq ⟨q, hq.continuous⟩ f.2).range := by
  have := hp.locallyPathConnectedSpace
  have := hq.locallyPathConnectedSpace
  rw [le_antisymm_iff, ← exists_based_lift_iff_range_le hp hq e f,
    ← exists_based_lift_iff_range_le hq hp f e]
  constructor
  · rintro ⟨H, hb, hc⟩
    have hc' : p ∘ H.symm = q := by rw [← hc, comp_assoc, H.self_comp_symm, comp_id]
    exact ⟨⟨H, hb, hc⟩, ⟨H.symm, H.symm_apply_eq.mpr hb.symm, hc'⟩⟩
  · rintro ⟨⟨H, H₀, hH⟩, ⟨K, K₀, hK⟩⟩
    have hKH : K ∘ H = id := hp.eq_of_comp_eq (K.continuous.comp H.continuous) continuous_id
      (by rw [← comp_assoc, hK, hH, comp_id]) e (by simp [H₀, K₀])
    have hHK : H ∘ K = id := hq.eq_of_comp_eq (H.continuous.comp K.continuous) continuous_id
      (by rw [← comp_assoc, hH, hK, comp_id]) f (by simp [K₀, H₀])
    let φ : E ≃ₜ F :=
      { toFun := H, invFun := K, left_inv := congrFun hKH, right_inv := congrFun hHK,
        continuous_toFun := H.continuous, continuous_invFun := K.continuous }
    exact ⟨φ, H₀, hH⟩

/-- **Uniqueness of a simply connected covering space.** Let $X$ be locally path-connected
and preconnected, meaning that it cannot be written as the union of two disjoint nonempty open
sets. If $p:E\to X$ and $q:F\to X$ are covering maps with simply connected total spaces, there
is a homeomorphism $H:E\to F$ commuting with the projections: $q\circ H=p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=77),
online edition, §1.3, p. 68, the paragraph after Theorem 1.38, for a path-connected base. -/
theorem exists_homeomorph_of_simplyConnectedSpace
    [PreconnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace E] [SimplyConnectedSpace F]
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) :
    ∃ H : E ≃ₜ F, q ∘ H = p := by
  let a : E := Classical.arbitrary E
  obtain ⟨b, hb⟩ := hq.surjective (p a)
  let e : p ⁻¹' {p a} := ⟨a, rfl⟩
  let f : q ⁻¹' {p a} := ⟨b, hb⟩
  obtain ⟨H, _, h⟩ := (hp.exists_based_homeomorph_iff_range_eq hq e f).2 (by
    trans (⊥ : Subgroup (FundamentalGroup X (p a)))
    · exact MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim ..)
    · exact (MonoidHom.range_eq_bot_iff.mpr (Subsingleton.elim ..)).symm)
  exact ⟨H, h⟩

end IsCoveringMap
