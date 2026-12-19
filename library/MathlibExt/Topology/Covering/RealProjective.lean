/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Set.Card
import MathlibExt.Topology.Homotopy.SphereSimplyConnected

/-!
# The antipodal cover of real projective space

The unit sphere maps to the space of real lines by taking the span of a vector. This is a
two-sheeted cover. When the sphere is simply connected, the two elements of the fundamental
group of projective space are distinguished by the endpoint of a lifted loop: it returns to
the starting unit vector or arrives at its negative.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Example 0.4,
  p. 6, and §1.3, Example 1.43, p. 74. Page numbers here are those of that edition.
-/

open Metric Function Set Topology NormedSpace FundamentalGroup CategoryTheory
open scoped LinearAlgebra.Projectivization Topology

noncomputable section

namespace Projectivization

private abbrev Signs := sphere (0 : ℝ) 1

private lemma sign_cases (r : Signs) : r = 1 ∨ r = -1 := by
  have h := (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp (mem_sphere_zero_iff_norm.mp r.2)
  exact h.imp (fun e ↦ Subtype.ext e) (fun e ↦ Subtype.ext e)

private lemma card_signs : Nat.card Signs = 2 := by
  change (sphere (0 : ℝ) 1).ncard = 2
  rw [Real.sphere_eq_pair _ zero_le_one, Set.ncard_pair (by norm_num)]

private def signEquiv : Signs ≃* Multiplicative (ZMod 2) :=
  mulEquivOfPrimeCardEq card_signs (show Nat.card (ZMod 2) = 2 by simp)

variable {E : Type*} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]

/-- **Projection of the unit sphere to the space of real lines.** For a real normed space $E$,
this is the continuous map sending each unit vector to the one-dimensional real subspace it spans.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=15),
online edition, Example 0.4, p. 6, for a finite-dimensional Euclidean space. -/
@[expose] public def sphereProjection : C(sphere (0 : E) 1, ℙ ℝ E) :=
  ⟨fun v ↦ mk ℝ v.val (ne_zero_of_mem_sphere one_ne_zero v), continuous_mk continuous_subtype_val _⟩

private lemma quotient_sphereProjection : IsQuotientMap (sphereProjection (E := E)) := by
  let N : {v : E // v ≠ 0} → sphere (0 : E) 1 := Prod.fst ∘ homeomorphUnitSphereProd E
  have hN : Continuous N := continuous_fst.comp (homeomorphUnitSphereProd E).continuous
  apply IsQuotientMap.of_comp hN sphereProjection.continuous
  have h : sphereProjection ∘ N = mk' ℝ := by
    funext v
    apply (mk_eq_mk_iff' ..).mpr
    exact ⟨‖v.val‖⁻¹, by change _ = (1 : ℝ) • ‖v.val‖⁻¹ • v.val; simp⟩
  rw [h]
  exact isQuotientMap_mk'

/-- **The antipodal action makes the unit sphere a cover of real projective space.**
For a real normed space $E$, the map from the unit sphere to the space of lines in $E$ is a
quotient covering map for the action of $\{1,-1\}$ by scalar multiplication. Its fibres are the
orbits, and every unit vector has a neighbourhood disjoint from its antipodal translate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.43, p. 74, for the Euclidean unit sphere and real projective
space; here no finite-dimensionality or inner product is required. -/
public theorem isQuotientCoveringMap_sphereProjection :
    IsQuotientCoveringMap (sphereProjection (E := E)) (sphere (0 : ℝ) 1) where
  __ := quotient_sphereProjection
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro v w
    constructor
    · intro h
      obtain ⟨r, hr⟩ := (mk_eq_mk_iff' ..).mp h
      have hn : ‖r‖ = 1 := by
        simpa [norm_smul, mem_sphere_zero_iff_norm.mp v.2, mem_sphere_zero_iff_norm.mp w.2]
          using congrArg norm hr
      exact ⟨⟨r, mem_sphere_zero_iff_norm.mpr hn⟩, Subtype.ext hr⟩
    · rintro ⟨r, rfl⟩
      exact (mk_eq_mk_iff' ..).mpr ⟨r.val, rfl⟩
  disjoint v := by
    obtain ⟨U, V, hU, hV, hv, hn, hd⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ v)
    refine ⟨U ∩ (fun w : sphere (0 : E) 1 ↦ -w) ⁻¹' V,
      (hU.inter (hV.preimage continuous_neg)).mem_nhds ⟨hv, hn⟩, ?_⟩
    intro r hr
    rcases sign_cases r with hh | rfl
    · exact hh
    · obtain ⟨_, ⟨w, hw, rfl⟩, hs⟩ := hr
      have eqn : (-1 : Signs) • w = -w := Subtype.ext (neg_one_smul ℝ _)
      have hu : -w ∈ U := by rw [← eqn]; exact hs.1
      exact False.elim (Set.disjoint_left.mp hd hu hw.2)

/-- **Each real projective point has two lifts to the unit sphere.** For each line in a real
normed space, the fibre of the unit-sphere projection over that line has cardinality two.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=15),
online edition, Example 0.4, p. 6, and §1.3, Example 1.43, p. 74, for real projective
$n$-space. The cardinality assertion here applies to lines in any real normed space. -/
public theorem natCard_fiber_sphereProjection (x : ℙ ℝ E) :
    Nat.card ((sphereProjection (E := E)) ⁻¹' {x}) = 2 := by
  let h := isQuotientCoveringMap_sphereProjection (E := E)
  obtain ⟨v, hv⟩ := h.surjective x
  exact (Nat.card_congr (h.fiberEquivGroup ⟨v, hv⟩)).trans card_signs

end

variable [InnerProductSpace ℝ E]

/-- **The antipodal lift detects the generator of the fundamental group of real projective space.**
Let $E$ be a real inner product space of dimension greater than two. At any line $x$ the
fundamental group of its real projective space is isomorphic to $\mathbb Z/2\mathbb Z$.
Under this isomorphism a loop represents the nonzero element if and only if a lift of the loop
to the unit sphere ends at the negative of its starting point, for any choice of lift.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=83),
online edition, §1.3, Example 1.43, p. 74, for $\mathbb{RP}^n$ with $n\ge 2$. Here $E$ may
also have infinite dimension, with projective space given its norm-quotient topology. -/
public theorem exists_fundamentalGroup_equiv_zmodTwo (hE : 2 < Module.rank ℝ E) (x : ℙ ℝ E) :
    ∃ F : FundamentalGroup (ℙ ℝ E) x ≃* Multiplicative (ZMod 2),
      ∀ (γ : Path x x) (Γ : C(unitInterval, sphere (0 : E) 1)), sphereProjection ∘ Γ = γ →
        ((F (fromPath (.mk γ))).toAdd = 1 ↔ Γ 1 = -Γ 0) := by
  have := simplyConnectedSpace_sphere (E := E) hE
  let hp := isQuotientCoveringMap_sphereProjection (E := E)
  obtain ⟨v, hv⟩ := hp.surjective x
  let e : sphereProjection ⁻¹' {x} := ⟨v, hv⟩
  let F := ((hp.fundamentalGroupEquiv e).trans MulOpposite.opMulEquiv.symm).trans signEquiv
  refine ⟨F, fun γ Γ hl ↦ ?_⟩
  let b : sphereProjection ⁻¹' {x} := ⟨Γ 0, (congrFun hl 0).trans γ.source⟩
  have hb := hp.fundamentalGroupEquiv_eq (e := e) b
  let g : Signs := ((hp.fundamentalGroupEquiv b) (fromPath (.mk γ))).unop
  have hg : g • Γ 0 = Γ 1 := by
    have hz := hp.unop_fundamentalGroupToMulOpposite_smul (e := b) (γ := fromPath (.mk γ))
    exact hz.trans (hp.isCoveringMap.monodromy_eq_apply_one hl rfl)
  change (signEquiv (((hp.fundamentalGroupEquiv e) _).unop)).toAdd = 1 ↔ _
  rw [hb]
  change (signEquiv g).toAdd = 1 ↔ _
  rcases sign_cases g with h | h
  · rw [h, one_smul] at hg
    simp [h, ← hg, ne_neg_of_mem_unit_sphere ℝ (Γ 0)]
  · have hne : g ≠ 1 := by
      rw [h]; exact (ne_neg_of_mem_unit_sphere ℝ (1 : Signs)).symm
    have hn : (signEquiv g).toAdd ≠ 0 :=
      fun e => hne ((map_eq_one_iff signEquiv signEquiv.injective).mp e)
    have h₁ := (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hn
    exact iff_of_true h₁ (show Γ 1 = -Γ 0 by rw [← hg, h]; exact Subtype.ext (neg_one_smul ℝ _))

end Projectivization

end
