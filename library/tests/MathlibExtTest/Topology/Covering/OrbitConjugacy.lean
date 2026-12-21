/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.OrbitConjugacy
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

open MulAction

-- Dilation by two descends from the period-one translation quotient to the period-two quotient.
example :
    let H := Subgroup.zpowers (Homeomorph.addLeft (1 : ℝ))
    let K := Subgroup.zpowers (Homeomorph.addLeft (2 : ℝ))
    ∃ f : orbitRel.Quotient H ℝ ≃ₜ orbitRel.Quotient K ℝ,
      ∀ x : ℝ, f (Quotient.mk _ x) = Quotient.mk _ (2 * x) := by
  let F := Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)
  apply Homeomorph.exists_orbitHomeomorph_of_conjugate _ _ F
  rw [MonoidHom.map_zpowers]
  congr 1
  apply Homeomorph.ext
  intro x
  change 2 * (1 + (2 : ℝ)⁻¹ * x) = 2 + x
  ring

-- A normalizing lift of the identity is fixed by its value at one point. Mark it at a translate,
-- not at the original point, to recover that particular deck transformation.
example {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (H : Subgroup (Y ≃ₜ Y)) (hp : IsCoveringMap (Quotient.mk (orbitRel H Y))) (a : Y) (g : H) :
    ∀ F : Y ≃ₜ Y, F a = g.val a → Quotient.mk (orbitRel H Y) ∘ F = Quotient.mk (orbitRel H Y) →
      H.map (MulAut.conj F).toMonoidHom = H → F = g.val := by
  let p := Quotient.mk (orbitRel H Y)
  have hg (y : Y) : p (g.val y) = p y := Quotient.sound ⟨g, rfl⟩
  have hn : H.map (MulAut.conj g.val).toMonoidHom = H := by
    ext t
    rw [Subgroup.mem_map_equiv]
    change g.val⁻¹ * t * g.val ∈ H ↔ t ∈ H
    constructor
    · intro ht
      simpa [mul_assoc] using H.mul_mem g.property (H.mul_mem ht (H.inv_mem g.property))
    · intro ht
      exact H.mul_mem (H.mul_mem (H.inv_mem g.property) ht) g.property
  have h := Homeomorph.existsUnique_conjugatingLift H H hp hp (.refl _) (a := a) (hg a).symm
  intro F hFa hF hc
  exact h.unique ⟨hFa, hF, hc⟩ ⟨rfl, funext hg, hn⟩

-- Different finite group orders obstruct a homeomorphism of the orbit spaces.
example {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (H K : Subgroup (Y ≃ₜ Y)) (hp : IsCoveringMap (Quotient.mk (orbitRel H Y)))
    (hq : IsCoveringMap (Quotient.mk (orbitRel K Y))) (hcard : Nat.card H ≠ Nat.card K) :
    ¬ Nonempty (orbitRel.Quotient H Y ≃ₜ orbitRel.Quotient K Y) := by
  intro h
  obtain ⟨F, hF⟩ := (Homeomorph.orbitQuotient_homeomorphic_iff_conjugate H K hp hq).mp h
  subst K
  exact hcard (Nat.card_congr (H.equivMapOfInjective _ (MulAut.conj F).injective).toEquiv)
