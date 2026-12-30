/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib
import MathlibExt.Geometry.MostowRigidity

/-!
# Tests for Mostow rigidity

Corollaries of `MathlibExt.Geometry.MostowRigidityWanted.Geometry.MostowRigidity.mostow_rigidity`:
isomorphic lattices are conjugate, automorphisms of a lattice come from its normalizer, and an
automorphism that moves an element has a conjugator that does not commute with that element.
-/

open MeasureTheory
open MathlibExt.Geometry.MostowRigidityWanted.Geometry.MostowRigidity

namespace MathlibExtTest.Geometry.MostowRigidity

/-- Isomorphic lattices in `PO(3, 1)` are conjugate subgroups. -/
example (Γ Λ : Subgroup (PO 3 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    (hΛ : IsDiscrete (SetLike.coe Λ)) [HasFundamentalDomain Γ (PO 3 1)]
    [HasFundamentalDomain Λ (PO 3 1)] (cΓ : covolume Γ (PO 3 1) ≠ ⊤)
    (cΛ : covolume Λ (PO 3 1) ≠ ⊤) (f : Γ ≃* Λ) :
    ∃ g : PO 3 1, Λ = Γ.map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, hg⟩ := mostow_rigidity 3 le_rfl Γ Λ hΓ hΛ cΓ cΛ f
  refine ⟨g, Subgroup.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · refine ⟨f.symm ⟨x, hx⟩, (f.symm ⟨x, hx⟩).2, ?_⟩
    have h := hg (f.symm ⟨x, hx⟩)
    rw [MulEquiv.apply_symm_apply] at h
    simpa using h.symm
  · rintro ⟨y, hy, rfl⟩
    have h := hg ⟨y, hy⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← h]
    exact (f ⟨y, hy⟩).2

/-- Every automorphism of a lattice in `PO(n, 1)`, `n ≥ 4`, is conjugation by an element of its
normalizer. -/
example (n : ℕ) (hn : 4 ≤ n) (Γ : Subgroup (PO n 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    [HasFundamentalDomain Γ (PO n 1)] (cΓ : covolume Γ (PO n 1) ≠ ⊤) (f : Γ ≃* Γ) :
    ∃ g ∈ Subgroup.normalizer (Γ : Set (PO n 1)), ∀ γ : Γ, (f γ : PO n 1) = g * γ * g⁻¹ := by
  obtain ⟨g, hg⟩ := mostow_rigidity n (by omega) Γ Γ hΓ hΓ cΓ cΓ f
  refine ⟨g, Subgroup.mem_normalizer_iff.2 fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, hg⟩
  · have h := hg ⟨x, hx⟩
    rw [← h]
    exact (f ⟨x, hx⟩).2
  · have h := hg (f.symm ⟨_, hx⟩)
    rw [MulEquiv.apply_symm_apply] at h
    have h' : x = (f.symm ⟨_, hx⟩ : PO n 1) := by
      simpa using h
    rw [h']
    exact (f.symm ⟨_, hx⟩).2

/-- An automorphism of a lattice that moves an element `γ` is conjugation by some `g` that does not
commute with `γ`; in particular `g ≠ 1`. -/
example (Γ : Subgroup (PO 3 1)) (hΓ : IsDiscrete (SetLike.coe Γ))
    [HasFundamentalDomain Γ (PO 3 1)] (cΓ : covolume Γ (PO 3 1) ≠ ⊤) (f : Γ ≃* Γ) (γ : Γ)
    (hγ : f γ ≠ γ) : ∃ g : PO 3 1, ¬ Commute g γ ∧ ∀ δ : Γ, (f δ : PO 3 1) = g * δ * g⁻¹ := by
  obtain ⟨g, hg⟩ := mostow_rigidity 3 le_rfl Γ Γ hΓ hΓ cΓ cΓ f
  refine ⟨g, fun hc ↦ hγ (Subtype.ext ?_), hg⟩
  rw [hg γ, hc.eq, mul_inv_cancel_right]

end MathlibExtTest.Geometry.MostowRigidity
