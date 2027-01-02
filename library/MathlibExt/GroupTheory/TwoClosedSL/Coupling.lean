/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Index

/-!
# Coupling two orbits of an action

Intersect the orbit equivalences of all point stabilizers from the first orbit. Translating
by a group element permutes these equivalences. On the orbit of a second point `y`, the class
of `y` therefore corresponds to a subgroup `L` containing the stabilizer `K` of `y`. For each
first-orbit stabilizer `H`, the index of `K` in `L` divides the order of `L ⊓ H`, with
infinite indices and orders represented by zero.
-/

open MulAction Subgroup

namespace MathlibExt.GroupTheory.TwoClosedSL

variable {G Ω : Type*} [Group G] [MulAction G Ω] {x y : Ω}

/-- The subgroup of elements moving `y` within its orbit under each stabilizer of a translate
of `x`. The two given points need not be in distinct orbits. -/
@[expose] public def coupling (G : Type*) [Group G] [MulAction G Ω] (x y : Ω) : Subgroup G where
  carrier := {g | ∀ k : G, ∃ a ∈ stabilizer G (k • x), g • y = a • y}
  one_mem' := fun _ => ⟨1, one_mem _, rfl⟩
  mul_mem' := by
    intro g h hg hh k
    obtain ⟨a, ha, ea⟩ := hg k
    obtain ⟨b, hb, eb⟩ := hh (g⁻¹ * k)
    rw [mem_stabilizer_iff, mul_smul] at hb
    refine ⟨g * b * g⁻¹ * a, mul_mem ?_ ha, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, hb, smul_inv_smul]
    · rw [mul_smul, eb, mul_smul, ← ea, mul_smul, inv_smul_smul, mul_smul]
  inv_mem' := by
    intro g hg k
    obtain ⟨a, ha, ea⟩ := hg (g * k)
    rw [mem_stabilizer_iff, mul_smul] at ha
    refine ⟨g⁻¹ * a⁻¹ * g, ?_, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff.mpr ha.symm, inv_smul_smul]
    · rw [mul_smul, mul_smul, ea, inv_smul_smul]

/-- The point stabilizer is contained in the coupling subgroup for any first orbit. -/
public theorem stabilizer_le_coupling (G : Type*) [Group G] [MulAction G Ω] (x y : Ω) :
    stabilizer G y ≤ coupling G x y := by
  intro g hg k
  exact ⟨1, one_mem _, (mem_stabilizer_iff.mp hg).trans (one_smul G y).symm⟩

/-- For each translate of `x`, the index of the stabilizer of `y` in the coupling subgroup
divides the order of the intersection of that subgroup with the translate's stabilizer.
Infinite indices and orders count as zero. The coupling subgroup and this intersection have
the same orbit of `y`, so `MulAction.index_stabilizer` applies to both. -/
public theorem coupling_index_dvd (x y : Ω) (k : G) :
    (stabilizer G y).relIndex (coupling G x y) ∣
      Nat.card (coupling G x y ⊓ stabilizer G (k • x) : Subgroup G) := by
  let L := coupling G x y
  let J := L ⊓ stabilizer G (k • x)
  have ho : orbit L y = orbit J y := by
    ext z
    rw [mem_orbit_iff, mem_orbit_iff]
    constructor
    · rintro ⟨⟨g, hg⟩, rfl⟩
      obtain ⟨a, ha, he⟩ := hg k
      have h : a ∈ L := by
        intro t
        obtain ⟨b, hb, e⟩ := hg t
        exact ⟨b, hb, he.symm.trans e⟩
      exact ⟨⟨a, h, ha⟩, he.symm⟩
    · rintro ⟨⟨a, h, _⟩, e⟩
      exact ⟨⟨a, h⟩, e⟩
  have he : (stabilizer G y).relIndex L = (stabilizer G y).relIndex J := by
    rw [relIndex, relIndex, stabilizer_subgroupOf, stabilizer_subgroupOf,
      index_stabilizer, index_stabilizer, ho]
  exact he.symm ▸ (stabilizer G y).relIndex_dvd_card J

/-- If a map is realized on each ordered pair by some group element and fixes the orbit of `x`
pointwise, it sends every translate of `y` into the same translate of the coupling class of `y`. -/
public theorem exists_coupling_shift {σ : Ω → Ω}
    (hp : ∀ a b, ∃ g : G, σ a = g • a ∧ σ b = g • b)
    (hx : ∀ a ∈ orbit G x, σ a = a) (y : Ω) (g : G) :
    ∃ l ∈ coupling G x y, σ (g • y) = g • l • y := by
  obtain ⟨h, he, -⟩ := hp (g • y) (g • y)
  refine ⟨g⁻¹ * h * g, ?_, by rw [mul_smul, mul_smul, smul_inv_smul, he]⟩
  intro k
  obtain ⟨a, ha, ea⟩ := hp (g • k • x) (g • y)
  have hfix := hx _ (mem_orbit_iff.mpr ⟨g * k, mul_smul _ _ _⟩)
  refine ⟨g⁻¹ * a * g, ?_, ?_⟩
  · rw [mem_stabilizer_iff, mul_smul, mul_smul, ← ha, hfix, inv_smul_smul]
  · rw [mul_smul, mul_smul, ← he, ea, mul_smul, mul_smul]

end MathlibExt.GroupTheory.TwoClosedSL
