/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Base
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Patterns

/-!
# Bounded orbits of a subset stabilizer

For a class with witnesses and under the primitive bound, choose a subset
separately on each orbit of a finite permutation action. The union retains
the uniform orbit bound.
-/

namespace DistinguishingSet

open MulAction
open scoped Pointwise

/-- Assuming the primitive bound, each class with witnesses admits a uniform bound
on the orbits of a suitable subset stabilizer in each finite permutation action. -/
public theorem small_orbits (h : PrimitiveBound)
    {C : (G : Type) → [Group G] → Prop} (hC : HasWitnesses C) : HasSmallOrbits C := by
  obtain ⟨D, hd, hr⟩ := regular_patterns h hC
  refine ⟨D ^ 2, ?_⟩
  intro Y _ P hc
  choose b hb using fun o : orbitRel.Quotient P Y =>
    transitive_small_orbits (X := o.orbit) hC hd hr hc
  let B : Set Y := ⋃ o, Subtype.val '' b o
  have hmem (o : orbitRel.Quotient P Y) (x : o.orbit) : x.val ∈ B ↔ x ∈ b o := by
    simp only [B, Set.mem_iUnion]
    refine ⟨?_, fun hx => ⟨o, x, hx, rfl⟩⟩
    rintro ⟨u, y, hy, he⟩
    have hu : u = o := by
      rw [← orbitRel.Quotient.mem_orbit.mp y.property, he]
      exact orbitRel.Quotient.mem_orbit.mp x.property
    subst u
    exact (Subtype.ext he : y = x) ▸ hy
  have hle (o : orbitRel.Quotient P Y) : stabilizer P B ≤ stabilizer P (b o) := by
    intro g hg
    refine mem_stabilizer_set.mpr fun x => ?_
    rw [← hmem, ← hmem]
    exact mem_stabilizer_set.mp hg x.val
  refine ⟨B, fun y => ?_⟩
  let o : orbitRel.Quotient P Y := Quotient.mk'' y
  let x : o.orbit := ⟨y, orbitRel.Quotient.mem_orbit.mpr rfl⟩
  have hi : orbit (stabilizer P B) y ⊆ Subtype.val '' orbit (stabilizer P (b o)) x := by
    rintro _ ⟨g, rfl⟩
    let k : stabilizer P (b o) := ⟨g.val, hle o g.property⟩
    exact ⟨k • x, mem_orbit x k, rfl⟩
  rw [Nat.card_coe_set_eq]
  have hcard := hb o x
  rw [Nat.card_coe_set_eq] at hcard
  exact (Set.ncard_le_ncard hi).trans ((Set.ncard_image_le (Set.toFinite _)).trans hcard)

end DistinguishingSet
