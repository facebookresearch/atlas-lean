/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicSurface

/-!
# Descent of scalars through a prime degree radical

Suppose `F = B(u)` with `u⁵ = b` and `j = e ∘ i` for embeddings of `B` into `M` and a
self-embedding `e` of `M`. If `j b` has a fifth root in `M` but `i b` does not, the preimage of the
range of `e` under the constructed embedding of `F` is the coefficient field.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField

variable {B F M : Type} [Field B] [Field F] [Field M] [Algebra B F]

/-- Extend a coefficient homomorphism by specifying a root of an irreducible quintic binomial. -/
theorem radical_lift {u : F} (hg : B⟮u⟯ = ⊤) {b : B} (hb : ∀ z, z ^ 5 ≠ b)
    (hu : u ^ 5 = algebraMap B F b) (f : B →+* M) (v : M) (hv : v ^ 5 = f b) :
    Module.finrank B F = 5 ∧ ∃ g : F →+* M, (∀ x, g (algebraMap B F x) = f x) ∧ g u = v := by
  have hr := irreducible_X_pow_sub_C_of_prime (by decide : Nat.Prime 5) hb
  have hm := monic_X_pow_sub_C b (by decide : 5 ≠ 0)
  have he : aeval u (X ^ 5 - C b) = 0 := by rw [map_sub, map_pow, aeval_X, aeval_C, hu, sub_self]
  have hp := minpoly.eq_of_irreducible_of_monic hr he hm
  have hi : IsIntegral B u := ⟨_, hm, he⟩
  let p := PowerBasis.ofAdjoinSimpleEqTop hi hg
  have hgen : p.gen = u := PowerBasis.ofAdjoinSimpleEqTop_gen hi hg
  have hdim : Module.finrank B F = 5 := by
    rw [p.finrank, PowerBasis.ofAdjoinSimpleEqTop_dim, ← hp, natDegree_X_pow_sub_C]
  let alg := f.toAlgebra
  have hv' : aeval v (minpoly B p.gen) = 0 := by
    rw [hgen, ← hp, map_sub, map_pow, aeval_X, aeval_C, hv]; exact sub_self _
  let g := p.lift v hv'
  exact ⟨hdim, g.toRingHom, g.commutes, hgen ▸ p.lift_gen v hv'⟩

/-- Elements sent into the image of the self-embedding come from the original coefficient
field. This uses irreducibility after base change, not just before base change. -/
theorem radical_reflect {u : F} (hg : B⟮u⟯ = ⊤) {b : B} (hu : u ^ 5 = algebraMap B F b)
    (i j : B →+* M) (e : M →+* M) (he : ∀ x, j x = e (i x)) (hn : ∀ z, z ^ 5 ≠ i b)
    (v : M) (hv : v ^ 5 = j b) :
    ∃ g : F →+* M, (∀ x, g (algebraMap B F x) = j x) ∧
      ∀ y z, g y = e z → ∃ x : B, y = algebraMap B F x ∧ i x = z := by
  have hb (r : B) : r ^ 5 ≠ b := fun h => hn (i r) (by rw [← map_pow, h])
  obtain ⟨hd, g, hc, hgu⟩ := radical_lift hg hb hu j v hv
  let L : IntermediateField B F := {
    carrier := {x | ∃ y, e y = g x}
    zero_mem' := ⟨0, by rw [map_zero, map_zero]⟩
    one_mem' := ⟨1, by rw [map_one, map_one]⟩
    add_mem' := by
      rintro a b ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
    mul_mem' := by
      rintro a b ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨x * y, by rw [map_mul, map_mul, hx, hy]⟩
    inv_mem' := by
      rintro a ⟨x, hx⟩
      exact ⟨x⁻¹, by rw [map_inv₀, map_inv₀, hx]⟩
    algebraMap_mem' := fun x => ⟨i x, by rw [hc, he]⟩ }
  have hs := isSimpleOrder_of_finrank_prime B F (by rw [hd]; decide)
  have hL : L ≠ ⊤ := by
    intro h
    obtain ⟨z, hz⟩ := (show ∃ z, e z = g u from (show u ∈ L by rw [h]; trivial))
    exact hn z (e.injective (by rw [map_pow, hz, hgu, hv, he]))
  refine ⟨g, hc, ?_⟩
  intro y z h
  have hy : y ∈ L := ⟨z, h.symm⟩
  rw [(hs.eq_bot_or_eq_top L).resolve_right hL, mem_bot] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl, e.injective (by rw [← he, ← hc, h])⟩

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
