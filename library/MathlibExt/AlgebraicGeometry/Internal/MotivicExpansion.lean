/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicTameStep

/-!
# Power expansions above the rational parameter field

Convert the basis of a simple extension into a presentation with polynomial numerators and
denominators for all five coefficients.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField

variable {k B F K : Type} [Field k] [Field B] [Field F] [Field K]

/-- Power expansion with fixed index type in a simple extension of degree five. -/
private theorem radical_expansion [Algebra F K] {u : K} (hi : IsIntegral F u) (hgen : F⟮u⟯ = ⊤)
    (hd : (minpoly F u).natDegree = 5) (z : K) :
    ∃ c : Fin 5 → F, z = ∑ r, algebraMap F K (c r) * u ^ r.val := by
  let b := PowerBasis.ofAdjoinSimpleEqTop hi hgen
  have h : b.dim = 5 := (PowerBasis.ofAdjoinSimpleEqTop_dim hi hgen).trans hd
  have he : z = ∑ r : Fin b.dim, algebraMap F K (b.basis.repr z r) * u ^ r.val := by
    simpa only [Algebra.smul_def, b.basis_eq_pow, show b.gen = u from
      PowerBasis.ofAdjoinSimpleEqTop_gen hi hgen] using (b.basis.sum_repr z).symm
  rw [← h]
  exact ⟨b.basis.repr z, he⟩

/-- Convert the degree-five power expansion to rational functions of the parameter. -/
theorem has_expansion [Algebra k B] [Algebra k K] [Algebra B K] [IsScalarTower k B K]
    {t u : K} (hi : IsIntegral B⟮t⟯ u) (hgen : B⟮t⟯⟮u⟯ = ⊤)
    (hd : (minpoly B⟮t⟯ u).natDegree = 5) : HasExpansion (IsScalarTower.toAlgHom k B K) t u := by
  let f : B[X] →+* K := (aeval t).toRingHom
  refine ⟨f, fun b => aeval_C _ _, aeval_X _, ?_⟩
  intro z
  obtain ⟨c, he⟩ := radical_expansion hi hgen hd z
  have h (r : Fin 5) : ∃ p q : B[X], algebraMap B⟮t⟯ K (c r) = f p / f q :=
    (IntermediateField.mem_adjoin_simple_iff B (c r : K)).mp (c r).property
  choose p q hpq using h
  refine ⟨p, q, he.trans ?_⟩
  exact Finset.sum_congr rfl (fun r _ => by rw [hpq r])

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
