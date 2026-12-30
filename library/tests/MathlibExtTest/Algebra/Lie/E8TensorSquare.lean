/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Lie.E8TensorSquare

/-!
# Tests for the tensor square of an irreducible `e₈`-module
-/

open scoped TensorProduct
open MathlibExt.GroupTheory.ExceptionalLieTensorSquareWanted.RepresentationTheory

section Statement

/-- The module structure of the statement on a tensor product is the tensor product
representation, not the action on one of the factors. -/
example {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
    (x : L) (m : M) (n : N) :
    UniversalEnvelopingAlgebra.ι R x • (m ⊗ₜ[R] n) = ⁅x, m⁆ ⊗ₜ[R] n + m ⊗ₜ[R] ⁅x, n⁆ := by
  change UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L (M ⊗[R] N)) _ _ = _
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieModule.toEnd_apply_apply,
    TensorProduct.LieModule.lie_tmul_right]

/-- The dimension of the tensor square. -/
example : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
    LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) V ∧
      Module.finrank ℂ (V ⊗[ℂ] V) = 607225887009 := by
  obtain ⟨V, add, scalar, bracket, lie, hdim, hirr, _⟩ := e8_irrep_tensor_square_decomp
  exact ⟨V, add, scalar, bracket, lie, hirr, by rw [Module.finrank_tensorProduct, hdim]⟩

/-- The tensor square has finitely many isotypic components and is not isotypic. -/
example : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (_ : LieRingModule (LieAlgebra.e₈ ℂ) V) (_ : LieModule ℂ (LieAlgebra.e₈ ℂ) V),
    (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ)) (V ⊗[ℂ] V)).Finite ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.e₈ ℂ))
        (V ⊗[ℂ] V)).Nontrivial := by
  obtain ⟨V, add, scalar, bracket, lie, _, _, hcount⟩ := e8_irrep_tensor_square_decomp
  refine ⟨V, add, scalar, bracket, lie, Set.finite_of_ncard_ne_zero (by rw [hcount]; decide), ?_⟩
  exact Set.one_lt_ncard_iff_nontrivial_and_finite.1 (by rw [hcount]; decide) |>.1

end Statement

open MathlibExt.Algebra.Lie.E8TensorSquare

section Lattice

/-- The highest root is a root; twice a simple root and `0` are not. -/
example : IsRoot (fw 7) ∧ ¬ IsRoot (2 • al 0) ∧ ¬ IsRoot 0 := by decide

/-- The pairings of the simple roots are the entries of the Cartan matrix. -/
example : ip (al 0) (al 2) = -1 ∧ ip (al 0) (al 1) = 0 ∧ ip (al 3) (al 3) = 2 := by decide

/-- There are `240` roots. -/
theorem card_root : Fintype.card Root = 240 := by
  have h := sum_root (fun _ => (1 : ℕ))
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at h
  rw [h]
  decide +kernel

/-- The adjoint module has dimension `248`. -/
example : Module.finrank ℂ Ad = 248 := by
  rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, card_root]

/-- The weight multiplicities of the module of dimension `779247`, by the norm of the weight. -/
example : normMult 10 = 1 ∧ normMult 0 = 1407 ∧ normMult 12 = 0 ∧ normMult 3 = 0 := by decide

end Lattice

section Verifier

/-- Accepted: a product of invariant forms of weight `0`. -/
example : IsWitness ([.kap 3 1, .kap 5 2, .kap 0 4],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
    ![2, 1, 3, 4, 3, 2, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]) := by decide +kernel

/-- Accepted: a product of weight `ω₈` with a bracket as an argument. -/
example : IsWitness ([.frm (.w 1) ![.br 2 3], .kap 1 5, .kap 4 0],
      ![-1, -2, -2, -4, -3, -2, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
      ![1, 2, 2, 4, 3, 2, 2, 0], ![2, 3, 4, 6, 5, 4, 3, 1]) ∧
    FormProduct.wt [.frm (.w 1) ![.br 2 3], .kap 1 5, .kap 4 0] = fw 7 := by decide +kernel

/-- Rejected: a vector is not used. -/
example : ¬ IsWitness ([.kap 3 1, .kap 5 2],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
    ![2, 1, 3, 4, 3, 2, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]) := by decide +kernel

/-- Rejected: a vector is used twice. -/
example : ¬ IsWitness ([.kap 3 1, .kap 5 2, .kap 0 4, .kap 0 4],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
    ![2, 1, 3, 4, 3, 2, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]) := by decide +kernel

/-- Rejected: the bracket of a vector with itself. -/
example : ¬ IsWitness ([.frm (.w 1) ![.br 2 2], .frm (.w 1) ![.one 3], .kap 1 5, .kap 4 0],
    ![-1, -2, -2, -4, -3, -2, -2, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 2, 2, 4, 3, 2, 2, 0], ![2, 3, 4, 6, 5, 4, 3, 1]) := by decide +kernel

/-- Rejected: the first vector is a root and has not norm `4`. -/
example : ¬ IsWitness ([.kap 3 1, .kap 5 2, .kap 0 4],
    ![-1, 0, -1, -1, -1, -1, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
    ![2, 1, 3, 4, 3, 2, 1, 0], ![1, 0, 1, 1, 1, 1, 1, 0]) := by decide +kernel

/-- Rejected: the extremal vectors do not pair to `2`. -/
example : ¬ IsWitness ([.kap 3 1, .kap 5 2, .kap 0 4],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![1, 0, 1, 1, 1, 1, 1, 0],
    ![2, 1, 3, 4, 3, 2, 1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0]) := by decide +kernel

/-- Rejected: the weights of the two extremal vectors do not add up to the weight of the form, so
the form vanishes on them. -/
example : ¬ IsWitness ([.kap 3 1, .kap 5 2, .kap 0 4],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0],
    ![-2, -1, -3, -4, -3, -2, -1, 0], ![-1, 0, -1, -1, -1, -1, -1, 0]) := by decide +kernel

/-- The weights of the table are dominant and lie below twice the highest weight. -/
example : ∀ x ∈ wts, (∀ i, 0 ≤ ip (al i) x) ∧ ∀ j, x j ≤ 2 * lam j := by decide +kernel

/-- Not in the table: a weight that is not dominant, and a dominant one that is too long. -/
example : fw 0 - al 0 ∉ wts ∧ 3 • lam ∉ wts := by decide +kernel

end Verifier
