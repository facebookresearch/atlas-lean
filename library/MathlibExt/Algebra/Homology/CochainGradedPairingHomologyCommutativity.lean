/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainGradedPairingHomologyLaws

/-!
# Scalar commutation identities for cochain pairings on homology

Let `K` be a natural-index cochain complex over a commutative ring and `P`, `Q` two graded
pairings on it. Fix degrees `p`, `q` and an integer `z`. Suppose the chain-level pairings
satisfy `P(x,y) = z • Q(y,x)` after transport from degree `p + q` to degree `q + p`, for all
cycles `x` and `y`. The case where the identity holds on all chain terms is a special case.

The same identity holds on all homology classes, as an equality of elements in the graded
family `n ↦ K.homology n`. The scalar `z` is arbitrary, so the statement includes any
specified commutation sign.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace HomologicalComplex.CochainGradedPairing

variable (R : Type u) [CommRing R]

/-- Scalar commutation of chain pairings descends to graded homology.

For pairings `P` and `Q`, degrees `p`, `q`, and `z : ℤ`, assume the chain pairing values
satisfy the stated degree-transported scalar commutation identity on every pair of cycles.
Then the degree-`p + q` class of `P.pairHomology(x,y)` equals `z` times the degree-`q + p`
class of `Q.pairHomology(y,x)` for all homology classes `x` and `y`. In particular, this
applies when the identity holds on every pair of chain terms. -/
theorem pairHomology_comm_mk_of_pair
    {K : CochainComplex (ModuleCat.{u} R) ℕ}
    (P Q : CochainGradedPairing K K K) (z : ℤ)
    (p q : ℕ)
    (hpair : ∀ (x : K.cycles p) (y : K.cycles q),
      (K.XIsoOfEq (Nat.add_comm p q)).hom.hom
          ((P.pair p q).hom ((K.iCycles p).hom x ⊗ₜ[R] (K.iCycles q).hom y)) =
        z • (Q.pair q p).hom ((K.iCycles q).hom y ⊗ₜ[R] (K.iCycles p).hom x))
    (x : K.homology p) (y : K.homology q) :
    (GradedMonoid.mk (p + q)
        ((P.pairHomology p q).hom (x ⊗ₜ[R] y)) :
      GradedMonoid (fun n ↦ K.homology n)) =
      z • GradedMonoid.mk (q + p)
        ((Q.pairHomology q p).hom (y ⊗ₜ[R] x)) := by
  obtain ⟨x₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K.homologyπ p)).mp inferInstance x
  obtain ⟨y₀, rfl⟩ :=
    (ModuleCat.epi_iff_surjective (K.homologyπ q)).mp inferInstance y
  have h_eq : p + q = q + p := Nat.add_comm p q
  have h_left :
      (P.pairHomology p q).hom
          ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀) =
        (K.homologyπ (p + q)).hom ((P.pairCycles p q).hom (x₀ ⊗ₜ[R] y₀)) :=
    pairHomology_π_apply R P p q x₀ y₀
  have h_right :
      (Q.pairHomology q p).hom
          ((K.homologyπ q).hom y₀ ⊗ₜ[R] (K.homologyπ p).hom x₀) =
        (K.homologyπ (q + p)).hom ((Q.pairCycles q p).hom (y₀ ⊗ₜ[R] x₀)) :=
    pairHomology_π_apply R Q q p y₀ x₀
  have h_cyc :
      ((K.cyclesIsoOfEq h_eq).hom.hom)
          ((P.pairCycles p q).hom (x₀ ⊗ₜ[R] y₀)) =
        z • (Q.pairCycles q p).hom (y₀ ⊗ₜ[R] x₀) := by
    apply (ModuleCat.mono_iff_injective (f := K.iCycles (q + p))).mp inferInstance
    have htransport := ConcreteCategory.congr_hom (K.cyclesIsoOfEq_hom_iCycles h_eq)
      ((P.pairCycles p q).hom (x₀ ⊗ₜ[R] y₀))
    simp only [ConcreteCategory.comp_apply] at htransport
    rw [htransport]
    simp only [pairCycles_i_apply R, map_zsmul]
    exact hpair x₀ y₀
  have h_hom :
      ((K.homologyIsoOfEq h_eq).hom.hom)
          ((P.pairHomology p q).hom
            ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀)) =
        z • (Q.pairHomology q p).hom
          ((K.homologyπ q).hom y₀ ⊗ₜ[R] (K.homologyπ p).hom x₀) := by
    have htransport :=
      ConcreteCategory.congr_hom (K.homologyπ_comp_homologyIsoOfEq_hom h_eq)
        ((P.pairCycles p q).hom (x₀ ⊗ₜ[R] y₀))
    simp only [ConcreteCategory.comp_apply] at htransport
    rw [h_left, htransport, h_cyc, map_zsmul, h_right]
  have h_heq : HEq
      ((P.pairHomology p q).hom
        ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀))
      (z • (Q.pairHomology q p).hom
        ((K.homologyπ q).hom y₀ ⊗ₜ[R] (K.homologyπ p).hom x₀)) := by
    have ht : HEq
        ((P.pairHomology p q).hom
          ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀))
        (((K.homologyIsoOfEq h_eq).hom.hom)
          ((P.pairHomology p q).hom
            ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀))) :=
      (HomologicalComplex.homologyIsoOfEq_hom_apply_heq K h_eq
        ((P.pairHomology p q).hom
          ((K.homologyπ p).hom x₀ ⊗ₜ[R] (K.homologyπ q).hom y₀))).symm
    exact HEq.trans ht (heq_of_eq h_hom)
  exact Sigma.ext h_eq h_heq

end HomologicalComplex.CochainGradedPairing
