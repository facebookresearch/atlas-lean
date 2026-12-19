/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestrictionDegreeZero

/-!
# Corestriction for subgroups of finite index

Let `k` be a commutative ring, `G` a group, `H ≤ G` a subgroup of finite index and `A` a
`k`-linear `G`-representation. This file proves `groupCohomology.cor_spec`: in every degree,
corestriction is the inverse of Shapiro's isomorphism followed by the cohomology map induced
by the counit of `Rep.coindResAdjunction k H`; the counit sends `x` to `∑ σ, σ • x(σ⁻¹)` over
any system of left-coset representatives; corestriction is `k`-linear and natural in `A`; and
in degree zero it is the norm on invariants.

## References

* J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29, p. 70.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3 (2020), Chapter I, §5, 4. Corestriction, p. 47, and §6, the map `ν` and the
  left-hand diagram of Proposition (1.6.5), p. 63.
-/

@[expose] public section

universe u

open CategoryTheory

namespace groupCohomology

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Two representatives of the same left coset differ by right multiplication by `H`. -/
private lemma exists_mul_of_mk_eq {G : Type u} [Group G]
    (H : Subgroup G) {g₁ g₂ : G} (h : (g₁ : G ⧸ H) = (g₂ : G ⧸ H)) :
    ∃ t : H, g₂ = g₁ * t := by
  have hm := QuotientGroup.leftRel_apply.mp (Quotient.exact h)
  refine ⟨⟨g₁⁻¹ * g₂, hm⟩, ?_⟩
  simp

/-- The counit summand `g ↦ A.ρ g (x g⁻¹)` is constant on left cosets. -/
private lemma counitSummand_congr {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) (A : Rep.{u} k G) (x : Rep.coind H.subtype (Rep.res H.subtype A))
    {g₁ g₂ : G} (h : (g₁ : G ⧸ H) = (g₂ : G ⧸ H)) :
    A.ρ g₁ (x.1 g₁⁻¹) = A.ρ g₂ (x.1 g₂⁻¹) := by
  obtain ⟨t, rfl⟩ := exists_mul_of_mk_eq H h
  have h2 := x.2 t⁻¹ g₁⁻¹
  have h2' : x.1 ((t : G)⁻¹ * g₁⁻¹) = A.ρ ((t : G))⁻¹ (x.1 g₁⁻¹) := by simpa using h2
  rw [mul_inv_rev, map_mul, h2']
  simp

open TensorProduct in
/-- The counit of `Rep.coindResAdjunction k H`, summed over right-coset representatives. -/
private lemma counit_eq_sum_rightRel {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) (x : Rep.coind H.subtype (Rep.res H.subtype A)) :
    ((Rep.coindResAdjunction k H).counit.app A).hom x =
      ∑ r : Quotient (QuotientGroup.rightRel H), A.ρ (r.out)⁻¹ (x.1 r.out) := by
  simp only [Rep.coindResAdjunction_counit_app, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  change ((Rep.indResAdjunction k H.subtype).counit.app A).hom (Rep.coindToInd _ x) = _
  rw [Rep.coindToInd_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs => rw [← Quotient.out_eq r]
  simp only [Quotient.liftOn_mk]
  change ((Rep.indResAdjunction k H.subtype).counit.app A).hom
    (Representation.Coinvariants.mk _ (MonoidAlgebra.single r.out 1 ⊗ₜ[k] (x.1 r.out))) = _
  simp [Rep.indResAdjunction, Rep.indResHomEquiv]

/-- The counit sends `x` to `∑ σ, σ • x(σ⁻¹)`, over any left-coset representatives. -/
private lemma counit_apply {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) (σ : G ⧸ H → G) (hσ : ∀ q, (σ q : G ⧸ H) = q)
    (x : Rep.coind H.subtype (Rep.res H.subtype A)) :
    ((Rep.coindResAdjunction k H).counit.app A).hom x =
      ∑ q : G ⧸ H, A.ρ (σ q) (x.1 (σ q)⁻¹) := by
  rw [counit_eq_sum_rightRel H A x]
  refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) _ _ fun r => ?_
  have hL : ((((r.out)⁻¹ : G)) : G ⧸ H) =
      (QuotientGroup.quotientRightRelEquivQuotientLeftRel H r : G ⧸ H) := by
    conv_rhs => rw [← Quotient.out_eq r]
    rfl
  have hcc := counitSummand_congr H A x (hL.trans (hσ _).symm)
  simpa using hcc

/-- The norm summand `g ↦ A.ρ g a` is constant on left cosets for `H`-invariant `a`. -/
private lemma normSummand_congr {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) (A : Rep.{u} k G) (a : (Rep.res H.subtype A).ρ.invariants)
    {g₁ g₂ : G} (h : (g₁ : G ⧸ H) = (g₂ : G ⧸ H)) :
    A.ρ g₁ (a : A) = A.ρ g₂ (a : A) := by
  have ha : ∀ t : H, A.ρ (t : G) (a : A) = (a : A) := by
    intro t
    simpa using a.2 t
  obtain ⟨t, rfl⟩ := exists_mul_of_mk_eq H h
  rw [map_mul]
  exact congrArg _ (ha t).symm

/-- In degree zero, corestriction is the norm, over any left-coset representatives. -/
private lemma cor_zero_norm {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) (σ : G ⧸ H → G) (hσ : ∀ q, (σ q : G ⧸ H) = q)
    (a : (Rep.res H.subtype A).ρ.invariants) :
    ((H0Iso A).hom (cor H A 0 ((H0Iso (Rep.res H.subtype A)).inv a)) : A) =
      ∑ q : G ⧸ H, A.ρ (σ q) (a : A) := by
  rw [cor_zero_apply H A a]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact normSummand_congr H A a ((Quotient.out_eq q).trans (hσ q).symm)

/-- For a finite-index subgroup `H` of `G`, corestriction in every degree is inverse Shapiro
followed by the cohomology map induced by the counit of `Rep.coindResAdjunction k H`.
The counit sends `x` to `∑ σ, σ • x(σ⁻¹)`, over left-coset representatives. Corestriction is
`k`-linear and natural in the representation, and is the norm on invariants in degree zero.

The decidability instance is required by Mathlib's finite-index adjunction; classically it is
available for every subgroup. The coset sums allow any choice of left-coset representatives.

Sources: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, Example 1.29,
p. 70; J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
edition 2.3 (2020), Chapter I, §5, 4. Corestriction, p. 47, and §6, the map `ν` and the left-hand
diagram of Proposition (1.6.5), p. 63. -/
public theorem cor_spec {k G : Type u} [CommRing k] [Group G]
    (H : Subgroup G) [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]
    (A : Rep.{u} k G) :
    (∀ (σ : G ⧸ H → G), (∀ q, (σ q : G ⧸ H) = q) →
      ∀ x : Rep.coind H.subtype (Rep.res H.subtype A),
        ((Rep.coindResAdjunction k H).counit.app A).hom x =
          ∑ q : G ⧸ H, A.ρ (σ q) (x.1 (σ q)⁻¹)) ∧
    (∀ n : ℕ, cor H A n =
      (coindIso (Rep.res H.subtype A) n).inv ≫
        map (MonoidHom.id G) ((Rep.coindResAdjunction k H).counit.app A) n) ∧
    (∀ (n : ℕ) (r : k) (x y : groupCohomology (Rep.res H.subtype A) n),
      cor H A n (r • x + y) = r • cor H A n x + cor H A n y) ∧
    (∀ (A' : Rep.{u} k G) (f : A ⟶ A') (n : ℕ),
      map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n ≫ cor H A' n =
        cor H A n ≫ map (MonoidHom.id G) f n) ∧
    (∀ (σ : G ⧸ H → G), (∀ q, (σ q : G ⧸ H) = q) →
      ∀ a : (Rep.res H.subtype A).ρ.invariants,
        ((H0Iso A).hom (cor H A 0 ((H0Iso (Rep.res H.subtype A)).inv a)) : A) =
          ∑ q : G ⧸ H, A.ρ (σ q) (a : A)) := by
  refine ⟨fun σ hσ x => counit_apply H A σ hσ x, fun n => rfl, fun n r x y => ?_, fun A' f n =>
    cor_naturality f n, fun σ hσ a => cor_zero_norm H A σ hσ a⟩
  simp

end groupCohomology
