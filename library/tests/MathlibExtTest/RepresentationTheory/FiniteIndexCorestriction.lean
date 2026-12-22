/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FiniteIndexCorestriction

/-!
Tests for `MathlibExt.RepresentationTheory.FiniteIndexCorestriction`.

`C₄ = ⟨r⟩` is cyclic of order four and `H = {1, r²}` has index two. Two coefficient
modules are used. The sign character `r ↦ -1` on `ZMod 5`, trivial on `H` but nontrivial
on `C₄`, tests only the counit-formula case of `groupCohomology.cor_spec`; the sums over
choices of representatives are shown independent of that choice, for two sections that
differ in every coset. The trivial action of `C₄` on `ZMod 4` tests the remaining cases
in degrees with nonzero cohomology: the Shapiro case, `k`-linearity and naturality in
degree one, where `H¹` is nonzero on both sides, and the norm case in degree zero, where
the norm of `1` is the nonzero value `2`.
-/

@[expose] public section

open CategoryTheory groupCohomology

namespace MathlibExtTest.RepresentationTheory.FiniteIndexCorestriction

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- The cyclic group of order four, written multiplicatively. -/
abbrev C₄ := Multiplicative (ZMod 4)

/-- The generator `r` of `C₄`. -/
def gen : C₄ := Multiplicative.ofAdd 1

/-- The subgroup `{1, r²}` of `C₄`: the even exponents. -/
def evenSub : Subgroup C₄ where
  carrier := {x | (Multiplicative.toAdd x).val % 2 = 0}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

lemma mem_evenSub {x : C₄} : x ∈ evenSub ↔ (Multiplicative.toAdd x).val % 2 = 0 := Iff.rfl

instance : DecidablePred (· ∈ evenSub) := fun _ => decidable_of_iff _ mem_evenSub.symm

/-- The element `r²` of `evenSub`. -/
def genSq : evenSub := ⟨gen * gen, by decide⟩

/-- Every coset of `evenSub` is the coset of `1` or of `r`. -/
lemma mk_cases (q : C₄ ⧸ evenSub) :
    q = ((1 : C₄) : C₄ ⧸ evenSub) ∨ q = ((gen : C₄) : C₄ ⧸ evenSub) := by
  refine QuotientGroup.induction_on q fun x => ?_
  rw [QuotientGroup.eq, QuotientGroup.eq]
  revert x
  decide

lemma mk_one_ne_mk_gen : ((1 : C₄) : C₄ ⧸ evenSub) ≠ ((gen : C₄) : C₄ ⧸ evenSub) := by
  rw [Ne, QuotientGroup.eq]
  decide

/-- `evenSub` has index two. -/
lemma evenSub_index : evenSub.index = 2 := by
  rw [Subgroup.index_eq_card, Nat.card_eq_two_iff]
  refine ⟨((1 : C₄) : C₄ ⧸ evenSub), ((gen : C₄) : C₄ ⧸ evenSub), mk_one_ne_mk_gen, ?_⟩
  rw [Set.eq_univ_iff_forall]
  intro q
  rcases mk_cases q with rfl | rfl <;> simp

/-- The quotient `C₄ ⧸ evenSub` has two elements. -/
lemma card_quotient : Fintype.card (C₄ ⧸ evenSub) = 2 := by
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, evenSub_index]

/-- A choice of left-coset representatives differing from `Quotient.out` in every coset. -/
noncomputable def σ₂ : C₄ ⧸ evenSub → C₄ := fun q => Quotient.out q * genSq

/-- `σ₂` is a section. -/
lemma σ₂_spec : ∀ q, ((σ₂ q : C₄) : C₄ ⧸ evenSub) = q := by
  intro q
  simp only [σ₂]
  conv_rhs => rw [← Quotient.out_eq q]
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply]
  have hmul : (Quotient.out q * (genSq : C₄))⁻¹ * Quotient.out q = (genSq : C₄)⁻¹ := by
    simp
  rw [hmul]
  exact Subgroup.inv_mem _ genSq.2

/-- `σ₂` differs from `Quotient.out` in every coset. -/
example : ∀ q : C₄ ⧸ evenSub, σ₂ q ≠ Quotient.out q := by
  intro q hcon
  simp only [σ₂] at hcon
  have h2 : Quotient.out q * (genSq : C₄) = Quotient.out q * 1 := by
    rw [mul_one]
    exact hcon
  have hrr : (genSq : C₄) = 1 := mul_left_cancel h2
  have hne : (gen * gen : C₄) ≠ 1 := by decide
  exact hne hrr

/-- The character of `C₄` on `ZMod 5` with `r ↦ -1`, trivial on `evenSub`. -/
def χ₄ : Representation (ZMod 5) C₄ (ZMod 5) where
  toFun x := (-1 : ZMod 5) ^ (Multiplicative.toAdd x).val • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp only [LinearMap.smul_apply, LinearMap.id_apply, mul_apply_eq_comp, smul_eq_mul, mul_one]
    revert a b
    decide

/-- `ZMod 5` as a representation of `C₄` through `χ₄`. -/
abbrev Aχ : Rep (ZMod 5) C₄ := Rep.of χ₄

/-- The generator acts by negation. -/
lemma Aχ_ρ_gen (y : ZMod 5) : Aχ.ρ gen y = -y := by
  revert y
  decide

/-- The action is nontrivial. -/
example : Aχ.ρ gen (1 : Aχ) ≠ (1 : Aχ) := by
  rw [Aχ_ρ_gen]
  decide

/-- The counit formula for `Quotient.out`. -/
example (x : Rep.coind evenSub.subtype (Rep.res evenSub.subtype Aχ)) :
    ((Rep.coindResAdjunction (ZMod 5) evenSub).counit.app Aχ).hom x =
      ∑ q : C₄ ⧸ evenSub, Aχ.ρ q.out (x.1 q.out⁻¹) :=
  (cor_spec evenSub Aχ).1 Quotient.out (fun q => Quotient.out_eq q) x

/-- The counit sum is independent of the choice of representatives. -/
example (x : Rep.coind evenSub.subtype (Rep.res evenSub.subtype Aχ)) :
    ∑ q : C₄ ⧸ evenSub, Aχ.ρ (σ₂ q) (x.1 (σ₂ q)⁻¹) =
      ∑ q : C₄ ⧸ evenSub, Aχ.ρ (Quotient.out q) (x.1 (Quotient.out q)⁻¹) := by
  rw [← (cor_spec evenSub Aχ).1 σ₂ σ₂_spec x,
    ← (cor_spec evenSub Aχ).1 Quotient.out (fun q => Quotient.out_eq q) x]

/-- `ZMod 4` as a trivial representation of `C₄`. -/
abbrev A₄ : Rep (ZMod 4) C₄ := Rep.trivial (ZMod 4) C₄ (ZMod 4)

instance : (Rep.res evenSub.subtype A₄).IsTrivial where
  out := fun _ => Rep.trivial_ρ _

/-- The identity hom `Additive C₄ →+ ZMod 4`. -/
def φ₄ : Additive C₄ →+ ZMod 4 where
  toFun x := Multiplicative.toAdd x.toMul
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `φ₄` sends the generator to `1`. -/
lemma φ₄_ofMul_gen : φ₄ (Additive.ofMul gen) = 1 := rfl

/-- `φ₄` is nonzero. -/
lemma φ₄_ne_zero : φ₄ ≠ 0 := by
  intro h
  have h2 := congrArg (fun f => f (Additive.ofMul gen)) h
  rw [φ₄_ofMul_gen] at h2
  have h3 : ((0 : Additive C₄ →+ ZMod 4) (Additive.ofMul gen)) = 0 := rfl
  rw [h3] at h2
  revert h2
  decide

/-- `H¹(C₄, A₄)` is nonzero. -/
lemma nontrivial_H1_A₄ : Nontrivial (groupCohomology A₄ 1) := by
  have hpt : ∀ z : (Additive C₄ →+ ZMod 4),
      (H1IsoOfIsTrivial A₄).hom ((H1IsoOfIsTrivial A₄).inv z) = z := fun z => by simp
  have hinj : Function.Injective ⇑(H1IsoOfIsTrivial A₄).inv := by
    intro a b hab
    have h2 := congrArg ⇑(H1IsoOfIsTrivial A₄).hom hab
    rwa [hpt, hpt] at h2
  obtain ⟨f, g, hfg⟩ := (⟨φ₄, 0, φ₄_ne_zero⟩ : Nontrivial (Additive C₄ →+ ZMod 4))
  exact ⟨(H1IsoOfIsTrivial A₄).inv f, (H1IsoOfIsTrivial A₄).inv g, fun hcon => hfg (hinj hcon)⟩

/-- Restriction of the identity hom to `evenSub`. -/
def φH : Additive evenSub →+ ZMod 4 where
  toFun x := Multiplicative.toAdd ((x.toMul : evenSub) : C₄)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- `φH` sends `r²` to `2`. -/
lemma φH_ofMul_genSq : φH (Additive.ofMul genSq) = 2 := rfl

/-- `φH` is nonzero. -/
lemma φH_ne_zero : φH ≠ 0 := by
  intro h
  have h2 := congrArg (fun f => f (Additive.ofMul genSq)) h
  rw [φH_ofMul_genSq] at h2
  have h3 : ((0 : Additive evenSub →+ ZMod 4) (Additive.ofMul genSq)) = 0 := rfl
  rw [h3] at h2
  revert h2
  decide

/-- `H¹(evenSub, Res A₄)` is nonzero. -/
lemma nontrivial_H1_res_A₄ : Nontrivial (groupCohomology (Rep.res evenSub.subtype A₄) 1) := by
  have hpt : ∀ z : (Additive evenSub →+ ZMod 4),
      (H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).hom
        ((H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).inv z) = z := fun z => by simp
  have hinj : Function.Injective ⇑(H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).inv := by
    intro a b hab
    have h2 := congrArg ⇑(H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).hom hab
    rwa [hpt, hpt] at h2
  obtain ⟨f, g, hfg⟩ := (⟨φH, 0, φH_ne_zero⟩ : Nontrivial (Additive evenSub →+ ZMod 4))
  exact ⟨(H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).inv f,
    (H1IsoOfIsTrivial (Rep.res evenSub.subtype A₄)).inv g, fun hcon => hfg (hinj hcon)⟩

/-- Corestriction is inverse Shapiro followed by the counit map, in degree one. -/
example : cor evenSub A₄ 1 =
    (coindIso (Rep.res evenSub.subtype A₄) 1).inv ≫
      map (MonoidHom.id C₄) ((Rep.coindResAdjunction (ZMod 4) evenSub).counit.app A₄) 1 :=
  (cor_spec evenSub A₄).2.1 1

/-- Corestriction is `k`-linear, in degree one. -/
example (r : ZMod 4) (x y : groupCohomology (Rep.res evenSub.subtype A₄) 1) :
    cor evenSub A₄ 1 (r • x + y) = r • cor evenSub A₄ 1 x + cor evenSub A₄ 1 y :=
  (cor_spec evenSub A₄).2.2.1 1 r x y

/-- Negation intertwines the trivial action. -/
lemma hintertw₄ (g : C₄) (v : A₄) :
    (-LinearMap.id : A₄ →ₗ[ZMod 4] A₄) (A₄.ρ g v) =
      A₄.ρ g ((-LinearMap.id : A₄ →ₗ[ZMod 4] A₄) v) := by
  simp

/-- Corestriction is natural, here for the negation endomorphism in degree one. -/
example : ∃ f : A₄ ⟶ A₄, f.hom.toLinearMap = (-LinearMap.id : A₄ →ₗ[ZMod 4] A₄) ∧
    (map (MonoidHom.id evenSub) ((Rep.resFunctor evenSub.subtype).map f) 1 ≫
      cor evenSub A₄ 1 =
    cor evenSub A₄ 1 ≫ map (MonoidHom.id C₄) f 1) := by
  refine ⟨Rep.ofHom (LinearMap.intertwiningMap_of_isIntertwiningMap _ _ _ hintertw₄), rfl, ?_⟩
  exact (cor_spec evenSub A₄).2.2.2.1 _ _ 1

/-- `1` is `evenSub`-invariant for the trivial action. -/
lemma ha₄₁ : ∀ h : evenSub, (Rep.res evenSub.subtype A₄).ρ h (1 : A₄) = 1 := fun _ => rfl

/-- In degree zero, the norm of `1` is `2`. -/
lemma norm_one_eq_two :
    ((H0Iso A₄).hom (cor evenSub A₄ 0 ((H0Iso (Rep.res evenSub.subtype A₄)).inv ⟨1, ha₄₁⟩)) :
      A₄) = 2 := by
  rw [(cor_spec evenSub A₄).2.2.2.2 Quotient.out (fun q => Quotient.out_eq q) ⟨1, ha₄₁⟩]
  simp only [Representation.trivial_apply, Finset.sum_const, Finset.card_univ, card_quotient]
  decide

/-- In degree zero, the norm of `1` is nonzero. -/
lemma norm_one_ne_zero :
    ((H0Iso A₄).hom (cor evenSub A₄ 0 ((H0Iso (Rep.res evenSub.subtype A₄)).inv ⟨1, ha₄₁⟩)) :
      A₄) ≠ 0 := by
  rw [norm_one_eq_two]
  decide

/-- The norm sum is independent of the choice of representatives. -/
example (a : (Rep.res evenSub.subtype A₄).ρ.invariants) :
    ∑ q : C₄ ⧸ evenSub, A₄.ρ (σ₂ q) (a : A₄) =
      ∑ q : C₄ ⧸ evenSub, A₄.ρ (Quotient.out q) (a : A₄) := by
  rw [← (cor_spec evenSub A₄).2.2.2.2 σ₂ σ₂_spec a,
    ← (cor_spec evenSub A₄).2.2.2.2 Quotient.out (fun q => Quotient.out_eq q) a]

end MathlibExtTest.RepresentationTheory.FiniteIndexCorestriction
