/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffinePerfectoidVSite
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Ring.Ideal

/-!
# Quotients of affine perfectoids

A closed proper ideal has a quotient among affine perfectoids when the image of the plus ring in the
quotient ring is integrally closed.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison

open CategoryTheory
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels

variable {p : ℕ} [Fact p.Prime]

/-- The image of a parameter has no inverse in the plus ring. -/
theorem image_parameter_mul_ne_one {Q M : Affine p} (q : M ⟶ Q) {c : M.ring} (hc : c ∈ M.plus) :
    q.hom (Q.parameter : Q.ring) * c ≠ 1 := by
  intro h
  have := CharP.nontrivial_of_char_ne_one (R := M.ring) (Fact.out : p.Prime).ne_one
  let u : M.ringˣ := Units.map q.hom.toMonoidHom Q.parameter
  have hu : IsTopologicallyNilpotent (u : M.ring) := Q.parameter_nilpotent.map q.continuous
  exact M.inv_notMem_plus hu (Units.inv_eq_of_mul_eq_one_right (u := u) h ▸ hc)

/-- Every element of the ring of `P` is a `p`th power. -/
theorem exists_frobenius_root (P : Affine p) (x : P.ring) : ∃ y : P.ring, y ^ p = x :=
  P.perfectRing.bijective_frobenius.2 x

private theorem firstCountable_ring (P : HuberPair) : FirstCountableTopology P.ring := by
  have := (P.hasBasis_nhds_zero P.parameter_nilpotent).isCountablyGenerated
  exact ⟨fun a ↦ by rw [← map_add_left_nhds_zero]; infer_instance⟩

-- A closed proper ideal has a quotient among affine perfectoids when the image of the plus ring in
-- the quotient ring is integrally closed.
/-- A closed proper ideal has a quotient pair if the plus ring has integrally closed image. -/
theorem exists_quotient (Q : Affine p) (I : Ideal Q.ring) (hI : IsClosed (I : Set Q.ring))
    (hne : I ≠ ⊤)
    (hi : IsIntegrallyClosedIn (Q.plus.map (Ideal.Quotient.mk I)) (Q.ring ⧸ I)) :
    ∃ (L : Affine p) (i : L ⟶ Q), Function.Surjective i.hom ∧ (∀ a, i.hom a = 0 ↔ a ∈ I) ∧
      (∀ b, b ∈ L.plus ↔ ∃ a ∈ Q.plus, i.hom a = b) ∧
      ∀ (M : Affine p) (q : M ⟶ Q), (∀ a ∈ I, q.hom a = 0) → ∃ u : M ⟶ L, u ≫ i = q := by
  let R := Q.ring ⧸ I
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hne
  let _ : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have := firstCountable_ring Q.toHuberPair
  have : CompleteSpace R := QuotientAddGroup.completeSpace_right Q.ring I.toAddSubgroup
  have : IsClosed (I.toAddSubgroup : Set Q.ring) := hI
  have : T2Space R := by
    have : T3Space (Q.ring ⧸ I.toAddSubgroup) := inferInstance
    exact (inferInstance : T2Space (Q.ring ⧸ I.toAddSubgroup))
  let π : Q.ring →+* R := Ideal.Quotient.mk I
  have hπ : IsOpenQuotientMap π := QuotientRing.isOpenQuotientMap_mk I
  have : CharP R p := by
    refine (CharP.charP_iff_prime_eq_zero Fact.out).mpr ?_
    have := congrArg π (CharP.cast_eq_zero Q.ring p)
    rwa [map_natCast, map_zero] at this
  let S : Subring R := Q.plus.map π
  have ho : IsOpen (S : Set R) := hπ.isOpenMap _ Q.plus_open
  have hb : IsBoundedSet R S := by
    intro U hU
    obtain ⟨V, hV, hv⟩ := Q.uniform (π ⁻¹' U)
      (hπ.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    refine ⟨π '' V, by rw [← map_zero π]; exact hπ.isOpenMap.image_mem_nhds hV, ?_⟩
    rintro _ ⟨v, hv', rfl⟩ _ ⟨a, ha, rfl⟩
    rw [← map_mul]
    exact hv v hv' a (Q.plus_bound ha)
  let u : Rˣ := Units.map π.toMonoidHom Q.parameter
  have hu : IsTopologicallyNilpotent (u : R) := Q.parameter_nilpotent.map hπ.continuous
  have hF : Function.Surjective fun x : R ↦ x ^ p := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := exists_frobenius_root Q a
    exact ⟨π b, (map_pow π b p).symm⟩
  refine ⟨CharPPerfectoidPair.ofBounded S u ho hi hb hu p hF,
    ⟨π, hπ.continuous, fun a ha ↦ ⟨a, ha, rfl⟩⟩, Ideal.Quotient.mk_surjective,
    fun a ↦ Ideal.Quotient.eq_zero_iff_mem, fun b ↦ Iff.rfl, fun M q hq ↦ ?_⟩
  refine ⟨⟨Ideal.Quotient.lift I q.hom hq, ?_, ?_⟩,
    RingMap.ext _ _ (Ideal.Quotient.lift_comp_mk ..)⟩
  · exact hπ.isQuotientMap.continuous_iff.mpr q.continuous
  · rintro _ ⟨a, ha, rfl⟩
    exact q.plus a ha

/-- An element that is integral over `S` and has an inverse in `S` lies in `S`. -/
theorem mem_of_isIntegral_of_mul_eq_one {A : Type} [CommRing A] (S : Subring A) {x y : A}
    (hy : y ∈ S) (hxy : x * y = 1) (hx : IsIntegral S x) : x ∈ S := by
  have := Algebra.IsIntegral.adjoin (R := S) (S := {x}) (by simpa using hx)
  let i := algebraMap S (Algebra.adjoin S {x})
  have : IsLocalHom i := (algebraMap_isIntegral_iff.2 this).isLocalHom fun _ _ h ↦
    Subtype.ext (congrArg (Algebra.adjoin S {x}).val h)
  obtain ⟨u, hu⟩ := isUnit_of_map_unit i ⟨y, hy⟩ (.of_mul_eq_one ⟨x, Algebra.subset_adjoin rfl⟩
    (Subtype.ext ((mul_comm _ _).trans hxy)))
  have h : y * (↑u⁻¹ : S) = 1 := congrArg Subtype.val (hu ▸ u.mul_inv)
  rw [← mul_one x, ← h, ← mul_assoc, hxy, one_mul]
  exact Subtype.property _

/-- If `f` is monic and `t * f.coeff k` lies in the plus ring, so does `t * r` for a root `r`. -/
theorem scaled_root_mem (P : HuberPair) (f : Polynomial P.ring) (hf : f.Monic) {t : P.ring}
    (h : ∀ k, t * f.coeff k ∈ P.plus) {r : P.ring} (hr : f.eval r = 0) : t * r ∈ P.plus := by
  have hl (k : ℕ) : (Polynomial.C t * f).coeff k ∈ Set.range P.plus.subtype :=
    ⟨⟨t * f.coeff k, h k⟩, (Polynomial.coeff_C_mul f).symm⟩
  obtain ⟨g, hg⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 hl)
  have hi := RingHom.isIntegralElem_leadingCoeff_mul P.plus.subtype g r (by
    rw [← Polynomial.eval_map, hg, Polynomial.eval_mul, hr, mul_zero])
  rw [← Polynomial.leadingCoeff_map_of_injective Subtype.val_injective, hg,
    Polynomial.leadingCoeff_mul_monic hf, Polynomial.leadingCoeff_C] at hi
  exact Subring.isIntegrallyClosedIn_iff.mp P.plus_integral hi

end MathlibExt.AlgebraicGeometry.PerfectoidSiteComparison
