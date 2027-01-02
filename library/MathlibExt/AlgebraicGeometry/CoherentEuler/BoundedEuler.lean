/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.ResolutionCohomology
public import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import MathlibExt.AlgebraicGeometry.CoherentEuler.DerivedDirectImage
public import MathlibExt.AlgebraicGeometry.ModelIntersectionDegrees

/-!
# Euler numbers of presentations of the derived direct image

* `boundedEuler_presentation`: let `f : X ⟶ Spec K` be a scheme over a field and `E` a sheaf of
  modules on `X`. The Euler number of a bounded complex of finite-dimensional vector spaces that
  presents the derived direct image of `E` is the Euler characteristic of `E`.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open CategoryTheory.Abelian

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

open CoherentCurveLinearSeries DerivedDirectImage

universe u

/-! ### Global sections over the spectrum of a field -/

section Point

variable {K : Type u} [Field K]

private instance instPreservesZeroMorphismsModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesZeroMorphisms :=
  have : (moduleSpecΓFunctor (R := .of K)).IsRightAdjoint := tilde.adjunction.isRightAdjoint
  Functor.preservesZeroMorphisms_of_isRightAdjoint _

private theorem app_top_surjective_of_epi {M N : (Spec (.of K)).Modules} (φ : M ⟶ N) [Epi φ] :
    Function.Surjective (φ.app ⊤) := by
  intro s
  let y : Spec (.of K) := default
  obtain ⟨V, i, hy, t, ht⟩ := (Scheme.Modules.Hom.epi_iff_locallySurjective φ).1 inferInstance
    ⊤ s y trivial
  have hV : V = ⊤ := by
    ext z
    rw [Subsingleton.elim z y]
    exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩
  subst hV
  refine ⟨t, ht.trans ?_⟩
  exact rs_self N i s

private instance instPreservesEpimorphismsModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesEpimorphisms where
  preserves φ _ := (ModuleCat.epi_iff_surjective _).2 (app_top_surjective_of_epi φ)

private instance instPreservesHomologyModuleSpecΓ :
    (moduleSpecΓFunctor (R := .of K)).PreservesHomology := by
  have : PreservesLimits (moduleSpecΓFunctor (R := .of K)) :=
    tilde.adjunction.rightAdjoint_preservesLimits
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

-- The sections of a direct image over the spectrum of a field.
private def pushSecEquiv (M : X.Modules) :
    (moduleSpecΓFunctor (R := .of K)).obj ((Scheme.Modules.pushforward f).obj M) ≃ₗ[K]
      Sec f M where
  toFun s := s
  invFun s := s
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

-- The sections of direct images over the spectrum of a field, naturally in the sheaf.
private def pushSecIso : Scheme.Modules.pushforward f ⋙ moduleSpecΓFunctor (R := .of K) ≅
    sectionsFunctor f :=
  NatIso.ofComponents (fun M ↦ (pushSecEquiv f M).toModuleIso) fun _ ↦ rfl

end Point

/-! ### Homology of isomorphic objects of the derived category -/

section Derived

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A]

-- Complexes which are isomorphic in the derived category have isomorphic homology.
private def homologyIsoOfQIso {C D : CochainComplex A ℤ}
    (e : DerivedCategory.Q.obj C ≅ DerivedCategory.Q.obj D) (n : ℤ) :
    C.homology n ≅ D.homology n :=
  ((DerivedCategory.homologyFunctorFactors A n).app C).symm ≪≫
    (DerivedCategory.homologyFunctor A n).mapIso e ≪≫
      (DerivedCategory.homologyFunctorFactors A n).app D

variable {B : Type*} [Category B] [Abelian B] (G : A ⥤ B) [G.PreservesZeroMorphisms]
  [G.PreservesHomology]

omit [HasDerivedCategory A] in
-- An exact functor commutes with homology.
private def mapComplexHomologyIso (C : CochainComplex A ℤ) (n : ℤ) :
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj C).homology n ≅ G.obj (C.homology n) :=
  (C.sc n).mapHomologyIso G

end Derived

/-! ### Euler characteristics of bounded complexes -/

section Euler

open BoundedProjectiveDeterminants ModelIntersectionDegrees

-- The sign of an integer degree.
private abbrev sgn (i : ℤ) : ℤ := (i.negOnePow : ℤ)

private theorem sgn_succ (i : ℤ) : sgn (i + 1) = -sgn i := by
  rw [sgn, Int.negOnePow_succ, Units.val_neg]

variable {K : Type} [Field K] (C : BoundedProjectiveDeterminants.Complex K)

-- The rank of the differential into degree `i`.
private def rk (i : ℤ) : ℤ := Module.finrank K (LinearMap.range (C.cochain.d (i - 1) i).hom)

private theorem finrank_X (i : ℤ) : (Module.finrank K (C.cochain.X i) : ℤ) =
    Module.finrank K (C.cochain.homology i) + rk C i + rk C (i + 1) := by
  let S := C.cochain.sc' (i - 1) i (i + 1)
  have : Module.Finite K S.X₂ := C.finite i
  have h := finrank_homology S
  have e : C.cochain.homology i ≅ S.homology :=
    ShortComplex.homologyMapIso (C.cochain.isoSc' _ _ _ (by simp) (by simp))
  have h₁ : Module.finrank K S.homology = Module.finrank K (C.cochain.homology i) :=
    e.symm.toLinearEquiv.finrank_eq
  have h₂ : rk C (i + 1) = Module.finrank K (LinearMap.range S.g.hom) := by
    have (j : ℤ) (hj : j = i) : (Module.finrank K (LinearMap.range (C.cochain.d j (i + 1)).hom) :
        ℤ) = Module.finrank K (LinearMap.range (C.cochain.d i (i + 1)).hom) := by rw [hj]
    exact this _ (by ring)
  have h₃ : rk C i = Module.finrank K (LinearMap.range S.f.hom) := rfl
  rw [h₂, h₃, ← h₁]
  exact_mod_cast h.symm

private theorem sum_sgn (a : ℤ) (N : ℕ) : ∑ k ∈ Finset.range N, sgn (a + k) *
      (Module.finrank K (C.cochain.X (a + k)) : ℤ) =
    ∑ k ∈ Finset.range N, sgn (a + k) * (Module.finrank K (C.cochain.homology (a + k)) : ℤ) +
      sgn a * rk C a - sgn (a + N) * rk C (a + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, finrank_X, Nat.cast_succ, ← add_assoc,
      sgn_succ]
    ring

private theorem rk_eq_zero_of_isZero {i : ℤ} (h : IsZero (C.cochain.X (i - 1))) : rk C i = 0 := by
  have h₁ : C.cochain.d (i - 1) i = 0 := h.eq_of_src _ _
  rw [rk, h₁]
  simp

private theorem rk_eq_zero_of_isZero' {i : ℤ} (h : IsZero (C.cochain.X i)) : rk C i = 0 := by
  have h₁ : C.cochain.d (i - 1) i = 0 := h.eq_of_tgt _ _
  rw [rk, h₁]
  simp

private theorem finrank_eq_zero_of_isZero {M : ModuleCat.{0} K} (h : IsZero M) :
    Module.finrank K M = 0 := by
  have := ModuleCat.subsingleton_of_isZero h
  exact Module.finrank_zero_of_subsingleton

private theorem boundedEuler_eq_sum (a : ℤ) (N : ℕ)
    (h : ∀ i : ℤ, i < a ∨ a + N ≤ i → IsZero (C.cochain.X i)) :
    boundedEuler C = ∑ k ∈ Finset.range N, sgn (a + k) *
      (Module.finrank K (C.cochain.X (a + k)) : ℤ) := by
  classical
  let g (i : ℤ) : ℤ := sgn i * (Module.finrank K (C.cochain.X i) : ℤ)
  have hg : (fun i : ℤ ↦ if Even i then (Module.finrank K (C.cochain.X i) : ℤ)
      else -(Module.finrank K (C.cochain.X i) : ℤ)) = g := by
    funext i
    by_cases h : Even i
    · simp only [g, sgn, h, ite_true, Int.negOnePow_even i h, Units.val_one, one_mul]
    · simp only [g, sgn, h, ite_false, Int.negOnePow_odd i (Int.not_even_iff_odd.1 h),
        Units.val_neg, Units.val_one, neg_one_mul]
  let T := (support_finite K C).toFinset
  have h₁ : boundedEuler C = ∑ i ∈ T, g i := by
    rw [boundedEuler, hg, degrees]
    have h₂ := Finset.sort_eq T (· ≤ ·)
    rw [Finset.sum, ← h₂, Multiset.map_coe, Multiset.sum_coe]
  have h₂ : ∑ k ∈ Finset.range N, g (a + k) =
      ∑ i ∈ (Finset.range N).image fun k : ℕ ↦ a + (k : ℤ), g i :=
    (Finset.sum_image fun k _ l _ hkl ↦ by simpa using hkl).symm
  rw [h₁]
  refine Eq.trans ?_ h₂.symm
  refine Finset.sum_subset (fun i hi ↦ ?_) fun i _ hi ↦ ?_
  · have hi' : ¬ IsZero (C.cochain.X i) := (support_finite K C).mem_toFinset.1 hi
    have h₃ := mt (h i) hi'
    rw [not_or, not_lt, not_le] at h₃
    refine Finset.mem_image.2 ⟨(i - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
  · have hi' : IsZero (C.cochain.X i) := by
      by_contra h₃
      exact hi ((support_finite K C).mem_toFinset.2 h₃)
    simp only [g]
    rw [finrank_eq_zero_of_isZero hi', Nat.cast_zero, mul_zero]

-- The Euler number of a bounded complex is the alternating sum of the dimensions of its
-- homology.
private theorem boundedEuler_eq_homology (a : ℤ) (N : ℕ)
    (h : ∀ i : ℤ, i < a ∨ a + N ≤ i → IsZero (C.cochain.X i)) :
    boundedEuler C = ∑ k ∈ Finset.range N, sgn (a + k) *
      (Module.finrank K (C.cochain.homology (a + k)) : ℤ) := by
  rw [boundedEuler_eq_sum C a N h, sum_sgn, rk_eq_zero_of_isZero C (h _ (Or.inl (by omega))),
    rk_eq_zero_of_isZero' C (h _ (Or.inr le_rfl)), mul_zero, add_zero, mul_zero, sub_zero]

end Euler

/-! ### Presentations of the derived direct image -/

section Presentation

open RelativeDeterminantPairings AffineDerivedCoefficientModules BoundedProjectiveDeterminants
open ModelIntersectionDegrees FourierMukai

attribute [local instance] HasDerivedCategory.standard

variable [HasDerivedPullbacks.{0}] [HasDerivedPushforwards.{0}]
  {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) (E : X.Modules)
  (P : AffinePresentation (directImage f E) (.of K) (𝟙 (Spec (.of K))))

-- The homology of a presentation of the derived direct image.
private def presentationHomologyIso (I : InjectiveResolution E) (n : ℤ) :
    P.complex.cochain.homology n ≅ (secComplex f I).homology n := by
  have : PreservesFiniteLimits (tilde.functor (.of K)) :=
    CoherentClosure.instPreservesFiniteLimitsTildeFunctor
  let G := moduleSpecΓFunctor (R := .of K)
  let J := ((Scheme.Modules.pushforward f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    I.cochainComplex
  let T := tildeComplex (.of K) P.complex.cochain
  let e₁ : DerivedCategory.Q.obj T ≅ DerivedCategory.Q.obj J :=
    ((derivedTildeFactors (.of K)).app P.complex.cochain).symm ≪≫ P.comparison ≪≫
      (derivedPullbackIdIso _).app _ ≪≫ derivedPushforwardSingleIso f I
  let e₂ : P.complex.cochain ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj T :=
    (Functor.mapHomologicalComplexIdIso _ _).symm.app P.complex.cochain ≪≫
      (NatIso.mapHomologicalComplex (tilde.toTildeΓNatIso (R := .of K))
        (ComplexShape.up ℤ)).app P.complex.cochain
  let e₃ : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj J ≅ secComplex f I :=
    (NatIso.mapHomologicalComplex (pushSecIso f) (ComplexShape.up ℤ)).app I.cochainComplex
  exact (HomologicalComplex.homologyMapIso e₂ n) ≪≫ mapComplexHomologyIso G T n ≪≫
    G.mapIso (homologyIsoOfQIso e₁ n) ≪≫ (mapComplexHomologyIso G J n).symm ≪≫
      HomologicalComplex.homologyMapIso e₃ n

/-- **Euler number of a presentation of the derived direct image.** Assume that derived pullbacks
and derived direct images of complexes of sheaves of modules exist. Let `f : X ⟶ Spec K` be a
morphism of schemes with `K` a field and `E` a sheaf of modules on `X`. Let `C` be a bounded complex
of finite-dimensional vector spaces over `K` with an isomorphism, in the derived category of
`Spec K`, between the associated complex of sheaves and the pullback along the identity of the
derived direct image of `E` (`AffinePresentation`). Then the sum over the degrees `i` of `(-1) ^ i`
times the dimension of the term of `C` in degree `i` is the Euler characteristic of `E` (`chi`). -/
theorem boundedEuler_presentation : boundedEuler P.complex = chi f E := by
  let I := injectiveResolution E
  let C := P.complex
  obtain ⟨a, b, hab⟩ := C.bounded
  let A := (-a).toNat
  let B := (b + 1).toNat
  have hzero (i : ℤ) (h : i < -(A : ℤ) ∨ (B : ℤ) ≤ i) : IsZero (C.cochain.X i) := hab i (by omega)
  have hH (n : ℕ) : Module.finrank K (C.cochain.homology (n : ℤ)) = Module.finrank K (H f E n) :=
    (presentationHomologyIso f E P I n).toLinearEquiv.finrank_eq.trans
      (nonempty_homology_secComplex f I n).some.finrank_eq
  have hneg (i : ℤ) (hi : i < 0) : Module.finrank K (C.cochain.homology i) = 0 :=
    (presentationHomologyIso f E P I i).toLinearEquiv.finrank_eq.trans
      (finrank_eq_zero_of_isZero (isZero_homology_secComplex f I hi))
  have hsub (n : ℕ) (hn : n ≥ B) : Subsingleton (H f E n) := by
    have h₁ : IsZero (C.cochain.homology (n : ℤ)) :=
      (C.cochain.exactAt_iff_isZero_homology n).1 (HomologicalComplex.ExactAt.of_isZero
        (hzero n (Or.inr (by exact_mod_cast hn))))
    have := ModuleCat.subsingleton_of_isZero h₁
    exact ((presentationHomologyIso f E P I n).toLinearEquiv.trans
      (nonempty_homology_secComplex f I n).some).symm.injective.subsingleton
  rw [chi_eq_sum hsub, boundedEuler_eq_homology P.complex (-(A : ℤ)) (A + B) fun i hi ↦
    hzero i (by push_cast at hi; omega), Finset.sum_range_add]
  have h₁ : ∑ k ∈ Finset.range A, sgn (-(A : ℤ) + k) *
      (Module.finrank K (C.cochain.homology (-(A : ℤ) + k)) : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have := Finset.mem_range.1 hk
    rw [hneg _ (by omega), Nat.cast_zero, mul_zero]
  refine (congrArg (· + _) h₁).trans ((zero_add _).trans (Finset.sum_congr rfl fun k _ ↦ ?_))
  have h₂ : (-(A : ℤ) + ((A + k : ℕ) : ℤ)) = k := by push_cast; ring
  rw [h₂, sgn, Int.coe_negOnePow_natCast]
  exact congrArg _ (congrArg _ (hH k))

end Presentation

end MathlibExt.AlgebraicGeometry.ModulesCohomology
