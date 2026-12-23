/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.RelativePrismaticCohomology
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.RingTheory.AdicCompletion.Completeness
import MathlibExt.Algebra.Category.ModuleCat.FlatTensorAcyclic
import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution
import MathlibExt.AlgebraicGeometry.GeneralPrismaticComparisonIdealBaseChange
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Exactness
import MathlibExt.CategoryTheory.Abelian.LeftDerived.Isomorphism

/-!
# Derived completeness of relative prismatic cohomology

For a bounded prism $(A, I)$ and a $p$-adic formal scheme $X$ over $\operatorname{Spf}(A/I)$ with
smooth levels, the relative prismatic cohomology $R\Gamma_\Delta(X/A)$ is derived
$(p, I)$-complete (`prismaticIsComplete`).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.PrismaticAlgebraModels

open CategoryTheory CategoryTheory.Limits TensorProduct
open MathlibExt.RingTheory
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.RingTheory.DerivedAdicCompleteness
open MathlibExt.AlgebraicGeometry.RelativePrismaticCohomology
open MathlibExt.AlgebraicGeometry.RelativePrismaticSite
open MathlibExt.AlgebraicGeometry.PadicFormalSchemes
open _root_.AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

section Homological

universe w

/-! ### The telescope of an element and derived completeness -/

/-- The endomorphism `x ↦ (xₖ - f xₖ₊₁)ₖ` of the module of sequences in `M`. Derived
`f`-completeness of `M` says that it is bijective. -/
private def milnor {R : Type} [CommRing R] (f : R) (M : Type*) [AddCommGroup M] [Module R M] :
    (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - f • LinearMap.funLeft R M Nat.succ

private theorem milnor_apply {R : Type} [CommRing R] (f : R) {M : Type*} [AddCommGroup M]
    [Module R M] (x : ℕ → M) (k : ℕ) : milnor f M x k = x k - f • x (k + 1) := rfl

section Telescope

open Polynomial

variable (B : Type) [CommRing B] (f : B)

/-- Multiplication by `1 - f X` on polynomials. -/
private def telescopeMap : B[X] →ₗ[B] B[X] := LinearMap.mulLeft B (1 - C f * X)

/-- Evaluation of polynomials at the inverse of `f`. It is the cokernel of `telescopeMap`. -/
private def telescopeEval : B[X] →ₗ[B] Localization.Away f :=
  (Localization.awayEquivAdjoin f).symm.toLinearMap ∘ₗ
    (AdjoinRoot.mkₐ (C f * X - 1)).toLinearMap.restrictScalars B

private theorem telescopeMap_injective : Function.Injective (telescopeMap B f) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have hq' : (1 - C f * X) * q = 0 := hq
  rw [sub_mul, one_mul, sub_eq_zero, mul_assoc] at hq'
  ext n
  induction n with
  | zero => rw [hq', coeff_C_mul, coeff_X_mul_zero, mul_zero, coeff_zero]
  | succ n ih => rw [hq', coeff_C_mul, coeff_X_mul, ih, coeff_zero, mul_zero, coeff_zero]

private theorem telescope_exact :
    Function.Exact (telescopeMap B f) (telescopeEval B f) := by
  intro q
  have h1 : telescopeEval B f q = 0 ↔ AdjoinRoot.mk (C f * X - 1) q = 0 :=
    (Localization.awayEquivAdjoin f).symm.map_eq_zero_iff
  rw [h1, AdjoinRoot.mk_eq_zero]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by change (1 - C f * X) * -r = _; ring⟩
  · rintro ⟨r, rfl⟩
    exact ⟨-r, by change (1 - C f * X) * r = _; ring⟩

private theorem telescopeEval_surjective : Function.Surjective (telescopeEval B f) :=
  (Localization.awayEquivAdjoin f).symm.surjective.comp AdjoinRoot.mk_surjective

/-- A linear map from the lift of `M` to the lift of `N`. -/
private def uliftHom {M N : Type} [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N]
    (g : M →ₗ[B] N) :
    ModuleCat.of B (ULift.{1} M) ⟶ ModuleCat.of B (ULift.{1} N) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ g ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- For a derived `f`-complete ring, `milnor f` is bijective on sequences in the ring. -/
private theorem milnor_bijective_of_isCompleteAt
    (h : IsCompleteAt B (ringObject B) f) : Function.Bijective (milnor f B) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{1} B) 0
  let E : ShortComplex (ModuleCat.{1} B) :=
    ShortComplex.mk (uliftHom B (telescopeMap B f)) (uliftHom B (telescopeEval B f)) (by
      ext q
      exact (telescope_exact B f).apply_apply_eq_zero q.down)
  have hE : E.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro q hq
      obtain ⟨r, hr⟩ := (telescope_exact B f q.down).1 (congrArg ULift.down hq)
      exact ⟨ULift.up r, ULift.ext hr⟩
    · rw [ModuleCat.mono_iff_injective]
      intro q r hqr
      exact ULift.ext (telescopeMap_injective B f (congrArg ULift.down hqr))
    · rw [ModuleCat.epi_iff_surjective]
      intro x
      obtain ⟨q, hq⟩ := telescopeEval_surjective B f x.down
      exact ⟨ULift.up q, ULift.ext hq⟩
  let T := hE.singleTriangle
  have hT : T ∈ distTriang (DerivedCategory (ModuleCat.{1} B)) := hE.singleTriangle_distinguished
  let N : ModuleCat.{1} B := ModuleCat.of B (ULift.{1} B)
  let ofSeq (x : ℕ → B) : B[X] →ₗ[B] B :=
    Polynomial.lsum fun k => LinearMap.toSpanSingleton B B (x k)
  have ofSeq_monomial (x : ℕ → B) (k : ℕ) : ofSeq x (X ^ k) = x k := by
    rw [X_pow_eq_monomial]
    change (monomial k (1 : B)).sum (fun k a => a • x k) = x k
    exact (sum_monomial_index 1 (fun k a => a • x k) (zero_smul _ _)).trans (one_smul _ _)
  have toSeq (g : B[X] →ₗ[B] B) (k : ℕ) :
      (g ∘ₗ telescopeMap B f) (X ^ k) = milnor f B (fun k => g (X ^ k)) k := by
    rw [milnor_apply, ← map_smul, ← map_sub]
    refine congrArg g ?_
    change (1 - C f * X) * X ^ k = X ^ k - f • X ^ (k + 1)
    rw [smul_eq_C_mul, pow_succ]
    ring
  have hext {g g' : B[X] →ₗ[B] B} (hg : ∀ k, g (X ^ k) = g' (X ^ k)) : g = g' := by
    refine Polynomial.lhom_ext' fun k => LinearMap.ext_ring ?_
    simpa [X_pow_eq_monomial] using hg k
  have hS {g : B[X] →ₗ[B] B} (hg : S.map (uliftHom B g) = 0) : g = 0 := by
    have h0 : uliftHom B g = 0 := S.map_injective (by rw [hg, Functor.map_zero])
    ext k
    exact congrArg ULift.down (ConcreteCategory.congr_hom h0 (ULift.up (monomial k (1 : B))))
  have hcomp (g : B[X] →ₗ[B] B) :
      uliftHom B (g ∘ₗ telescopeMap B f) = uliftHom B (telescopeMap B f) ≫ uliftHom B g := rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : ofSeq x ∘ₗ telescopeMap B f = 0 := by
      apply hext
      intro k
      rw [toSeq]
      simp only [ofSeq_monomial]
      rw [hx]
      rfl
    have h1 : T.mor₁ ≫ S.map (uliftHom B (ofSeq x)) = 0 := by
      change S.map (uliftHom B (telescopeMap B f)) ≫ S.map (uliftHom B (ofSeq x)) = 0
      rw [← S.map_comp, ← hcomp, h0]
      exact S.map_zero _ _
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₂ T hT _ h1
    have hg0 : g = 0 := by
      have := h 0 ((shiftFunctorZero _ ℤ).hom.app (localizationObject B f) ≫ g)
      rwa [← cancel_epi ((shiftFunctorZero _ ℤ).hom.app (localizationObject B f)), Limits.comp_zero]
    have h2 : ofSeq x = 0 := hS (by rw [hg, hg0, Limits.comp_zero])
    funext k
    rw [← ofSeq_monomial x k, h2]
    rfl
  · intro y
    have h1 : T.invRotate.mor₁ ≫ S.map (uliftHom B (ofSeq y)) = 0 :=
      h (-1) _
    obtain ⟨g, hg⟩ := Pretriangulated.Triangle.yoneda_exact₂ T.invRotate
      (Pretriangulated.inv_rot_of_distTriang T hT) _ h1
    obtain ⟨g', rfl⟩ := S.map_surjective g
    let x : B[X] →ₗ[B] B := ULift.moduleEquiv.toLinearMap ∘ₗ g'.hom ∘ₗ
      ULift.moduleEquiv.symm.toLinearMap
    have hx : uliftHom B x = g' := rfl
    have h2 : ofSeq y = x ∘ₗ telescopeMap B f := by
      rw [← sub_eq_zero]
      apply hS
      have h3 : S.map (uliftHom B (ofSeq y)) = S.map (uliftHom B (x ∘ₗ telescopeMap B f)) := by
        rw [hcomp, S.map_comp, hx]
        exact hg
      have h4 : uliftHom B (ofSeq y - x ∘ₗ telescopeMap B f) =
          uliftHom B (ofSeq y) - uliftHom B (x ∘ₗ telescopeMap B f) := rfl
      rw [h4, S.map_sub, h3, sub_self]
    refine ⟨fun k => x (X ^ k), funext fun k => ?_⟩
    rw [← toSeq, ← h2, ofSeq_monomial]

end Telescope

/-- For an adically complete ring, `milnor f` is bijective for every `f` in the ideal. -/
private theorem milnor_bijective_of_isAdicComplete (B : Type) [CommRing B] (K : Ideal B)
    (h : IsAdicComplete K B) (f : B) (hf : f ∈ K) : Function.Bijective (milnor f B) := by
  have hmem (n : ℕ) (x : B) : x ∈ (K ^ n • ⊤ : Submodule B B) ↔ x ∈ K ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h1 (k : ℕ) : x k = f * x (k + 1) := sub_eq_zero.1 (congrFun hx k)
    have h2 (n k : ℕ) : x k = f ^ n * x (k + n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [ih, h1, pow_succ, mul_assoc, add_assoc]
    funext k
    refine h.haus _ fun n => ?_
    rw [SModEq.zero, hmem, h2 n k]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf n)
  · intro y
    let s (k n : ℕ) : B := ∑ i ∈ Finset.range n, f ^ i * y (k + i)
    have hs (k m n : ℕ) : s k (m + n) - s k m ∈ K ^ m := by
      change ∑ i ∈ Finset.range (m + n), _ - ∑ i ∈ Finset.range m, _ ∈ _
      rw [Finset.sum_range_add, add_sub_cancel_left]
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ ?_
      rw [pow_add]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf m)
    have hs' (k n : ℕ) : s k (n + 1) = y k + f * s (k + 1) n := by
      change ∑ i ∈ Finset.range (n + 1), _ = _ + f * ∑ i ∈ Finset.range n, _
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ', mul_assoc, add_assoc, add_comm 1 i]
    have hL (k : ℕ) : ∃ L, ∀ n, s k n ≡ L [SMOD (K ^ n • ⊤ : Submodule B B)] := by
      refine h.prec' _ fun {m n} hmn => ?_
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmn
      rw [SModEq.comm, SModEq.sub_mem, hmem]
      exact hs k m n
    choose L hL using hL
    refine ⟨L, funext fun k => ?_⟩
    rw [milnor_apply, ← sub_eq_zero]
    refine h.haus _ fun n => ?_
    rw [SModEq.zero, hmem]
    have h1 := hL k n
    have h2 := hL (k + 1) n
    rw [SModEq.sub_mem, hmem] at h1 h2
    have h3 := hs k n 1
    rw [hs'] at h3
    have h4 : L k - f • L (k + 1) - y k =
        f * (s (k + 1) n - L (k + 1)) - (s k n - L k) - (y k + f * s (k + 1) n - s k n) := by
      rw [smul_eq_mul]
      ring
    rw [h4]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_left _ _ h2) h1) h3

/-! ### Sequences in modules and complexes -/

variable (R : Type) [CommRing R]

/-- The functor of sequences. -/
private def pow : ModuleCat.{1} R ⥤ ModuleCat.{1} R where
  obj M := ModuleCat.of R (ℕ → M)
  map g := ModuleCat.ofHom (g.hom.compLeft ℕ)

private instance instAdditivePow : (pow R).Additive where
  map_add {M N} f g := by ext x; rfl

/-- The components of a sequence. -/
private def powEv (k : ℕ) : pow R ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (LinearMap.proj k)

/-- The endomorphism `milnor` as a natural transformation. -/
private def powMilnor (f : R) : pow R ⟶ pow R where
  app M := ModuleCat.ofHom (milnor f M)
  naturality M N g := by
    ext x
    funext k
    change g.hom (x k) - f • g.hom (x (k + 1)) = g.hom (x k - f • x (k + 1))
    rw [map_sub, map_smul]

/-- The functor of finitely supported families indexed by `ι`. -/
private def finsuppFunctor (ι : Type) : ModuleCat.{w} R ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (ι →₀ M)
  map g := ModuleCat.ofHom (Finsupp.mapRange.linearMap g.hom)
  map_id M := by
    ext k x : 3
    simp
  map_comp f g := by
    ext k x : 3
    simp

/-- The adjunction between finitely supported sequences and sequences. -/
private def powAdjunction : finsuppFunctor R ℕ ⊣ pow R :=
  Adjunction.mkOfHomEquiv
    { homEquiv M N :=
        { toFun g := ModuleCat.ofHom (LinearMap.pi fun k => g.hom ∘ₗ Finsupp.lsingle k)
          invFun g := ModuleCat.ofHom
            (Finsupp.lsum R fun k => (LinearMap.proj k : (ℕ → N) →ₗ[R] N) ∘ₗ g.hom)
          left_inv g := by
            apply ModuleCat.hom_ext
            refine Finsupp.lhom_ext' fun k => LinearMap.ext fun x => ?_
            exact Finsupp.sum_single_index (by simp)
          right_inv g := by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun x => funext fun k => ?_
            exact Finsupp.sum_single_index (by simp) }
      homEquiv_naturality_left_symm {M M' N} f g := by
        apply ModuleCat.hom_ext
        refine Finsupp.lhom_ext' fun k => LinearMap.ext fun x => ?_
        refine (Finsupp.sum_single_index (by simp)).trans ?_
        change _ = (Finsupp.lsum R fun k => (LinearMap.proj k : (ℕ → N) →ₗ[R] N) ∘ₗ g.hom)
          (Finsupp.mapRange.linearMap f.hom (Finsupp.single k x))
        rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lsum_single]
        rfl
      homEquiv_naturality_right f g := rfl }

private instance instIsRightAdjointPow : (pow R).IsRightAdjoint := (powAdjunction R).isRightAdjoint

private instance instPreservesHomologyPow : (pow R).PreservesHomology := by
  have h := (Functor.exact_tfae (pow R)).out 1 3
  apply h.1
  intro S hS
  have hf := hS.mono_f
  have hg := hS.epi_g
  rw [ModuleCat.mono_iff_injective] at hf
  rw [ModuleCat.epi_iff_surjective] at hg
  have he := hS.exact
  rw [ShortComplex.moduleCat_exact_iff] at he
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : ∀ k, S.g (x k) = 0 := fun k => congrFun hx k
    choose y hy using fun k => he (x k) (hx' k)
    exact ⟨y, funext hy⟩
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    funext k
    exact hf (congrFun hxy k)
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    choose y hy using fun k => hg (x k)
    exact ⟨y, funext hy⟩

/-- Sequences of cochains. -/
private abbrev powComplex :
    CochainComplex (ModuleCat.{1} R) ℤ ⥤ CochainComplex (ModuleCat.{1} R) ℤ :=
  (pow R).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The endomorphism `milnor` in every degree. -/
private abbrev complexMilnor (f : R) (N : CochainComplex (ModuleCat.{1} R) ℤ) :
    (powComplex R).obj N ⟶ (powComplex R).obj N :=
  (NatTrans.mapHomologicalComplex (powMilnor R f) (ComplexShape.up ℤ)).app N

/-- A sequence of cochain maps with common source, as one map to sequences of cochains. -/
private def powLift {Z N : CochainComplex (ModuleCat.{1} R) ℤ} (v : ℕ → (Z ⟶ N)) :
    Z ⟶ (powComplex R).obj N where
  f i := ModuleCat.ofHom (LinearMap.pi fun k => ((v k).f i).hom)
  comm' i j _ := by
    ext x
    funext k
    exact ConcreteCategory.congr_hom ((v k).comm i j) x

/-- The first component of a sequence of cochains. -/
private def powZero (N : CochainComplex (ModuleCat.{1} R) ℤ) : (powComplex R).obj N ⟶ N where
  f i := (powEv R 0).app (N.X i)

/-- An inverse of `f` on a module acts as an inverse of `f` on the module placed in one degree. -/
private theorem single_smul_map (X : ModuleCat.{1} R) (f : R) (u : X ⟶ X)
    (hu : ∀ x : X, f • u x = x) (j : ℤ)
    (x : ((HomologicalComplex.single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).obj X).X j) :
    f • (((HomologicalComplex.single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0).map u).f j) x =
      x := by
  by_cases h : j = 0
  · subst h
    rw [HomologicalComplex.single_map_f_self]
    let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 X
    change f • e.inv (u (e.hom x)) = x
    rw [← map_smul, hu]
    exact ConcreteCategory.congr_hom e.hom_inv_id x
  · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 X j h
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _

/-- A complex on which `milnor f` is a quasi-isomorphism is derived `f`-complete. -/
private theorem isCompleteAt_of_quasiIso (N : CochainComplex (ModuleCat.{1} R) ℤ) (f : R)
    (h : QuasiIso (complexMilnor R f N)) : IsCompleteAt R (DerivedCategory.Q.obj N) f := by
  intro n g
  let X : ModuleCat.{1} R := localizedModule R f
  let S := HomologicalComplex.single (ModuleCat.{1} R) (ComplexShape.up ℤ) 0
  let u₀ : X ⟶ X := ModuleCat.ofHom
    { toFun x := ULift.up (IsLocalization.Away.invSelf f * x.down)
      map_add' x y := ULift.ext (mul_add _ _ _)
      map_smul' a x := ULift.ext (mul_smul_comm _ _ _) }
  have hu₀ (x : X) : f • u₀ x = x := by
    apply ULift.ext
    change f • (IsLocalization.Away.invSelf f * x.down) = x.down
    rw [← smul_mul_assoc, Algebra.smul_def, IsLocalization.Away.mul_invSelf, one_mul]
  let Z : CochainComplex (ModuleCat.{1} R) ℤ := (S.obj X)⟦n⟧
  let u : Z ⟶ Z := (S.map u₀)⟦n⟧'
  have hu (i : ℤ) (x : Z.X i) : f • (u.f i) x = x :=
    single_smul_map R X f u₀ hu₀ (i + n) x
  let e : DerivedCategory.Q.obj Z ≅ (localizationObject R f)⟦n⟧ :=
    (DerivedCategory.Q.commShiftIso n).app (S.obj X)
  have key : e.hom ≫ g = 0 := by
    obtain ⟨N', a, s, hs, hfac⟩ := DerivedCategory.left_fac (e.hom ≫ g)
    rw [hfac]
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hs
    let v : ℕ → (Z ⟶ N') := fun k => Nat.rec a (fun _ w => u ≫ w) k
    have hv (k : ℕ) (i : ℤ) (x : Z.X i) : ((v k).f i) x - f • ((v (k + 1)).f i) x = 0 := by
      change ((v k).f i) x - f • ((v k).f i) ((u.f i) x) = 0
      rw [← map_smul, hu, sub_self]
    have hzero : powLift R v ≫ complexMilnor R f N' = 0 := by
      ext i x
      funext k
      exact hv k i x
    have hN' : QuasiIso (complexMilnor R f N') := by
      have hnat : (powComplex R).map s ≫ complexMilnor R f N' =
          complexMilnor R f N ≫ (powComplex R).map s :=
        (NatTrans.mapHomologicalComplex (powMilnor R f) (ComplexShape.up ℤ)).naturality s
      have : QuasiIso ((powComplex R).map s ≫ complexMilnor R f N') := by
        rw [hnat]
        infer_instance
      exact quasiIso_of_comp_left ((powComplex R).map s) _
    have hlift : DerivedCategory.Q.map (powLift R v) = 0 := by
      have := congrArg DerivedCategory.Q.map hzero
      rw [Functor.map_comp, Functor.map_zero] at this
      rwa [← cancel_mono (DerivedCategory.Q.map (complexMilnor R f N')), zero_comp]
    have ha : powLift R v ≫ powZero R N' = a := by
      ext i x
      rfl
    rw [← ha, Functor.map_comp, hlift, zero_comp, zero_comp]
  rwa [← cancel_epi e.hom, comp_zero]

/-- A ring which is adically complete for an ideal is derived complete for it. -/
private theorem isCompleteRing_of_isAdicComplete (B : Type) [CommRing B] (K : Ideal B)
    (h : IsAdicComplete K B) : IsCompleteRing B K := by
  intro f hf
  let M : ModuleCat.{1} B := ModuleCat.of B (ULift.{1} B)
  let N := (HomologicalComplex.single (ModuleCat.{1} B) (ComplexShape.up ℤ) 0).obj M
  refine isCompleteAt_of_quasiIso B N f ?_
  have hM : IsIso ((powMilnor B f).app M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let e : (ℕ → ULift.{1} B) ≃ (ℕ → B) := Equiv.piCongrRight fun _ => Equiv.ulift
    have he : e ∘ milnor f (ULift.{1} B) = milnor f B ∘ e := rfl
    change Function.Bijective (milnor f (ULift.{1} B))
    rw [← e.bijective.of_comp_iff', he, e.bijective.of_comp_iff]
    exact milnor_bijective_of_isAdicComplete B K h f hf
  have : IsIso (complexMilnor B f N) := by
    have (i : ℤ) : IsIso ((complexMilnor B f N).f i) := by
      change IsIso ((powMilnor B f).app (N.X i))
      by_cases hi : i = 0
      · subst hi
        exact (NatTrans.isIso_app_iff_of_iso (powMilnor B f)
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)).2 hM
      · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
        have hz' : IsZero ((pow B).obj (N.X i)) := (pow B).map_isZero hz
        exact ⟨0, hz'.eq_of_src _ _, hz'.eq_of_src _ _⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  infer_instance

/-! ### Sequences of sections of sheaves -/

section Sheaves

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- Covering sieves are closed under countable intersections. -/
private def CountablyClosed : Prop :=
  ∀ (U : C) (S : ℕ → Sieve U), (∀ n, S n ∈ J U) → ⨅ n, S n ∈ J U

variable {J}

private theorem iInf_arrows {U V : C} (S : ℕ → Sieve U) (g : V ⟶ U) :
    (⨅ n, S n).arrows g ↔ ∀ n, (S n).arrows g := by
  rw [iInf, Sieve.sInf_apply]
  exact ⟨fun h n => h _ ⟨n, rfl⟩, by rintro h _ ⟨n, rfl⟩; exact h n⟩

variable {R}

/-- Locally injective maps stay locally injective on sequences of sections. -/
private theorem isLocallyInjective_pow (hJ : CountablyClosed J)
    {F G : Cᵒᵖ ⥤ ModuleCat.{1} R} (φ : F ⟶ G) [Presheaf.IsLocallyInjective J φ] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight φ (pow R)) where
  equalizerSieve_mem {U} x y h := by
    have hk (k : ℕ) : φ.app U (x k) = φ.app U (y k) := congrFun h k
    refine J.superset_covering ?_
      (hJ _ _ fun k => Presheaf.equalizerSieve_mem J φ (x k) (y k) (hk k))
    intro V g hg
    rw [iInf_arrows] at hg
    exact funext hg

/-- Locally surjective maps stay locally surjective on sequences of sections. -/
private theorem isLocallySurjective_pow (hJ : CountablyClosed J)
    {F G : Cᵒᵖ ⥤ ModuleCat.{1} R} (φ : F ⟶ G) [Presheaf.IsLocallySurjective J φ] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight φ (pow R)) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_
      (hJ _ _ fun k => Presheaf.imageSieve_mem J φ (U := Opposite.op U) (s k))
    intro V g hg
    rw [iInf_arrows] at hg
    choose t ht using hg
    exact ⟨t, funext ht⟩

private instance instHasLimitsOfSizeModuleCat : HasLimitsOfSize.{1, 1} (ModuleCat.{1} R) :=
  ModuleCat.hasLimitsOfSize.{1, 1, 1, 0}

variable [HasSheafify J (ModuleCat.{1} R)]

variable (J R) in
/-- Sequences of sections. -/
private abbrev powSheaf : Sheaf J (ModuleCat.{1} R) ⥤ Sheaf J (ModuleCat.{1} R) :=
  sheafCompose J (pow R)

variable (J) in
/-- The endomorphism `milnor` of sequences of sections. -/
private abbrev sheafMilnor (f : R) : powSheaf R J ⟶ powSheaf R J :=
  sheafCompose_map J (powMilnor R f)

private instance instAdditivePowSheaf : (powSheaf R J).Additive where
  map_add := rfl

private instance instPreservesFiniteLimitsPowSheaf : PreservesFiniteLimits (powSheaf R J) where
  preservesFiniteLimits K _ _ := by
    have : HasLimitsOfShape K (ModuleCat.{1} R) :=
      hasLimitsOfShape_of_hasFiniteLimits _ _
    have : PreservesLimitsOfShape K (powSheaf R J ⋙ sheafToPresheaf J (ModuleCat.{1} R)) := by
      change PreservesLimitsOfShape K (sheafToPresheaf J (ModuleCat.{1} R) ⋙
        (Functor.whiskeringRight _ _ _).obj (pow R))
      infer_instance
    exact preservesLimitsOfShape_of_reflects_of_preserves _
      (sheafToPresheaf J (ModuleCat.{1} R))

/-- If `milnor f` is bijective on the values of a presheaf, it is an isomorphism on its
sheafification. -/
private theorem isIso_sheafMilnor [J.WEqualsLocallyBijective (ModuleCat.{1} R)]
    (hJ : CountablyClosed J) (f : R) (F : Cᵒᵖ ⥤ ModuleCat.{1} R)
    (hF : ∀ U, Function.Bijective (milnor f (F.obj U))) :
    IsIso ((sheafMilnor J f).app ((presheafToSheaf J _).obj F)) := by
  let aF := (presheafToSheaf J (ModuleCat.{1} R)).obj F
  let u : F ⟶ aF.obj := toSheafify J F
  let Φ (G : Cᵒᵖ ⥤ ModuleCat.{1} R) : G ⋙ pow R ⟶ G ⋙ pow R :=
    Functor.whiskerLeft G (powMilnor R f)
  have hu : J.W (Functor.whiskerRight u (pow R)) := by
    have h1 : Presheaf.IsLocallyInjective J u := inferInstanceAs
      (Presheaf.IsLocallyInjective J (toSheafify J F))
    have h2 : Presheaf.IsLocallySurjective J u := inferInstanceAs
      (Presheaf.IsLocallySurjective J (toSheafify J F))
    have := isLocallyInjective_pow hJ u
    have := isLocallySurjective_pow hJ u
    exact J.W_of_isLocallyBijective _
  have hΦ : IsIso (Φ F) := by
    have (U : Cᵒᵖ) : IsIso ((Φ F).app U) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact hF U
    exact NatIso.isIso_of_isIso_app _
  have hnat : Functor.whiskerRight u (pow R) ≫ Φ aF.obj =
      Φ F ≫ Functor.whiskerRight u (pow R) := by
    ext U x
    exact ConcreteCategory.congr_hom ((powMilnor R f).naturality (u.app U)) x
  rw [← J.W_sheafToPresheaf_map_iff_isIso]
  change J.W (Φ aF.obj)
  rw [J.W_iff] at hu ⊢
  have h := congrArg (presheafToSheaf J (ModuleCat.{1} R)).map hnat
  rw [Functor.map_comp, Functor.map_comp] at h
  have : IsIso ((presheafToSheaf J (ModuleCat.{1} R)).map (Functor.whiskerRight u (pow R)) ≫
      (presheafToSheaf J (ModuleCat.{1} R)).map (Φ aF.obj)) := by
    rw [h]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((presheafToSheaf J (ModuleCat.{1} R)).map (Functor.whiskerRight u (pow R))) _

/-- Taking sequences of sections is exact on sheaves. -/
private theorem preservesHomology_powSheaf [J.WEqualsLocallyBijective (ModuleCat.{1} R)]
    (hJ : CountablyClosed J) :
    (powSheaf R J).PreservesHomology := by
  have : (powSheaf R J).PreservesEpimorphisms := by
    constructor
    intro F G g hg
    rw [← Sheaf.isLocallySurjective_iff_epi'] at hg ⊢
    exact isLocallySurjective_pow hJ g.hom
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- A sequence of maps of sheaves with common source, as one map to sequences of sections. -/
private def sheafLift {F G : Sheaf J (ModuleCat.{1} R)} (v : ℕ → (F ⟶ G)) :
    F ⟶ (powSheaf R J).obj G :=
  ⟨{ app U := ModuleCat.ofHom (LinearMap.pi fun k => ((v k).hom.app U).hom)
     naturality U V g := by
      ext x
      funext k
      exact ConcreteCategory.congr_hom ((v k).hom.naturality g) x }⟩

variable (J R) in
/-- The components of a sequence of sections. -/
private def sheafEv (k : ℕ) : powSheaf R J ⟶ 𝟭 _ :=
  sheafCompose_map J (powEv R k)

omit [HasSheafify J (ModuleCat.{1} R)] in
private theorem sheafLift_ev {F G : Sheaf J (ModuleCat.{1} R)} (v : ℕ → (F ⟶ G)) (k : ℕ) :
    sheafLift v ≫ (sheafEv R J k).app G = v k := rfl

omit [HasSheafify J (ModuleCat.{1} R)] in
private theorem sheaf_hom_ext {F G : Sheaf J (ModuleCat.{1} R)}
    {a b : F ⟶ (powSheaf R J).obj G}
    (h : ∀ k, a ≫ (sheafEv R J k).app G = b ≫ (sheafEv R J k).app G) : a = b := by
  ext U x
  funext k
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) (h k)) U) x

/-- Sequences of sections of a K-injective complex form a K-injective complex. -/
private theorem isKInjective_powSheaf (I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((powSheaf R J).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} g hK := by
    let e (k : ℕ) : ((powSheaf R J).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶ I :=
      { f i := (sheafEv R J k).app (I.X i)
        comm' i j _ := ((sheafEv R J k).naturality (I.d i j)).symm }
    let h (k : ℕ) : Homotopy (g ≫ e k) 0 := CochainComplex.IsKInjective.homotopyZero _ hK
    refine ⟨{ hom := fun i j => sheafLift fun k => (h k).hom i j, zero := ?_, comm := ?_ }⟩
    · intro i j hij
      apply sheaf_hom_ext
      intro k
      rw [sheafLift_ev, (h k).zero i j hij, zero_comp]
    · intro i
      apply sheaf_hom_ext
      intro k
      have hk := (h k).comm i
      rw [dNext_eq (i' := i + 1) _ (by simp), prevD_eq (j' := i - 1) _ (by simp)] at hk ⊢
      rw [HomologicalComplex.zero_f, add_zero, Preadditive.add_comp, Category.assoc,
        Category.assoc, sheafLift_ev] at *
      have hnat : (((powSheaf R J).mapHomologicalComplex (ComplexShape.up ℤ)).obj I).d (i - 1) i ≫
          (sheafEv R J k).app (I.X i) = (sheafEv R J k).app (I.X (i - 1)) ≫ I.d (i - 1) i :=
        (sheafEv R J k).naturality (I.d (i - 1) i)
      rw [hnat, ← Category.assoc, sheafLift_ev]
      exact hk

end Sheaves

/-! ### Right derived functors on K-injective resolutions -/

section RightDerived

universe v₁ u₁ v₂ u₂

variable {S : Type u₁} [Category.{v₁} S] [Abelian S] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  (G : S ⥤ B) [G.Additive]

/-- An additive functor sends a quasi-isomorphism of K-injective complexes to a
quasi-isomorphism. -/
private theorem quasiIso_map_of_isKInjective {K L : CochainComplex S ℤ} [K.IsKInjective]
    [L.IsKInjective] (g : K ⟶ L) (hg : QuasiIso g) :
    QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map g) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff g).1 hg
  exact homotopyEquivalences_le_quasiIso _ _ _ ⟨G.mapHomotopyEquiv e, rfl⟩

/-- A right derived functor at `K` is a retract of the functor at a K-injective resolution. -/
private theorem exists_retract (T : MathlibExt.FunctorialKInjective S)
    (RG : DerivedCategory S ⥤ DerivedCategory B)
    (α : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RG)
    [RG.IsRightDerivedFunctor α (HomologicalComplex.quasiIso S (ComplexShape.up ℤ))]
    (K : CochainComplex S ℤ) :
    ∃ (i : RG.obj (DerivedCategory.Q.obj K) ⟶
        DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj (T.functor.obj K)))
      (r : DerivedCategory.Q.obj ((G.mapHomologicalComplex _).obj (T.functor.obj K)) ⟶
        RG.obj (DerivedCategory.Q.obj K)), i ≫ r = 𝟙 _ := by
  let W := HomologicalComplex.quasiIso S (ComplexShape.up ℤ)
  let F := G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B)
  have hT (K : CochainComplex S ℤ) : (T.functor.obj K).IsKInjective := T.kInjective K
  have hη (K : CochainComplex S ℤ) : QuasiIso (T.unit.app K) := T.quasiIso K
  have hinv : W.IsInvertedBy (T.functor ⋙ F) := by
    intro K L g hg
    have hg' : QuasiIso g := hg
    have hTg : QuasiIso (T.functor.map g) := by
      have hnat := T.unit.naturality g
      have : QuasiIso (T.unit.app K ≫ T.functor.map g) := by
        rw [← hnat]
        change QuasiIso (g ≫ T.unit.app L)
        infer_instance
      exact quasiIso_of_comp_left (T.unit.app K) _
    have := quasiIso_map_of_isKInjective G (T.functor.map g) hTg
    change IsIso (DerivedCategory.Q.map ((G.mapHomologicalComplex _).map (T.functor.map g)))
    infer_instance
  let E := Localization.lift (T.functor ⋙ F) hinv DerivedCategory.Q
  let fac : DerivedCategory.Q ⋙ E ≅ T.functor ⋙ F :=
    Localization.fac (T.functor ⋙ F) hinv DerivedCategory.Q
  let β : F ⟶ DerivedCategory.Q ⋙ E := Functor.whiskerRight T.unit F ≫ fac.inv
  let τ : T.functor ⋙ F ⟶ DerivedCategory.Q ⋙ RG :=
    Functor.whiskerLeft T.functor α ≫
      { app K := inv (RG.map (DerivedCategory.Q.map (T.unit.app K)))
        naturality K L g := by
          have hnat := congrArg (fun t => RG.map (DerivedCategory.Q.map t)) (T.unit.naturality g)
          simp only [Functor.map_comp, Functor.id_map] at hnat
          change RG.map (DerivedCategory.Q.map (T.functor.map g)) ≫ inv _ =
            inv _ ≫ RG.map (DerivedCategory.Q.map g)
          rw [IsIso.eq_inv_comp, ← Category.assoc, ← hnat, Category.assoc, IsIso.hom_inv_id,
            Category.comp_id] }
  let d : RG ⟶ E := RG.rightDerivedDesc α W E β
  let e : E ⟶ RG := Localization.liftNatTrans DerivedCategory.Q W (T.functor ⋙ F)
    (DerivedCategory.Q ⋙ RG) E RG τ
  have hde : d ≫ e = 𝟙 RG := by
    apply RG.rightDerived_ext α W
    ext K
    have h1 : α.app K ≫ d.app (DerivedCategory.Q.obj K) = β.app K :=
      RG.rightDerived_fac_app α W E β K
    have h2 : e.app (DerivedCategory.Q.obj K) = fac.hom.app K ≫ τ.app K := by
      rw [Localization.liftNatTrans_app]
      change fac.hom.app K ≫ τ.app K ≫ 𝟙 _ = _
      rw [Category.comp_id]
    have h3 : F.map (T.unit.app K) ≫ α.app (T.functor.obj K) =
        α.app K ≫ RG.map (DerivedCategory.Q.map (T.unit.app K)) := α.naturality (T.unit.app K)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.id_app, Functor.comp_obj,
      Category.comp_id]
    rw [← Category.assoc, h1, h2]
    simp only [β, τ, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Category.assoc, Iso.inv_hom_id_app_assoc]
    rw [← Category.assoc, h3, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨d.app _ ≫ fac.hom.app K, fac.inv.app K ≫ e.app _, ?_⟩
  have := NatTrans.congr_app hde (DerivedCategory.Q.obj K)
  simpa using this

end RightDerived

/-! ### Derived global sections -/

section Site

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
  [HasSheafify J (ModuleCat.{1} R)] [HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} R)]

/-- Global sections. -/
private abbrev globalSections : Sheaf J (ModuleCat.{1} R) ⥤ ModuleCat.{1} R :=
  sheafToPresheaf J _ ⋙ lim

/-- Global sections commute with sequences. -/
private def globalSectionsPow : globalSections R J ⋙ pow R ≅ powSheaf R J ⋙ globalSections R J :=
  Functor.isoWhiskerLeft (sheafToPresheaf J _) (preservesLimitNatIso (pow R))

omit [HasSheafify J (ModuleCat.{1} R)] in
private theorem globalSectionsPow_milnor (f : R) (G : Sheaf J (ModuleCat.{1} R)) :
    (powMilnor R f).app ((globalSections R J).obj G) ≫ (globalSectionsPow R J).hom.app G =
      (globalSectionsPow R J).hom.app G ≫ (globalSections R J).map ((sheafMilnor J f).app G) := by
  apply limit.hom_ext
  intro U
  have h1 (G : Sheaf J (ModuleCat.{1} R)) :
      (globalSectionsPow R J).hom.app G ≫ limit.π (G.obj ⋙ pow R) U =
        (pow R).map (limit.π G.obj U) :=
    preservesLimitIso_hom_π (pow R) G.obj U
  have h2 : (globalSections R J).map ((sheafMilnor J f).app G) ≫ limit.π (G.obj ⋙ pow R) U =
      limit.π (G.obj ⋙ pow R) U ≫ (powMilnor R f).app (G.obj.obj U) :=
    limMap_π _ _
  rw [Category.assoc, Category.assoc]
  refine (congrArg (fun t => (powMilnor R f).app _ ≫ t) (h1 G)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => (globalSectionsPow R J).hom.app G ≫ t) h2).symm
  rw [← Category.assoc, h1]
  exact ((powMilnor R f).naturality (limit.π G.obj U)).symm

private instance instAdditiveGlobalSections : (globalSections R J).Additive := by
  have := (constLimAdj (J := Cᵒᵖ) (C := ModuleCat.{1} R)).right_adjoint_additive
  infer_instance

/-- Derived global sections of the sheafification of a presheaf are derived `f`-complete if
`milnor f` is bijective on the values of the presheaf and covering sieves are closed under
countable intersections. -/
private theorem isCompleteAt_derivedSections [J.WEqualsLocallyBijective (ModuleCat.{1} R)]
    [IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R))]
    (hJ : CountablyClosed J) (f : R) (F : Cᵒᵖ ⥤ ModuleCat.{1} R)
    (hF : ∀ U, Function.Bijective (milnor f (F.obj U)))
    (RG : DerivedCategory (Sheaf J (ModuleCat.{1} R)) ⥤ DerivedCategory (ModuleCat.{1} R))
    (α : (globalSections R J).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ RG)
    [RG.IsRightDerivedFunctor α
      (HomologicalComplex.quasiIso (Sheaf J (ModuleCat.{1} R)) (ComplexShape.up ℤ))] :
    IsCompleteAt R (RG.obj ((DerivedCategory.singleFunctor _ 0).obj
      ((presheafToSheaf J _).obj F))) f := by
  let S := Sheaf J (ModuleCat.{1} R)
  let T := (CochainComplex.functorialKInjectiveResolution S).toFunctorialKInjective
  let F₀ : S := (presheafToSheaf J _).obj F
  let K : CochainComplex S ℤ := (HomologicalComplex.single S (ComplexShape.up ℤ) 0).obj F₀
  let I := T.functor.obj K
  let η : K ⟶ I := T.unit.app K
  let G := globalSections R J
  let GI := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj I
  let pS := (powSheaf R J).mapHomologicalComplex (ComplexShape.up ℤ)
  let Φ (L : CochainComplex S ℤ) : pS.obj L ⟶ pS.obj L :=
    (NatTrans.mapHomologicalComplex (sheafMilnor J f) (ComplexShape.up ℤ)).app L
  have hI : I.IsKInjective := T.kInjective K
  have hη : QuasiIso η := T.quasiIso K
  have hex : (powSheaf R J).PreservesHomology := preservesHomology_powSheaf hJ
  have hpI : CochainComplex.IsKInjective (pS.obj I) := isKInjective_powSheaf I
  have hΦK : IsIso (Φ K) := by
    have (i : ℤ) : IsIso ((Φ K).f i) := by
      change IsIso ((sheafMilnor J f).app (K.X i))
      by_cases h : i = 0
      · subst h
        have := isIso_sheafMilnor hJ f F hF
        exact (NatTrans.isIso_app_iff_of_iso (sheafMilnor J f)
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F₀)).2 this
      · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 F₀ i h
        have hz' : IsZero ((powSheaf R J).obj (K.X i)) := (powSheaf R J).map_isZero hz
        exact ⟨0, hz'.eq_of_src _ _, hz'.eq_of_src _ _⟩
    exact HomologicalComplex.Hom.isIso_of_components _
  have hΦI : QuasiIso (Φ I) := by
    have hnat : pS.map η ≫ Φ I = Φ K ≫ pS.map η :=
      (NatTrans.mapHomologicalComplex (sheafMilnor J f) (ComplexShape.up ℤ)).naturality η
    have : QuasiIso (pS.map η ≫ Φ I) := by
      rw [hnat]
      infer_instance
    exact quasiIso_of_comp_left (pS.map η) _
  have hG : QuasiIso ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map (Φ I)) :=
    quasiIso_map_of_isKInjective G (Φ I) hΦI
  let θ : (powComplex R).obj GI ≅ (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj (pS.obj I) :=
    HomologicalComplex.Hom.isoOfComponents (fun i => (globalSectionsPow R J).app (I.X i))
      (fun i j _ => ((globalSectionsPow R J).hom.naturality (I.d i j)).symm)
  have hθ : complexMilnor R f GI ≫ θ.hom =
      θ.hom ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map (Φ I) := by
    ext i : 1
    exact globalSectionsPow_milnor R J f (I.X i)
  have hq : QuasiIso (complexMilnor R f GI) := by
    have : QuasiIso (complexMilnor R f GI ≫ θ.hom) := by
      rw [hθ]
      infer_instance
    exact quasiIso_of_comp_right _ θ.hom
  obtain ⟨i, r, hir⟩ := exists_retract G T RG α K
  intro n g
  have h0 := isCompleteAt_of_quasiIso R GI f hq n (g ≫ i)
  calc g = g ≫ i ≫ r := (Category.comp_id g).symm.trans (congrArg (fun t => g ≫ t) hir.symm)
    _ = (g ≫ i) ≫ r := (Category.assoc _ _ _).symm
    _ = 0 := by rw [h0, zero_comp]

end Site

/-- The forgetful functor of modules over a ring in `Type` preserves filtered colimits. -/
private instance instPreservesFilteredColimitsOfSizeForget :
    PreservesFilteredColimitsOfSize.{1, 1} (forget (ModuleCat.{1} R)) :=
  have := ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} R
  comp_preservesFilteredColimits.{1, 1} (forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1})
    (forget AddCommGrpCat.{1})

/-- Sheaves of modules over a ring in `Type` form a Grothendieck abelian category. -/
private theorem isGrothendieckAbelian_sheaves {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) [HasSheafify J (ModuleCat.{1} R)] :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} R)) := by
  have : IsGrothendieckAbelian.{1} (ModuleCat.{1} R) :=
    .of_equivalence (ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv.{0, 1}.symm)
  have (B : Type 1) [SmallCategory B] (K : GrothendieckTopology B) :
      HasSheafify K (ModuleCat.{1} R) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1, 1, 0, 2, 1} J (ModuleCat.{1} R)

/-- The prismatic cohomology of `X` is derived `f`-complete if `milnor f` is bijective on the ring
of every prism of the site and covering sieves are closed under countable intersections. -/
private theorem isCompleteAt_prismatic (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal) [HasDerivedSections p P X]
    (hσ : CountablyClosed (topology p P X))
    (f : P.ring) (hf : ∀ U : Obj p P X, Function.Bijective (milnor f U.prism.ring)) :
    IsCompleteAt P.ring (prismatic p P X) f := by
  have := isGrothendieckAbelian_sheaves P.ring (topology p P X)
  have hF (U : (Obj p P X)ᵒᵖ) :
      Function.Bijective (milnor f ((structurePresheaf p P X).obj U)) := by
    let e : (ℕ → (structurePresheaf p P X).obj U) ≃ (ℕ → U.unop.prism.ring) :=
      Equiv.piCongrRight fun _ => Equiv.ulift
    have h : e ∘ milnor f ((structurePresheaf p P X).obj U) =
        milnor f U.unop.prism.ring ∘ e := rfl
    rw [← e.bijective.of_comp_iff', h, e.bijective.of_comp_iff]
    exact hf U.unop
  have hd := derivedSections_isRightDerived p P X
  exact @isCompleteAt_derivedSections P.ring _ (Obj p P X) _ (topology p P X) _ _ _ _ hσ f
    (structurePresheaf p P X) hF (derivedSections p P X) (derivedSectionsUnit p P X) hd

end Homological

/-! ### Flatness modulo an ideal and Tor modules -/

/-- Tensoring with `M` preserves injections into modules killed by `J`. -/
private def FlatMod {A : Type} [CommRing A] (J : Ideal A) (M : Type) [AddCommGroup M]
    [Module A M] : Prop :=
  ∀ ⦃N' N : Type⦄ [AddCommGroup N'] [Module A N'] [AddCommGroup N] [Module A N]
    (u : N' →ₗ[A] N), Function.Injective u → (∀ a ∈ J, ∀ x : N, a • x = 0) →
      Function.Injective (u.lTensor M)

section Tor

variable {A : Type} [CommRing A] (M : Type) [AddCommGroup M] [Module A M]

/-- Tensoring with `M`. -/
private abbrev tens : ModuleCat.{0} A ⥤ ModuleCat.{0} A :=
  (MonoidalCategory.tensoringLeft (ModuleCat.{0} A)).obj (ModuleCat.of A M)

/-- The module `Tor n M N`, by its definition as a left derived functor. -/
private abbrev tor (n : ℕ) (N : Type) [AddCommGroup N] [Module A N] : ModuleCat.{0} A :=
  ((tens (A := A) M).leftDerived n).obj (ModuleCat.of A N)

private instance instPreservesFiniteColimitsTens : PreservesFiniteColimits (tens (A := A) M) :=
  inferInstanceAs (PreservesFiniteColimits (MonoidalCategory.tensorLeft (ModuleCat.of A M)))

/-- A short exact sequence of modules from an injection and a surjection. -/
private theorem shortExact_mk {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y]
    [Module A Y] [AddCommGroup Z] [Module A Z] (u : X →ₗ[A] Y) (v : Y →ₗ[A] Z)
    (hu : Function.Injective u) (hv : Function.Surjective v) (huv : Function.Exact u v) :
    (ShortComplex.mk (ModuleCat.ofHom u) (ModuleCat.ofHom v)
      (by ext x; exact huv.apply_apply_eq_zero x)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun y hy => (huv y).1 hy
  · rwa [ModuleCat.mono_iff_injective]
  · rwa [ModuleCat.epi_iff_surjective]

section ShortExact

variable {X Y Z : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [AddCommGroup Z] [Module A Z] {u : X →ₗ[A] Y} {v : Y →ₗ[A] Z}

/-- The Tor modules of the middle term vanish when those of the outer terms do. -/
private theorem tor_middle (hu : Function.Injective u) (hv : Function.Surjective v)
    (huv : Function.Exact u v) (n : ℕ) (h₁ : IsZero (tor (A := A) M n X))
    (h₃ : IsZero (tor (A := A) M n Z)) : IsZero (tor (A := A) M n Y) := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_B (tens M) n _ (shortExact_mk u v hu hv huv)
  exact h.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)

/-- `Tor (n + 1) M Z` vanishes when `Tor (n + 1) M Y` and `Tor n M X` do. -/
private theorem tor_right (hu : Function.Injective u) (hv : Function.Surjective v)
    (huv : Function.Exact u v) (n : ℕ) (h₂ : IsZero (tor (A := A) M (n + 1) Y))
    (h₁ : IsZero (tor (A := A) M n X)) : IsZero (tor (A := A) M (n + 1) Z) := by
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_C (tens M) n _ (shortExact_mk u v hu hv huv)
  exact h.isZero_X₂ (h₂.eq_of_src _ _) (h₁.eq_of_tgt _ _)

/-- `Tor 1 M Z` vanishes when `Tor 1 M Y` does and `M ⊗ X → M ⊗ Y` is injective. -/
private theorem tor_one_right (hu : Function.Injective u) (hv : Function.Surjective v)
    (huv : Function.Exact u v) (h₂ : IsZero (tor (A := A) M 1 Y))
    (h₁ : Function.Injective (u.lTensor M)) : IsZero (tor (A := A) M 1 Z) := by
  let S := ShortComplex.mk (ModuleCat.ofHom u) (ModuleCat.ofHom v)
      (by ext x; exact huv.apply_apply_eq_zero x)
  have hS : S.ShortExact := shortExact_mk u v hu hv huv
  obtain ⟨w, h⟩ := LeftDerivedDelta.LDexact_C (tens M) 0 _ hS
  obtain ⟨w', h'⟩ := LeftDerivedDelta.LDexact_A (tens M) 0 _ hS
  have hm : Mono (((tens M).leftDerived 0).map S.f) := by
    have h1 : Mono ((tens (A := A) M).map S.f) := (ModuleCat.mono_iff_injective _).2 h₁
    have h2 := (tens (A := A) M).leftDerivedZeroIsoSelf.hom.naturality S.f
    have h3 : Mono (((tens M).leftDerived 0).map S.f ≫
        (tens (A := A) M).leftDerivedZeroIsoSelf.hom.app S.X₂) := by
      rw [h2]
      infer_instance
    exact mono_of_mono _ ((tens (A := A) M).leftDerivedZeroIsoSelf.hom.app S.X₂)
  have hδ : LeftDerivedDelta.LDdelta (tens M) 0 S hS = 0 := by
    rw [← cancel_mono (((tens M).leftDerived 0).map S.f), w', zero_comp]
  exact h.isZero_X₂ (h₂.eq_of_src _ _) hδ

/-- `M ⊗ X → M ⊗ Y` is injective when `Tor 1 M Z` vanishes. -/
private theorem lTensor_injective_of_tor_one (hu : Function.Injective u)
    (hv : Function.Surjective v) (huv : Function.Exact u v) (h₃ : IsZero (tor (A := A) M 1 Z)) :
    Function.Injective (u.lTensor M) := by
  have h := (shortExact_mk u v hu hv huv).map_of_isZero_leftDerived_one (tens M) h₃
  exact (ModuleCat.mono_iff_injective _).1 h.mono_f

end ShortExact

private instance instAdditiveFinsuppFunctor (ι : Type) : (finsuppFunctor.{0} A ι).Additive where
  map_add {M N} f g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext' fun k => LinearMap.ext fun x => ?_
    change Finsupp.mapRange.linearMap (f.hom + g.hom) (Finsupp.single k x) =
      Finsupp.mapRange.linearMap f.hom (Finsupp.single k x) +
        Finsupp.mapRange.linearMap g.hom (Finsupp.single k x)
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearMap.add_apply,
      Finsupp.single_add]

private instance instPreservesHomologyFinsuppFunctor (ι : Type) :
    (finsuppFunctor.{0} A ι).PreservesHomology := by
  apply ((Functor.exact_tfae (finsuppFunctor.{0} A ι)).out 1 3).1
  intro S hS
  have hf := hS.mono_f
  have hg := hS.epi_g
  rw [ModuleCat.mono_iff_injective] at hf
  rw [ModuleCat.epi_iff_surjective] at hg
  have he := hS.exact
  rw [ShortComplex.moduleCat_exact_iff] at he
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ι →₀ S.X₂) hx
    have hx0 : (Finsupp.mapRange.linearMap S.g.hom x : ι →₀ S.X₃) = 0 := hx
    have hx' : ∀ k, S.g (x k) = 0 := fun k => DFunLike.congr_fun hx0 k
    choose y hy using fun k => he (x k) (hx' k)
    refine ⟨Finsupp.onFinset x.support y fun k hk => ?_, Finsupp.ext hy⟩
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hk
    apply hf
    rw [hy, h0, map_zero]
  · rw [ModuleCat.mono_iff_injective]
    exact Finsupp.mapRange_injective _ (map_zero _) hf
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.mapRange_surjective _ (map_zero _) hg

private instance instPreservesProjectiveObjectsFinsuppFunctor (ι : Type) :
    (finsuppFunctor.{0} A ι).PreservesProjectiveObjects where
  projective_obj {P} hP := by
    rw [← IsProjective.iff_projective] at hP
    change Projective (ModuleCat.of A (ι →₀ P))
    rw [← IsProjective.iff_projective]
    infer_instance

/-- Tensoring with `M` commutes with finitely supported families. -/
private def tensFinsupp (ι : Type) [DecidableEq ι] :
    finsuppFunctor.{0} A ι ⋙ tens M ≅ tens M ⋙ finsuppFunctor.{0} A ι :=
  NatIso.ofComponents (fun N => (TensorProduct.finsuppRight A A M N ι).toModuleIso) (by
    intro N N' g
    apply ModuleCat.hom_ext
    refine TensorProduct.ext' fun m x => ?_
    change TensorProduct.finsuppRight A A M N' ι (m ⊗ₜ Finsupp.mapRange.linearMap g.hom x) =
      Finsupp.mapRange.linearMap (g.hom.lTensor M) (TensorProduct.finsuppRight A A M N ι (m ⊗ₜ x))
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
    | single k x => simp)

/-- The vanishing of a Tor module passes to finitely supported families. -/
private theorem tor_finsupp (n : ℕ) (N : Type) [AddCommGroup N] [Module A N] (ι : Type)
    (h : IsZero (tor (A := A) M n N)) : IsZero (tor (A := A) M n (ι →₀ N)) := by
  classical
  let U := finsuppFunctor.{0} A ι
  let e : tor (A := A) M n (ι →₀ N) ≅ U.obj (tor (A := A) M n N) :=
    ((Functor.leftDerivedPrecompIso U (tens M) n).app (ModuleCat.of A N)).symm ≪≫
      (CategoryTheory.NatIso.leftDerived (tensFinsupp M ι) n).app (ModuleCat.of A N) ≪≫
      ((tens M).leftDerivedCompIsoOfPreservesHomology U n).symm.app (ModuleCat.of A N)
  exact (U.map_isZero h).of_iso e

variable {M}

private theorem isZero_tor_of_subsingleton (n : ℕ) (N : Type) [AddCommGroup N] [Module A N]
    [Subsingleton N] : IsZero (tor (A := A) M n N) :=
  Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton (ModuleCat.of A N))

/-- Suppose that `M` is flat modulo `K` and that `Q` is killed by `K` and maps onto every element
of every module killed by `K`. If the Tor modules of `Q` vanish in degrees `1` to `k`, so do those
of every module killed by `K`. -/
private theorem tor_of_killed_aux {K : Ideal A} (hM : FlatMod K M) (k : ℕ)
    (Q : Type) [AddCommGroup Q] [Module A Q] (q : Q) (hQ : ∀ a ∈ K, ∀ x : Q, a • x = 0)
    (hq : ∀ (N : Type) [AddCommGroup N] [Module A N], (∀ a ∈ K, ∀ x : N, a • x = 0) →
      ∀ x : N, ∃ w : Q →ₗ[A] N, w q = x)
    (hk : ∀ i, i < k → IsZero (tor (A := A) M (i + 1) Q)) :
    ∀ i, i < k → ∀ (N : Type) [AddCommGroup N] [Module A N], (∀ a ∈ K, ∀ x : N, a • x = 0) →
      IsZero (tor (A := A) M (i + 1) N) := by
  have hcover (N : Type) [AddCommGroup N] [Module A N] (hN : ∀ a ∈ K, ∀ x : N, a • x = 0) :
      ∃ v : (N →₀ Q) →ₗ[A] N, Function.Surjective v := by
    choose w hw using hq N hN
    exact ⟨Finsupp.lsum A w, fun x =>
      ⟨Finsupp.single x q, by rw [Finsupp.lsum_single, hw]⟩⟩
  have hkill (N : Type) (a : A) (ha : a ∈ K) (x : N →₀ Q) : a • x = 0 := by
    ext n
    exact hQ a ha (x n)
  intro i
  induction i with
  | zero =>
    intro hi N _ _ hN
    obtain ⟨v, hv⟩ := hcover N hN
    exact tor_one_right M (u := v.ker.subtype) (v := v) (Submodule.injective_subtype _) hv
      (LinearMap.exact_subtype_ker_map v) (tor_finsupp M _ _ N (hk 0 hi))
      (hM v.ker.subtype (Submodule.injective_subtype _) (hkill N))
  | succ i ih =>
    intro hi N _ _ hN
    obtain ⟨v, hv⟩ := hcover N hN
    exact tor_right M (u := v.ker.subtype) (v := v) (Submodule.injective_subtype _) hv
      (LinearMap.exact_subtype_ker_map v) _ (tor_finsupp M _ _ N (hk _ hi))
      (ih (by omega) v.ker fun a ha x => Subtype.ext (hkill N a ha x.1))

/-- An ideal kills its quotient ring. -/
private theorem smul_quotient (K : Ideal A) (a : A) (ha : a ∈ K) (x : A ⧸ K) : a • x = 0 := by
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective K x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ ha

/-- If `M` is flat modulo `K` and the Tor modules of `A ⧸ K` vanish in degrees `1` to `k`, so do
those of every module killed by `K`. -/
private theorem tor_of_killed {K : Ideal A} (hM : FlatMod K M) (k : ℕ)
    (hk : ∀ i, i < k → IsZero (tor (A := A) M (i + 1) (A ⧸ K))) :
    ∀ i, i < k → ∀ (N : Type) [AddCommGroup N] [Module A N], (∀ a ∈ K, ∀ x : N, a • x = 0) →
      IsZero (tor (A := A) M (i + 1) N) :=
  tor_of_killed_aux hM k (A ⧸ K) (Submodule.Quotient.mk 1) (smul_quotient K)
    (fun N _ _ hN x => ⟨Submodule.liftQ K (LinearMap.toSpanSingleton A N x) fun a ha => hN a ha x,
      one_smul A x⟩) hk

/-- A module which is flat modulo `K` and whose first Tor module with `A ⧸ K` vanishes is flat
modulo every power of `K`. -/
private theorem flatMod_pow {K : Ideal A} (hM : FlatMod K M)
    (h : IsZero (tor (A := A) M 1 (A ⧸ K))) (n : ℕ) : FlatMod (K ^ n) M := by
  have key (n : ℕ) : ∀ (N : Type) [AddCommGroup N] [Module A N],
      (∀ a ∈ K ^ n, ∀ x : N, a • x = 0) → IsZero (tor (A := A) M 1 N) := by
    induction n with
    | zero =>
      intro N _ _ hN
      have : Subsingleton N := ⟨fun x y => by
        rw [← one_smul A x, ← one_smul A y, hN 1 (by simp) x, hN 1 (by simp) y]⟩
      exact isZero_tor_of_subsingleton 1 N
    | succ n ih =>
      intro N _ _ hN
      let L : Submodule A N := K • ⊤
      refine tor_middle M (u := L.subtype) (v := L.mkQ) (Submodule.injective_subtype _)
        (Submodule.mkQ_surjective L) (LinearMap.exact_subtype_mkQ L) 1 (ih L ?_)
        (tor_of_killed hM 1 (fun i hi => by obtain rfl : i = 0 := by omega
                                            exact h) 0 one_pos _ ?_)
      · rintro a ha ⟨x, hx⟩
        apply Subtype.ext
        change a • x = 0
        refine Submodule.smul_induction_on hx (fun b hb y _ => ?_) fun y z hy hz => ?_
        · rw [← mul_smul]
          exact hN _ (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb) y
        · rw [smul_add, hy, hz, add_zero]
      · intro a ha x
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L x
        rw [← map_smul]
        exact (Submodule.Quotient.mk_eq_zero L).2 (Submodule.smul_mem_smul ha trivial)
  intro N' N _ _ _ _ u hu hN
  refine lTensor_injective_of_tor_one M (v := u.range.mkQ) hu (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range u) (key n _ ?_)
  intro a ha x
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [← map_smul, hN a ha x, map_zero]

end Tor

/-! ### Flatness of the reduction modulo an ideal -/

section Quotient

variable {A B A' B' : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing A'] [CommRing B']
  [Algebra A' B'] (α : A →+* A') (β : B →+* B')
  (hαβ : ∀ a, algebraMap A' B' (α a) = β (algebraMap A B a))

include hαβ in
private theorem smul_reduction (a : A) (b : B) : β (a • b) = α a • β b := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hαβ]

/-- The comparison `B ⊗[A] N → B' ⊗[A'] N` for an `A'`-module `N`. -/
private def reductionMap (N : Type) [AddCommGroup N] [Module A N] [Module A' N]
    (hN : ∀ (a : A) (x : N), a • x = α a • x) : B ⊗[A] N →+ B' ⊗[A'] N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun x => β b ⊗ₜ[A'] x) fun x y => tmul_add _ _ _)
      fun b c => by
        ext x
        change β (b + c) ⊗ₜ[A'] x = β b ⊗ₜ[A'] x + β c ⊗ₜ[A'] x
        rw [map_add, add_tmul])
    fun a b x => by
      change β (a • b) ⊗ₜ[A'] x = β b ⊗ₜ[A'] (a • x)
      rw [smul_reduction α β hαβ, hN, smul_tmul]

private theorem reductionMap_injective (hβ : Function.Surjective β)
    (hker : ∀ b, β b = 0 → b ∈ (RingHom.ker α).map (algebraMap A B))
    (N : Type) [AddCommGroup N] [Module A N] [Module A' N]
    (hN : ∀ (a : A) (x : N), a • x = α a • x) (hα : Function.Surjective α) :
    Function.Injective (reductionMap α β hαβ N hN) := by
  let f : B →+ N →+ B ⊗[A] N :=
    AddMonoidHom.mk' (fun b => AddMonoidHom.mk' (fun x => b ⊗ₜ[A] x) fun x y => tmul_add _ _ _)
      fun b c => by
        ext x
        exact add_tmul b c x
  have hf : β.toAddMonoidHom.ker ≤ f.ker := by
    intro b hb
    have hb' := hker b hb
    rw [AddMonoidHom.mem_ker]
    refine Submodule.span_induction (p := fun b _ => f b = 0) ?_ (map_zero f)
      (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero]) (fun c x _ hx => ?_) hb'
    · rintro _ ⟨a, ha, rfl⟩
      ext x
      change algebraMap A B a ⊗ₜ[A] x = 0
      have ha' : α a = 0 := ha
      rw [Algebra.algebraMap_eq_smul_one, smul_tmul, hN, ha', zero_smul, tmul_zero]
    · ext n
      have h0 : x ⊗ₜ[A] n = 0 := DFunLike.congr_fun hx n
      change (c • x) ⊗ₜ[A] n = 0
      rw [← smul_tmul', h0, smul_zero]
  let g : B' →+ N →+ B ⊗[A] N := β.toAddMonoidHom.liftOfSurjective hβ ⟨f, hf⟩
  have hg (b : B) : g (β b) = f b :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hβ) ⟨f, hf⟩ b
  let r : B' ⊗[A'] N →+ B ⊗[A] N := TensorProduct.liftAddHom g fun a b x => by
    obtain ⟨a, rfl⟩ := hα a
    obtain ⟨b, rfl⟩ := hβ b
    rw [← smul_reduction α β hαβ, hg, hg, ← hN]
    exact smul_tmul a b x
  have hr : r.comp (reductionMap α β hαβ N hN) = AddMonoidHom.id _ := by
    ext z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul b x =>
      change g (β b) x = b ⊗ₜ x
      rw [hg]
      rfl
  exact Function.LeftInverse.injective (g := r) fun z => DFunLike.congr_fun hr z

private theorem reductionMap_surjective (hβ : Function.Surjective β)
    (N : Type) [AddCommGroup N] [Module A N] [Module A' N]
    (hN : ∀ (a : A) (x : N), a • x = α a • x) :
    Function.Surjective (reductionMap α β hαβ N hN) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩
  | tmul b x =>
    obtain ⟨b, rfl⟩ := hβ b
    exact ⟨b ⊗ₜ x, rfl⟩

/-- The comparison is natural in the module. -/
private theorem reductionMap_lTensor {N' N : Type} [AddCommGroup N'] [Module A N'] [Module A' N']
    [AddCommGroup N] [Module A N] [Module A' N] (hN' : ∀ (a : A) (x : N'), a • x = α a • x)
    (hN : ∀ (a : A) (x : N), a • x = α a • x) (u : N' →ₗ[A] N) (u' : N' →ₗ[A'] N)
    (hu : ∀ x, u' x = u x) (z : B ⊗[A] N') :
    reductionMap α β hαβ N hN (u.lTensor B z) =
      u'.lTensor B' (reductionMap α β hαβ N' hN' z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    change β b ⊗ₜ[A'] u x = β b ⊗ₜ[A'] u' x
    rw [hu]

end Quotient

section FaithfullyFlat

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (K : Ideal A)
  [Algebra (A ⧸ K) (B ⧸ K.map (algebraMap A B))]
  (hc : ∀ a : A, algebraMap (A ⧸ K) (B ⧸ K.map (algebraMap A B)) (Ideal.Quotient.mk K a) =
    Ideal.Quotient.mk (K.map (algebraMap A B)) (algebraMap A B a))

omit [Algebra (A ⧸ K) (B ⧸ K.map (algebraMap A B))] in
private theorem mem_map_ker (b : B) (hb : Ideal.Quotient.mk (K.map (algebraMap A B)) b = 0) :
    b ∈ (RingHom.ker (Ideal.Quotient.mk K)).map (algebraMap A B) := by
  rwa [Ideal.mk_ker, ← Ideal.Quotient.eq_zero_iff_mem]

include hc in
/-- If `B ⧸ K B` is flat over `A ⧸ K`, then `B` is flat modulo `K`. -/
private theorem flatMod_of_flat [Module.Flat (A ⧸ K) (B ⧸ K.map (algebraMap A B))] :
    FlatMod K B := by
  intro N' N _ _ _ _ u hu hN
  have hN' (a : A) (ha : a ∈ K) (x : N') : a • x = 0 :=
    hu (by rw [map_smul, hN a ha, map_zero])
  let _ := (show Module.IsTorsionBySet A N K from fun x a => hN a a.2 x).module
  let _ := (show Module.IsTorsionBySet A N' K from fun x a => hN' a a.2 x).module
  let u' : N' →ₗ[A ⧸ K] N :=
    { toFun := u
      map_add' := map_add u
      map_smul' := by
        intro a x
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact map_smul u a x }
  have hu' : Function.Injective (u'.lTensor (B ⧸ K.map (algebraMap A B))) :=
    Module.Flat.lTensor_preserves_injective_linearMap u' hu
  have h := reductionMap_lTensor (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
    (N' := N') (N := N) (fun _ _ => rfl) (fun _ _ => rfl) u u' (fun _ => rfl)
  have hinj := reductionMap_injective (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
    Ideal.Quotient.mk_surjective (mem_map_ker K) N' (fun _ _ => rfl) Ideal.Quotient.mk_surjective
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply hinj
  apply hu'
  rw [← h, hz, map_zero, map_zero, map_zero]

include hc in
/-- If `B ⧸ K B` is faithfully flat over `A ⧸ K`, a module killed by `K` embeds in its base
change to `B`. -/
private theorem faithful_of_faithfullyFlat
    [Module.FaithfullyFlat (A ⧸ K) (B ⧸ K.map (algebraMap A B))]
    (N : Type) [AddCommGroup N] [Module A N] (hN : ∀ a ∈ K, ∀ x : N, a • x = 0) :
    Function.Injective (fun x : N => (1 : B) ⊗ₜ[A] x) := by
  let _ := (show Module.IsTorsionBySet A N K from fun x a => hN a a.2 x).module
  have key (x : N) (hx : (1 : B) ⊗ₜ[A] x = 0) : x = 0 := by
    have h := congrArg (reductionMap (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc N
      (fun _ _ => rfl)) hx
    rw [map_zero] at h
    change (1 : B ⧸ K.map (algebraMap A B)) ⊗ₜ[A ⧸ K] x = 0 at h
    exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff _ _ x).1 h
  intro x y hxy
  rw [← sub_eq_zero]
  apply key
  rw [tmul_sub]
  exact sub_eq_zero.2 hxy

include hc in
/-- If `B` is flat modulo `K` and every module killed by `K` embeds in its base change to `B`,
then `B ⧸ K B` is faithfully flat over `A ⧸ K`. -/
private theorem faithfullyFlat_of_flatMod (hB : FlatMod K B)
    (hf : ∀ ⦃N : Type⦄ [AddCommGroup N] [Module A N], (∀ a ∈ K, ∀ x : N, a • x = 0) →
      Function.Injective (fun x : N => (1 : B) ⊗ₜ[A] x)) :
    Module.FaithfullyFlat (A ⧸ K) (B ⧸ K.map (algebraMap A B)) := by
  rw [Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  constructor
  · rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
    intro N' N _ _ _ _ u' hu
    let _ : Module A N := Module.compHom N (Ideal.Quotient.mk K)
    let _ : Module A N' := Module.compHom N' (Ideal.Quotient.mk K)
    let u : N' →ₗ[A] N :=
      { toFun := u'
        map_add' := map_add u'
        map_smul' := fun a x => map_smul u' (Ideal.Quotient.mk K a) x }
    have hN (a : A) (ha : a ∈ K) (x : N) : a • x = 0 := by
      change Ideal.Quotient.mk K a • x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]
    have hu0 := hB u hu hN
    have h := reductionMap_lTensor (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
      (N' := N') (N := N) (fun _ _ => rfl) (fun _ _ => rfl) u u' (fun _ => rfl)
    have hinj := reductionMap_injective (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
      Ideal.Quotient.mk_surjective (mem_map_ker K) N (fun _ _ => rfl) Ideal.Quotient.mk_surjective
    have hsurj := reductionMap_surjective (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
      Ideal.Quotient.mk_surjective N' (fun _ _ => rfl)
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨z, rfl⟩ := hsurj z
    rw [← h] at hz
    have h0 : u.lTensor B z = 0 := hinj (by rw [hz, map_zero])
    rw [hu0 (h0.trans (map_zero _).symm), map_zero]
  · intro N _ _ hN
    let _ : Module A N := Module.compHom N (Ideal.Quotient.mk K)
    have hinj := reductionMap_injective (B := B) (Ideal.Quotient.mk K) (Ideal.Quotient.mk _) hc
      Ideal.Quotient.mk_surjective (mem_map_ker K) N (fun _ _ => rfl) Ideal.Quotient.mk_surjective
    have h0 : Subsingleton (B ⊗[A] N) := hinj.subsingleton
    exact (hf fun a ha x => by
      change Ideal.Quotient.mk K a • x = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_smul]).subsingleton

end FaithfullyFlat

/-! ### Cartier ideals -/

section Cartier

variable {A : Type} [CommRing A] {p : ℕ} {I : Ideal A}

/-- An element is in a submodule as soon as, near every prime, a power of a function that does
not vanish there carries it into the submodule. -/
private theorem mem_of_local {M : Type} [AddCommGroup M] [Module A M] (N : Submodule A M) (z : M)
    (h : ∀ x : Ideal A, x.IsPrime → ∃ f ∉ x, ∃ l : ℕ, f ^ l • z ∈ N) : z ∈ N := by
  let r : Ideal A := N.comap (LinearMap.toSpanSingleton A M z)
  by_contra hz
  have hr : r ≠ ⊤ := by
    intro hr
    have h1 : (1 : A) ∈ r := hr ▸ Submodule.mem_top
    exact hz (by simpa [r] using h1)
  obtain ⟨x, hx, hrx⟩ := Ideal.exists_le_maximal r hr
  obtain ⟨f, hf, l, hl⟩ := h x hx.isPrime
  exact hf (hx.isPrime.mem_of_pow_mem l (hrx hl))

/-- A Cartier ideal is generated by one element near every prime, and this element is a
nonzerodivisor there. -/
private theorem cartier_local (hI : IsCartierIdeal I) (x : Ideal A) (hx : x.IsPrime) :
    ∃ f ∉ x, ∃ d ∈ I, (∀ i ∈ I, ∃ (l : ℕ) (b : A), f ^ l * i = d * b) ∧
      ∀ z, d * z = 0 → ∃ l : ℕ, f ^ l * z = 0 := by
  obtain ⟨f, hf, a, ha, hIa⟩ := hI ⟨x, hx⟩
  have haI : a ∈ I.map (algebraMap A (Localization.Away f)) := by
    rw [hIa]
    exact Ideal.mem_span_singleton_self a
  obtain ⟨⟨⟨d, hd⟩, ⟨s, hs⟩⟩, hda⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) (Localization.Away f)).1 haI
  have hsu : IsUnit (algebraMap A (Localization.Away f) s) :=
    IsLocalization.map_units _ (⟨s, hs⟩ : Submonoid.powers f)
  refine ⟨f, hf, d, hd, fun i hi => ?_, fun z hz => ?_⟩
  · have h1 : algebraMap A (Localization.Away f) i ∈ Ideal.span {a} := by
      rw [← hIa]
      exact Ideal.mem_map_of_mem _ hi
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨⟨b, ⟨t, ht⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f) c
    have h2 : algebraMap A (Localization.Away f) (s * t * i) =
        algebraMap A (Localization.Away f) (d * b) := by
      dsimp only at hda hb
      rw [map_mul, map_mul, map_mul, ← hda, ← hb, ← hc]
      ring
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) _).1 h2
    obtain ⟨k, rfl⟩ := hs
    obtain ⟨m, rfl⟩ := ht
    refine ⟨n + k + m, f ^ n * b, ?_⟩
    dsimp only at hn
    linear_combination hn
  · have h1 : a * (algebraMap A (Localization.Away f) s * algebraMap A (Localization.Away f) z)
        = 0 := by
      dsimp only at hda
      rw [← mul_assoc, hda, ← map_mul, hz, map_zero]
    have h2 : algebraMap A (Localization.Away f) z = 0 := by
      have h3 := ha.left.mul_left_eq_zero_iff.1 h1
      exact (hsu.mul_right_eq_zero).1 h3
    obtain ⟨⟨_, ⟨n, rfl⟩⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h2
    exact ⟨n, hn⟩

/-- The elements over which a Cartier ideal is principal generate the unit ideal. -/
private theorem cartier_span (hI : IsCartierIdeal I) :
    Ideal.span {f : A | ∃ a : Localization.Away f, IsRegular a ∧
      I.map (algebraMap A (Localization.Away f)) = Ideal.span {a}} = ⊤ := by
  by_contra h
  obtain ⟨x, hx, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨f, hf, hfa⟩ := hI ⟨x, hx.isPrime⟩
  exact hf (hle (Ideal.subset_span hfa))

/-- A Cartier ideal is finitely generated. -/
private theorem cartier_fg (hI : IsCartierIdeal I) : I.FG := by
  refine Ideal.fg_of_localizationSpan _ (cartier_span hI) ?_
  rintro ⟨f, hf⟩
  obtain ⟨a, -, ha⟩ := hf
  have h : (I.map (algebraMap A (Localization.Away f))).FG := by
    rw [ha]
    exact ⟨{a}, by simp⟩
  exact h

/-- A Cartier ideal is a flat module. -/
private theorem cartier_flat (hI : IsCartierIdeal I) : Module.Flat A I := by
  refine Module.flat_of_isLocalized_span A _ _ (cartier_span hI)
    (fun r => I.map (algebraMap A (Localization.Away r.1)))
    (fun r => Algebra.idealMap (Localization.Away r.1) I) ?_
  rintro ⟨f, a, ha, hIa⟩
  have h1 : Module.Flat A (Localization.Away f) := IsLocalization.flat _ (Submonoid.powers f)
  let g : Localization.Away f →ₗ[Localization.Away f] Localization.Away f :=
    LinearMap.toSpanSingleton _ _ a
  have hg : Function.Injective g := fun x y hxy => ha.right hxy
  have hrange : g.range = I.map (algebraMap A (Localization.Away f)) := by
    rw [hIa]
    exact LinearMap.range_toSpanSingleton a
  let e : Localization.Away f ≃ₗ[Localization.Away f] I.map (algebraMap A (Localization.Away f)) :=
    (LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hrange)
  exact Module.Flat.of_linearEquiv (e.restrictScalars A).symm

private theorem natCast_mem_completionIdeal : (p : A) ∈ completionIdeal p I :=
  Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)

private theorem le_completionIdeal : I ≤ completionIdeal p I := le_sup_right

/-- The ideal `(p) + I` is finitely generated when `I` is Cartier. -/
private theorem completionIdeal_fg (hI : IsCartierIdeal I) : (completionIdeal p I).FG :=
  (Submodule.fg_span_singleton _).sup (cartier_fg hI)

variable (p I) in
/-- A power of `(p) + I` consists of multiples of the same power of `p`, up to multiples of
`I`. -/
private theorem completionIdeal_pow_le (m : ℕ) :
    completionIdeal p I ^ (m + 1) ≤
      Ideal.span {(p : A) ^ (m + 1)} ⊔ I * completionIdeal p I ^ m := by
  induction m with
  | zero => simp [completionIdeal]
  | succ m ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul, mul_assoc, ← pow_succ]
    refine sup_le ?_ le_sup_right
    conv_lhs => rw [completionIdeal, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
      ← pow_succ]
    refine sup_le_sup le_rfl ?_
    rw [mul_comm]
    refine Ideal.mul_mono_right ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_mem_pow natCast_mem_completionIdeal _

/-- Division by a local generator `d` of `I` lowers the powers of `(p) + I` by a constant, for `N` a
bound on the `p`-power torsion of `A / I`. -/
private theorem local_division {N : ℕ}
    (hN : ∀ (x : A ⧸ I) (n : ℕ), (p : A ⧸ I) ^ n * x = 0 → (p : A ⧸ I) ^ N * x = 0)
    {f d : A} (hd : d ∈ I) (hgen : ∀ i ∈ I, ∃ (l : ℕ) (b : A), f ^ l * i = d * b)
    (hreg : ∀ z, d * z = 0 → ∃ l : ℕ, f ^ l * z = 0) (n : ℕ) (a : A)
    (ha : d * a ∈ completionIdeal p I ^ (n + N + 1)) :
    ∃ l : ℕ, f ^ l * a ∈ completionIdeal p I ^ n := by
  have hy (y : A) (hy : y ∈ I * completionIdeal p I ^ (n + N)) :
      ∃ (l : ℕ), ∃ c ∈ completionIdeal p I ^ (n + N), f ^ l * y = d * c := by
    refine Submodule.mul_induction_on hy (fun i hi c hc => ?_) ?_
    · obtain ⟨l, b, hb⟩ := hgen i hi
      exact ⟨l, b * c, Ideal.mul_mem_left _ _ hc, by linear_combination c * hb⟩
    · rintro y z ⟨l, c, hc, h⟩ ⟨l', c', hc', h'⟩
      refine ⟨l + l', f ^ l' * c + f ^ l * c',
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hc) (Ideal.mul_mem_left _ _ hc'), ?_⟩
      rw [pow_add]
      linear_combination f ^ l' * h + f ^ l * h'
  obtain ⟨u, hu, y, hyI, hsum⟩ := Submodule.mem_sup.1 (completionIdeal_pow_le p I (n + N) ha)
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨l, c, hc, hlc⟩ := hy y hyI
  have h1 : (p : A) ^ (n + N + 1) * (f ^ l * b) = d * (f ^ l * a - c) := by
    linear_combination f ^ l * hsum - hlc
  have h2 : (p : A) ^ N * (f ^ l * b) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, map_natCast]
    refine hN _ (n + N + 1) ?_
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, ← map_mul, h1,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ hd
  obtain ⟨l', e, he⟩ := hgen _ h2
  have h3 : d * (f ^ l' * (f ^ l * a - c) - (p : A) ^ (n + 1) * e) = 0 := by
    have h4 : (p : A) ^ (n + N + 1) = (p : A) ^ (n + 1) * (p : A) ^ N := by ring
    rw [h4] at h1
    linear_combination (-f ^ l') * h1 + (p : A) ^ (n + 1) * he
  obtain ⟨l'', hl''⟩ := hreg _ h3
  refine ⟨l'' + l' + l, ?_⟩
  have h5 : f ^ (l'' + l' + l) * a =
      f ^ l'' * f ^ l' * c + f ^ l'' * e * (p : A) ^ (n + 1) := by
    rw [pow_add, pow_add]
    linear_combination hl''
  rw [h5]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hc))
    (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ n)
      (Ideal.pow_mem_pow natCast_mem_completionIdeal _)))

/-- Elements which `I` multiplies into a power of `(p) + I` lie in a power which is lower by a
constant, for `N` a bound on the `p`-power torsion of `A / I`. -/
private theorem mem_pow_of_forall_mul_mem (hI : IsCartierIdeal I) {N : ℕ}
    (hN : ∀ (x : A ⧸ I) (n : ℕ), (p : A ⧸ I) ^ n * x = 0 → (p : A ⧸ I) ^ N * x = 0)
    (n : ℕ) (a : A) (ha : ∀ i ∈ I, i * a ∈ completionIdeal p I ^ (n + N + 1)) :
    a ∈ completionIdeal p I ^ n := by
  refine mem_of_local _ a fun x hx => ?_
  obtain ⟨f, hf, d, hd, hgen, hreg⟩ := cartier_local hI x hx
  exact ⟨f, hf, local_division hN hd hgen hreg n a (ha d hd)⟩

/-- The Artin–Rees property of `I` for the powers of `(p) + I`, for `N` a bound on the `p`-power
torsion of `A / I`. -/
private theorem inf_pow_le (hI : IsCartierIdeal I) {N : ℕ}
    (hN : ∀ (x : A ⧸ I) (n : ℕ), (p : A ⧸ I) ^ n * x = 0 → (p : A ⧸ I) ^ N * x = 0) (n : ℕ) :
    I ⊓ completionIdeal p I ^ (n + N + 1) ≤ I * completionIdeal p I ^ n := by
  rintro y ⟨hyI, hy⟩
  refine mem_of_local _ y fun x hx => ?_
  obtain ⟨f, hf, d, hd, hgen, hreg⟩ := cartier_local hI x hx
  obtain ⟨l, a, hla⟩ := hgen y hyI
  obtain ⟨l', hl'⟩ := local_division hN hd hgen hreg n a (hla ▸ Ideal.mul_mem_left _ _ hy)
  refine ⟨f, hf, l' + l, ?_⟩
  have h : f ^ (l' + l) • y = d * (f ^ l' * a) := by
    rw [smul_eq_mul, pow_add]
    linear_combination f ^ l' * hla
  rw [h]
  exact Ideal.mul_mem_mul hd hl'

end Cartier

/-! ### Modules which are flat modulo an ideal -/

section Modules

variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

/-- For `M` flat modulo `J`, an element of `M ⊗ X` which dies in `M ⊗ (Y / J Y)` comes from the
elements of `X` which land in `J Y`. -/
private theorem mem_range_of_lTensor_eq_zero {J : Ideal A} (hM : FlatMod J M) {X Y : Type}
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] (u : X →ₗ[A] Y) (z : M ⊗[A] X)
    (hz : (J • ⊤ : Submodule A Y).mkQ.lTensor M (u.lTensor M z) = 0) :
    z ∈ LinearMap.range (((J • ⊤ : Submodule A Y).comap u).subtype.lTensor M) := by
  let L := (J • ⊤ : Submodule A Y).comap u
  let v : X ⧸ L →ₗ[A] Y ⧸ (J • ⊤ : Submodule A Y) := L.mapQ _ u le_rfl
  have hv : Function.Injective v := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective L x
    exact (Submodule.Quotient.mk_eq_zero L).2
      ((Submodule.Quotient.mk_eq_zero (J • ⊤ : Submodule A Y) (x := u x)).1 hx)
  have hinj := hM v hv fun a ha x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha trivial)
  have h1 : v.lTensor M (L.mkQ.lTensor M z) = 0 := by
    rw [← hz, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp]
    rfl
  exact (lTensor_exact M (LinearMap.exact_subtype_mkQ L) (Submodule.mkQ_surjective L) z).1
    (hinj (h1.trans (map_zero _).symm))

/-- The image of `M ⊗ L` in `M` lies in `J M` when `L ≤ J`. -/
private theorem rid_lTensor_mem {L J : Ideal A} (h : L ≤ J) (z : M ⊗[A] L) :
    TensorProduct.rid A M ((Submodule.subtype L).lTensor M z) ∈ (J • ⊤ : Submodule A M) := by
  induction z using TensorProduct.inductionOn with
  | tmul m a =>
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact Submodule.smul_mem_smul (h a.2) trivial
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

/-- Every element of `J M` comes from `M ⊗ J`. -/
private theorem exists_rid_lTensor {J : Ideal A} {x : M} (hx : x ∈ (J • ⊤ : Submodule A M)) :
    ∃ z : M ⊗[A] J, TensorProduct.rid A M ((Submodule.subtype J).lTensor M z) = x := by
  refine Submodule.smul_induction_on hx (fun a ha m _ => ⟨m ⊗ₜ ⟨a, ha⟩, ?_⟩) ?_
  · rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    rfl
  · rintro _ _ ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, by rw [map_add, map_add]⟩

/-- Elements of `J M` are zero after tensoring with a module killed by `J`. -/
private theorem tmul_eq_zero_of_mem {J : Ideal A} {Y : Type} [AddCommGroup Y] [Module A Y]
    (hY : ∀ a ∈ J, ∀ y : Y, a • y = 0) {x : M} (hx : x ∈ (J • ⊤ : Submodule A M)) (y : Y) :
    x ⊗ₜ[A] y = 0 := by
  refine Submodule.smul_induction_on hx (fun a ha m _ => ?_) fun x x' h h' => ?_
  · rw [TensorProduct.smul_tmul, hY a ha, tmul_zero]
  · rw [add_tmul, h, h', add_zero]

/-- For `M` flat modulo `J`, the intersection of `L M` and `J M` is `(L ⊓ J) M`. -/
private theorem smul_top_inf_le {J : Ideal A} (hM : FlatMod J M) (L : Ideal A) :
    (L • ⊤ : Submodule A M) ⊓ (J • ⊤ : Submodule A M) ≤ (L ⊓ J) • ⊤ := by
  rintro x ⟨hxL, hxJ⟩
  obtain ⟨z, rfl⟩ := exists_rid_lTensor hxL
  have h1 : (Submodule.subtype L).lTensor M z =
      TensorProduct.rid A M ((Submodule.subtype L).lTensor M z) ⊗ₜ (1 : A) := by
    rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]
  have h2 := mem_range_of_lTensor_eq_zero hM (Submodule.subtype L) z (by
    rw [h1, LinearMap.lTensor_tmul]
    refine tmul_eq_zero_of_mem (fun a ha y => ?_) hxJ _
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul ha trivial))
  obtain ⟨w, rfl⟩ := h2
  let v : ((J • ⊤ : Submodule A A).comap (Submodule.subtype L)) →ₗ[A] (L ⊓ J : Ideal A) :=
    { toFun a := ⟨a.1.1, a.1.2, by simpa using a.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h3 : (Submodule.subtype L).lTensor M ((Submodule.subtype _).lTensor M w) =
      (Submodule.subtype (L ⊓ J)).lTensor M (v.lTensor M w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      ← LinearMap.lTensor_comp]
    rfl
  rw [h3]
  exact rid_lTensor_mem le_rfl _

end Modules

/-! ### Complete modules over a ring with a Cartier ideal -/

section PrismModules

variable {A : Type} [CommRing A] {p : ℕ} {I : Ideal A} {M : Type} [AddCommGroup M] [Module A M]
  (hI : IsCartierIdeal I) {N : ℕ}
  (hN : ∀ (x : A ⧸ I) (n : ℕ), (p : A ⧸ I) ^ n * x = 0 → (p : A ⧸ I) ^ N * x = 0)

include hI in
/-- If every element of a Cartier ideal kills `y` up to a power of `f`, one power works for all. -/
private theorem exists_uniform_pow (f : A) (y : M) (h : ∀ i ∈ I, ∃ l : ℕ, (f ^ l * i) • y = 0) :
    ∃ l : ℕ, ∀ i ∈ I, (f ^ l * i) • y = 0 := by
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (cartier_fg hI)
  choose l hl using fun j : Fin r => h (g j) (hg ▸ Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨∑ j, l j, fun i hi => ?_⟩
  rw [← hg] at hi
  refine Submodule.span_induction (p := fun i _ => (f ^ ∑ j, l j) * i ∈
    LinearMap.ker (LinearMap.toSpanSingleton A M y)) ?_ (by simp) ?_ ?_ hi
  · rintro _ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    change ((f ^ ∑ j, l j) * g j) • y = 0
    rw [hk, pow_add, mul_right_comm, mul_comm, mul_smul, hl, smul_zero]
  · intro a b _ _ ha hb
    rw [mul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [smul_eq_mul, mul_left_comm]
    exact Submodule.smul_mem _ a hb

include hI hN in
/-- `M` has no nonzero elements killed by `I`. -/
private theorem eq_zero_of_forall_smul (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hc : IsHausdorff (completionIdeal p I) M) (x : M)
    (hx : ∀ i ∈ I, i • x = 0) : x = 0 := by
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (cartier_fg hI)
  let u : A →ₗ[A] (Fin r → A) := LinearMap.toSpanSingleton A (Fin r → A) g
  have h0 : u.lTensor M (x ⊗ₜ 1) = 0 := by
    have h1 : u 1 = ∑ j, g j • Pi.single j (1 : A) := by
      rw [LinearMap.toSpanSingleton_apply, one_smul]
      exact pi_eq_sum_univ' g
    rw [LinearMap.lTensor_tmul, h1, tmul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← TensorProduct.smul_tmul, hx, zero_tmul]
    rw [← hg]
    exact Submodule.subset_span ⟨j, rfl⟩
  refine hc.haus x fun n => ?_
  rw [SModEq.zero]
  have h1 := mem_range_of_lTensor_eq_zero (hM (n + N + 1)) u (x ⊗ₜ 1) (by rw [h0, map_zero])
  obtain ⟨w, hw⟩ := h1
  have h2 : (completionIdeal p I ^ (n + N + 1) • ⊤ : Submodule A (Fin r → A)).comap u ≤
      completionIdeal p I ^ n := by
    intro a ha
    refine mem_pow_of_forall_mul_mem hI hN n a fun i hi => ?_
    rw [← hg] at hi
    refine Submodule.span_induction (p := fun i _ => i * a ∈ _) ?_ (by simp)
      (fun y z _ _ hy hz => by rw [add_mul]; exact add_mem hy hz)
      (fun b y _ hy => by rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hy) hi
    rintro _ ⟨j, rfl⟩
    have h3 : (completionIdeal p I ^ (n + N + 1) • ⊤ : Submodule A (Fin r → A)) ≤
        Submodule.comap (LinearMap.proj j : (Fin r → A) →ₗ[A] A)
          (completionIdeal p I ^ (n + N + 1)) := by
      rw [Submodule.smul_le]
      intro b hb y _
      exact Ideal.mul_mem_right _ _ hb
    have h4 := h3 ha
    change a * g j ∈ completionIdeal p I ^ (n + N + 1) at h4
    rwa [mul_comm]
  have h3 := rid_lTensor_mem h2 w
  rw [hw, TensorProduct.rid_tmul, one_smul] at h3
  exact h3

include hI hN in
/-- The map from `M ⊗ I` to `M` is injective. -/
private theorem lTensor_subtype_injective (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hc : IsHausdorff (completionIdeal p I) M) :
    Function.Injective ((Submodule.subtype I).lTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have key : z ∈ (⊥ : Submodule A (M ⊗[A] I)) := by
    refine mem_of_local _ z fun x hx => ?_
    obtain ⟨f, hf, d, hd, hgen, -⟩ := cartier_local hI x hx
    have h1 (z : M ⊗[A] I) : ∃ (l : ℕ) (y : M), f ^ l • z = y ⊗ₜ ⟨d, hd⟩ := by
      induction z using TensorProduct.inductionOn with
      | tmul m i =>
        obtain ⟨l, b, hb⟩ := hgen i i.2
        refine ⟨l, b • m, ?_⟩
        rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_smul]
        congr 1
        apply Subtype.ext
        change f ^ l * i.1 = b * d
        rw [hb, mul_comm]
      | add z w hz hw =>
        obtain ⟨l, y, h⟩ := hz
        obtain ⟨l', y', h'⟩ := hw
        refine ⟨l + l', f ^ l' • y + f ^ l • y', ?_⟩
        rw [smul_add, add_tmul, ← smul_tmul', ← smul_tmul', ← h, ← h', smul_smul, smul_smul,
          ← pow_add, ← pow_add, add_comm l' l]
    obtain ⟨l, y, hy⟩ := h1 z
    have h2 : d • y = 0 := by
      have h3 := congrArg (fun t => TensorProduct.rid A M ((Submodule.subtype I).lTensor M t)) hy
      simp only [map_smul, hz, map_zero, smul_zero, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul] at h3
      exact h3.symm
    have h3 : ∃ l : ℕ, ∀ i ∈ I, (f ^ l * i) • y = 0 := by
      refine exists_uniform_pow hI f y fun i hi => ?_
      obtain ⟨l, b, hb⟩ := hgen i hi
      exact ⟨l, by rw [hb, mul_comm, mul_smul, h2, smul_zero]⟩
    obtain ⟨l', hl'⟩ := h3
    have h4 : f ^ l' • y = 0 := by
      refine eq_zero_of_forall_smul hI hN hM hc _ fun i hi => ?_
      rw [smul_smul, mul_comm]
      exact hl' i hi
    refine ⟨f, hf, l' + l, ?_⟩
    rw [Submodule.mem_bot, pow_add, mul_smul, hy, smul_tmul', h4, zero_tmul]
  exact key

include hI hN in
/-- `I M` is closed in the topology of `M` defined by the powers of `(p) + I`. -/
private theorem mem_smul_top_of_forall (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hc : IsAdicComplete (completionIdeal p I) M) (x : M)
    (hx : ∀ n, x ∈ (I • ⊤ ⊔ completionIdeal p I ^ n • ⊤ : Submodule A M)) :
    x ∈ (I • ⊤ : Submodule A M) := by
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (cartier_fg hI)
  have hdec (n : ℕ) (y : M) (hyI : y ∈ (I • ⊤ : Submodule A M))
      (hy : y ∈ (completionIdeal p I ^ (n + N + 1) • ⊤ : Submodule A M)) :
      ∃ v : Fin r → M, (∀ j, v j ∈ (completionIdeal p I ^ n • ⊤ : Submodule A M)) ∧
        y = ∑ j, g j • v j := by
    have h1 : y ∈ (I • completionIdeal p I ^ n • ⊤ : Submodule A M) := by
      rw [← Submodule.mul_smul]
      exact Submodule.smul_mono_left (inf_pow_le hI hN n) (smul_top_inf_le (hM _) I ⟨hyI, hy⟩)
    refine Submodule.smul_induction_on h1 (fun i hi m hm => ?_) ?_
    · rw [← hg, Submodule.mem_span_range_iff_exists_fun] at hi
      obtain ⟨c, rfl⟩ := hi
      refine ⟨fun j => c j • m, fun j => Submodule.smul_mem _ _ hm, ?_⟩
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, mul_comm, mul_smul]
    · rintro _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
      refine ⟨v + w, fun j => add_mem (hv j) (hw j), ?_⟩
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  have hy (n : ℕ) : ∃ y ∈ (I • ⊤ : Submodule A M),
      x - y ∈ (completionIdeal p I ^ n • ⊤ : Submodule A M) := by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx n)
    exact ⟨y, hy, by rwa [add_sub_cancel_left]⟩
  choose y hyI hyx using hy
  have hw (n : ℕ) := hdec n (y (n + 1 + N + 1) - y (n + N + 1)) (sub_mem (hyI _) (hyI _)) (by
    have h1 : y (n + 1 + N + 1) - y (n + N + 1) =
        (x - y (n + N + 1)) - (x - y (n + 1 + N + 1)) := by abel
    rw [h1]
    exact sub_mem (hyx _) (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hyx _)))
  choose v hv hvy using hw
  let s (j : Fin r) (n : ℕ) : M := ∑ i ∈ Finset.range n, v i j
  have hL (j : Fin r) :
      ∃ L, ∀ n, s j n ≡ L [SMOD (completionIdeal p I ^ n • ⊤ : Submodule A M)] := by
    refine hc.prec' _ fun {m n} hmn => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.comm, SModEq.sub_mem]
    change ∑ i ∈ Finset.range (m + n), _ - ∑ i ∈ Finset.range m, _ ∈ _
    rw [Finset.sum_range_add, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right _ _)) (hv (m + i) j)
  choose L hL using hL
  have hsum (n : ℕ) : y (n + N + 1) = y (0 + N + 1) + ∑ j, g j • s j n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      have h1 : ∑ j, g j • s j (n + 1) = ∑ j, g j • s j n + ∑ j, g j • v n j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← smul_add]
        congr 1
        exact Finset.sum_range_succ _ _
      rw [h1, ← add_assoc, ← ih, ← hvy]
      abel
  have hx' : x = y (0 + N + 1) + ∑ j, g j • L j := by
    rw [← sub_eq_zero]
    refine hc.haus _ fun n => ?_
    rw [SModEq.zero]
    have h1 : x - (y (0 + N + 1) + ∑ j, g j • L j) =
        (x - y (n + N + 1)) + ∑ j, g j • (s j n - L j) := by
      rw [hsum n]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [h1]
    refine add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hyx _))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
    exact SModEq.sub_mem.1 (hL j n)
  rw [hx']
  refine add_mem (hyI _) (Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul ?_ trivial)
  rw [← hg]
  exact Submodule.subset_span ⟨j, rfl⟩

end PrismModules

/-! ### Tor modules of complete modules

In this section `Q` is a module generated by `q₀`, whose annihilator is `I`; the case of interest
is `Q = A / I`. -/

section CyclicModules

variable {A : Type} [CommRing A] {p : ℕ} {I : Ideal A} {M : Type} [AddCommGroup M] [Module A M]
  {Q : Type} [AddCommGroup Q] [Module A Q] {q₀ : Q} (hq : ∀ q : Q, ∃ a : A, a • q₀ = q)
  (hqI : ∀ a : A, a • q₀ = 0 ↔ a ∈ I) {N : ℕ}
  (hN : ∀ (q : Q) (n : ℕ), (p : A) ^ n • q = 0 → (p : A) ^ N • q = 0)

include hq hqI in
/-- The annihilator of the generator kills `Q`. -/
private theorem smul_cyclic (a : A) (ha : a ∈ I) (q : Q) : a • q = 0 := by
  obtain ⟨b, rfl⟩ := hq q
  rw [smul_smul, hqI]
  exact Ideal.mul_mem_right _ _ ha

include hq in
/-- Every element of `M ⊗ Q` is a pure tensor with the generator `q₀`. -/
private theorem exists_eq_tmul (z : M ⊗[A] Q) : ∃ y : M, z = y ⊗ₜ q₀ := by
  induction z using TensorProduct.inductionOn with
  | tmul m q =>
    obtain ⟨a, rfl⟩ := hq q
    exact ⟨a • m, (TensorProduct.smul_tmul _ _ _).symm⟩
  | add z w hz hw =>
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨y', rfl⟩ := hw
    exact ⟨y + y', (add_tmul _ _ _).symm⟩

include hq hqI in
/-- If `y ⊗ q₀` lies in `J (M ⊗ Q)`, then `y` lies in `I M + J M`. -/
private theorem mem_of_tmul_mem (J : Ideal A) {y : M}
    (hy : y ⊗ₜ q₀ ∈ (J • ⊤ : Submodule A (M ⊗[A] Q))) :
    y ∈ (I • ⊤ ⊔ J • ⊤ : Submodule A M) := by
  let π : A →ₗ[A] Q := LinearMap.toSpanSingleton A Q q₀
  have hπ : Function.Surjective π := hq
  have hπI : Function.Exact (Submodule.subtype I) π := fun a =>
    (hqI a).trans ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩
  have hsurj : Function.Surjective (π.lTensor M) := LinearMap.lTensor_surjective M hπ
  have h1 : (J • ⊤ : Submodule A (M ⊗[A] Q)) =
      (J • ⊤ : Submodule A (M ⊗[A] A)).map (π.lTensor M) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hsurj]
  rw [h1] at hy
  obtain ⟨w, hw, hwy⟩ := hy
  have h2 : TensorProduct.rid A M w ∈ (J • ⊤ : Submodule A M) := by
    have h3 := Submodule.mem_map_of_mem (f := (TensorProduct.rid A M).toLinearMap) hw
    rw [Submodule.map_smul''] at h3
    exact Submodule.smul_mono le_rfl le_top h3
  have h4 : π.lTensor M (y ⊗ₜ 1 - w) = 0 := by
    rw [map_sub, hwy, LinearMap.lTensor_tmul, sub_eq_zero]
    exact congrArg (fun q => y ⊗ₜ[A] q) (one_smul A q₀)
  obtain ⟨t, ht⟩ := (lTensor_exact M hπI hπ _).1 h4
  have h5 := rid_lTensor_mem (le_refl I) t
  rw [ht, map_sub, TensorProduct.rid_tmul, one_smul] at h5
  have h6 : y = (y - TensorProduct.rid A M w) + TensorProduct.rid A M w := by abel
  rw [h6]
  exact Submodule.add_mem_sup h5 h2

include hq hqI in
/-- The tensor `y ⊗ q₀` vanishes exactly when `y` lies in `I M`. -/
private theorem tmul_eq_zero_iff (y : M) : y ⊗ₜ[A] q₀ = 0 ↔ y ∈ (I • ⊤ : Submodule A M) := by
  constructor
  · intro h
    have h1 := mem_of_tmul_mem hq hqI (⊥ : Ideal A) (y := y) (by rw [h]; exact zero_mem _)
    simpa using h1
  · exact fun h => tmul_eq_zero_of_mem (smul_cyclic hq hqI) h _

include hq hqI in
/-- Multiples of a power of `(p) + I` in `Q` are multiples of the same power of `p`. -/
private theorem exists_eq_pow_smul (m : ℕ) (q : Q)
    (hqm : q ∈ (completionIdeal p I ^ m • ⊤ : Submodule A Q)) :
    ∃ q' : Q, q = (p : A) ^ m • q' := by
  cases m with
  | zero => exact ⟨q, by simp⟩
  | succ m =>
    refine Submodule.smul_induction_on hqm (fun a ha q _ => ?_) ?_
    · obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 (completionIdeal_pow_le p I m ha)
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hu
      have hyI : y ∈ I := Ideal.mul_le_left hy
      refine ⟨b • q, ?_⟩
      rw [add_smul, smul_cyclic hq hqI y hyI, add_zero, mul_comm, mul_smul]
    · rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
      exact ⟨q + q', (smul_add _ _ _).symm⟩

include hq hqI in
/-- An element of `M ⊗ Q` killed by a power of `p` comes, up to a multiple of a high power
of `p`, from the elements of `Q` killed by this power. -/
private theorem exists_of_pow_smul_eq_zero (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (k m : ℕ) (z : M ⊗[A] Q) (hz : (p : A) ^ k • z = 0) :
    ∃ (t : M ⊗[A] LinearMap.ker ((p : A) ^ k • LinearMap.id : Q →ₗ[A] Q))
      (z' : M ⊗[A] Q), z = (Submodule.subtype _).lTensor M t + (p : A) ^ m • z' := by
  let u : Q →ₗ[A] Q := (p : A) ^ k • LinearMap.id
  have h1 : u.lTensor M z = 0 := by
    rw [LinearMap.lTensor_smul, LinearMap.lTensor_id]
    exact hz
  obtain ⟨w, rfl⟩ := mem_range_of_lTensor_eq_zero (hM (k + m)) u z (by rw [h1, map_zero])
  clear hz h1
  induction w using TensorProduct.inductionOn with
  | tmul y q =>
    obtain ⟨q', hq'⟩ := exists_eq_pow_smul hq hqI (k + m) (u q.1) q.2
    refine ⟨y ⊗ₜ ⟨q.1 - (p : A) ^ m • q', ?_⟩, y ⊗ₜ q', ?_⟩
    · rw [LinearMap.mem_ker, map_sub, hq', sub_eq_zero]
      change (p : A) ^ (k + m) • q' = (p : A) ^ k • (p : A) ^ m • q'
      rw [smul_smul, pow_add]
    · rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← tmul_smul, ← tmul_add]
      congr 1
      exact (sub_add_cancel _ _).symm
  | add w w' hw hw' =>
    obtain ⟨t, z', h⟩ := hw
    obtain ⟨t', z'', h'⟩ := hw'
    refine ⟨t + t', z' + z'', ?_⟩
    rw [map_add, map_add, h, h', smul_add]
    abel

include hq hqI hN in
/-- The torsion of `M / I M` for the powers of `p` has the same bound as that of `Q`. -/
private theorem pow_smul_mem (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hsep : ∀ x : M, (∀ n, x ∈ (I • ⊤ ⊔ completionIdeal p I ^ n • ⊤ : Submodule A M)) →
      x ∈ (I • ⊤ : Submodule A M))
    (x : M) (k : ℕ) (hx : (p : A) ^ k • x ∈ (I • ⊤ : Submodule A M)) :
    (p : A) ^ N • x ∈ (I • ⊤ : Submodule A M) := by
  refine hsep _ fun m => mem_of_tmul_mem hq hqI _ ?_
  have hz : (p : A) ^ k • (x ⊗ₜ[A] q₀) = 0 := by
    rw [TensorProduct.smul_tmul', tmul_eq_zero_iff hq hqI]
    exact hx
  obtain ⟨t, z', hz'⟩ := exists_of_pow_smul_eq_zero hq hqI hM k m _ hz
  have ht (t : M ⊗[A] LinearMap.ker ((p : A) ^ k • LinearMap.id : Q →ₗ[A] Q)) :
      (p : A) ^ N • t = 0 := by
    induction t using TensorProduct.inductionOn with
    | tmul y q =>
      rw [← tmul_smul, show (p : A) ^ N • q = 0 from Subtype.ext (hN q.1 k q.2), tmul_zero]
    | add t t' h h' => rw [smul_add, h, h', add_zero]
  rw [← TensorProduct.smul_tmul', hz', smul_add, ← map_smul, ht, map_zero, zero_add, smul_comm]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow natCast_mem_completionIdeal _) trivial

include hq hqI in
/-- Elements killed by `I` are the images of `q₀` under linear maps out of `Q`. -/
private theorem exists_cyclic_map {Y : Type} [AddCommGroup Y] [Module A Y] (y : Y)
    (hy : ∀ a ∈ I, a • y = 0) : ∃ w : Q →ₗ[A] Y, w q₀ = y := by
  let π : A →ₗ[A] Q := LinearMap.toSpanSingleton A Q q₀
  let e := π.quotKerEquivOfSurjective hq
  let w : (A ⧸ LinearMap.ker π) →ₗ[A] Y :=
    Submodule.liftQ _ (LinearMap.toSpanSingleton A Y y) fun a ha => hy a ((hqI a).1 ha)
  refine ⟨w ∘ₗ e.symm.toLinearMap, ?_⟩
  have h1 : e.symm q₀ = Submodule.Quotient.mk 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact (one_smul A q₀).symm
  change w (e.symm q₀) = y
  rw [h1]
  exact one_smul A y

/-- The kernel of multiplication by `p` on `Q`. -/
private abbrev mulKer (p : ℕ) (Q : Type) [AddCommGroup Q] [Module A Q] : Submodule A Q :=
  LinearMap.ker ((p : A) ^ 1 • LinearMap.id : Q →ₗ[A] Q)

/-- The image of multiplication by `p` on `Q`. -/
private abbrev mulRange (p : ℕ) (Q : Type) [AddCommGroup Q] [Module A Q] : Submodule A Q :=
  LinearMap.range ((p : A) ^ 1 • LinearMap.id : Q →ₗ[A] Q)

include hq hqI hN in
/-- The map from `M ⊗ Q[p]` to `M ⊗ Q` is injective. -/
private theorem lTensor_mulKer_injective (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M) :
    Function.Injective ((mulKer (A := A) p Q).subtype.lTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨w, rfl⟩ := mem_range_of_lTensor_eq_zero (hM (N + 1)) (mulKer (A := A) p Q).subtype z
    (by rw [hz, map_zero])
  have h1 : Subsingleton ((completionIdeal p I ^ (N + 1) • ⊤ : Submodule A Q).comap
      (mulKer (A := A) p Q).subtype) := by
    refine subsingleton_of_forall_eq 0 fun t => Subtype.ext (Subtype.ext ?_)
    obtain ⟨q', hq'⟩ := exists_eq_pow_smul hq hqI (N + 1) t.1.1 t.2
    have h2 : (p : A) ^ 1 • t.1.1 = 0 := t.1.2
    change t.1.1 = 0
    rw [hq', smul_smul, ← pow_add] at h2
    rw [hq', pow_succ', mul_smul, hN q' _ h2, smul_zero]
  have h2 : w = 0 := Subsingleton.elim _ _
  rw [h2, map_zero]

include hq hqI hN in
/-- The map from `M ⊗ p Q` to `M ⊗ Q` is injective. -/
private theorem lTensor_mulRange_injective (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hsep : ∀ x : M, (∀ n, x ∈ (I • ⊤ ⊔ completionIdeal p I ^ n • ⊤ : Submodule A M)) →
      x ∈ (I • ⊤ : Submodule A M)) :
    Function.Injective ((mulRange (A := A) p Q).subtype.lTensor M) := by
  let u : Q →ₗ[A] Q := (p : A) ^ 1 • LinearMap.id
  let u' : Q →ₗ[A] mulRange (A := A) p Q := u.rangeRestrict
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective M (g := u') u.surjective_rangeRestrict w
  have h1 : u.lTensor M z = 0 := by
    rw [← hw, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  have h2 : (p : A) ^ 1 • z = 0 := by
    rwa [LinearMap.lTensor_smul, LinearMap.lTensor_id] at h1
  obtain ⟨t, z', hz'⟩ := exists_of_pow_smul_eq_zero hq hqI hM 1 (N + 1) z h2
  have h3 (t : M ⊗[A] mulKer (A := A) p Q) :
      u.lTensor M ((mulKer (A := A) p Q).subtype.lTensor M t) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_ker_subtype,
      LinearMap.lTensor_zero, LinearMap.zero_apply]
  have h4 : (p : A) ^ (N + 1) • z' = 0 := by
    obtain ⟨y, rfl⟩ := exists_eq_tmul hq z'
    have h5 : (p : A) ^ (1 + (N + 1)) • y ∈ (I • ⊤ : Submodule A M) := by
      rw [← tmul_eq_zero_iff hq hqI, ← TensorProduct.smul_tmul', pow_add, mul_smul]
      have h6 := congrArg (u.lTensor M) hz'
      rw [h1, map_add, h3, zero_add] at h6
      rw [LinearMap.lTensor_smul, LinearMap.lTensor_id] at h6
      exact h6.symm
    have h6 := pow_smul_mem hq hqI hN hM hsep y _ h5
    rw [TensorProduct.smul_tmul', tmul_eq_zero_iff hq hqI, pow_succ', mul_smul]
    exact Submodule.smul_mem _ _ h6
  rw [hz', h4, add_zero]
  have h5 : (mulRange (A := A) p Q).subtype ∘ₗ u' = u := rfl
  have h6 : u' ∘ₗ (mulKer (A := A) p Q).subtype = 0 := by
    ext q
    exact q.2
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, h6, LinearMap.lTensor_zero,
    LinearMap.zero_apply]

include hq hqI in
/-- The higher Tor modules of `M` and `Q` vanish when `I` is flat and `M ⊗ I → M` is injective. -/
private theorem tor_cyclic (hflat : Module.Flat A I)
    (hinj : Function.Injective ((Submodule.subtype I).lTensor M)) (i : ℕ) :
    IsZero (tor (A := A) M (i + 1) Q) := by
  let π : A →ₗ[A] Q := LinearMap.toSpanSingleton A Q q₀
  have hπI : Function.Exact (Submodule.subtype I) π := fun a =>
    (hqI a).trans ⟨fun h => ⟨⟨a, h⟩, rfl⟩, by rintro ⟨b, rfl⟩; exact b.2⟩
  have hA (i : ℕ) : IsZero (tor (A := A) M (i + 1) A) := by
    have : Projective (ModuleCat.of A A) := (IsProjective.iff_projective A).1 inferInstance
    exact Functor.isZero_leftDerived_obj_projective_succ (tens M) i (ModuleCat.of A A)
  cases i with
  | zero =>
    exact tor_one_right M (u := Submodule.subtype I) (v := π) (Submodule.injective_subtype I) hq hπI
      (hA 0) hinj
  | succ i =>
    refine tor_right M (u := Submodule.subtype I) (v := π) (Submodule.injective_subtype I) hq hπI _
      (hA _) ?_
    exact ModuleCat.FlatTensorAcyclic.isZero_leftDerived_obj A (ModuleCat.of A M)
      (ModuleCat.of A I) i

include hq hqI hN in
/-- The higher Tor modules of `M` and a cyclic module whose annihilator is `(p) + I` vanish. -/
private theorem tor_residue (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hsep : ∀ x : M, (∀ n, x ∈ (I • ⊤ ⊔ completionIdeal p I ^ n • ⊤ : Submodule A M)) →
      x ∈ (I • ⊤ : Submodule A M))
    (hQ : ∀ i, IsZero (tor (A := A) M (i + 1) Q))
    {Y : Type} [AddCommGroup Y] [Module A Y] {y₀ : Y} (hy : ∀ y : Y, ∃ a : A, a • y₀ = y)
    (hyK : ∀ a : A, a • y₀ = 0 ↔ a ∈ completionIdeal p I) (i : ℕ) :
    IsZero (tor (A := A) M (i + 1) Y) := by
  let T : Submodule A Q := mulKer (A := A) p Q
  let R : Submodule A Q := mulRange (A := A) p Q
  let u : Q →ₗ[A] Q := (p : A) ^ 1 • LinearMap.id
  let u' : Q →ₗ[A] R := u.rangeRestrict
  obtain ⟨v, hv⟩ := exists_cyclic_map hq hqI y₀ fun a ha => (hyK a).2 (le_completionIdeal ha)
  have hvs : Function.Surjective v := by
    intro y
    obtain ⟨a, rfl⟩ := hy y
    exact ⟨a • q₀, by rw [map_smul, hv]⟩
  have hRv : Function.Exact R.subtype v := by
    intro q
    constructor
    · intro hq0
      obtain ⟨a, rfl⟩ := hq q
      rw [map_smul, hv, hyK] at hq0
      obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.1 hq0
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hc
      refine ⟨⟨u (c • q₀), ⟨_, rfl⟩⟩, ?_⟩
      change (p : A) ^ 1 • c • q₀ = (c * p + b) • q₀
      rw [add_smul, (hqI b).2 hb, add_zero, smul_smul, pow_one, mul_comm]
    · rintro ⟨⟨_, ⟨q, rfl⟩⟩, rfl⟩
      change v ((p : A) ^ 1 • q) = 0
      obtain ⟨a, rfl⟩ := hq q
      rw [map_smul, map_smul, hv, smul_smul, hyK, pow_one]
      exact Ideal.mul_mem_right _ _ natCast_mem_completionIdeal
  have hTu : Function.Exact T.subtype u' := by
    intro q
    constructor
    · intro h
      exact ⟨⟨q, congrArg Subtype.val h⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact Subtype.ext t.2
  have hR1 : IsZero (tor (A := A) M 1 R) :=
    tor_one_right M (u := T.subtype) (v := u') (Submodule.injective_subtype T)
      u.surjective_rangeRestrict hTu (hQ 0) (lTensor_mulKer_injective hq hqI hN hM)
  have hY1 : IsZero (tor (A := A) M 1 Y) :=
    tor_one_right M (u := R.subtype) (v := v) (Submodule.injective_subtype R) hvs hRv (hQ 0)
      (lTensor_mulRange_injective hq hqI hN hM hsep)
  have hY2 : IsZero (tor (A := A) M 2 Y) :=
    tor_right M (u := R.subtype) (v := v) (Submodule.injective_subtype R) hvs hRv 1 (hQ 1) hR1
  have hT (a : A) (ha : a ∈ completionIdeal p I) (t : T) : a • t = 0 := by
    obtain ⟨c, hc, b, hb, rfl⟩ := Submodule.mem_sup.1 ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hc
    apply Subtype.ext
    have h1 : (p : A) ^ 1 • t.1 = 0 := t.2
    rw [pow_one] at h1
    change (c * p + b) • t.1 = 0
    rw [add_smul, smul_cyclic hq hqI b hb, add_zero, mul_smul, h1, smul_zero]
  have hK : FlatMod (completionIdeal p I) M := by simpa using hM 1
  have key (k : ℕ) : ∀ i, i < k → IsZero (tor (A := A) M (i + 1) Y) := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      match i with
      | 0 => exact hY1
      | 1 => exact hY2
      | i + 2 =>
        have h1 : IsZero (tor (A := A) M (i + 1) T) :=
          tor_of_killed_aux hK k Y y₀ (fun a ha y => smul_cyclic hy hyK a ha y)
            (fun N _ _ hN x => exists_cyclic_map hy hyK x fun a ha => hN a ha x) ih i (by omega)
            T hT
        have h2 : IsZero (tor (A := A) M (i + 2) R) :=
          tor_right M (u := T.subtype) (v := u') (Submodule.injective_subtype T)
            u.surjective_rangeRestrict hTu _ (hQ _) h1
        exact tor_right M (u := R.subtype) (v := v) (Submodule.injective_subtype R) hvs hRv _
          (hQ _) h2
  exact key (i + 1) i (Nat.lt_succ_self i)

end CyclicModules

/-- The quotient ring `A ⧸ J` is generated by the class of `1`. -/
private theorem quotient_generated {A : Type} [CommRing A] (J : Ideal A) (q : A ⧸ J) :
    ∃ a : A, a • (Submodule.Quotient.mk 1 : A ⧸ J) = q := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective J q
  exact ⟨a, congrArg Submodule.Quotient.mk (mul_one a)⟩

/-- The annihilator of the class of `1` in `A ⧸ J` is `J`. -/
private theorem quotient_annihilator {A : Type} [CommRing A] (J : Ideal A) (a : A) :
    a • (Submodule.Quotient.mk 1 : A ⧸ J) = 0 ↔ a ∈ J := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]

/-- A bound on the `p`-power torsion of `A ⧸ I`, in terms of the action of `A`. -/
private theorem quotient_pow_smul {A : Type} [CommRing A] {p : ℕ} {I : Ideal A} {N : ℕ}
    (hN : ∀ (x : A ⧸ I) (n : ℕ), (p : A ⧸ I) ^ n * x = 0 → (p : A ⧸ I) ^ N * x = 0)
    (q : A ⧸ I) (n : ℕ) (h : (p : A) ^ n • q = 0) : (p : A) ^ N • q = 0 := by
  have hp (m : ℕ) : (p : A) ^ m • q = (p : A ⧸ I) ^ m * q := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [hp] at h ⊢
  exact hN q n h

section Complete

variable {A : Type} [CommRing A] {p : ℕ} {I : Ideal A} (hI : IsCartierIdeal I)
  (hb : HasBoundedTorsion p I) (M : Type) [AddCommGroup M] [Module A M]

include hI hb in
/-- Let `I` be a Cartier ideal such that `A / I` has bounded `p`-power torsion. For a complete
module which is flat modulo all powers of `(p) + I`, the higher Tor modules with
`A / ((p) + I)` vanish. -/
private theorem isZero_tor_quotient (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hc : IsAdicComplete (completionIdeal p I) M) (i : ℕ) :
    IsZero (tor (A := A) M (i + 1) (A ⧸ completionIdeal p I)) := by
  obtain ⟨N, hN⟩ := hb
  exact tor_residue (quotient_generated I) (quotient_annihilator I) (quotient_pow_smul hN) hM
    (mem_smul_top_of_forall hI hN hM hc)
    (tor_cyclic (quotient_generated I) (quotient_annihilator I) (cartier_flat hI)
      (lTensor_subtype_injective hI hN hM hc.toIsHausdorff))
    (quotient_generated _) (quotient_annihilator _) i

include hI hb in
/-- Under the same hypotheses, `M / I M` has bounded `p`-power torsion. -/
private theorem exists_pow_smul_mem (hM : ∀ n, FlatMod (completionIdeal p I ^ n) M)
    (hc : IsAdicComplete (completionIdeal p I) M) :
    ∃ N : ℕ, ∀ (x : M) (k : ℕ), (p : A) ^ k • x ∈ (I • ⊤ : Submodule A M) →
      (p : A) ^ N • x ∈ (I • ⊤ : Submodule A M) := by
  obtain ⟨N, hN⟩ := hb
  exact ⟨N, pow_smul_mem (quotient_generated I) (quotient_annihilator I) (quotient_pow_smul hN) hM
    (mem_smul_top_of_forall hI hN hM hc)⟩

end Complete

section CartierMap

variable {A : Type} [CommRing A] {p : ℕ} {I : Ideal A} {E : Type} [CommRing E] [Algebra A E]

/-- The extension of a Cartier ideal to an algebra without nonzero elements killed by it is
Cartier. -/
private theorem isCartierIdeal_map (hI : IsCartierIdeal I)
    (h : ∀ x : E, (∀ i ∈ I, i • x = 0) → x = 0) : IsCartierIdeal (I.map (algebraMap A E)) := by
  intro y
  obtain ⟨f, hf, a, -, ha⟩ := hI (y.comap (algebraMap A E))
  let g : E := algebraMap A E f
  let ρ : Localization.Away f →+* Localization.Away g := Localization.awayMap (algebraMap A E) f
  have hρ (x : A) : ρ (algebraMap A _ x) = algebraMap E _ (algebraMap A E x) :=
    IsLocalization.map_eq _ _
  have hspan : (I.map (algebraMap A E)).map (algebraMap E (Localization.Away g)) =
      Ideal.span {ρ a} := by
    have h1 : (algebraMap E (Localization.Away g)).comp (algebraMap A E) =
        ρ.comp (algebraMap A (Localization.Away f)) := RingHom.ext fun x => (hρ x).symm
    rw [Ideal.map_map, h1, ← Ideal.map_map, ha, Ideal.map_span, Set.image_singleton]
  refine ⟨g, hf, ρ a, ?_, hspan⟩
  have key (z : Localization.Away g) (hz : ρ a * z = 0) : z = 0 := by
    obtain ⟨⟨e, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers g) z
    have h1 : ∀ i ∈ I, ∃ l : ℕ, (f ^ l * i) • e = 0 := by
      intro i hi
      have h2 : algebraMap E (Localization.Away g) (algebraMap A E i) ∈ Ideal.span {ρ a} := by
        rw [← hspan]
        exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hi)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h2
      have h3 : algebraMap E (Localization.Away g) (algebraMap A E i * e) = 0 := by
        dsimp only at hs
        rw [map_mul, ← hs, ← hc]
        linear_combination c * algebraMap E (Localization.Away g) s * hz
      obtain ⟨⟨_, ⟨l, rfl⟩⟩, hl⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).1 h3
      refine ⟨l, ?_⟩
      rw [Algebra.smul_def, map_mul, map_pow, mul_assoc]
      exact hl
    obtain ⟨l, hl⟩ := exists_uniform_pow hI f e h1
    have h2 : f ^ l • e = 0 := h _ fun i hi => by rw [smul_smul, mul_comm, hl i hi]
    have h3 : algebraMap E (Localization.Away g) e = 0 := by
      rw [IsLocalization.map_eq_zero_iff (Submonoid.powers g)]
      refine ⟨⟨g ^ l, l, rfl⟩, ?_⟩
      rw [Algebra.smul_def, map_pow] at h2
      exact h2
    dsimp only at hs
    rw [h3] at hs
    exact (IsLocalization.map_units (Localization.Away g) s).mul_left_eq_zero.1 hs
  have hreg : IsLeftRegular (ρ a) := isLeftRegular_of_non_zero_divisor _ key
  exact ⟨hreg, hreg.right_of_commute fun _ => mul_comm _ _⟩

end CartierMap

/-! ### Weak covers -/

/-- An algebra `B` which is flat modulo every power of `K` and in whose base change every module
killed by `K` embeds. -/
private structure WeakCover {A : Type} [CommRing A] (K : Ideal A) (B : Type) [CommRing B]
    [Algebra A B] : Prop where
  flat : ∀ n : ℕ, FlatMod (K ^ n) B
  faithful : ∀ ⦃N : Type⦄ [AddCommGroup N] [Module A N], (∀ a ∈ K, ∀ x : N, a • x = 0) →
    Function.Injective (fun x : N => (1 : B) ⊗ₜ[A] x)

section Transitivity

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra B C]
  [Algebra A C] [IsScalarTower A B C]

/-- The base change of a module killed by `J` is killed by the extension of `J`. -/
private theorem smul_baseChange_eq_zero {J : Ideal A} {N : Type} [AddCommGroup N] [Module A N]
    (hN : ∀ a ∈ J, ∀ x : N, a • x = 0) :
    ∀ b ∈ J.map (algebraMap A B), ∀ x : B ⊗[A] N, b • x = 0 := by
  intro b hb x
  refine Submodule.span_induction (p := fun b _ => b • x = 0) ?_ (zero_smul _ _)
    (fun b c _ _ hb hc => by rw [add_smul, hb, hc, add_zero])
    (fun b c _ hc => by rw [smul_eq_mul, mul_smul, hc, smul_zero]) hb
  rintro _ ⟨a, ha, rfl⟩
  rw [algebraMap_smul]
  induction x using TensorProduct.inductionOn with
  | tmul b n => rw [← tmul_smul, hN a ha, tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

/-- Flatness modulo an ideal is transitive. -/
private theorem FlatMod.trans {J : Ideal A} (hB : FlatMod J B)
    (hC : FlatMod (J.map (algebraMap A B)) C) : FlatMod J C := by
  intro N' N _ _ _ _ u hu hN
  have h1 : Function.Injective (u.baseChange B) := hB u hu hN
  have h2 := hC (u.baseChange B) h1 (smul_baseChange_eq_zero hN)
  let e (N : Type) [AddCommGroup N] [Module A N] : C ⊗[B] (B ⊗[A] N) ≃ₗ[B] C ⊗[A] N :=
    AlgebraTensorModule.cancelBaseChange A B B C N
  have h3 (z : C ⊗[B] (B ⊗[A] N')) :
      u.lTensor C (e N' z) = e N ((u.baseChange B).lTensor C z) := by
    induction z using TensorProduct.inductionOn with
    | tmul c y =>
      induction y using TensorProduct.inductionOn with
      | tmul b n =>
        simp only [e, LinearMap.lTensor_tmul, LinearMap.baseChange_tmul,
          AlgebraTensorModule.cancelBaseChange_tmul]
      | add y y' hy hy' => simp only [tmul_add, map_add, hy, hy']
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨z, rfl⟩ := (e N').surjective z
  rw [h3, map_eq_zero_iff _ (e N).injective] at hz
  rw [h2 (hz.trans (map_zero _).symm), map_zero]

/-- Weak covers are transitive. -/
private theorem WeakCover.trans {K : Ideal A} (hB : WeakCover K B)
    (hC : WeakCover (K.map (algebraMap A B)) C) : WeakCover K C where
  flat n := (hB.flat n).trans (by rw [Ideal.map_pow]; exact hC.flat n)
  faithful N _ _ hN := by
    have h1 := hB.faithful hN
    have h2 := hC.faithful (N := B ⊗[A] N) (smul_baseChange_eq_zero hN)
    let e : C ⊗[B] (B ⊗[A] N) ≃ₗ[B] C ⊗[A] N := AlgebraTensorModule.cancelBaseChange A B B C N
    have h3 : (fun x : N => (1 : C) ⊗ₜ[A] x) =
        e ∘ (fun y : B ⊗[A] N => (1 : C) ⊗ₜ[B] y) ∘ fun x : N => (1 : B) ⊗ₜ[A] x := by
      funext x
      simp only [e, Function.comp_apply, AlgebraTensorModule.cancelBaseChange_tmul, one_smul]
    rw [h3]
    exact e.injective.comp (h2.comp h1)

end Transitivity

section BaseChange

variable {R A S : Type} [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra R S]

/-- The identification `(A ⊗ S) ⊗ N = S ⊗ N` for an `A`-module `N`. -/
private def baseChangeEquiv (N : Type) [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] : (A ⊗[R] S) ⊗[A] N ≃+ S ⊗[R] N :=
  (TensorProduct.comm A (A ⊗[R] S) N).toAddEquiv.trans
    ((AlgebraTensorModule.cancelBaseChange R A A N S).toAddEquiv.trans
      (TensorProduct.comm R N S).toAddEquiv)

private theorem baseChangeEquiv_tmul (N : Type) [AddCommGroup N] [Module A N] [Module R N]
    [IsScalarTower R A N] (a : A) (s : S) (x : N) :
    baseChangeEquiv N ((a ⊗ₜ[R] s) ⊗ₜ[A] x) = s ⊗ₜ[R] (a • x) := rfl

/-- Weak covers are stable under base change, for any ideal containing the extension of `K`. -/
private theorem WeakCover.baseChange {K : Ideal R} {L : Ideal A} (h : WeakCover K S)
    (hKL : K.map (algebraMap R A) ≤ L) : WeakCover L (A ⊗[R] S) where
  flat n := by
    intro N' N _ _ _ _ u hu hN
    let _ : Module R N := Module.compHom N (algebraMap R A)
    let _ : Module R N' := Module.compHom N' (algebraMap R A)
    have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower R A N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have h1 := h.flat n (u.restrictScalars R) hu fun r hr x => hN _ (by
      have h2 := Ideal.mem_map_of_mem (algebraMap R A) hr
      rw [Ideal.map_pow] at h2
      exact Ideal.pow_right_mono hKL n h2) x
    have h2 (z : (A ⊗[R] S) ⊗[A] N') : baseChangeEquiv N (u.lTensor _ z) =
        (u.restrictScalars R).lTensor S (baseChangeEquiv N' z) := by
      induction z using TensorProduct.inductionOn with
      | tmul y x =>
        induction y using TensorProduct.inductionOn with
        | tmul a s =>
          rw [LinearMap.lTensor_tmul, baseChangeEquiv_tmul, baseChangeEquiv_tmul,
            LinearMap.lTensor_tmul, ← map_smul]
          rfl
        | add y y' hy hy' => simp only [add_tmul, map_add, hy, hy']
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply (baseChangeEquiv N').injective
    apply h1
    rw [← h2, hz, map_zero, map_zero, map_zero]
  faithful N _ _ hN := by
    let _ : Module R N := Module.compHom N (algebraMap R A)
    have : IsScalarTower R A N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have h1 := h.faithful (N := N) fun r hr x => hN _ (hKL (Ideal.mem_map_of_mem _ hr)) x
    intro x y hxy
    have h2 := congrArg (baseChangeEquiv N) hxy
    change baseChangeEquiv N ((1 ⊗ₜ 1) ⊗ₜ x) = baseChangeEquiv N ((1 ⊗ₜ 1) ⊗ₜ y) at h2
    rw [baseChangeEquiv_tmul, baseChangeEquiv_tmul, one_smul, one_smul] at h2
    exact h1 h2

end BaseChange

/-- A ring is a weak cover of itself. -/
private theorem WeakCover.self {A : Type} [CommRing A] (K : Ideal A) : WeakCover K A where
  flat n N' N _ _ _ _ u hu _ := by
    have h : Module.Flat A A := inferInstance
    exact Module.Flat.lTensor_preserves_injective_linearMap u hu
  faithful N _ _ _ x y hxy := by
    have h := congrArg (TensorProduct.lid A N) hxy
    simpa using h

section Completion

variable {A C E : Type} [CommRing A] [CommRing C] [CommRing E] [Algebra A C] [Algebra A E]
  [Algebra C E] [IsScalarTower A C E] {K : Ideal A}

/-- A completion of a weak cover is a weak cover. -/
private theorem WeakCover.of_completion (h : WeakCover K C)
    (hdense : ∀ (n : ℕ) (x : E), ∃ c : C,
      x - algebraMap C E c ∈ (K ^ n • ⊤ : Submodule A E))
    (hinj : ∀ (n : ℕ) (c : C), algebraMap C E c ∈ (K ^ n • ⊤ : Submodule A E) →
      c ∈ (K ^ n • ⊤ : Submodule A C)) : WeakCover K E := by
  let ι : C →ₗ[A] E := (IsScalarTower.toAlgHom A C E).toLinearMap
  have hbij (n : ℕ) (N : Type) [AddCommGroup N] [Module A N]
      (hN : ∀ a ∈ K ^ n, ∀ x : N, a • x = 0) : Function.Bijective (ι.rTensor N) := by
    constructor
    · let v : C ⧸ (K ^ n • ⊤ : Submodule A C) →ₗ[A] E ⧸ (K ^ n • ⊤ : Submodule A E) :=
        Submodule.mapQ _ _ ι (Submodule.smul_top_le_comap_smul_top (K ^ n) ι)
      have hv : Function.Bijective v := by
        constructor
        · rw [injective_iff_map_eq_zero]
          intro q hq
          obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          exact (Submodule.Quotient.mk_eq_zero _).2
            (hinj n c ((Submodule.Quotient.mk_eq_zero (K ^ n • ⊤ : Submodule A E)).1 hq))
        · intro q
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
          obtain ⟨c, hc⟩ := hdense n x
          refine ⟨Submodule.Quotient.mk c, Eq.symm ?_⟩
          exact (Submodule.Quotient.eq (K ^ n • ⊤ : Submodule A E)).2 hc
      have hv' : Function.Injective (v.rTensor N) :=
        ((LinearEquiv.ofBijective v hv).rTensor N).injective
      rw [injective_iff_map_eq_zero]
      intro z hz
      have h1 : v.rTensor N ((K ^ n • ⊤ : Submodule A C).mkQ.rTensor N z) = 0 := by
        have h2 := congrArg ((K ^ n • ⊤ : Submodule A E).mkQ.rTensor N) hz
        rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at h2
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        exact h2
      obtain ⟨w, rfl⟩ := (rTensor_exact N (LinearMap.exact_subtype_mkQ _)
        (Submodule.mkQ_surjective _) z).1 (hv' (h1.trans (map_zero _).symm))
      clear hz h1
      induction w using TensorProduct.inductionOn with
      | tmul y n' => exact tmul_eq_zero_of_mem hN y.2 n'
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
    · intro z
      induction z using TensorProduct.inductionOn with
      | tmul x n' =>
        obtain ⟨c, hc⟩ := hdense n x
        refine ⟨c ⊗ₜ n', ?_⟩
        have h1 : x ⊗ₜ[A] n' = ι c ⊗ₜ[A] n' := by
          rw [← sub_eq_zero, ← sub_tmul]
          exact tmul_eq_zero_of_mem hN hc n'
        rw [h1]
        rfl
      | add x y hx hy =>
        obtain ⟨x, rfl⟩ := hx
        obtain ⟨y, rfl⟩ := hy
        exact ⟨x + y, map_add _ _ _⟩
  refine ⟨fun n N' N _ _ _ _ u hu hN => ?_, fun N _ _ hN => ?_⟩
  · have hN' (a : A) (ha : a ∈ K ^ n) (x : N') : a • x = 0 :=
      hu (by rw [map_smul, hN a ha, map_zero])
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := (hbij n N' hN').2 z
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
      LinearMap.comp_apply] at hz
    have h1 := (hbij n N hN).1 (hz.trans (map_zero _).symm)
    rw [h.flat n u hu hN (h1.trans (map_zero _).symm), map_zero]
  · have h1 := (hbij 1 N (by simpa using hN)).1.comp (h.faithful hN)
    have h2 : (fun x : N => (1 : E) ⊗ₜ[A] x) = (ι.rTensor N) ∘ fun x : N => (1 : C) ⊗ₜ[A] x := by
      funext x
      change (1 : E) ⊗ₜ[A] x = algebraMap C E 1 ⊗ₜ[A] x
      rw [map_one]
    rw [h2]
    exact h1

end Completion

/-! ### Tensor products of `δ`-rings -/

section WittTwo

/-- Witt vectors of length two over `B` for the prime `p`. -/
@[ext]
private structure WittTwo (p : ℕ) (B : Type) where
  /-- The first component. -/
  fst : B
  /-- The second component. -/
  snd : B

variable {p : ℕ} {B : Type} [CommRing B]

/-- The additive correction term is homogeneous of degree `p`. -/
private theorem addCorrection_mul_left (a x y : B) :
    DeltaRing.addCorrection p (a * x) (a * y) = a ^ p * DeltaRing.addCorrection p x y := by
  rw [DeltaRing.addCorrection_def, DeltaRing.addCorrection_def, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : a ^ p = a ^ i * a ^ (p - i) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ioo.1 hi).2.le]
  rw [h]
  ring

private instance instAddWittTwo : Add (WittTwo p B) :=
  ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd + DeltaRing.addCorrection p x.fst y.fst⟩⟩

private instance instMulWittTwo : Mul (WittTwo p B) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst ^ p * y.snd + y.fst ^ p * x.snd + p * x.snd * y.snd⟩⟩

private instance instZeroWittTwo : Zero (WittTwo p B) := ⟨⟨0, 0⟩⟩

private instance instOneWittTwo : One (WittTwo p B) := ⟨⟨1, 0⟩⟩

private instance instNegWittTwo : Neg (WittTwo p B) :=
  ⟨fun x => ⟨-x.fst, -x.snd - DeltaRing.addCorrection p x.fst (-x.fst)⟩⟩

private theorem WittTwo.mul_comm_aux (x y : WittTwo p B) : x * y = y * x := by
  apply WittTwo.ext
  · exact mul_comm _ _
  · change x.fst ^ p * y.snd + y.fst ^ p * x.snd + p * x.snd * y.snd =
      y.fst ^ p * x.snd + x.fst ^ p * y.snd + p * y.snd * x.snd
    ring

private theorem WittTwo.add_comm_aux (x y : WittTwo p B) : x + y = y + x := by
  apply WittTwo.ext
  · exact add_comm _ _
  · change x.snd + y.snd + DeltaRing.addCorrection p x.fst y.fst =
      y.snd + x.snd + DeltaRing.addCorrection p y.fst x.fst
    rw [DeltaRing.addCorrection_comm, add_comm x.snd]

private theorem WittTwo.zero_add_aux (x : WittTwo p B) : 0 + x = x := by
  apply WittTwo.ext
  · exact zero_add _
  · change 0 + x.snd + DeltaRing.addCorrection p 0 x.fst = x.snd
    rw [DeltaRing.addCorrection_zero_left, add_zero, zero_add]

private theorem WittTwo.one_mul_aux (x : WittTwo p B) : 1 * x = x := by
  apply WittTwo.ext
  · exact one_mul _
  · change 1 ^ p * x.snd + x.fst ^ p * 0 + p * 0 * x.snd = x.snd
    ring

variable [hp : Fact p.Prime]

/-- The cocycle identity of the additive correction term. -/
private theorem addCorrection_assoc (x y z : B) :
    DeltaRing.addCorrection p x y + DeltaRing.addCorrection p (x + y) z =
      DeltaRing.addCorrection p y z + DeltaRing.addCorrection p x (y + z) := by
  let X (i : Fin 3) : MvPolynomial (Fin 3) ℤ := MvPolynomial.X i
  have h : DeltaRing.addCorrection p (X 0) (X 1) + DeltaRing.addCorrection p (X 0 + X 1) (X 2) =
      DeltaRing.addCorrection p (X 1) (X 2) + DeltaRing.addCorrection p (X 0) (X 1 + X 2) := by
    have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    apply mul_left_cancel₀ hp0
    rw [mul_add, mul_add]
    simp only [DeltaRing.natCast_mul_addCorrection]
    ring
  have h1 := congrArg (MvPolynomial.aeval ![x, y, z]) h
  simpa [X] using h1

private theorem WittTwo.mul_add_aux (x y z : WittTwo p B) : x * (y + z) = x * y + x * z := by
  apply WittTwo.ext
  · exact mul_add _ _ _
  · change x.fst ^ p * (y.snd + z.snd + DeltaRing.addCorrection p y.fst z.fst) +
        (y.fst + z.fst) ^ p * x.snd +
        p * x.snd * (y.snd + z.snd + DeltaRing.addCorrection p y.fst z.fst) =
      (x.fst ^ p * y.snd + y.fst ^ p * x.snd + p * x.snd * y.snd) +
        (x.fst ^ p * z.snd + z.fst ^ p * x.snd + p * x.snd * z.snd) +
        DeltaRing.addCorrection p (x.fst * y.fst) (x.fst * z.fst)
    rw [addCorrection_mul_left]
    linear_combination x.snd * DeltaRing.natCast_mul_addCorrection (p := p) y.fst z.fst

private theorem WittTwo.zero_mul_aux (x : WittTwo p B) : 0 * x = 0 := by
  apply WittTwo.ext
  · exact zero_mul _
  · change 0 ^ p * x.snd + x.fst ^ p * 0 + p * 0 * x.snd = 0
    rw [zero_pow hp.out.ne_zero]
    ring

private instance instCommRingWittTwo : CommRing (WittTwo p B) where
  add_assoc x y z := by
    apply WittTwo.ext
    · exact add_assoc _ _ _
    · change x.snd + y.snd + DeltaRing.addCorrection p x.fst y.fst + z.snd +
          DeltaRing.addCorrection p (x.fst + y.fst) z.fst =
        x.snd + (y.snd + z.snd + DeltaRing.addCorrection p y.fst z.fst) +
          DeltaRing.addCorrection p x.fst (y.fst + z.fst)
      linear_combination addCorrection_assoc (p := p) x.fst y.fst z.fst
  zero_add := WittTwo.zero_add_aux
  add_zero x := by rw [WittTwo.add_comm_aux, WittTwo.zero_add_aux]
  add_comm := WittTwo.add_comm_aux
  left_distrib := WittTwo.mul_add_aux
  right_distrib x y z := by
    rw [WittTwo.mul_comm_aux, WittTwo.mul_add_aux, WittTwo.mul_comm_aux z x,
      WittTwo.mul_comm_aux z y]
  zero_mul := WittTwo.zero_mul_aux
  mul_zero x := by rw [WittTwo.mul_comm_aux, WittTwo.zero_mul_aux]
  mul_assoc x y z := by
    apply WittTwo.ext
    · exact mul_assoc _ _ _
    · change (x.fst * y.fst) ^ p * z.snd +
          z.fst ^ p * (x.fst ^ p * y.snd + y.fst ^ p * x.snd + p * x.snd * y.snd) +
          p * (x.fst ^ p * y.snd + y.fst ^ p * x.snd + p * x.snd * y.snd) * z.snd =
        x.fst ^ p * (y.fst ^ p * z.snd + z.fst ^ p * y.snd + p * y.snd * z.snd) +
          (y.fst * z.fst) ^ p * x.snd +
          p * x.snd * (y.fst ^ p * z.snd + z.fst ^ p * y.snd + p * y.snd * z.snd)
      ring
  one_mul := WittTwo.one_mul_aux
  mul_one x := by rw [WittTwo.mul_comm_aux, WittTwo.one_mul_aux]
  neg_add_cancel x := by
    apply WittTwo.ext
    · exact neg_add_cancel _
    · change -x.snd - DeltaRing.addCorrection p x.fst (-x.fst) + x.snd +
        DeltaRing.addCorrection p (-x.fst) x.fst = 0
      rw [DeltaRing.addCorrection_comm (-x.fst)]
      ring
  mul_comm := WittTwo.mul_comm_aux
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The ring map `a ↦ (g a, g (δ a))` given by a ring map `g` out of a `δ`-ring. -/
private def WittTwo.ofDelta {A : Type} [CommRing A] [DeltaRing p A] (g : A →+* B) :
    A →+* WittTwo p B where
  toFun a := ⟨g a, g (DeltaRing.delta p a)⟩
  map_one' := WittTwo.ext (map_one g) (by rw [DeltaRing.delta_one, map_zero]; rfl)
  map_zero' := WittTwo.ext (map_zero g) (by rw [DeltaRing.delta_zero, map_zero]; rfl)
  map_add' a b := WittTwo.ext (map_add g a b) (by
    simp only [DeltaRing.delta_add, map_add, DeltaRing.map_addCorrection]
    rfl)
  map_mul' a b := WittTwo.ext (map_mul g a b) (by
    rw [DeltaRing.delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast]
    rfl)

/-- A section of the first component of Witt vectors of length two is a `δ`-structure. -/
private abbrev deltaOfWittTwo (σ : B →+* WittTwo p B) (hσ : ∀ x, (σ x).fst = x) :
    DeltaRing p B where
  delta x := (σ x).snd
  delta_zero := by rw [map_zero]; rfl
  delta_one := by rw [map_one]; rfl
  delta_add x y := by
    rw [map_add]
    change (σ x).snd + (σ y).snd + DeltaRing.addCorrection p (σ x).fst (σ y).fst = _
    rw [hσ, hσ]
  delta_mul x y := by
    rw [map_mul]
    change (σ x).fst ^ p * (σ y).snd + (σ y).fst ^ p * (σ x).snd + p * (σ x).snd * (σ y).snd = _
    rw [hσ, hσ]

/-- The tensor product of two `δ`-rings over a `δ`-ring is a `δ`-ring. -/
private theorem exists_delta_tensor {R A S : Type} [CommRing R] [CommRing A] [CommRing S]
    [DeltaRing p R] [DeltaRing p A] [DeltaRing p S] [Algebra R A] [Algebra R S]
    (hA : ∀ r : R, algebraMap R A (DeltaRing.delta p r) = DeltaRing.delta p (algebraMap R A r))
    (hS : ∀ r : R, algebraMap R S (DeltaRing.delta p r) = DeltaRing.delta p (algebraMap R S r)) :
    ∃ _ : DeltaRing p (A ⊗[R] S),
      (∀ a : A, DeltaRing.delta p a ⊗ₜ[R] (1 : S) = DeltaRing.delta p (a ⊗ₜ[R] (1 : S))) ∧
      ∀ s : S, (1 : A) ⊗ₜ[R] DeltaRing.delta p s = DeltaRing.delta p ((1 : A) ⊗ₜ[R] s) := by
  let wA : A →+* WittTwo p (A ⊗[R] S) :=
    WittTwo.ofDelta (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] S)
  let wS : S →+* WittTwo p (A ⊗[R] S) :=
    WittTwo.ofDelta (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S).toRingHom
  have hR (r : R) : wA (algebraMap R A r) = wS (algebraMap R S r) := by
    have h (r : R) : (algebraMap R A r) ⊗ₜ[R] (1 : S) = (1 : A) ⊗ₜ[R] (algebraMap R S r) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]
    apply WittTwo.ext
    · exact h r
    · change (DeltaRing.delta p (algebraMap R A r)) ⊗ₜ[R] (1 : S) =
        (1 : A) ⊗ₜ[R] DeltaRing.delta p (algebraMap R S r)
      rw [← hA, ← hS, h]
  let _ : Algebra R (WittTwo p (A ⊗[R] S)) := (wA.comp (algebraMap R A)).toAlgebra
  let wA' : A →ₐ[R] WittTwo p (A ⊗[R] S) := { wA with commutes' := fun _ => rfl }
  let wS' : S →ₐ[R] WittTwo p (A ⊗[R] S) := { wS with commutes' := fun r => (hR r).symm }
  let σ : A ⊗[R] S →ₐ[R] WittTwo p (A ⊗[R] S) :=
    Algebra.TensorProduct.lift wA' wS' fun _ _ => Commute.all _ _
  have hσt (a : A) (s : S) : σ (a ⊗ₜ s) = wA a * wS s := Algebra.TensorProduct.lift_tmul _ _ _ _ _
  have hσ (x : A ⊗[R] S) : (σ x).fst = x := by
    induction x using TensorProduct.inductionOn with
    | tmul a s =>
      rw [hσt]
      change (a ⊗ₜ[R] (1 : S)) * ((1 : A) ⊗ₜ[R] s) = a ⊗ₜ[R] s
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy =>
      rw [map_add]
      change (σ x).fst + (σ y).fst = x + y
      rw [hx, hy]
  refine ⟨deltaOfWittTwo σ.toRingHom hσ, fun a => ?_, fun s => ?_⟩
  · change _ = (σ (a ⊗ₜ 1)).snd
    rw [hσt, map_one, mul_one]
    rfl
  · change _ = (σ (1 ⊗ₜ s)).snd
    rw [hσt, map_one, one_mul]
    rfl

end WittTwo

/-! ### Completions of `δ`-rings -/

section CompletionDelta

variable {p : ℕ}

/-- The additive correction term of `x` and `y` lies in every ideal which contains `x`. -/
private theorem addCorrection_mem {B : Type} [CommRing B] (J : Ideal B) {x : B} (hx : x ∈ J)
    (y : B) : DeltaRing.addCorrection p x y ∈ J := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, DeltaRing.map_addCorrection,
    Ideal.Quotient.eq_zero_iff_mem.2 hx, DeltaRing.addCorrection_zero_left]

variable [hp : Fact p.Prime] {C : Type} [CommRing C] [DeltaRing p C] {K : Ideal C}

/-- For an ideal `K` containing `p`, `δ` maps `K ^ (n + 1)` to `K ^ n`. -/
private theorem delta_mem_pow (hK : (p : C) ∈ K) (n : ℕ) {x : C} (hx : x ∈ K ^ (n + 1)) :
    DeltaRing.delta p x ∈ K ^ n := by
  have hself {J : Ideal C} {a : C} (ha : a ∈ J) : a ^ p ∈ J :=
    J.pow_mem_of_mem ha p hp.out.pos
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    refine (Submodule.mul_induction_on (C := fun x => x ∈ K ^ (n + 1) ∧
      DeltaRing.delta p x ∈ K ^ (n + 1)) hx (fun a ha b hb => ⟨Ideal.mul_mem_right _ _ ha, ?_⟩)
      fun x y hx hy => ⟨add_mem hx.1 hy.1, ?_⟩).2
    · rw [DeltaRing.delta_mul]
      refine add_mem (add_mem (Ideal.mul_mem_right _ _ (hself ha)) ?_)
        (Ideal.mul_mem_right _ _ ?_)
      · rw [pow_succ']
        exact Ideal.mul_mem_mul (hself hb) (ih ha)
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hK (ih ha)
    · rw [DeltaRing.delta_add]
      exact add_mem (add_mem hx.2 hy.2) (addCorrection_mem _ hx.1 _)

/-- For an ideal `K` containing `p`, `δ` maps elements which are congruent modulo `K ^ (n + 1)`
to elements which are congruent modulo `K ^ n`. -/
private theorem delta_sub_mem (hK : (p : C) ∈ K) (n : ℕ) {x y : C} (h : x - y ∈ K ^ (n + 1)) :
    DeltaRing.delta p x - DeltaRing.delta p y ∈ K ^ n := by
  have h1 : DeltaRing.delta p x - DeltaRing.delta p y =
      DeltaRing.delta p (x - y) + DeltaRing.addCorrection p (x - y) y := by
    have h2 := DeltaRing.delta_add (p := p) (x - y) y
    rw [sub_add_cancel] at h2
    rw [h2]
    ring
  rw [h1]
  exact add_mem (delta_mem_pow hK n h)
    (Ideal.pow_le_pow_right (Nat.le_succ n) (addCorrection_mem _ h _))

/-- The `δ`-structure of a ring extends to its completion at an ideal containing `p`. -/
private theorem exists_delta_completion {E : Type} [CommRing E] (ι : C →+* E)
    (hK : (p : C) ∈ K) (hc : IsAdicComplete (K.map ι) E)
    (hdense : ∀ (n : ℕ) (x : E), ∃ c, x - ι c ∈ K.map ι ^ n)
    (hinj : ∀ (n : ℕ) (c : C), ι c ∈ K.map ι ^ n → c ∈ K ^ n) :
    ∃ _ : DeltaRing p E, ∀ c, ι (DeltaRing.delta p c) = DeltaRing.delta p (ι c) := by
  have hmem (n : ℕ) (x : E) : x ∈ (K.map ι ^ n • ⊤ : Submodule E E) ↔ x ∈ K.map ι ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  have hmap (n : ℕ) {c : C} (h : c ∈ K ^ n) : ι c ∈ K.map ι ^ n := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem ι h
  have heq {x y : E} (h : ∀ n, x - y ∈ K.map ι ^ n) : x = y := by
    rw [← sub_eq_zero]
    exact hc.haus _ fun n => by rw [SModEq.zero, hmem]; exact h n
  have hex (x : E) : ∃ d : E, ∀ (n : ℕ) (c : C), x - ι c ∈ K.map ι ^ (n + 1) →
      d - ι (DeltaRing.delta p c) ∈ K.map ι ^ n := by
    choose c hcx using fun n => hdense (n + 1) x
    have hcong (n : ℕ) (a b : C) (ha : x - ι a ∈ K.map ι ^ (n + 1))
        (hb : x - ι b ∈ K.map ι ^ (n + 1)) :
        ι (DeltaRing.delta p a) - ι (DeltaRing.delta p b) ∈ K.map ι ^ n := by
      rw [← map_sub]
      refine hmap n (delta_sub_mem hK n (hinj _ _ ?_))
      have h1 : ι (a - b) = (x - ι b) - (x - ι a) := by rw [map_sub]; ring
      rw [h1]
      exact sub_mem hb ha
    obtain ⟨d, hd⟩ := hc.prec' (fun n => ι (DeltaRing.delta p (c n))) fun {m n} hmn => by
      rw [SModEq.sub_mem, hmem]
      exact hcong m _ _ (hcx m) (Ideal.pow_le_pow_right (by omega) (hcx n))
    refine ⟨d, fun n a ha => ?_⟩
    have h1 := hd n
    rw [SModEq.sub_mem, hmem] at h1
    have h2 : d - ι (DeltaRing.delta p a) =
        (ι (DeltaRing.delta p (c n)) - ι (DeltaRing.delta p a)) -
          (ι (DeltaRing.delta p (c n)) - d) := by ring
    rw [h2]
    exact sub_mem (hcong n _ _ (hcx n) ha) h1
  choose δ hδ using hex
  have hδι (c : C) : δ (ι c) = ι (DeltaRing.delta p c) :=
    heq fun n => hδ _ n c (by rw [sub_self]; exact zero_mem _)
  have hq (n : ℕ) {x : E} {c : C} (h : x - ι c ∈ K.map ι ^ (n + 1)) :
      Ideal.Quotient.mk (K.map ι ^ n) x = Ideal.Quotient.mk _ (ι c) ∧
        Ideal.Quotient.mk (K.map ι ^ n) (δ x) = Ideal.Quotient.mk _ (ι (DeltaRing.delta p c)) :=
    ⟨Ideal.Quotient.eq.2 (Ideal.pow_le_pow_right (Nat.le_succ n) h),
      Ideal.Quotient.eq.2 (hδ x n c h)⟩
  refine ⟨{ delta := δ
            delta_zero := by rw [← map_zero ι, hδι, DeltaRing.delta_zero]
            delta_one := by rw [← map_one ι, hδι, DeltaRing.delta_one, map_zero]
            delta_add := fun x y => heq fun n => ?_
            delta_mul := fun x y => heq fun n => ?_ }, fun c => (hδι c).symm⟩
  · obtain ⟨a, ha⟩ := hdense (n + 1) x
    obtain ⟨b, hb⟩ := hdense (n + 1) y
    have hab : (x + y) - ι (a + b) ∈ K.map ι ^ (n + 1) := by
      rw [map_add, add_sub_add_comm]
      exact add_mem ha hb
    rw [← Ideal.Quotient.eq, map_add, map_add, DeltaRing.map_addCorrection, (hq n ha).1,
      (hq n ha).2, (hq n hb).1, (hq n hb).2, (hq n hab).2, DeltaRing.delta_add]
    simp only [map_add, DeltaRing.map_addCorrection]
  · obtain ⟨a, ha⟩ := hdense (n + 1) x
    obtain ⟨b, hb⟩ := hdense (n + 1) y
    have hab : (x * y) - ι (a * b) ∈ K.map ι ^ (n + 1) := by
      have h1 : x * y - ι (a * b) = x * (y - ι b) + ι b * (x - ι a) := by rw [map_mul]; ring
      rw [h1]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ ha)
    rw [← Ideal.Quotient.eq, (hq n hab).2, DeltaRing.delta_mul]
    simp only [map_add, map_mul, map_pow, map_natCast, (hq n ha).1, (hq n ha).2, (hq n hb).1,
      (hq n hb).2]

end CompletionDelta

/-! ### Countable compositions of weak covers -/

section Colimit

variable {A : Type} [CommRing A]

/-- Injectivity after tensoring with `M` only depends on `M` up to isomorphism. -/
private theorem lTensor_equiv_injective {M M' N' N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup M'] [Module A M'] [AddCommGroup N'] [Module A N'] [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] M') (u : N' →ₗ[A] N) (h : Function.Injective (u.lTensor M)) :
    Function.Injective (u.lTensor M') := by
  have h1 : (e.toLinearMap.rTensor N) ∘ₗ (u.lTensor M) =
      (u.lTensor M') ∘ₗ (e.toLinearMap.rTensor N') := by
    rw [LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
  have h2 : Function.Bijective (e.toLinearMap.rTensor N') := (e.rTensor N').bijective
  have h3 : Function.Injective (e.toLinearMap.rTensor N) := (e.rTensor N).injective
  have h4 : Function.Injective ((u.lTensor M') ∘ (e.toLinearMap.rTensor N')) := by
    rw [← LinearMap.coe_comp, ← h1, LinearMap.coe_comp]
    exact h3.comp h
  exact (Function.Injective.of_comp_iff' _ h2).1 h4

variable (E : ℕ → Type) [∀ n, AddCommGroup (E n)] [∀ n, Module A (E n)]
  (f : ∀ i j, i ≤ j → E i →ₗ[A] E j) [DirectedSystem E fun i j h => f i j h]

omit [DirectedSystem E fun i j h => f i j h] in
/-- Elements of the tensor product of a sequential colimit with `N` come from a finite stage. -/
private theorem tensor_directLimit_exists (N : Type) [AddCommGroup N] [Module A N]
    (z : Module.DirectLimit E f ⊗[A] N) :
    ∃ (i : ℕ) (y : E i ⊗[A] N), z = (Module.DirectLimit.of A ℕ E f i).rTensor N y := by
  obtain ⟨i, y, hy⟩ := Module.DirectLimit.exists_of (TensorProduct.directLimitLeft f N z)
  refine ⟨i, y, (TensorProduct.directLimitLeft f N).injective ?_⟩
  rw [TensorProduct.directLimitLeft_rTensor_of, hy]

/-- An element of a finite stage which vanishes in the tensor product of a sequential colimit with
`N` vanishes at some later stage. -/
private theorem tensor_directLimit_zero (N : Type) [AddCommGroup N] [Module A N] (i : ℕ)
    (y : E i ⊗[A] N) (hy : (Module.DirectLimit.of A ℕ E f i).rTensor N y = 0) :
    ∃ (j : ℕ) (h : i ≤ j), (f i j h).rTensor N y = 0 := by
  have h1 := congrArg (TensorProduct.directLimitLeft f N) hy
  rw [TensorProduct.directLimitLeft_rTensor_of, map_zero] at h1
  exact Module.DirectLimit.of.zero_exact h1

/-- Flatness modulo an ideal passes to sequential colimits. -/
private theorem FlatMod.directLimit {J : Ideal A} (h : ∀ i, FlatMod J (E i)) :
    FlatMod J (Module.DirectLimit E f) := by
  intro N' N _ _ _ _ u hu hN
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨i, y, rfl⟩ := tensor_directLimit_exists E f N' z
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply] at hz
  obtain ⟨j, hij, hj⟩ := tensor_directLimit_zero E f N i _ hz
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply] at hj
  have h1 : (f i j hij).rTensor N' y = 0 := h j u hu hN (hj.trans (map_zero _).symm)
  have h2 : Module.DirectLimit.of A ℕ E f i = Module.DirectLimit.of A ℕ E f j ∘ₗ f i j hij := by
    ext x
    exact (Module.DirectLimit.of_f).symm
  rw [h2, LinearMap.rTensor_comp, LinearMap.comp_apply, h1, map_zero]

end Colimit

/-- The colimit of a sequence of `δ`-rings which are weak covers is a `δ`-ring and a weak
cover. -/
private theorem exists_colimit {p : ℕ} {A : Type} [CommRing A] (K : Ideal A) (E : ℕ → Type)
    [∀ n, CommRing (E n)] [∀ n, DeltaRing p (E n)]
    (φ : ∀ n, A →+* E n) (t : ∀ n, E n →+* E (n + 1))
    (ht : ∀ n x, t n (DeltaRing.delta p x) = DeltaRing.delta p (t n x))
    (hφ : ∀ n, (t n).comp (φ n) = φ (n + 1))
    (hw : ∀ n, letI := (φ n).toAlgebra; WeakCover K (E n)) :
    ∃ (C : Type) (_ : CommRing C) (_ : DeltaRing p C) (ι : ∀ n, E n →+* C),
      (∀ n x, ι n (DeltaRing.delta p x) = DeltaRing.delta p (ι n x)) ∧
      (∀ n, (ι (n + 1)).comp (t n) = ι n) ∧
      (letI := ((ι 0).comp (φ 0)).toAlgebra; WeakCover K C) := by
  let F : ℕ ⥤ CommRingCat.{0} :=
    CategoryTheory.Functor.ofSequence (X := fun n => CommRingCat.of (E n))
      fun n => CommRingCat.ofHom (t n)
  let f (i j : ℕ) (h : i ≤ j) : E i →+* E j := (F.map (CategoryTheory.homOfLE h)).hom
  have hfs (n : ℕ) : f n (n + 1) (Nat.le_succ n) = t n :=
    congrArg CommRingCat.Hom.hom (CategoryTheory.Functor.ofSequence_map_homOfLE_succ
      (X := fun n => CommRingCat.of (E n)) (fun n => CommRingCat.ofHom (t n)) n)
  have hf0 (n : ℕ) : f n n le_rfl = RingHom.id _ :=
    congrArg CommRingCat.Hom.hom (F.map_id n)
  have hfc (i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
    (congrArg CommRingCat.Hom.hom
      (F.map_comp (CategoryTheory.homOfLE hij) (CategoryTheory.homOfLE hjk))).symm
  have hsys : DirectedSystem E fun i j h => f i j h :=
    { map_self := fun i x => DFunLike.congr_fun (hf0 i) x
      map_map := fun i j k hij hjk x => DFunLike.congr_fun (hfc k j i hij hjk) x }
  have hfδ (i j : ℕ) (h : i ≤ j) (x : E i) :
      f i j h (DeltaRing.delta p x) = DeltaRing.delta p (f i j h x) := by
    induction j, h using Nat.le_induction with
    | base => rw [hf0]; rfl
    | succ j hij ih =>
      rw [← hfc i j (j + 1) hij (Nat.le_succ j), RingHom.comp_apply, RingHom.comp_apply, ih, hfs,
        ht]
  have hfφ (i j : ℕ) (h : i ≤ j) : (f i j h).comp (φ i) = φ j := by
    induction j, h using Nat.le_induction with
    | base => rw [hf0]; rfl
    | succ j hij ih =>
      rw [← hfc i j (j + 1) hij (Nat.le_succ j), RingHom.comp_assoc, ih, hfs, hφ]
  let C := _root_.DirectLimit E fun i j h => f i j h
  let ι (n : ℕ) : E n →+* C :=
    { toFun := fun x => ⟦⟨n, x⟩⟧
      map_one' := (DirectLimit.one_def n).symm
      map_mul' := fun x y => (DirectLimit.mul_def n x y).symm
      map_zero' := (DirectLimit.zero_def n).symm
      map_add' := fun x y => (DirectLimit.add_def n x y).symm }
  have hιf (i j : ℕ) (h : i ≤ j) (x : E i) : ι j (f i j h x) = ι i x :=
    DirectLimit.mk_apply (f := fun i j h => f i j h) i j x h
  let δ : C → C := DirectLimit.map _ _ (fun n => DeltaRing.delta (A := E n) p) fun i j h x =>
    hfδ i j h x
  have hδ (n : ℕ) (x : E n) : δ (ι n x) = ι n (DeltaRing.delta p x) := rfl
  let D : DeltaRing p C :=
    { delta := δ
      delta_zero := by
        rw [← map_zero (ι 0), hδ, DeltaRing.delta_zero]
      delta_one := by
        rw [← map_one (ι 0), hδ, DeltaRing.delta_one, map_zero]
      delta_add := by
        intro x y
        obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
        change δ (ι n x + ι n y) = δ (ι n x) + δ (ι n y) + DeltaRing.addCorrection p (ι n x) (ι n y)
        rw [← map_add, hδ, hδ, hδ, DeltaRing.delta_add, map_add, map_add,
          DeltaRing.map_addCorrection]
      delta_mul := by
        intro x y
        obtain ⟨n, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
        change δ (ι n x * ι n y) = ι n x ^ p * δ (ι n y) + ι n y ^ p * δ (ι n x) +
          p * δ (ι n x) * δ (ι n y)
        rw [← map_mul, hδ, hδ, hδ, DeltaRing.delta_mul]
        simp only [map_add, map_mul, map_pow, map_natCast] }
  refine ⟨C, inferInstance, D, ι, fun n x => rfl, fun n => ?_, ?_⟩
  · ext x
    change ι (n + 1) (t n x) = ι n x
    rw [← hfs, hιf]
  let _ : Algebra A C := ((ι 0).comp (φ 0)).toAlgebra
  let _ (n : ℕ) : Algebra A (E n) := (φ n).toAlgebra
  have hιφ (n : ℕ) (a : A) : ι n (φ n a) = algebraMap A C a := by
    rw [← hfφ 0 n (Nat.zero_le n), RingHom.comp_apply, hιf]
    rfl
  let fl (i j : ℕ) (h : i ≤ j) : E i →ₗ[A] E j :=
    { toFun := f i j h
      map_add' := map_add _
      map_smul' := fun a x => by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        congr 1
        exact DFunLike.congr_fun (hfφ i j h) a }
  have hfl : DirectedSystem E fun i j h => fl i j h := ⟨hsys.map_self, hsys.map_map⟩
  let ιl (n : ℕ) : E n →ₗ[A] C :=
    { toFun := ι n
      map_add' := map_add _
      map_smul' := fun a x => by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def]
        congr 1
        exact hιφ n a }
  let Ψ : Module.DirectLimit E fl →ₗ[A] C :=
    Module.DirectLimit.lift A ℕ E fl ιl fun i j h x => hιf i j h x
  have hΨ (n : ℕ) (x : E n) : Ψ (Module.DirectLimit.of A ℕ E fl n x) = ι n x :=
    Module.DirectLimit.lift_of _ _ _
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨n, x, rfl⟩ := Module.DirectLimit.exists_of z
    rw [hΨ, ← map_zero (ι n)] at hz
    obtain ⟨j, h1, h2, h3⟩ := Quotient.exact hz
    have h4 : fl n j h1 x = 0 := h3.trans (map_zero (f n j h2))
    rw [← Module.DirectLimit.of_f (hij := h1), h4, map_zero]
  have hsurj : Function.Surjective Ψ := by
    intro z
    obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
    exact ⟨_, hΨ n x⟩
  let e : Module.DirectLimit E fl ≃ₗ[A] C := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  refine ⟨fun n N' N _ _ _ _ u hu hN => ?_, fun N _ _ hN => ?_⟩
  · exact lTensor_equiv_injective e u
      (FlatMod.directLimit E fl (fun i => (hw i).flat n) u hu hN)
  · have key (x : N) (hx : (1 : C) ⊗ₜ[A] x = 0) : x = 0 := by
      have h1 : (Module.DirectLimit.of A ℕ E fl 0).rTensor N ((1 : E 0) ⊗ₜ[A] x) = 0 := by
        apply (e.rTensor N).injective
        rw [map_zero]
        change Ψ (Module.DirectLimit.of A ℕ E fl 0 1) ⊗ₜ[A] x = 0
        rw [hΨ, map_one, hx]
      obtain ⟨j, hj, h2⟩ := tensor_directLimit_zero E fl N 0 _ h1
      apply (hw j).faithful hN
      change (1 : E j) ⊗ₜ[A] x = (1 : E j) ⊗ₜ[A] 0
      rw [tmul_zero, ← h2]
      change (1 : E j) ⊗ₜ[A] x = f 0 j hj 1 ⊗ₜ[A] x
      rw [map_one]
    intro x y hxy
    rw [← sub_eq_zero]
    apply key
    rw [tmul_sub]
    exact sub_eq_zero.2 hxy

/-! ### Prisms from weak covers -/

/-- The ideal `(p) + I` extends to `(p) + I B`. -/
private theorem map_completionIdeal {A B : Type} [CommRing A] [CommRing B] (p : ℕ) (I : Ideal A)
    (f : A →+* B) : (completionIdeal p I).map f = completionIdeal p (I.map f) := by
  rw [completionIdeal, completionIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    map_natCast]

/-- A complete ring in which a weak cover of the prism `W` is dense is a prism and a weak cover
of `W`. -/
private theorem exists_prism_of_completion (p : ℕ) [Fact p.Prime] (W : Prism.{0} p) {C E : Type}
    [CommRing C] [DeltaRing p C] [CommRing E] (φ : W.ring →+* C) (ι : C →+* E)
    (hφ : ∀ a, φ (DeltaRing.delta p a) = DeltaRing.delta p (φ a))
    (hw : letI := φ.toAlgebra; WeakCover (completionIdeal p W.ideal) C)
    (hc : IsAdicComplete (((completionIdeal p W.ideal).map φ).map ι) E)
    (hdense : ∀ (n : ℕ) (x : E), ∃ c, x - ι c ∈ ((completionIdeal p W.ideal).map φ).map ι ^ n)
    (hinj : ∀ (n : ℕ) (c : C), ι c ∈ ((completionIdeal p W.ideal).map φ).map ι ^ n →
      c ∈ (completionIdeal p W.ideal).map φ ^ n) :
    ∃ (T : Prism.{0} p) (c : W ⟶ T) (ι : C →+* T.ring),
      (∀ x, ι (DeltaRing.delta p x) = DeltaRing.delta p (ι x)) ∧ ι.comp φ = c.hom ∧
      (letI := c.hom.toAlgebra; IsAdicComplete (completionIdeal p W.ideal) T.ring) ∧
      (letI := c.hom.toAlgebra; WeakCover (completionIdeal p W.ideal) T.ring) := by
  let K := completionIdeal p W.ideal
  let ψ : W.ring →+* E := ι.comp φ
  let _ : Algebra W.ring C := φ.toAlgebra
  let _ : Algebra C E := ι.toAlgebra
  let _ : Algebra W.ring E := ψ.toAlgebra
  have : IsScalarTower W.ring C E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpK : (p : C) ∈ K.map φ := by
    have h := Ideal.mem_map_of_mem φ (natCast_mem_completionIdeal (p := p) (I := W.ideal))
    rwa [map_natCast] at h
  obtain ⟨D, hD⟩ := exists_delta_completion ι hpK hc hdense hinj
  have hψδ (a : W.ring) : ψ (DeltaRing.delta p a) = DeltaRing.delta p (ψ a) := by
    rw [RingHom.comp_apply, hφ, hD]
    rfl
  have hmemE (J : Ideal W.ring) (x : E) : x ∈ (J • ⊤ : Submodule W.ring E) ↔ x ∈ J.map ψ := by
    rw [Ideal.smul_top_eq_map]
    rfl
  have hmemC (n : ℕ) (c : C) : c ∈ (K ^ n • ⊤ : Submodule W.ring C) ↔ c ∈ K.map φ ^ n := by
    rw [Ideal.smul_top_eq_map, Ideal.map_pow]
    rfl
  have hpow (n : ℕ) : (K ^ n).map ψ = (K.map φ).map ι ^ n := by
    rw [Ideal.map_pow, Ideal.map_map]
  have hwE : WeakCover K E := hw.of_completion (C := C)
    (fun n x => (hdense n x).imp fun c hc => (hmemE _ _).2 (hpow n ▸ hc))
    (fun n c hc => (hmemC n c).2 (hinj n c (hpow n ▸ (hmemE _ _).1 hc)))
  have hcE : IsAdicComplete K E := by
    rw [← IsAdicComplete.map_algebraMap_iff K E (S := E)]
    change IsAdicComplete (K.map ψ) E
    rw [← Ideal.map_map]
    exact hc
  obtain ⟨N, hN⟩ := W.bounded
  obtain ⟨N', hN'⟩ := exists_pow_smul_mem W.cartier W.bounded E hwE.flat hcE
  let T : Prism.{0} p :=
    { ring := CommRingCat.of E
      delta := D
      ideal := W.ideal.map ψ
      cartier := isCartierIdeal_map W.cartier
        (eq_zero_of_forall_smul W.cartier hN hwE.flat hcE.toIsHausdorff)
      complete := by
        refine isCompleteRing_of_isAdicComplete E _ ?_
        rw [← map_completionIdeal, ← Ideal.map_map]
        exact hc
      p_mem := by
        have h1 := Ideal.mem_map_of_mem ψ W.p_mem
        have h2 : ψ.comp (DeltaRing.frobenius p W.ring) = (DeltaRing.frobenius p E).comp ψ := by
          refine RingHom.ext fun a => ?_
          change ψ (DeltaRing.frobenius p W.ring a) = DeltaRing.frobenius p E (ψ a)
          rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_mul, map_pow,
            map_natCast, hψδ]
        have h3 : (W.ideal.map (DeltaRing.frobenius p W.ring)).map ψ =
            (W.ideal.map ψ).map (DeltaRing.frobenius p E) := by
          rw [Ideal.map_map, h2, ← Ideal.map_map]
        rw [map_natCast, Ideal.map_sup, h3] at h1
        exact h1
      bounded := by
        have hp (n : ℕ) (x : E) : (p : E ⧸ W.ideal.map ψ) ^ n * Ideal.Quotient.mk _ x = 0 ↔
            (p : W.ring) ^ n • x ∈ (W.ideal • ⊤ : Submodule W.ring E) := by
          rw [hmemE, ← Ideal.Quotient.eq_zero_iff_mem, Algebra.smul_def, map_mul, map_pow, map_pow,
            map_natCast, map_natCast]
        refine ⟨N', fun x n hx => ?_⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact (hp N' x).2 (hN' x n ((hp n x).1 hx)) }
  exact ⟨T, ⟨ψ, hψδ, le_rfl⟩, ι, hD, rfl, hcE, hwE⟩

/-- The completion of a `δ`-ring over a prism `W` which is a weak cover of `W` is a prism and a weak
cover of `W`. -/
private theorem exists_completion (p : ℕ) [Fact p.Prime] (W : Prism.{0} p) (C : Type)
    [CommRing C] [DeltaRing p C] (φ : W.ring →+* C)
    (hφ : ∀ a, φ (DeltaRing.delta p a) = DeltaRing.delta p (φ a))
    (hw : letI := φ.toAlgebra; WeakCover (completionIdeal p W.ideal) C) :
    ∃ (T : Prism.{0} p) (c : W ⟶ T) (ι : C →+* T.ring),
      (∀ x, ι (DeltaRing.delta p x) = DeltaRing.delta p (ι x)) ∧ ι.comp φ = c.hom ∧
      (letI := c.hom.toAlgebra; IsAdicComplete (completionIdeal p W.ideal) T.ring) ∧
      (letI := c.hom.toAlgebra; WeakCover (completionIdeal p W.ideal) T.ring) := by
  let L : Ideal C := (completionIdeal p W.ideal).map φ
  have hL : L.FG := (completionIdeal_fg W.cartier).map φ
  let ι : C →+* AdicCompletion L C := algebraMap C (AdicCompletion L C)
  have hev (n : ℕ) (x : AdicCompletion L C) :
      x ∈ L.map ι ^ n ↔ AdicCompletion.eval L C n x = 0 := by
    rw [← LinearMap.mem_ker, ← AdicCompletion.pow_smul_top_eq_ker_eval hL, Ideal.smul_top_eq_map,
      Ideal.map_pow]
    rfl
  have hevι (n : ℕ) (c : C) : AdicCompletion.eval L C n (ι c) =
      (L ^ n • ⊤ : Submodule C C).mkQ c := AdicCompletion.eval_of L C n c
  refine exists_prism_of_completion p W φ ι hφ hw
    ((IsAdicComplete.map_algebraMap_iff L (AdicCompletion L C)).2
      (AdicCompletion.isAdicComplete hL)) (fun n x => ?_) fun n c h => ?_
  · obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval L C n x)
    exact ⟨c, (hev n _).2 (by rw [map_sub, hevι, hc, sub_self])⟩
  · have h1 := (hev n _).1 h
    rw [hevι] at h1
    have h2 := (Submodule.Quotient.mk_eq_zero _).1 h1
    rwa [smul_eq_mul, Ideal.mul_top] at h2

/-- Being a weak cover only depends on the structure map. -/
private theorem WeakCover.congr {A B : Type} [CommRing A] [CommRing B] {K : Ideal A}
    (P Q : Algebra A B) (h : ∀ a, @algebraMap A B _ _ P a = @algebraMap A B _ _ Q a)
    (hw : @WeakCover A _ K B _ P) : @WeakCover A _ K B _ Q := by
  obtain rfl : P = Q := Algebra.algebra_ext P Q h
  exact hw

/-- Weak covers are stable under composition of ring maps. -/
private theorem WeakCover.comp_ringHom {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {K : Ideal A} (f : A →+* B) (g : B →+* C) (hf : letI := f.toAlgebra; WeakCover K B)
    (hg : letI := g.toAlgebra; WeakCover (K.map f) C) :
    letI := (g.comp f).toAlgebra; WeakCover K C := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hf.trans hg

/-- A `δ`-ring over `W` which is a weak cover. -/
private structure DeltaCover {p : ℕ} [Fact p.Prime] (W : Prism.{0} p) where
  /-- The underlying type. -/
  carrier : Type
  [ring : CommRing carrier]
  [delta : DeltaRing p carrier]
  /-- The structure map. -/
  hom : W.ring →+* carrier
  hom_delta : ∀ a, hom (DeltaRing.delta p a) = DeltaRing.delta p (hom a)
  weak : letI := hom.toAlgebra; WeakCover (completionIdeal p W.ideal) carrier

attribute [local instance] DeltaCover.ring DeltaCover.delta

/-- The tensor product of a `δ`-ring over `W` which is a weak cover and of a weak cover `V ⟶ U`
along a map `V ⟶ W` is a weak cover of `W`. -/
private theorem DeltaCover.exists_tensor {p : ℕ} [Fact p.Prime] {W V U : Prism.{0} p}
    (E : DeltaCover W) (s : V ⟶ U) (a : V ⟶ W)
    (hs : letI := s.hom.toAlgebra; WeakCover (completionIdeal p V.ideal) U.ring) :
    ∃ (E' : DeltaCover W) (t : E.carrier →+* E'.carrier) (j : U.ring →+* E'.carrier),
      (∀ x, t (DeltaRing.delta p x) = DeltaRing.delta p (t x)) ∧
      (∀ x, j (DeltaRing.delta p x) = DeltaRing.delta p (j x)) ∧
      t.comp E.hom = E'.hom ∧ j.comp s.hom = E'.hom.comp a.hom := by
  let _ : Algebra V.ring E.carrier := (E.hom.comp a.hom).toAlgebra
  let _ : Algebra V.ring U.ring := s.hom.toAlgebra
  obtain ⟨D, hD₁, hD₂⟩ := exists_delta_tensor (p := p) (R := V.ring) (A := E.carrier) (S := U.ring)
    (fun r => by
      change E.hom (a.hom _) = DeltaRing.delta p (E.hom (a.hom r))
      rw [a.delta, E.hom_delta]) s.delta
  let t : E.carrier →+* E.carrier ⊗[V.ring] U.ring := Algebra.TensorProduct.includeLeftRingHom
  let j : U.ring →+* E.carrier ⊗[V.ring] U.ring :=
    (Algebra.TensorProduct.includeRight : U.ring →ₐ[V.ring] E.carrier ⊗[V.ring] U.ring).toRingHom
  have hle : (completionIdeal p V.ideal).map (algebraMap V.ring E.carrier) ≤
      (completionIdeal p W.ideal).map E.hom := by
    have h : algebraMap V.ring E.carrier = E.hom.comp a.hom := rfl
    rw [h, ← Ideal.map_map, map_completionIdeal p V.ideal]
    exact Ideal.map_mono (sup_le_sup le_rfl a.ideal)
  refine ⟨⟨E.carrier ⊗[V.ring] U.ring, t.comp E.hom, fun x => ?_, ?_⟩, t, j, hD₁, hD₂, rfl, ?_⟩
  · rw [RingHom.comp_apply, E.hom_delta]
    exact hD₁ _
  · exact WeakCover.comp_ringHom E.hom t E.weak
      (WeakCover.congr Algebra.TensorProduct.leftAlgebra t.toAlgebra (fun _ => rfl)
        (hs.baseChange hle))
  · ext r
    change (1 : E.carrier) ⊗ₜ[V.ring] (algebraMap V.ring U.ring r) =
      (algebraMap V.ring E.carrier r) ⊗ₜ[V.ring] (1 : U.ring)
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_tmul]

/-- Countably many weak covers `V n ⟶ U n` and maps `V n ⟶ W` have a common weak cover of `W`,
as `δ`-rings. -/
private theorem exists_tower (p : ℕ) [Fact p.Prime] (W : Prism.{0} p) (V U : ℕ → Prism.{0} p)
    (s : ∀ n, V n ⟶ U n) (a : ∀ n, V n ⟶ W)
    (hs : ∀ n, letI := (s n).hom.toAlgebra; WeakCover (completionIdeal p (V n).ideal) (U n).ring) :
    ∃ (C : Type) (_ : CommRing C) (_ : DeltaRing p C) (φ : W.ring →+* C)
      (ι : ∀ n, (U n).ring →+* C),
      (∀ a, φ (DeltaRing.delta p a) = DeltaRing.delta p (φ a)) ∧
      (∀ n x, ι n (DeltaRing.delta p x) = DeltaRing.delta p (ι n x)) ∧
      (∀ n, (ι n).comp (s n).hom = φ.comp (a n).hom) ∧
      (letI := φ.toAlgebra; WeakCover (completionIdeal p W.ideal) C) := by
  choose next t j ht hj htn hjn using fun (E : DeltaCover W) (n : ℕ) =>
    E.exists_tensor (s n) (a n) (hs n)
  let E (n : ℕ) : DeltaCover W :=
    Nat.rec ⟨W.ring, RingHom.id _, fun _ => rfl, WeakCover.self _⟩ (fun n E => next E n) n
  obtain ⟨C, _, _, ι, hι, hιt, hw⟩ := @exists_colimit p W.ring _ (completionIdeal p W.ideal)
    (fun n => (E n).carrier) (fun n => (E n).ring) (fun n => (E n).delta) (fun n => (E n).hom)
    (fun n => t (E n) n) (fun n => ht (E n) n) (fun n => htn (E n) n) (fun n => (E n).weak)
  have hφ (n : ℕ) : (ι n).comp (E n).hom = (ι 0).comp (E 0).hom := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← hιt n, RingHom.comp_assoc]
      exact congrArg (ι (n + 1)).comp (htn (E n) n).symm
  refine ⟨C, inferInstance, inferInstance, (ι 0).comp (E 0).hom,
    fun n => (ι (n + 1)).comp (j (E n) n), fun x => ?_, fun n x => ?_, fun n => ?_, hw⟩
  · rw [RingHom.comp_apply, (E 0).hom_delta, hι]
    rfl
  · rw [RingHom.comp_apply, hj, hι]
    rfl
  · rw [← hφ (n + 1), RingHom.comp_assoc, RingHom.comp_assoc]
    exact congrArg (ι (n + 1)).comp (hjn (E n) n)

/-- Countably many weak covers `V n ⟶ U n` and maps `V n ⟶ W` have a common completed weak cover
of `W`, as prisms. -/
private theorem exists_common_cover (p : ℕ) [Fact p.Prime] (W : Prism.{0} p)
    (V U : ℕ → Prism.{0} p) (s : ∀ n, V n ⟶ U n) (a : ∀ n, V n ⟶ W)
    (hs : ∀ n, letI := (s n).hom.toAlgebra; WeakCover (completionIdeal p (V n).ideal) (U n).ring) :
    ∃ (T : Prism.{0} p) (c : W ⟶ T) (u : ∀ n, U n ⟶ T),
      (letI := c.hom.toAlgebra; IsAdicComplete (completionIdeal p W.ideal) T.ring) ∧
      (letI := c.hom.toAlgebra; WeakCover (completionIdeal p W.ideal) T.ring) ∧
      ∀ n, s n ≫ u n = a n ≫ c := by
  obtain ⟨C, _, _, φ, ι, hφ, hι, hcomp, hw⟩ := exists_tower p W V U s a hs
  obtain ⟨T, c, j, hj, hjc, hT, hTw⟩ := exists_completion p W C φ hφ hw
  refine ⟨T, c, fun n => ⟨j.comp (ι n), fun x => ?_, ?_⟩, hT, hTw, fun n => ?_⟩
  · simp only [RingHom.comp_apply, hι, hj]
  · have h1 : (V n).ideal.map (s n).hom = (U n).ideal :=
      MathlibExt.AlgebraicGeometry.GeneralPrismaticComparison.idealBaseChange p _ _ (s n)
    rw [← h1, Ideal.map_map, RingHom.comp_assoc, hcomp, ← RingHom.comp_assoc, hjc,
      ← Ideal.map_map]
    exact (Ideal.map_mono (a n).ideal).trans c.ideal
  · apply BoundedPrisms.Hom.ext
    change (j.comp (ι n)).comp (s n).hom = c.hom.comp (a n).hom
    rw [RingHom.comp_assoc, hcomp, ← RingHom.comp_assoc, hjc]

/-- Weak covers are stable under composition of maps of prisms. -/
private theorem WeakCover.comp {p : ℕ} [Fact p.Prime] {U V W : Prism.{0} p} (f : U ⟶ V)
    (g : V ⟶ W)
    (hf : letI := f.hom.toAlgebra; WeakCover (completionIdeal p U.ideal) V.ring)
    (hg : letI := g.hom.toAlgebra; WeakCover (completionIdeal p V.ideal) W.ring) :
    letI := (f ≫ g).hom.toAlgebra
    WeakCover (completionIdeal p U.ideal) W.ring := by
  refine WeakCover.comp_ringHom f.hom g.hom hf ?_
  rw [map_completionIdeal,
    MathlibExt.AlgebraicGeometry.GeneralPrismaticComparison.idealBaseChange p U V f]
  exact hg

/-! ### Covers in the prismatic site -/

section PrismaticSite

variable (p : ℕ) [Fact p.Prime] (P : Prism.{0} p) (X : FormalScheme p P.ring P.ideal)

/-- A morphism of the site whose ring map is a weak cover. -/
private def IsWeak {U V : Obj p P X} (f : U ⟶ V) : Prop :=
  letI := f.map.hom.toAlgebra
  WeakCover (completionIdeal p V.prism.ideal) U.prism.ring

/-- The covers of the site are weak covers. -/
private theorem isWeak_of_isCover {U V : Obj p P X} (f : U ⟶ V) (h : IsCover p P X f) :
    IsWeak p P X f := by
  let K := completionIdeal p V.prism.ideal
  let _ := f.map.hom.toAlgebra
  let _ := (Ideal.Quotient.lift K ((Ideal.Quotient.mk (K.map f.map.hom)).comp f.map.hom)
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)).toAlgebra
  have hflat : Module.FaithfullyFlat (V.prism.ring ⧸ K)
      (U.prism.ring ⧸ K.map (algebraMap V.prism.ring U.prism.ring)) := h.2
  exact ⟨flatMod_pow (flatMod_of_flat K fun _ => rfl) (h.1 0),
    fun N _ _ => faithful_of_faithfullyFlat K (fun _ => rfl) N⟩

/-- Weak covers by complete rings are covers of the site. -/
private theorem isCover_of_isWeak {U V : Obj p P X} (f : U ⟶ V)
    (hU : letI := f.map.hom.toAlgebra
      IsAdicComplete (completionIdeal p V.prism.ideal) U.prism.ring)
    (h : IsWeak p P X f) : IsCover p P X f := by
  let K := completionIdeal p V.prism.ideal
  let _ := f.map.hom.toAlgebra
  let _ := (Ideal.Quotient.lift K ((Ideal.Quotient.mk (K.map f.map.hom)).comp f.map.hom)
    fun _ ha => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ ha)).toAlgebra
  exact ⟨isZero_tor_quotient V.prism.cartier V.prism.bounded U.prism.ring h.flat hU,
    faithfullyFlat_of_flatMod K (fun _ => rfl) (by simpa using h.flat 1) h.faithful⟩

/-- Countably many weak covers `U n ⟶ V n` and maps `W ⟶ V n` have a common cover of `W`. -/
private theorem exists_common_isCover (W : Obj p P X) (V U : ℕ → Obj p P X)
    (f : ∀ n, U n ⟶ V n) (g : ∀ n, W ⟶ V n) (hf : ∀ n, IsWeak p P X (f n)) :
    ∃ (T : Obj p P X) (t : T ⟶ W) (h : ∀ n, T ⟶ U n),
      IsCover p P X t ∧ ∀ n, h n ≫ f n = t ≫ g n := by
  obtain ⟨T, c, u, hT, hTw, hu⟩ := exists_common_cover p W.prism (fun n => (V n).prism)
    (fun n => (U n).prism) (fun n => (f n).map) (fun n => (g n).map) hf
  let T' : Obj p P X :=
    { prism := T
      base := W.base ≫ c
      point := mapDiagram p c.hom c.ideal ≫ W.point
      point_base := by
        rw [Category.assoc, W.point_base]
        exact mapDiagram_comp p W.base.hom c.hom W.base.ideal c.ideal }
  let t : T' ⟶ W := { map := c, base := rfl, point := rfl }
  have hbase (n : ℕ) : (U n).base ≫ u n = W.base ≫ c := by
    rw [← (f n).base, Category.assoc, hu n, ← Category.assoc, (g n).base]
  have hpoint (n : ℕ) : mapDiagram p (u n).hom (u n).ideal ≫ (U n).point =
      mapDiagram p c.hom c.ideal ≫ W.point := by
    rw [← (f n).point, ← (g n).point, ← Category.assoc, ← Category.assoc,
      mapDiagram_comp p (f n).map.hom (u n).hom (f n).map.ideal (u n).ideal,
      mapDiagram_comp p (g n).map.hom c.hom (g n).map.ideal c.ideal]
    have h : (u n).hom.comp (f n).map.hom = c.hom.comp (g n).map.hom :=
      congrArg BoundedPrisms.Hom.hom (hu n)
    congr 1
    congr 1
  refine ⟨T', t, fun n => { map := u n, base := hbase n, point := hpoint n },
    isCover_of_isWeak p P X t hT hTw, fun n => ?_⟩
  apply MathlibExt.AlgebraicGeometry.RelativePrismaticSite.Hom.ext
  exact hu n

/-- The sieves containing a weak cover. -/
private def weakTopology : GrothendieckTopology (Obj p P X) where
  sieves V := {S | ∃ (U : Obj p P X) (f : U ⟶ V), IsWeak p P X f ∧ S.arrows f}
  top_mem' V := ⟨V, 𝟙 V, WeakCover.self _, trivial⟩
  pullback_stable' := by
    rintro V W S g ⟨U, f, hf, hS⟩
    obtain ⟨T, t, h, ht, hh⟩ := exists_common_isCover p P X W (fun _ => V) (fun _ => U)
      (fun _ => f) (fun _ => g) (fun _ => hf)
    refine ⟨T, t, isWeak_of_isCover p P X t ht, ?_⟩
    change S.arrows (t ≫ g)
    rw [← hh 0]
    exact S.downward_closed hS _
  transitive' := by
    rintro V S ⟨U, f, hf, hS⟩ S' hS'
    obtain ⟨T, t, ht, hT⟩ := hS' hS
    exact ⟨T, t ≫ f, WeakCover.comp f.map t.map hf ht, hT⟩

/-- The covering sieves of the site are the sieves containing a weak cover. -/
private theorem topology_eq : topology p P X = weakTopology p P X := by
  apply le_antisymm
  · apply sInf_le
    intro U V f hf
    exact ⟨U, f, isWeak_of_isCover p P X f hf, Sieve.ofArrows_mk _ _ ()⟩
  · intro V S hS
    obtain ⟨U, f, hf, hS⟩ := hS
    obtain ⟨T, t, h, ht, hh⟩ := exists_common_isCover p P X V (fun _ => V) (fun _ => U)
      (fun _ => f) (fun _ => 𝟙 V) (fun _ => hf)
    refine GrothendieckTopology.superset_covering _ ?_ (cover_mem p P X t ht)
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y g ⟨⟩
    have := hh 0
    rw [Category.comp_id] at this
    change S.arrows t
    rw [← this]
    exact S.downward_closed hS _

/-- Covering sieves of the site are closed under countable intersections. -/
private theorem countablyClosed_topology : CountablyClosed (topology p P X) := by
  intro U S hS
  rw [topology_eq] at hS ⊢
  choose V f hf hfS using hS
  obtain ⟨T, t, h, ht, hh⟩ := exists_common_isCover p P X U (fun _ => U) V f (fun _ => 𝟙 U) hf
  refine ⟨T, t, isWeak_of_isCover p P X t ht, ?_⟩
  rw [iInf, Sieve.sInf_apply]
  rintro _ ⟨n, rfl⟩
  have := hh n
  rw [Category.comp_id] at this
  rw [← this]
  exact (S n).downward_closed (hfS n) _

/-- The prismatic cohomology of a formal scheme over `Spf (A / I)` is derived complete for
`(p) + I`, without any smoothness assumption. -/
private theorem isComplete_prismatic [HasDerivedSections p P X] :
    IsComplete P.ring (completionIdeal p P.ideal) (prismatic p P X) := by
  intro f hf
  refine isCompleteAt_prismatic p P X (countablyClosed_topology p P X) f fun U => ?_
  have hmem : U.base.hom f ∈ completionIdeal p U.prism.ideal := by
    have h := Ideal.mem_map_of_mem U.base.hom hf
    rw [map_completionIdeal] at h
    exact sup_le_sup le_rfl U.base.ideal h
  exact milnor_bijective_of_isCompleteAt U.prism.ring (U.base.hom f) (U.prism.complete _ hmem)

end PrismaticSite

-- Smoothness of the levels is part of the statement; the proof does not use it.
set_option linter.unusedVariables false in
/-- Prismatic cohomology is derived complete: let $p$ be a prime, $(A, I)$ a bounded prism and $X$ a
$p$-adic formal scheme over $\operatorname{Spf}(A/I)$ whose $n$-th level is smooth over
$A/(I+(p)^{n+1})$ for every $n$, with a derived global sections functor (`HasDerivedSections`).
Then the relative prismatic cohomology $R\Gamma_\Delta(X/A)$ is derived $(p, I)$-complete. -/
public theorem prismaticIsComplete
    (p : ℕ) [Fact p.Prime] (P : Prism.{0} p)
    (X : FormalScheme p P.ring P.ideal) [HasDerivedSections p P X]
    (hSmooth : ∀ n : ℕ, Smooth (X.structureMap.app n)) :
    IsComplete P.ring (completionIdeal p P.ideal) (prismatic p P X) :=
  isComplete_prismatic p P X

end WantedExt.AlgebraicGeometry.PrismaticAlgebraModels
