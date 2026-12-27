/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NativeRationalCurveRealizations
import MathlibExt.Analysis.Complex.LocalLinearODE
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # The two-term analytic connection complex resolves its horizontal sections -/

public noncomputable section

namespace WantedExt.AlgebraicGeometry.NativeRationalCurveRealizationWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.RegularSingularConnections
open MathlibExt.AlgebraicGeometry.NativeRationalCurveRealizations
open MathlibExt.Algebra.Homology

private lemma ambient_isOpen (S : Finset ℂ) (U : Opens (puncturedLine S)) :
    IsOpen (ambientOpen S U) :=
  S.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap _ U.isOpen

section

variable {S : Finset ℂ} {r : ℕ} {A : Matrix (Fin r) (Fin r) RationalFunctions}
  {hA : PolesWithin S A} (D : AnalyticConnectionDeRhamData S r A hA)

private def forgetSolution (U : Opens (puncturedLine S)) :
    solutionSections S A hA U →ₗ[ℂ] holomorphicSections S r U where
  toFun v := ⟨v.1, v.2.1, fun z hz i ↦ (v.2.2 z hz i).differentiableWithinAt⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def includeSolutions : solutionPresheaf S A hA ⟶ D.functions.obj where
  app U := ModuleCat.ofHom ((D.functionSections U.unop).symm.toLinearMap.comp
    (forgetSolution U.unop))
  naturality {U V} f := by
    classical
    ext v
    apply (D.functionSections V.unop).injective
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ ambientOpen S V.unop
    · change ((D.functionSections V.unop) ((D.functionSections V.unop).symm
          (forgetSolution V.unop (restrictSolution S A hA f.unop.le v)))).1 z =
        ((D.functionSections V.unop) (D.functions.obj.map (homOfLE f.unop.le).op
          ((D.functionSections U.unop).symm (forgetSolution U.unop v)))).1 z
      rw [D.function_restriction _ _ f.unop.le _ z hz, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      change (if z ∈ ambientOpen S V.unop then v.1 z else 0) = v.1 z
      simp [hz]
    · exact ((D.functionSections V.unop _).2.1 z hz).trans
        ((D.functionSections V.unop _).2.1 z hz).symm

private lemma kernelCriterion (U : Opens (puncturedLine S)) (f : D.functions.obj.obj (op U)) :
    D.differential.hom.app (op U) f = 0 ↔ ∀ z ∈ ambientOpen S U, ∀ i : Fin r,
      HasDerivWithinAt (fun t ↦ (D.functionSections U f).1 t i)
        ((evaluatedAt hA z).mulVec ((D.functionSections U f).1 z) i) (ambientOpen S U) z := by
  constructor
  · intro he z hz i
    have hn := D.differential_normalization U f z hz i
    rw [he, map_zero] at hn
    have hv := (D.functionSections U f).2.2 z hz i
    rw [← sub_eq_zero.mp hn.symm]
    exact hv.hasDerivWithinAt
  · intro h
    apply (D.formSections U).injective
    rw [map_zero]
    apply Subtype.ext
    funext z
    by_cases hz : z ∈ ambientOpen S U
    · ext i
      rw [D.differential_normalization U f z hz i, (h z hz i).derivWithin
        ((ambient_isOpen S U).uniqueDiffOn z hz), sub_self]
      rfl
    · exact (D.formSections U _).2.1 z hz

private lemma includeExact (U : Opens (puncturedLine S)) :
    Function.Exact ((includeSolutions D).app (op U)).hom (D.differential.hom.app (op U)).hom := by
  intro f
  rw [Set.mem_range]
  constructor
  · intro hf
    have h := (kernelCriterion D U f).1 hf
    exact ⟨⟨(D.functionSections U f).1, (D.functionSections U f).2.1, h⟩,
      (D.functionSections U).symm_apply_apply f⟩
  · rintro ⟨v, rfl⟩
    apply (kernelCriterion D U _).2
    have e : D.functionSections U (((includeSolutions D).app (op U)).hom v) =
        forgetSolution U v := (D.functionSections U).apply_symm_apply _
    rw [e]
    exact v.2.2

private lemma includeInjective (U : Opens (puncturedLine S)) :
    Function.Injective ((includeSolutions D).app (op U)).hom := by
  intro f g h
  have e : forgetSolution U f = forgetSolution U g := (D.functionSections U).symm.injective h
  exact Subtype.ext (congrArg (fun v : holomorphicSections S r U ↦ v.1) e)

private def solutionsIsoKernel : solutionSheaf S A hA ≅ kernel D.differential := by
  let F := sheafToPresheaf (Opens.grothendieckTopology (puncturedLine S)) (ModuleCat.{0} ℂ)
  have zero : includeSolutions D ≫ D.differential.hom = 0 := by
    ext U x
    exact (includeExact D U.unop).apply_apply_eq_zero x
  let cone := KernelFork.ofι (includeSolutions D) zero
  let limit : IsLimit cone := evaluationJointlyReflectsLimits cone (fun U ↦
    (isLimitMapConeForkEquiv' ((evaluation _ _).obj U) zero).symm
      (ModuleCat.isLimitKernelFork _ _ (includeExact D U.unop) (includeInjective D U.unop)))
  let e : solutionPresheaf S A hA ≅ F.obj (kernel D.differential) :=
    limit.conePointUniqueUpToIso (kernelIsKernel D.differential.hom) ≪≫
      (PreservesKernel.iso F D.differential).symm
  exact (presheafToSheaf _ _).mapIso e ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app (kernel D.differential))

private def matrixOperator : (Fin r → Fin r → ℂ) →L[ℂ] ((Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap)

private lemma differential_epi : Epi D.differential := by
  classical
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).1
  apply (TopCat.Presheaf.isLocallySurjective_iff _).2
  intro U b x hx
  let Ω := ambientOpen S U
  have ho : IsOpen Ω := ambient_isOpen S U
  have hA' : DifferentiableOn ℂ (fun z ↦ matrixOperator (evaluated A z)) Ω := by
    apply matrixOperator.differentiable.comp_differentiableOn
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    apply differentiableWithinAt_pi.mpr
    intro i
    apply differentiableWithinAt_pi.mpr
    intro j
    simpa [evaluated, RatFunc.eval] using
      (((A i j).num.hasDerivAt x.val).fun_div ((A i j).denom.hasDerivAt x.val)
        (hA x.val x.property i j)).differentiableAt.differentiableWithinAt (s := Ω)
  let b' : ℂ → Fin r → ℂ := fun z i ↦ (D.formSections U b).1 z i
  have hb : DifferentiableOn ℂ b' Ω :=
    fun z hz ↦ differentiableWithinAt_pi.mpr ((D.formSections U b).2.2 z hz)
  obtain ⟨ρ, hρ, hsub, y, hy⟩ := MathlibExt.Analysis.Complex.exists_local_linear_ode_solution
    ho hA' hb (c := x.val) ⟨x, hx, rfl⟩
  let ball := Metric.ball x.val ρ
  let V : Opens (puncturedLine S) := ⟨Subtype.val ⁻¹' ball,
    Metric.isOpen_ball.preimage continuous_subtype_val⟩
  have hV : V ≤ U := by
    intro t ht
    obtain ⟨t', ht', eq⟩ := hsub ht
    exact (Subtype.ext eq : t' = t) ▸ ht'
  have hball {z : ℂ} (hz : z ∈ ambientOpen S V) : z ∈ ball := by
    obtain ⟨t, ht, rfl⟩ := hz
    exact ht
  let v (z : ℂ) : EuclideanSpace ℂ (Fin r) :=
    if z ∈ ambientOpen S V then WithLp.toLp 2 (y z) else 0
  have hd (z : ℂ) (hz : z ∈ ambientOpen S V) (i : Fin r) :
      HasDerivWithinAt (fun t ↦ v t i) (((evaluated A z).mulVec (y z)) i + b' z i)
        (ambientOpen S V) z := by
    let π := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) i
    have H := π.hasFDerivAt.comp_hasDerivAt z (hy z (hball hz))
    exact H.hasDerivWithinAt.congr (fun t ht ↦ by simp [v, ht, π]) (by simp [v, hz, π])
  let vs : holomorphicSections S r V := ⟨v, (fun z hz ↦ by simp [v, hz]),
    fun z hz i ↦ (hd z hz i).differentiableWithinAt⟩
  refine ⟨V, hV, ⟨(D.functionSections V).symm vs, ?_⟩, Metric.mem_ball_self hρ⟩
  apply (D.formSections V).injective
  apply Subtype.ext
  funext z
  by_cases hz : z ∈ ambientOpen S V
  · ext i
    rw [D.differential_normalization V _ z hz i, LinearEquiv.apply_symm_apply]
    change derivWithin (fun t ↦ v t i) (ambientOpen S V) z -
      (evaluatedAt hA z).mulVec (v z) i =
      ((D.formSections V) (D.forms.obj.map (homOfLE hV).op b)).1 z i
    rw [D.form_restriction U V hV b z hz, (hd z hz i).derivWithin
      ((ambient_isOpen S V).uniqueDiffOn z hz)]
    simp [v, hz, evaluatedAt, b']
  · exact ((D.formSections V _).2.1 z hz).trans ((D.formSections V _).2.1 z hz).symm

private lemma twoTermComplex_d_zero {C : Type*} [Category* C] [HasZeroMorphisms C]
    [HasZeroObject C] {X Y : C} (f : X ⟶ Y) :
    (twoTermComplex f).d 0 1 = f := by
  dsimp [twoTermComplex]
  apply CochainComplex.of_d

private def kernelInclusion {C : Type*} [Category* C] [Abelian C] {X Y : C} (f : X ⟶ Y) :
    (CochainComplex.single₀ C).obj (kernel f) ⟶ twoTermComplex f :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨kernel.ι f, by rw [twoTermComplex_d_zero]; exact kernel.condition f⟩

private lemma kernelInclusion_quasiIso {C : Type*} [Category* C] [Abelian C] {X Y : C}
    (f : X ⟶ Y) [Epi f] : QuasiIso (kernelInclusion f) := by
  rw [quasiIso_iff]
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff]
    apply (ShortComplex.quasiIso_iff_of_zeros _
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 (kernel f) 0 0)
      (HomologicalComplex.single_obj_d (ComplexShape.up ℕ) 0 (kernel f) 0 1)
      ((twoTermComplex f).shape 0 0 (by simp))).2
    have e₀ : (kernelInclusion f).f 0 = kernel.ι f :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := twoTermComplex f) _ _
    have w : (kernelInclusion f).f 0 ≫ (twoTermComplex f).d 0 1 = 0 := by
      rw [e₀, twoTermComplex_d_zero]; exact kernel.condition f
    change (ShortComplex.mk ((kernelInclusion f).f 0) ((twoTermComplex f).d 0 1) w).Exact ∧
      Mono ((kernelInclusion f).f 0)
    simp only [e₀, twoTermComplex_d_zero]
    exact ⟨ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι f) f (kernel.condition f))
      (kernelIsKernel f), (inferInstance : Mono (kernel.ι f))⟩
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n)).2
    cases n with
    | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
      apply (ShortComplex.exact_iff_epi _ (Limits.IsZero.eq_of_tgt (isZero_zero _) _ _)).2
      change Epi ((twoTermComplex f).d 0 1)
      rw [twoTermComplex_d_zero]
      exact ‹Epi f›
    | succ n => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_zero _)

end

variable (S : Finset ℂ)
  [HasSheafify (Opens.grothendieckTopology (puncturedLine S)) (ModuleCat.{0} ℂ)]
  {r : ℕ} (A : Matrix (Fin r) (Fin r) RationalFunctions)

attribute [local instance] Abelian.toPreadditive HasDerivedCategory.standard

/-- **De Rham complex of a rational connection is its solution sheaf.** Let $S \subset \mathbb{C}$
be finite, $A$ an $r \times r$ matrix of rational functions whose poles lie in $S$, and $D$ analytic
de Rham data for the connection $d - A$ on the punctured line $\mathbb{C} \setminus S$ (sheaves
identified with holomorphic vector functions and with their $dt$-coefficients, with differential
$f \mapsto f' - A f$). Then the de Rham complex of $D$ shifted by one (`ordinaryCurveDR`) is
isomorphic, in the derived category of sheaves of complex vector spaces on $\mathbb{C} \setminus S$,
to the sheaf of holomorphic solutions of $f' = A f$ shifted by one (`horizontalDR`). -/
def actual_curve_de_rham_horizontal_iso (hA : PolesWithin S A)
    (D : AnalyticConnectionDeRhamData S r A hA) :
  ordinaryCurveDR S A hA D ≅ horizontalDR S A hA := by
  let e := ComplexShape.embeddingUpNat
  let i := kernelInclusion D.differential
  haveI := differential_epi D
  haveI : QuasiIso i := kernelInclusion_quasiIso D.differential
  haveI : QuasiIso (HomologicalComplex.extendMap i e) := inferInstance
  apply (shiftFunctor _ (1 : ℤ)).mapIso
  exact (asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap i e))).symm ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso e _ 0 0 rfl) ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (solutionsIsoKernel D).symm

end WantedExt.AlgebraicGeometry.NativeRationalCurveRealizationWanted
