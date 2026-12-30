/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.Curvature
public import MathlibExt.Geometry.Manifold.Lorentzian.Geodesic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import MathlibExt.Analysis.ODE.RiccatiLifespan
import MathlibExt.Analysis.ODE.ScreenJacobiRaychaudhuri
import MathlibExt.Geometry.Manifold.VectorBundle.LocalFrameCoeff
import MathlibExt.LinearAlgebra.Matrix.TraceDispersion

/-!
# Timelike Raychaudhuri equation and focusing

## i. Overview

For an irrotational unit timelike geodesic field in four dimensions, the expansion obeys the
Raychaudhuri equation. Nonnegative timelike Ricci curvature along an extending normal geodesic
forces a focal point by proper time `3 / |θ₀|` when its initial expansion `θ₀` is negative.

## References

* [S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*
  (Chapter 4, §4.1, eq. (4.26) and Proposition 4.4.3)][hawkingEllis1973] (not read; unverified).
* [R. M. Wald, *General Relativity*
  (Chapter 9, §9.2, eq. (9.2.11) and Lemma 9.2.1)][wald1984relativity] (not read; unverified).
* [B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity*
  (Chapter 10, Proposition 10.37)][oneill1983semiRiemannian] (not read; unverified).
-/

open Bundle Set Filter Module VectorField Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.Operator
noncomputable section
namespace WantedExt.Physics
/-! ## A. Local connection and curvature -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Differentiation of a scalar function along a vector field. -/
private abbrev directional (I : ModelWithCorners ℝ E H) (X : (y : M) → TangentSpace I y)
    (f : M → ℝ) (x : M) := mvfderiv I f x (X x)

private lemma smooth_pair (S : Lorentzian.Spacetime I M) {x : M} {X Y : (y : M) → TangentSpace I y}
    (hX : CMDiffAt ∞ (T% X) x) (hY : CMDiffAt ∞ (T% Y) x) :
    CMDiffAt ∞ (fun y ↦ S.g y (X y) (Y y)) x := by
  have h : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
      y (S.g y (X y) (Y y))) x := (S.contMDiff x).clm_bundle_apply₂ hX hY
  exact (contMDiffAt_totalSpace_iff.mp h).2

omit [FiniteDimensional ℝ E] in
private lemma smooth_directional {x : M} {X : (y : M) → TangentSpace I y} {f : M → ℝ}
    (hf : CMDiffAt ∞ f x) (hX : CMDiffAt ∞ (T% X) x) : CMDiffAt ∞ (directional I X f) x := by
  have h := (hf.contMDiffAt_tangentMap (X := (⟨x, X x⟩ : TangentBundle I M)) (m :=
      ∞) (by simp)).comp x hX
  have h' := (contMDiffAt_totalSpace_iff.mp h).2
  simpa [TangentBundle.trivializationAt_apply, mfld_simps, directional, mvfderiv] using! h'

/-- The pairing of a covariant derivative with a smooth test field has a Koszul expression. -/
private lemma local_koszul (S : Lorentzian.Spacetime I M) {x : M}
    {X Y Z : (y : M) → TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    2 * S.g x (S.connection Y x (X x)) (Z x) =
      directional I X (fun y ↦ S.g y (Y y) (Z y)) x + directional I Y (fun y ↦
          S.g y (X y) (Z y)) x -
      directional I Z (fun y ↦ S.g y (X y) (Y y)) x + S.g x (mlieBracket I X Y x) (Z x) -
      S.g x (mlieBracket I X Z x) (Y x) - S.g x (mlieBracket I Y Z x) (X x) := by
  have ht {P Q : (y : M) → TangentSpace I y} (hP : MDiffAt (T% P) x) (hQ : MDiffAt (T% Q) x) :=
    S.connection.torsion_eq_zero_iff.mp (funext S.torsion_eq_zero) hP hQ
  have h1 := S.metric_compatible Y Z x hY hZ (X x)
  have h2 := S.metric_compatible X Z x hX hZ (Y x)
  have h3 := S.metric_compatible X Y x hX hY (Z x)
  rw [← ht hX hY, ← ht hX hZ, ← ht hY hZ]
  simp only [map_sub, sub_apply]
  change directional I X (fun y ↦ S.g y (Y y) (Z y)) x = _ at h1
  change directional I Y (fun y ↦ S.g y (X y) (Z y)) x = _ at h2
  change directional I Z (fun y ↦ S.g y (X y) (Y y)) x = _ at h3
  rw [h1, h2, h3, S.symm x (Y x) (S.connection Z x (X x)),
    S.symm x (X x) (S.connection Z x (Y x)), S.symm x (X x) (S.connection Y x (Z x))]
  ring

private lemma smooth_connection_pair (S : Lorentzian.Spacetime I M) {x : M} {U : Set M}
    (hU : IsOpen U) (hx : x ∈ U) {X Y Z : (y : M) → TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiffAt ∞ (fun y ↦ S.g y (S.connection Y y (X y)) (Z y)) x := by
  let instInf : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let instMin : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hx' := hU.mem_nhds hx
  have Xx := hX.contMDiffAt hx'
  have Yx := hY.contMDiffAt hx'
  have Zx := hZ.contMDiffAt hx'
  have hxy := Xx.mlieBracket_vectorField (m := ⊤) Yx (by simp)
  have hxz := Xx.mlieBracket_vectorField (m := ⊤) Zx (by simp)
  have hyz := Yx.mlieBracket_vectorField (m := ⊤) Zx (by simp)
  have h := (((((smooth_directional (smooth_pair S Yx Zx) Xx).add (smooth_directional (smooth_pair
      S Xx Zx) Yx)).sub
      (smooth_directional (smooth_pair S Xx Yx) Zx)).add (smooth_pair S hxy Zx)).sub
      (smooth_pair S hxz Yx)).sub (smooth_pair S hyz Xx)
  apply (h.div₀ (contMDiffAt_const (c := (2 : ℝ))) (by norm_num)).congr_of_eventuallyEq
  filter_upwards [hx'] with y hy
  have he := local_koszul S ((hX.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hY.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
    ((hZ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
  simpa only [Pi.add_apply, Pi.sub_apply, mul_comm (2 : ℝ)] using! he

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma smooth_linear_solve {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : M} {s : Set M} {A : M → Matrix ι ι ℝ} {b z : M → ι → ℝ} (hx : x ∈ s)
    (hA : ∀ i j, CMDiffAt[s] ∞ (fun y ↦ A y i j) x) (hb : ∀ i, CMDiffAt[s] ∞ (fun y ↦ b y i) x)
    (hn : (A x).det ≠ 0) (hEq : ∀ᶠ y in 𝓝[s] x, A y *ᵥ z y = b y) (j : ι) :
    CMDiffAt[s] ∞ (fun y ↦ z y j) x := by
  apply (Matrix.contMDiffWithinAt_cramer_div_det hA hb hn j).congr_of_eventuallyEq_of_mem _ hx
  have hdet := (Matrix.contMDiffWithinAt_det_of_entries hA).continuousWithinAt
  filter_upwards [hEq, hdet.eventually_ne hn] with y hy hdy
  rw [← hy, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hdy]

private lemma gram_det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (g : V →L[ℝ] V →L[ℝ] ℝ) (hg : ∀ v, (∀ w, g w v = 0) → v = 0) (b : Basis ι ℝ V) :
    (Matrix.of fun i j ↦ g (b i) (b j)).det ≠ 0 := by
  have hGram : LinearMap.toMatrix₂ b b g.toLinearMap₁₂ = Matrix.of fun i j ↦ g (b i) (b j) :=
    Matrix.ext fun i j ↦ by simp
  rw [← hGram]
  exact (LinearMap.separatingRight_iff_det_ne_zero (B := g.toLinearMap₁₂) b).mp hg

private lemma smooth_local_connection (S : Lorentzian.Spacetime I M) {U : Set M} (ho : IsOpen U)
    {X Y : (y : M) → TangentSpace I y} (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) :
    CMDiff[U] ∞ (T% (fun y ↦ S.connection Y y (X y))) := by
  classical
  intro x hx
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  let F := e.localFrame b
  let Z := fun y ↦ S.connection Y y (X y)
  let W := U ∩ e.baseSet
  have hWo : IsOpen W := ho.inter e.open_baseSet
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hxW : x ∈ W := ⟨hx, hxe⟩
  have hF (i) : CMDiff[W] ∞ (T% (F i)) := (e.contMDiffOn_localFrame_baseSet ∞ b i).mono
      inter_subset_right
  let G y := Matrix.of fun i j ↦ S.g y (F i y) (F j y)
  let p y i := S.g y (F i y) (Z y)
  let q y i := e.localFrameCoeff I b i y (Z y)
  have hG i j : CMDiffAt ∞ (fun y ↦ G y i j) x := smooth_pair S
    ((hF i).contMDiffAt (hWo.mem_nhds hxW)) ((hF j).contMDiffAt (hWo.mem_nhds hxW))
  have hp i : CMDiffAt ∞ (fun y ↦ p y i) x := by
    have hh := smooth_connection_pair S hWo hxW (hX.mono inter_subset_left)
        (hY.mono inter_subset_left) (hF i)
    exact hh.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ S.symm y _ _)
  have hinv : (G x).det ≠ 0 := by
    have hh := gram_det_ne_zero (S.g x) (fun v h ↦ S.toLorentzianMetric.nondegenerate x v
      (fun w ↦ (S.symm x v w).trans (h w))) (e.basisAt b hxe)
    simpa [G, F, hxe] using hh
  have hEq : ∀ᶠ y in 𝓝 x, G y *ᵥ q y = p y := by
    filter_upwards [e.open_baseSet.mem_nhds hxe] with y hy
    ext i
    have hh := congrArg (S.g y (F i y)) (e.eq_sum_localFrameCoeff_smul (I := I) (b := b) (s :=
        Z) hy)
    simpa only [p, q, G, F, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
      smul_eq_mul, mul_comm] using hh.symm
  refine ((contMDiffAt_iff_localFrameCoeff b hxe).mpr (fun j ↦ ?_)).contMDiffWithinAt
  exact contMDiffWithinAt_univ.mp (smooth_linear_solve (mem_univ x)
    (fun i k ↦ (hG i k).contMDiffWithinAt) (fun i ↦ (hp i).contMDiffWithinAt) hinv
    (by simpa only [nhdsWithin_univ] using hEq) j)

variable (I) in
/-- Vector fields smooth on a neighborhood of the base point. -/
private def smoothNear (X : (y : M) → TangentSpace I y) (x : M) : Prop :=
  ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ CMDiff[U] ∞ (T% X)

omit [FiniteDimensional ℝ E] in
private lemma near_at {X : (y : M) → TangentSpace I y} {x : M} (hX : smoothNear I X x) :
    CMDiffAt ∞ (T% X) x := by
  obtain ⟨U, ho, hx, hh⟩ := hX
  exact hh.contMDiffAt (ho.mem_nhds hx)

private lemma near_connection (S : Lorentzian.Spacetime I M) {X Y : (y : M) →
    TangentSpace I y} {x : M}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) : smoothNear I (fun y ↦ S.connection Y y (X y))
        x := by
  obtain ⟨U, hU, hx, hu⟩ := hX
  obtain ⟨V, hV, hy, hv⟩ := hY
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hy⟩, smooth_local_connection S (hU.inter hV)
    (hu.mono inter_subset_left) (hv.mono inter_subset_right)⟩

omit [FiniteDimensional ℝ E] in
private lemma near_frame {ι : Type*} (b : Basis ι ℝ E) {x : M}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (hx : x ∈ e.baseSet) (i : ι) : smoothNear I (e.localFrame b i) x :=
  ⟨e.baseSet, e.open_baseSet, hx, e.contMDiffOn_localFrame_baseSet ∞ b i⟩

omit [FiniteDimensional ℝ E] in
private lemma near_extend {x : M} (v : TangentSpace I x) : smoothNear I (FiberBundle.extend E v)
    x := by
  obtain ⟨U, hu, hh⟩ := FiberBundle.exists_contMDiffOn_extend I E (k := ∞) v
  exact ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hu, hh.mono interior_subset⟩

private lemma mdiff_connection_direction (S : Lorentzian.Spacetime I M) {x : M}
    {X Z : (y : M) → TangentSpace I y} (hX : MDiffAt (T% X) x) (hZ : smoothNear I Z x) :
    MDiffAt (T% (fun y ↦ S.connection Z y (X y))) x := by
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  let c i y := e.localFrameCoeff I b i y (X y)
  let F := e.localFrame b
  let D i y := S.connection Z y (F i y)
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hc i : MDiffAt (c i) x := mdifferentiableAt_localFrameCoeff b hx hX i
  have hd i : MDiffAt (T% (D i)) x := (near_at (near_connection S (near_frame b e hx i)
      hZ)).mdifferentiableAt (by simp)
  have H := MDifferentiableAt.sum_section (s := Finset.univ) fun i _ ↦ (hc i).smul_section (hd i)
  apply H.congr_of_eventuallyEq
  filter_upwards [e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := X) hx] with y hy
  apply congrArg (TotalSpace.mk y)
  conv_lhs => rw [hy]
  simp only [map_sum, map_smul]
  rfl

/-- Covariant differentiation of vector fields, direction first. -/
private abbrev nabla (S : Lorentzian.Spacetime I M) (X Y : (y : M) → TangentSpace I y) y :=
  S.connection Y y (X y)

/-- The curvature expression before substituting extensions. -/
private def fieldR (S : Lorentzian.Spacetime I M) (X Y Z : (y : M) → TangentSpace I y) x :=
  nabla S X (nabla S Y Z) x - nabla S Y (nabla S X Z) x - nabla S (mlieBracket I X Y) Z x

private lemma fieldR_skew (S : Lorentzian.Spacetime I M) (X Y Z : (y : M) → TangentSpace I y) (x :
    M) :
    fieldR S X Y Z x = -fieldR S Y X Z x := by
  unfold fieldR nabla
  rw [mlieBracket_swap_apply (V := Y) (W := X), map_neg]
  abel

private lemma fieldR_tensorial (S : Lorentzian.Spacetime I M) (Y : (y : M) → TangentSpace I y)
    {Z : (y : M) → TangentSpace I y} {x : M} (hZ : smoothNear I Z x) :
    TensorialAt I E (fun X ↦ fieldR S X Y Z x) x where
  smul {f X} hf hX := by
    have H : nabla S (f • X) Z = f • nabla S X Z := by
      funext y
      exact map_smul _ _ _
    have hD := mdiff_connection_direction S hX hZ
    simp only [fieldR, H, nabla, mlieBracket_smul_left hf hX, map_add, map_smul,
      Pi.smul_apply', S.connection.isCovariantDerivativeOnUniv.leibniz hD hf,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    module
  add {X X'} hX hX' := by
    have H : nabla S (X + X') Z = nabla S X Z + nabla S X' Z := by
      funext y
      exact map_add _ _ _
    have hD := mdiff_connection_direction S hX hZ
    have hD' := mdiff_connection_direction S hX' hZ
    simp only [fieldR, H, nabla, mlieBracket_add_left hX hX', Pi.add_apply, map_add,
      S.connection.isCovariantDerivativeOnUniv.add hD hD', add_apply]
    abel

private lemma fieldR_dirs_congr (S : Lorentzian.Spacetime I M) {x : M}
    {X X' Y Y' Z : (y : M) → TangentSpace I y} (hZ : smoothNear I Z x)
    (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x) (ex : X x = X' x) (ey : Y x = Y' x) :
    fieldR S X Y Z x = fieldR S X' Y' Z x := by
  calc fieldR S X Y Z x = fieldR S X' Y Z x := (fieldR_tensorial S Y hZ).pointwise hX hX' ex
    _ = -fieldR S Y X' Z x := fieldR_skew ..
    _ = -fieldR S Y' X' Z x := congrArg Neg.neg ((fieldR_tensorial S X' hZ).pointwise hY hY' ey)
    _ = fieldR S X' Y' Z x := (fieldR_skew ..).symm

omit [FiniteDimensional ℝ E] in
private lemma near_mdiff {X : (y : M) → TangentSpace I y} {x : M} (h : smoothNear I X x) :
    ∀ᶠ y in 𝓝 x, MDiffAt (T% X) y := by
  obtain ⟨U, ho, hx, hU⟩ := h
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (hU.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)

private lemma bracket_step (S : Lorentzian.Spacetime I M) {x : M} {X Y Z : (y : M) →
    TangentSpace I y}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) (hZ : smoothNear I Z x) :
    nabla S X (nabla S Y Z) x - nabla S X (nabla S Z Y) x - nabla S (mlieBracket I Y Z) X x =
      mlieBracket I X (mlieBracket I Y Z) x := by
  have hV := (near_mdiff (near_connection S hY hZ)).self_of_nhds
  have hW := (near_mdiff (near_connection S hZ hY)).self_of_nhds
  have he : ∀ᶠ y in 𝓝 x, mlieBracket I Y Z y = (nabla S Y Z - nabla S Z Y) y := by
    filter_upwards [near_mdiff hY, near_mdiff hZ] with y hy hz
    exact (S.connection.torsion_eq_zero_iff.mp (funext S.torsion_eq_zero) hy hz).symm
  have hbr : MDiffAt (T% (mlieBracket I Y Z)) x := (mdifferentiableAt_sub_section hV
      hW).congr_of_eventuallyEq
    (he.mono fun y hy ↦ congrArg (TotalSpace.mk y) hy)
  have hadd : ∀ᶠ y in 𝓝 x, nabla S Y Z y = (mlieBracket I Y Z + nabla S Z Y) y :=
    he.mono fun y hy ↦ by simp only [Pi.add_apply, hy, Pi.sub_apply, sub_add_cancel]
  have hh := S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hV
    (mdifferentiableAt_add_section hbr hW) univ_mem hadd
  have ht := S.connection.torsion_eq_zero_iff.mp (funext S.torsion_eq_zero) (near_mdiff
      hX).self_of_nhds hbr
  rw [← ht]
  unfold nabla at hh ⊢
  rw [hh, S.connection.isCovariantDerivativeOnUniv.add hbr hW, add_apply]
  abel

private lemma first_bianchi (S : Lorentzian.Spacetime I M) {x : M} {X Y Z : (y : M) →
    TangentSpace I y}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) (hZ : smoothNear I Z x) :
    fieldR S X Y Z x + fieldR S Y Z X x + fieldR S Z X Y x = 0 := by
  let instMin : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  let instMin3 : IsManifold I (minSmoothness ℝ 3) M :=
      by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have hJ := leibniz_identity_mlieBracket_apply (I := I) ((near_at hX).of_le (by simp))
    ((near_at hY).of_le (by simp)) ((near_at hZ).of_le (by simp))
  rw [mlieBracket_swap_apply (V := mlieBracket I X Y)] at hJ
  have h1 := bracket_step S hX hY hZ
  have h2 := bracket_step S hY hX hZ
  have h3 := bracket_step S hZ hX hY
  unfold fieldR nabla at *
  rw [mlieBracket_swap_apply (V := Z) (W := X), map_neg]
  linear_combination (norm := abel) h1 - h2 + h3 + hJ

private lemma curvature_on_fields (S : Lorentzian.Spacetime I M) {x : M} {X Y Z : (y : M) →
    TangentSpace I y}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) (hZ : smoothNear I Z x) :
    S.connection.extendCurvature x (X x) (Y x) (Z x) = fieldR S X Y Z x := by
  let X' := FiberBundle.extend E (X x)
  let Y' := FiberBundle.extend E (Y x)
  let Z' := FiberBundle.extend E (Z x)
  have hX' : smoothNear I X' x := near_extend _
  have hY' : smoothNear I Y' x := near_extend _
  have hZ' : smoothNear I Z' x := near_extend _
  have ex : X' x = X x := FiberBundle.extend_apply_self ..
  have ey : Y' x = Y x := FiberBundle.extend_apply_self ..
  have ez : Z' x = Z x := FiberBundle.extend_apply_self ..
  have hstart : S.connection.extendCurvature x (X x) (Y x) (Z x) = fieldR S X' Y' Z' x := by
    simp only [CovariantDerivative.extendCurvature, fieldR, nabla, X', Y', Z',
        FiberBundle.extend_apply_self]
  rw [hstart, fieldR_dirs_congr S hZ' (near_mdiff hX').self_of_nhds (near_mdiff hX).self_of_nhds
    (near_mdiff hY').self_of_nhds (near_mdiff hY).self_of_nhds ex ey]
  have hb := first_bianchi S hX hY hZ'
  rw [fieldR_dirs_congr S hX (near_mdiff hY).self_of_nhds (near_mdiff hY).self_of_nhds
      (near_mdiff hZ').self_of_nhds (near_mdiff hZ).self_of_nhds rfl ez,
    fieldR_dirs_congr S hY (near_mdiff hZ').self_of_nhds (near_mdiff hZ).self_of_nhds
      (near_mdiff hX).self_of_nhds (near_mdiff hX).self_of_nhds ez rfl] at hb
  linear_combination (norm := abel) hb - first_bianchi S hX hY hZ

/-- The tidal endomorphism in the Jacobi equation. -/
private def tidal (S : Lorentzian.Spacetime I M) (x : M) (v : TangentSpace I x) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  TensorialAt.mkHom (fun X ↦ fieldR S X (FiberBundle.extend E v) (FiberBundle.extend E v) x) x
    (fieldR_tensorial S _ (near_extend v))

private lemma tidal_apply (S : Lorentzian.Spacetime I M) (x : M) (v w : TangentSpace I x) :
    tidal S x v w = S.connection.extendCurvature x w v v := by
  unfold tidal
  rw [TensorialAt.mkHom_apply_eq_extend, ← curvature_on_fields S (near_extend w) (near_extend v)
      (near_extend v)]
  simp only [FiberBundle.extend_apply_self]

private lemma ricci_eq_trace_tidal (S : Lorentzian.Spacetime I M) (x : M) (v : TangentSpace I x) :
    S.ricci x v v = LinearMap.trace ℝ _ (tidal S x v).toLinearMap := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Lorentzian.Spacetime.ricci, CovariantDerivative.extendRicci, Matrix.trace,
      Matrix.diag_apply,
    LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, tidal_apply]
  rfl

private lemma conn_sum (S : Lorentzian.Spacetime I M) {x : M} {ι : Type*} (s : Finset ι)
    (Z : ι → (y : M) → TangentSpace I y) (hZ : ∀ i ∈ s, MDiffAt (T% (Z i)) x) :
    S.connection (fun y ↦ ∑ i ∈ s, Z i y) x = ∑ i ∈ s, S.connection (Z i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact S.connection.isCovariantDerivativeOnUniv.zero (x := x)
  | insert i s hi ih =>
    have hn := hZ i (Finset.mem_insert_self i s)
    have hr j (hj : j ∈ s) := hZ j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [← ih hr]
    exact S.connection.isCovariantDerivativeOnUniv.add hn (.sum_section hr)

private lemma christoffel_expansion (S : Lorentzian.Spacetime I M) {x : M} {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (hx : x ∈ e.baseSet) (W : (y : M) → TangentSpace I y)
    (hW : MDiffAt (T% W) x) (v : TangentSpace I x) :
    S.connection W x v = ∑ j, ((mvfderiv I (fun y ↦ e.localFrameCoeff I b j y (W y)) x v) •
      e.localFrame b j x + (e.localFrameCoeff I b j x (W x)) • S.connection (e.localFrame b j) x
          v) := by
  let c j y := e.localFrameCoeff I b j y (W y)
  let F := e.localFrame b
  let Z (j : ι) : (y : M) → TangentSpace I y := c j • F j
  have hc (j : ι) : MDiffAt (c j) x := mdifferentiableAt_localFrameCoeff b hx hW j
  have hf (j : ι) : MDiffAt (T% (F j)) x := (contMDiffAt_localFrame_of_mem 1 _ b j
      hx).mdifferentiableAt one_ne_zero
  have hz (j : ι) : MDiffAt (T% (Z j)) x := (hc j).smul_section (hf j)
  have hrep := S.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hW
    (.sum_section (s := Finset.univ) (fun j _ ↦
        hz j)) univ_mem (e.eventually_eq_localFrame_sum_coeff_smul b hx)
  rw [hrep, conn_sum S _ Z (fun j _ ↦ hz j)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h := S.connection.isCovariantDerivativeOnUniv.leibniz (hf i) (hc i)
  simpa only [Z, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, mvfderiv, add_comm] using congrArg (fun L ↦ L v) h

private lemma field_riccati (S : Lorentzian.Spacetime I M) {U : Set M} {x : M} (hx : U ∈ 𝓝 x)
    (u v : (y : M) → TangentSpace I y) (hu : MDiffAt (T% u) x) (hv : MDiffAt (T% v) x)
    (hg : ∀ y ∈ U, S.connection u y (u y) = 0) :
    let D := fun (X Y : (y : M) → TangentSpace I y) y ↦ S.connection Y y (X y)
    let R := D u (D v u) x - D v (D u u) x - S.connection u x (mlieBracket I u v x)
    D u (D v u) x - S.connection u x (D u v x) = R - S.connection u x (D v u x) := by
  intro D R
  have hzero : MDiffAt (T% (D u u)) x := by
    apply (mdifferentiableAt_zeroSection ℝ (TangentSpace I)).congr_of_eventuallyEq
    filter_upwards [hx] with y hy
    exact congrArg (TotalSpace.mk y) (hg y hy)
  have hacc := S.connection.isCovariantDerivativeOn.congr_of_eqOn hzero
    (mdifferentiableAt_zeroSection ℝ (TangentSpace I)) hx hg
  have ht := S.connection.torsion_eq_zero_iff.mp (funext S.torsion_eq_zero) hu hv
  change S.connection (D v u) x (u x) - S.connection u x (S.connection v x (u x)) =
    S.connection (D v u) x (u x) - S.connection (D u u) x (v x) -
      S.connection u x (mlieBracket I u v x) - S.connection u x (S.connection u x (v x))
  rw [hacc, ← ht, map_sub, show (fun y : M ↦ (0 : TangentSpace I y)) = 0 from rfl,
    S.connection.zero]
  simp only [Pi.zero_apply, zero_apply, sub_zero]
  abel

private lemma metric_pairing_along (S : Lorentzian.Spacetime I M) {p : ℝ → M} {t : ℝ}
    {s : Set ℝ} {vel : TangentSpace I (p t)}
    (hp : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I p s t (ContinuousLinearMap.toSpanSingleton ℝ vel))
    {V W : (y : M) → TangentSpace I y} (hV : MDiffAt (T% V) (p t)) (hW : MDiffAt (T% W) (p t)) :
    HasDerivWithinAt (fun r ↦ S.g (p r) (V (p r)) (W (p r)))
      (S.g (p t) (S.connection V (p t) vel) (W (p t)) +
        S.g (p t) (V (p t)) (S.connection W (p t) vel)) s t := by
  let f := fun y ↦ S.g y (V y) (W y)
  have hG : MDiffAt f (p t) := by
    have h : MDifferentiableAt I (I.prod 𝓘(ℝ, ℝ))
        (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (f y)) (p t) :=
      (S.contMDiff.mdifferentiableAt (by simp) (x := p t)).clm_bundle_apply₂ hV hW
    rw [mdifferentiableAt_totalSpace] at h
    exact h.2
  have hc := hG.hasMFDerivAt.comp_hasMFDerivWithinAt t hp
  rw [← S.metric_compatible V W (p t) hV hW vel]
  have hh : HasFDerivWithinAt (f ∘ p)
      ((mfderiv I 𝓘(ℝ, ℝ) f (p t)).comp (ContinuousLinearMap.toSpanSingleton ℝ vel)) s t :=
    hc.hasFDerivWithinAt
  have hd := @HasFDerivWithinAt.hasDerivWithinAt ℝ _ ℝ _ _ _ _ _ _ _ _ hh
  change HasDerivWithinAt (f ∘ p) (mfderiv I 𝓘(ℝ, ℝ) f (p t) ((1 : ℝ) • vel)) s t at hd
  rwa [one_smul] at hd

/-! ## B. Spatial shear and expansion -/

section Algebra
private lemma orthogonal_coordinates {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (hd : finrank ℝ V = 4) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (u : V) (e : Fin 3 → V) (hu : g u u = -1)
    (he : ∀ i, g u (e i) = 0) (hee : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) :
    ∃ b : Basis (Fin 4) ℝ V, b 0 = u ∧ (∀ i, b i.succ = e i) ∧
      (∀ v, b.repr v 0 = -g u v) ∧ ∀ i v, b.repr v i.succ = g (e i) v := by
  let f : Fin 4 → V := Fin.cons u e
  let d : Fin 4 → (V →L[ℝ] ℝ) := Fin.cons (-g u) (fun i ↦ g (e i))
  have hdf : ∀ i j, d i (f j) = if j = i then 1 else 0 := by
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [d, f, hu, he, hee, hs _ u, eq_comm]
  have hdual (w : Fin 4 → ℝ) (i : Fin 4) : d i (∑ j, w j • f j) = w i := by
    simp [map_sum, map_smul, hdf]
  have hi : LinearIndependent ℝ f := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    simpa [hw] using (hdual w i).symm
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by simpa using hd.symm)
  have hb : ⇑b = f := coe_basisOfLinearIndependentOfCardEqFinrank ..
  have hcoord (v : V) (i : Fin 4) : b.repr v i = d i v := by
    have h := hdual (b.repr v) i
    rw [← hb, b.sum_repr] at h
    exact h.symm
  exact ⟨b, by rw [hb]; rfl, fun i ↦ by rw [hb]; rfl,
    fun v ↦ hcoord v 0, fun i v ↦ hcoord v i.succ⟩

private lemma spatial_algebra {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (hd : finrank ℝ V = 4) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (u : V) (e : Fin 3 → V) (hu : g u u = -1)
    (he : ∀ i, g u (e i) = 0) (hee : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (B : V →L[ℝ] V) (hBu : B u = 0) (hB : ∀ v w, g (B v) w = g (B w) v) :
    let P := fun v ↦ v + g u v • u
    let h := fun v w ↦ g v w + g u v * g u w
    let θ := LinearMap.trace ℝ V B.toLinearMap
    let σ := fun v w ↦ g (B (P v)) (P w) - θ / 3 * h v w
    (∀ v w, σ v w = σ w v) ∧ (∑ i, σ (e i) (e i)) = 0 ∧
      (∀ v, g u v = 0 → v ≠ 0 → 0 < h v v) ∧ 0 ≤ ∑ i, ∑ j, σ (e i) (e j) ^ 2 := by
  intro P h θ σ
  obtain ⟨b, hb, hbi, h0, hi⟩ := orthogonal_coordinates hd g hs u e hu he hee
  have traceB : θ = ∑ i, g (B (e i)) (e i) := by
    rw [show θ = _ from LinearMap.trace_eq_matrix_trace ℝ b B.toLinearMap]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, LinearMap.toMatrix_apply, hb, hbi, hBu,
      hi, hs (e _) (B _)]
  refine ⟨fun v w ↦ ?_, ?_, ?_, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _⟩
  · simp only [σ, h, hB (P v) (P w), hs v w, mul_comm (g u v)]
  · simp [σ, P, h, he, hee, Finset.sum_sub_distrib, ← traceB]
    ring
  · intro v hv hn
    have nz : ∃ i, g (e i) v ≠ 0 := by
      by_contra! hz
      apply hn
      apply b.repr.injective
      ext i
      cases i using Fin.cases <;> simp [hi, h0, hz, hv]
    obtain ⟨k, hk⟩ := nz
    have heq := congrArg (g v) (b.sum_repr v)
    rw [map_sum, Fin.sum_univ_succ] at heq
    simp only [map_smul, smul_eq_mul, hb, hbi, hi, h0, hv, neg_zero, zero_mul, zero_add] at heq
    simp only [h, hv, mul_zero, add_zero, ← heq]
    exact Finset.sum_pos' (fun i _ ↦ by rw [hs v (e i)]; exact mul_self_nonneg _)
      ⟨k, Finset.mem_univ _, by rw [hs v (e k)]; exact mul_self_pos.mpr hk⟩

private lemma regular_bound {θ σSq ric : ℝ → ℝ} {s : Set ℝ}
    (hθ : ∀ t ∈ s, HasDerivAt θ (-(θ t ^ 2) / 3 - σSq t - ric t) t)
    (hσ : ∀ t ∈ s, 0 ≤ σSq t) (hric : ∀ t ∈ s, 0 ≤ ric t) :
    (∀ t ∈ s, deriv θ t ≤ -(θ t ^ 2) / 3) ∧
      ∀ a b : ℝ, Icc a b ⊆ s → θ a < 0 → b - a < 3 / |θ a| := by
  have hle t (ht : t ∈ s) : deriv θ t ≤ -(θ t ^ 2) / 3 := by
    rw [(hθ t ht).deriv]
    linarith [hσ t ht, hric t ht]
  refine ⟨hle, fun a b hab ha ↦ riccati_sub_lt_of_neg (v := deriv θ) (by norm_num) ha ?_ ?_ ?_⟩
  · exact fun t ht ↦ (hθ t (hab ht)).continuousAt.continuousWithinAt
  · exact fun t ht ↦ (hθ t (hab (Ioo_subset_Icc_self ht))).differentiableAt.hasDerivAt
  · exact fun t ht ↦ hle t (hab (Ioo_subset_Icc_self ht))

private lemma stress_equivalence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x)
    (hE : ∀ x v w, S.ricci x v w = 8 * Real.pi *
      (S.g x (A x v) w - LinearMap.trace ℝ _ (A x).toLinearMap / 2 * S.g x v w)) :
    (∀ x v, S.IsTimelike x v → 0 ≤ S.ricci x v v) ↔ ∀ x v, S.IsTimelike x v →
      0 ≤ S.g x (A x v) v - LinearMap.trace ℝ _ (A x).toLinearMap / 2 * S.g x v v := by
  have hp : 0 < 8 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  simp only [hE, mul_nonneg_iff_of_pos_left hp]

private lemma shear_matrix {A : Matrix (Fin 3) (Fin 3) ℝ} (hs : ∀ i j, A i j = A j i) :
    (A * A).trace = A.trace ^ 2 / 3 + ∑ i, ∑ j, (A i j - A.trace / 3 * (if i =
        j then 1 else 0)) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three, hs 1 0, hs 2 0, hs 2 1]
  ring

private lemma shear_trace_square {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (hd : finrank ℝ V = 4) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hs : ∀ v w, g v w = g w v) (u : V) (e : Fin 3 → V) (hu : g u u = -1)
    (he : ∀ i, g u (e i) = 0) (hee : ∀ i j, g (e i) (e j) = if i = j then 1 else 0)
    (B : V →L[ℝ] V) (hBu : B u = 0) (hB : ∀ v w, g (B v) w = g (B w) v) :
    let P := fun v ↦ v + g u v • u
    let h := fun v w ↦ g v w + g u v * g u w
    let θ := LinearMap.trace ℝ V B.toLinearMap
    let σ := fun v w ↦ g (B (P v)) (P w) - θ / 3 * h v w
    LinearMap.trace ℝ V (B.toLinearMap * B.toLinearMap) = θ^2 / 3 + ∑ i, ∑ j, σ (e i) (e j) ^ 2 :=
        by
  intro P h θ σ
  obtain ⟨b, hb, hbi, _, hi⟩ := orthogonal_coordinates hd g hs u e hu he hee
  let T := LinearMap.toMatrix b b B.toLinearMap
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun i j ↦ g (B (e i)) (e j)
  have hcol (i : Fin 4) : T i 0 = 0 := by simp [T, LinearMap.toMatrix_apply, hb, hBu]
  have hblock (i j : Fin 3) : T i.succ j.succ = A i j := by
    simp [T, A, LinearMap.toMatrix_apply, hbi, hi, hs (e i), hB (e j) (e i)]
  have hθ : θ = A.trace := by
    change LinearMap.trace ℝ V _ = _
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    change T.trace = A.trace
    rw [Matrix.trace, Fin.sum_univ_succ]
    simp only [Matrix.diag_apply, hblock, hcol, zero_add, Matrix.trace]
  have hT : (T*T).trace = (A*A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_succ (n := 3),
      hcol, hblock, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_mul, hT,
    shear_matrix (A := A) (fun i j ↦ hB (e i) (e j))]
  simp [σ, P, h, he, hee, A, hθ]

end Algebra

/-! ## C. The expansion along an integral curve -/

private lemma frame_component (S : Lorentzian.Spacetime I M) {x : M} {ι : Type*} [Fintype ι]
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (hx : x ∈ e.baseSet) {Z : (y : M) → TangentSpace I y} (hZ : MDiffAt (T% Z) x)
    (w : TangentSpace I x) (i : ι) :
    e.localFrameCoeff I b i x (S.connection Z x w) =
      mvfderiv I (fun y ↦ e.localFrameCoeff I b i y (Z y)) x w + ∑ j, e.localFrameCoeff I b j x (Z
          x) *
        e.localFrameCoeff I b i x (S.connection (e.localFrame b j) x w) := by
  classical
  have hb (j : ι) : e.localFrameCoeff I b i x (e.localFrame b j x) = if j = i then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hx (e.localFrame b j),
        e.localFrame_apply_of_mem_baseSet b hx]
    simp [Finsupp.single_apply, eq_comm]
  rw [christoffel_expansion S e b hx Z hZ w, map_sum]
  simp only [map_add, map_smul, smul_eq_mul, hb, Finset.sum_add_distrib]
  simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma scalar_along {p : ℝ → M} {t : ℝ} {s : Set ℝ} {w : TangentSpace I (p t)} {f : M → ℝ}
    (hp : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I p s t (ContinuousLinearMap.toSpanSingleton ℝ w))
    (hf : MDiffAt f (p t)) : HasDerivWithinAt (fun r ↦ f (p r)) (mvfderiv I f (p t) w) s t := by
  have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t hp
  have hh : HasFDerivWithinAt (f ∘ p)
      ((mfderiv I 𝓘(ℝ, ℝ) f (p t)).comp (ContinuousLinearMap.toSpanSingleton ℝ w)) s t :=
    hc.hasFDerivWithinAt
  have hd := @HasFDerivWithinAt.hasDerivWithinAt ℝ _ ℝ _ _ _ _ _ _ _ _ hh
  change HasDerivWithinAt (f ∘ p) (mvfderiv I f (p t) ((1 : ℝ) • w)) s t at hd
  rwa [one_smul] at hd

private lemma congruence_riccati (S : Lorentzian.Spacetime I M) {U : Set M} {x : M} (hU : U ∈ 𝓝 x)
    {u v : (y : M) → TangentSpace I y} (hu : smoothNear I u x) (hv : smoothNear I v x)
    (hg : ∀ y ∈ U, S.connection u y (u y) = 0) :
    S.connection (nabla S v u) x (u x) - S.connection u x (nabla S u v x) =
      -tidal S x (u x) (v x) - S.connection u x (nabla S v u x) := by
  rw [tidal_apply, curvature_on_fields S hv hu hu, fieldR_skew S v u u x, neg_neg]
  exact field_riccati S hU u v (near_mdiff hu).self_of_nhds (near_mdiff hv).self_of_nhds hg

private lemma ray_trace (S : Lorentzian.Spacetime I M) {U : Set M} (ho : IsOpen U)
    {u : (y : M) → TangentSpace I y} (hu : CMDiff[U] ∞ (T% u))
    (hg : ∀ y ∈ U, S.connection u y (u y) = 0) {γ : ℝ → M} {t : ℝ} (hx : γ t ∈ U)
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) I γ t (ContinuousLinearMap.toSpanSingleton ℝ (u (γ t)))) :
    let B y := (S.connection u y).toLinearMap
    HasDerivAt (fun r ↦ LinearMap.trace ℝ _ (B (γ r)))
      (-S.ricci (γ t) (u (γ t)) (u (γ t)) - LinearMap.trace ℝ _ (B (γ t) * B (γ t))) t := by
  intro B
  let x := γ t
  let e := trivializationAt E (TangentSpace I) x
  let b := Module.finBasis ℝ E
  let ι := Fin (Module.finrank ℝ E)
  let F := e.localFrame b
  let c := e.localFrameCoeff I b
  let A (y : M) : Matrix ι ι ℝ := Matrix.of fun i j ↦ c i y (nabla S (F j) u y)
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ c i x (nabla S u (F j) x)
  let dA : Matrix ι ι ℝ := Matrix.of fun i j ↦ directional I u (fun y ↦ A y i j) x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  let β := e.basisAt b hxe
  let R := LinearMap.toMatrix β β (tidal S x (u x)).toLinearMap
  have huN : smoothNear I u x := ⟨U, ho, hx, hu⟩
  have hFN (j : ι) : smoothNear I (F j) x := near_frame b e hxe j
  have hZN (j : ι) := near_connection S (hFN j) huN
  have coeff {y : M} (hy : y ∈ e.baseSet) (i : ι) (v : TangentSpace I y) :
      c i y v = (e.basisAt b hy).repr v i := by
    simpa only [FiberBundle.extend_apply_self] using e.localFrameCoeff_apply_of_mem_baseSet b hy
        (FiberBundle.extend E v) i
  have hA {y : M} (hy : y ∈ e.baseSet) : A y = LinearMap.toMatrix (e.basisAt b hy) (e.basisAt b hy)
      (B y) := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [A, Matrix.of_apply, coeff hy, nabla, F, e.localFrame_apply_of_mem_baseSet b hy, B,
        ContinuousLinearMap.coe_coe]
  have hBz (i : ι) (v : TangentSpace I x) : c i x (S.connection u x v) = ∑ j, A x i j * c j x v :=
      by
    simpa only [hA hxe, coeff hxe, β, Matrix.mulVec, dotProduct, B, ContinuousLinearMap.coe_coe]
        using
      congrFun (LinearMap.toMatrix_mulVec_repr β β (B x) v).symm i
  have hR (i j : ι) : R i j = c i x (tidal S x (u x) (F j x)) := by
    simp [R, β, F, LinearMap.toMatrix_apply, coeff hxe, e.localFrame_apply_of_mem_baseSet b hxe]
  have hmat : dA + G * A x - A x * G = -R - A x * A x := by
    ext i j
    have hr := congrArg (c i x) (congruence_riccati S (ho.mem_nhds hx) huN (hFN j) hg)
    have hC := frame_component S e b hxe (near_mdiff (hZN j)).self_of_nhds (u x) i
    change c i x (nabla S u (nabla S (F j) u) x) = dA i j + ∑ k, A x k j * G i k at hC
    simp only [map_sub, map_neg] at hr
    rw [hC, hBz, hBz, ← hR] at hr
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply]
    simpa only [mul_comm (A x _ j)] using! hr
  have htr := congrArg Matrix.trace hmat
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_mul_comm G (A x),
    add_sub_cancel_right] at htr
  have hRtr : R.trace = S.ricci x (u x) (u x) := by
    rw [ricci_eq_trace_tidal, LinearMap.trace_eq_matrix_trace ℝ β]
  have hAtr : (A x * A x).trace = LinearMap.trace ℝ _ (B x * B x) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ β, LinearMap.toMatrix_mul, hA hxe]
  have hdiff i : MDiffAt (fun y ↦ A y i i) x :=
    mdifferentiableAt_localFrameCoeff b hxe (near_mdiff (hZN i)).self_of_nhds i
  have hsum : HasDerivAt (fun r ↦ (A (γ r)).trace) dA.trace t := by
    apply HasDerivAt.fun_sum
    intro i _
    exact hasDerivWithinAt_univ.mp (scalar_along hγ.hasMFDerivWithinAt (hdiff i))
  rw [htr, hRtr, hAtr] at hsum
  apply hsum.congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt.eventually (e.open_baseSet.mem_nhds hxe)] with r hr
  rw [hA hr, LinearMap.trace_eq_matrix_trace ℝ (e.basisAt b hr)]

private lemma congruence_raychaudhuri
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (U : Set M) (hU : IsOpen U) (u : (x : M) → TangentSpace I x)
    (hu : CMDiff[U] ∞ (T% u))
    (hunit : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hfuture : ∀ x ∈ U, S.IsFutureTimelike x (u x))
    (hgeodesic : ∀ x ∈ U, S.connection u x (u x) = 0)
    (horthogonal : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      S.g x (S.connection u x v) w = S.g x (S.connection u x w) v)
    (e : (x : M) → Fin 3 → TangentSpace I x)
    (he : ∀ x ∈ U, (∀ i, S.g x (u x) (e x i) = 0) ∧
      ∀ i j, S.g x (e x i) (e x j) = if i = j then 1 else 0) :
    let P := fun (x : M) (v : TangentSpace I x) ↦ v + S.g x (u x) v • u x
    let h := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x v w + S.g x (u x) v * S.g x (u x) w
    let θ := fun x : M ↦ LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap
    let σ := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x (S.connection u x (P x v)) (P x w) - θ x / 3 * h x v w
    let σSq := fun x : M ↦ ∑ i : Fin 3, ∑ j : Fin 3, σ x (e x i) (e x j) ^ 2
    let convergence := ∀ (x : M) (v : TangentSpace I x),
      S.IsTimelike x v → 0 ≤ S.ricci x v v
    (∀ (γ : ℝ → M) (s : Set ℝ), IsOpen s → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s →
      (∀ t ∈ s, γ t ∈ U) →
      (∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        (ContinuousLinearMap.toSpanSingleton ℝ (u (γ t)))) →
      (∀ t ∈ s, HasDerivAt (fun r ↦ θ (γ r))
        (-(θ (γ t) ^ 2) / 3 - σSq (γ t) - S.ricci (γ t) (u (γ t)) (u (γ t))) t) ∧
      (convergence ∨ (∀ t ∈ s, 0 ≤ S.ricci (γ t) (u (γ t)) (u (γ t))) →
        (∀ t ∈ s, deriv (fun r ↦ θ (γ r)) t ≤ -(θ (γ t) ^ 2) / 3) ∧
        ∀ a b : ℝ, Icc a b ⊆ s → θ (γ a) < 0 → b - a < 3 / |θ (γ a)|)) := by
  intro P h θ σ σSq convergence γ s _hs _hγ hm hvel
  have hevol t (ht : t ∈ s) := ray_trace S hU hu hgeodesic (hm t ht) (hvel t ht)
  have hθ t (ht : t ∈ s) : HasDerivAt (fun r ↦ θ (γ r))
      (-(θ (γ t) ^ 2) / 3 - σSq (γ t) - S.ricci (γ t) (u (γ t)) (u (γ t))) t := by
    have hx := hm t ht
    have hsquare := shear_trace_square hdim (S.g (γ t)) (S.symm _) (u _) (e _) (hunit _ hx)
      (he _ hx).1 (he _ hx).2 (S.connection u _) (hgeodesic _ hx) (horthogonal _ hx)
    change LinearMap.trace ℝ (TangentSpace I (γ t)) ((S.connection u (γ t)).toLinearMap *
      (S.connection u (γ t)).toLinearMap) = θ (γ t) ^ 2 / 3 + σSq (γ t) at hsquare
    apply (hevol t ht).congr_deriv
    linarith only [hsquare]
  refine ⟨hθ, fun hr ↦ regular_bound hθ (fun t _ ↦ Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _) ?_⟩
  rcases hr with hc | hc
  · exact fun t ht ↦ hc _ _ (hfuture _ (hm t ht)).1
  · exact hc

/-! ## D. Metric symmetries of the tidal operator -/

omit [FiniteDimensional ℝ E] in
private lemma near_at_eventually {X : (y : M) → TangentSpace I y} {x : M} (h : smoothNear I X x) :
    ∀ᶠ y in 𝓝 x, CMDiffAt ∞ (T% X) y := by
  obtain ⟨s, hs, hx, hh⟩ := h
  exact eventually_of_mem (hs.mem_nhds hx) fun y hy ↦ hh.contMDiffAt (hs.mem_nhds hy)

private lemma near_bracket {X Y : (y : M) → TangentSpace I y} {x : M}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) : smoothNear I (mlieBracket I X Y) x := by
  let instInf : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let instMin : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  obtain ⟨U, ho, hx, hu⟩ := hX
  obtain ⟨V, hp, hy, hv⟩ := hY
  refine ⟨U ∩ V, ho.inter hp, ⟨hx, hy⟩, fun y h ↦ ?_⟩
  exact ((hu.contMDiffAt (ho.mem_nhds h.1)).mlieBracket_vectorField (m := ⊤)
    (hv.contMDiffAt (hp.mem_nhds h.2)) (by simp)).contMDiffWithinAt

private lemma nested_bracket_smul {X Y Z : (y : M) → TangentSpace I y} {x : M} {f : M → ℝ}
    (hY : smoothNear I Y x) (hZ : smoothNear I Z x) (hf : ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    mlieBracket I X (mlieBracket I Y (f • Z)) x =
      directional I X (directional I Y f) x • Z x + directional I Y f x • mlieBracket I X Z x +
      (directional I X f x • mlieBracket I Y Z x + f x • mlieBracket I X (mlieBracket I Y Z) x) :=
          by
  have he : ∀ᶠ y in 𝓝 x, mlieBracket I Y (f • Z) y =
      (directional I Y f • Z + f • mlieBracket I Y Z) y := by
    filter_upwards [hf, near_mdiff hZ] with y hy hz
    exact mlieBracket_smul_right (hy.mdifferentiableAt (by simp)) hz
  have hf' := hf.self_of_nhds.mdifferentiableAt (by simp)
  have hd := (smooth_directional hf.self_of_nhds (near_at hY)).mdifferentiableAt (by simp)
  have hz := (near_mdiff hZ).self_of_nhds
  have hb := (near_mdiff (near_bracket hY hZ)).self_of_nhds
  rw [EventuallyEq.mlieBracket_vectorField_eq (I := I) (EventuallyEq.rfl (f := X)) he,
    mlieBracket_add_right (hd.smul_section hz) (hf'.smul_section hb), mlieBracket_smul_right hd hz,
    mlieBracket_smul_right hf' hb]

private lemma scalar_commutator (S : Lorentzian.Spacetime I M) {X Y : (y : M) → TangentSpace I y}
    {x : M} {f : M → ℝ} (hX : smoothNear I X x) (hY : smoothNear I Y x)
    (hf : ∀ᶠ y in 𝓝 x, CMDiffAt ∞ f y) :
    directional I X (directional I Y f) x - directional I Y (directional I X f) x =
      directional I (mlieBracket I X Y) f x := by
  let instMin2 : IsManifold I (minSmoothness ℝ 2) M :=
      by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let instMin3 : IsManifold I (minSmoothness ℝ 3) M :=
      by rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let Z := S.timeOrientation
  have hZ : smoothNear I Z x := ⟨univ, isOpen_univ, mem_univ _,
      S.timeOrientation_contMDiff.contMDiffOn⟩
  have hX' := (near_at hX).of_le (show minSmoothness ℝ 2 ≤ ∞ by simp)
  have hY' := (near_at hY).of_le (show minSmoothness ℝ 2 ≤ ∞ by simp)
  have hZ' := (near_at hZ).of_le (show minSmoothness ℝ 2 ≤ ∞ by simp)
  have hJ := leibniz_identity_mlieBracket_apply hX' hY' hZ'
  have h := leibniz_identity_mlieBracket_apply hX' hY' ((hf.self_of_nhds.smul_section (near_at
      hZ)).of_le (by simp))
  rw [nested_bracket_smul hY hZ hf, nested_bracket_smul hX hZ hf,
    mlieBracket_smul_right (hf.self_of_nhds.mdifferentiableAt (by simp)) (near_mdiff
        hZ).self_of_nhds,
    hJ, smul_add] at h
  have hn : Z x ≠ 0 := by
    intro hz
    have hneg := S.timeOrientation_timelike x
    change S.g x (Z x) (Z x) < 0 at hneg
    simp [hz] at hneg
  have hz : (directional I X (directional I Y f) x - directional I Y (directional I X f) x -
      directional I (mlieBracket I X Y) f x) • Z x = 0 := by
    simp only [sub_smul]
    linear_combination (norm := abel) h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hn)

private lemma metric_act (S : Lorentzian.Spacetime I M) {x : M} (X : (y : M) → TangentSpace I y)
    {Y Z : (y : M) → TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    directional I X (fun y ↦ S.g y (Y y) (Z y)) x =
      S.g x (nabla S X Y x) (Z x) + S.g x (Y x) (nabla S X Z x) := S.metric_compatible Y Z x hY hZ _

private lemma metric_act_twice (S : Lorentzian.Spacetime I M) {x : M} (X : (y : M) →
    TangentSpace I y)
    {Y Z W : (y : M) → TangentSpace I y} (hY : smoothNear I Y x) (hZ : smoothNear I Z x) (hW :
        smoothNear I W x) :
    directional I X (directional I Y (fun y ↦ S.g y (Z y) (W y))) x =
      (S.g x (nabla S X (nabla S Y Z) x) (W x) + S.g x (nabla S Y Z x) (nabla S X W x)) +
      (S.g x (nabla S X Z x) (nabla S Y W x) + S.g x (Z x) (nabla S X (nabla S Y W) x)) := by
  let f y := S.g y (nabla S Y Z y) (W y)
  let g y := S.g y (Z y) (nabla S Y W y)
  have he : directional I Y (fun y ↦ S.g y (Z y) (W y)) =ᶠ[𝓝 x] f + g := by
    filter_upwards [near_mdiff hZ, near_mdiff hW] with y hz hw using metric_act S Y hz hw
  have hf : MDiffAt f x := (smooth_pair S (near_at (near_connection S hY hZ)) (near_at
      hW)).mdifferentiableAt (by simp)
  have hg : MDiffAt g x := (smooth_pair S (near_at hZ) (near_at (near_connection S hY
      hW))).mdifferentiableAt (by simp)
  calc
    _ = directional I X (f + g) x := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L (X x))
        (he.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
    _ = directional I X f x + directional I X g x := by simp [directional, mvfderiv_add hf hg]
    _ = _ := congrArg₂ (· + ·) (metric_act S X (near_mdiff (near_connection S hY hZ)).self_of_nhds
      (near_mdiff hW).self_of_nhds) (metric_act S X (near_mdiff hZ).self_of_nhds
      (near_mdiff (near_connection S hY hW)).self_of_nhds)

private lemma fieldR_metric (S : Lorentzian.Spacetime I M) {x : M} {X Y Z W : (y : M) →
    TangentSpace I y}
    (hX : smoothNear I X x) (hY : smoothNear I Y x) (hZ : smoothNear I Z x) (hW :
        smoothNear I W x) :
    S.g x (fieldR S X Y Z x) (W x) + S.g x (Z x) (fieldR S X Y W x) = 0 := by
  have h := scalar_commutator S hX hY (f := fun y ↦ S.g y (Z y) (W y)) (by
    filter_upwards [near_at_eventually hZ, near_at_eventually hW] with y hz hw using smooth_pair S
        hz hw)
  rw [metric_act_twice S X hY hZ hW, metric_act_twice S Y hX hZ hW,
    metric_act S (mlieBracket I X Y) (near_mdiff hZ).self_of_nhds (near_mdiff hW).self_of_nhds] at h
  simp only [fieldR, map_sub, sub_apply]
  linarith only [h]

private lemma tidal_selfAdjoint (S : Lorentzian.Spacetime I M) (x : M) (u v w : TangentSpace I x) :
    S.g x (tidal S x u v) w = S.g x (tidal S x u w) v := by
  let U := FiberBundle.extend E u
  let V := FiberBundle.extend E v
  let W := FiberBundle.extend E w
  have hu : smoothNear I U x := near_extend _
  have hv : smoothNear I V x := near_extend _
  have hw : smoothNear I W x := near_extend _
  have hxu : S.connection.extendCurvature x v u u = fieldR S V U U x := by
    simpa only [U, V, FiberBundle.extend_apply_self] using curvature_on_fields S hv hu hu
  have hyu : S.connection.extendCurvature x w u u = fieldR S W U U x := by
    simpa only [U, W, FiberBundle.extend_apply_self] using curvature_on_fields S hw hu hu
  rw [tidal_apply, tidal_apply, hxu, hyu]
  have h1 := fieldR_metric S hv hu hu hw
  have h2 := fieldR_metric S hw hu hu hv
  have h3 := fieldR_metric S hw hv hu hu
  rw [S.symm x (fieldR S W V U x)] at h3
  have h4 := congrArg (S.g x (U x)) (first_bianchi S hv hu hw)
  rw [fieldR_skew S U W V x] at h4
  simp only [map_add, map_neg, map_zero] at h4
  change S.g x (fieldR S V U U x) (W x) + _ = 0 at h1
  change S.g x (fieldR S W U U x) (V x) + _ = 0 at h2
  simp only [U, V, W, FiberBundle.extend_apply_self] at h1 h2 h3 h4 ⊢
  linarith only [h1, h2, h3, h4]

private lemma curv_cyclic (S : Lorentzian.Spacetime I M) (x : M) (u v w : TangentSpace I x) :
    S.connection.extendCurvature x u v w + S.connection.extendCurvature x v w u +
      S.connection.extendCurvature x w u v = 0 := by
  have h := first_bianchi S (near_extend u) (near_extend v) (near_extend w)
  simpa only [← curvature_on_fields S (near_extend u) (near_extend v) (near_extend w),
    ← curvature_on_fields S (near_extend v) (near_extend w) (near_extend u),
    ← curvature_on_fields S (near_extend w) (near_extend u) (near_extend v),
        FiberBundle.extend_apply_self] using h

private lemma curv_sum_one {ι : Type*} [Fintype ι] (S : Lorentzian.Spacetime I M) (x : M)
    (q : ι → ℝ) (F : ι → TangentSpace I x) (v w : TangentSpace I x) :
    S.connection.extendCurvature x (∑ i, q i • F i) v w = ∑ i, q i • S.connection.extendCurvature x
        (F i) v w := by
  let Y := FiberBundle.extend E v
  let Z := FiberBundle.extend E w
  let L := TensorialAt.mkHom (fun X ↦ fieldR S X Y Z x) x (fieldR_tensorial S Y (near_extend w))
  have hl (p : TangentSpace I x) : L p = S.connection.extendCurvature x p v w := by
    change fieldR S (FiberBundle.extend E p) Y Z x = _
    simpa only [Y, Z, FiberBundle.extend_apply_self] using (curvature_on_fields S (near_extend p)
        (near_extend v) (near_extend w)).symm
  simp only [← hl, map_sum, map_smul]

private lemma curv_sum_two {ι : Type*} [Fintype ι] (S : Lorentzian.Spacetime I M) (x : M)
    (u : TangentSpace I x) (q : ι → ℝ) (F : ι → TangentSpace I x) (w : TangentSpace I x) :
    S.connection.extendCurvature x u (∑ i, q i • F i) w = ∑ i, q i • S.connection.extendCurvature x
        u (F i) w := by
  rw [S.connection.extendCurvature_antisymm, curv_sum_one, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [S.connection.extendCurvature_antisymm x (F i) u, smul_neg, neg_neg]

private lemma curv_sum_three {ι : Type*} [Fintype ι] (S : Lorentzian.Spacetime I M) (x : M)
    (u v : TangentSpace I x) (q : ι → ℝ) (F : ι → TangentSpace I x) :
    S.connection.extendCurvature x u v (∑ i, q i • F i) = ∑ i, q i • S.connection.extendCurvature x
        u v (F i) := by
  have hh := curv_cyclic S x u v (∑ i, q i • F i)
  rw [curv_sum_two, curv_sum_one] at hh
  have h (i : ι) := congrArg (q i • ·) (curv_cyclic S x u v (F i))
  have hz := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ h i
  simp only [smul_add, smul_zero, Finset.sum_add_distrib, Finset.sum_const_zero] at hz
  linear_combination (norm := abel) hh - hz

private lemma smooth_field_curvature (S : Lorentzian.Spacetime I M) {U : Set M} (ho : IsOpen U)
    {X Y Z : (y : M) → TangentSpace I y}
    (hX : CMDiff[U] ∞ (T% X)) (hY : CMDiff[U] ∞ (T% Y)) (hZ : CMDiff[U] ∞ (T% Z)) :
    CMDiff[U] ∞ (T% (fun y ↦ S.connection.extendCurvature y (X y) (Y y) (Z y))) := by
  have hb : CMDiff[U] ∞ (T% (mlieBracket I X Y)) := fun y hy ↦ (near_at
    (near_bracket (x := y) ⟨U, ho, hy, hX⟩ ⟨U, ho, hy, hY⟩)).contMDiffWithinAt
  have h := ((smooth_local_connection S ho hX (smooth_local_connection S ho hY hZ)).sub_section
    (smooth_local_connection S ho hY (smooth_local_connection S ho hX hZ))).sub_section
        (smooth_local_connection S ho hb hZ)
  apply h.congr
  exact fun y hy ↦ congrArg (TotalSpace.mk y) (curvature_on_fields S ⟨U, ho, hy, hX⟩ ⟨U, ho, hy,
      hY⟩ ⟨U, ho, hy, hZ⟩)

private lemma expanded_curv_pair {ι : Type*} [Fintype ι] (S : Lorentzian.Spacetime I M) (x : M)
    (F : ι → TangentSpace I x) (a b c d : ι → ℝ) :
    S.g x (S.connection.extendCurvature x (∑ i, a i • F i) (∑ j, b j • F j) (∑ k, c k • F k)) (∑ l,
        d l • F l) =
      ∑ l, d l * (∑ i, a i * (∑ k, c k * (∑ j, b j * S.g x (S.connection.extendCurvature x (F i) (F
          j) (F k)) (F l)))) := by
  rw [curv_sum_one]
  simp only [curv_sum_two, curv_sum_three, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-! ## E. Parallel transport on a compact interval -/

variable (I) in
/-- Smooth vectors along a velocity curve, with derivatives restricted to the parameter set. -/
private def alongSmooth (c : ℝ → TangentBundle I M) (J : (r : ℝ) → TangentSpace I (c r).proj) (s :
    Set ℝ) :=
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ (fun r ↦ TotalSpace.mk' E (c r).proj (J r)) s

/-- The covariant derivative along the curve vanishes, tested against ambient fields. -/
private def parallelOn (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (J : (r : ℝ) → TangentSpace I (c r).proj) (s : Set ℝ) :=
  ∀ t ∈ s, ∀ W : (y : M) → TangentSpace I y, MDiffAt (T% W) (c t).proj →
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J r) (W (c r).proj))
      (S.g (c t).proj (J t) (S.connection W (c t).proj (c t).snd)) s t

private lemma par_mono {S : Lorentzian.Spacetime I M} {c : ℝ → TangentBundle I M}
    {J : (r : ℝ) → TangentSpace I (c r).proj} {s s' : Set ℝ} (hp : parallelOn S c J s) (h :
        s' ⊆ s) :
    parallelOn S c J s' := fun t ht W hW ↦ (hp t (h ht) W hW).mono h

omit [FiniteDimensional ℝ E] in
private lemma coeff_along_eq {ι : Type*} (e : Trivialization E (TotalSpace.proj :
    TangentBundle I M → M))
    [MemTrivializationAtlas e] (b : Basis ι ℝ E) {p : M} (hp : p ∈ e.baseSet) (v :
        TangentSpace I p) (i : ι) :
    e.localFrameCoeff I b i p v = b.repr (e ⟨p, v⟩).2 i := by
  simpa only [FiberBundle.extend_apply_self] using e.localFrameCoeff_eq_coeff (s :=
      FiberBundle.extend E v) (b := b) hp (i := i)

private lemma smooth_coeff_along {ι : Type*} (e : Trivialization E (TotalSpace.proj :
    TangentBundle I M → M))
    [MemTrivializationAtlas e] (b : Basis ι ℝ E) {s : Set ℝ} (c : ℝ → TangentBundle I M)
    (J : (r : ℝ) → TangentSpace I (c r).proj) (hJ : alongSmooth I c J s)
    (he : ∀ r ∈ s, (c r).proj ∈ e.baseSet) (i : ι) :
    ContDiffOn ℝ ∞ (fun r ↦ e.localFrameCoeff I b i (c r).proj (J r)) s := by
  have h : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun r ↦ (e ⟨(c r).proj, J r⟩).2) s :=
    (e.contMDiffOn_iff (f := fun r ↦ TotalSpace.mk' E (c r).proj (J r)) (fun r hr ↦
        e.mem_source.mpr (he r hr)) |>.mp hJ).2
  exact ((b.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn h.contDiffOn).congr
    (fun r hr ↦ coeff_along_eq e b (he r hr) (J r) i)

omit [FiniteDimensional ℝ E] in
private lemma frame_decompose {ι : Type*} [Fintype ι] (e : Trivialization E (TotalSpace.proj :
    TangentBundle I M → M))
    [MemTrivializationAtlas e] (b : Basis ι ℝ E) {p : M} (hp : p ∈ e.baseSet) (v :
        TangentSpace I p) :
    v = ∑ i, e.localFrameCoeff I b i p v • e.localFrame b i p := by
  simpa only [FiberBundle.extend_apply_self] using e.eq_sum_localFrameCoeff_smul (I := I) (b :=
      b) (s := FiberBundle.extend E v) hp

/-- Connection coefficients along the curve in a local tangent frame. -/
private def timeConnection {ι : Type*} (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (t : ℝ) (i j : ι) : ℝ :=
  e.localFrameCoeff I b i (c t).proj (S.connection (e.localFrame b j) (c t).proj (c t).snd)

private lemma timeConnection_smooth {ι : Type*} [Finite ι] (S : Lorentzian.Spacetime I M)
    (c : ℝ → TangentBundle I M) {s : Set ℝ} (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (he : ∀ r ∈ s, (c r).proj ∈ e.baseSet) (i j : ι) :
    ContDiffOn ℝ ∞ (fun r ↦ timeConnection S c e b r i j) s := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let p r := (c r).proj
  let F := e.localFrame b
  let coord := e.localFrameCoeff I b
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ p s := (Bundle.contMDiff_proj (TangentSpace
      I)).comp_contMDiffOn hc
  have hF k : CMDiff[e.baseSet] ∞ (T% (F k)) := e.contMDiffOn_localFrame_baseSet ∞ b k
  have hg k := (contMDiffOn_baseSet_localFrameCoeff b (smooth_local_connection S e.open_baseSet
      (hF k) (hF j)) i).comp hp he
  have hh : ContDiffOn ℝ ∞ (fun r ↦ ∑ k, coord k (p r) (c r).snd * coord i (p r) (S.connection (F
      j) (p r) (F k (p r)))) s :=
    ContDiffOn.sum (fun k _ ↦ (smooth_coeff_along e b c (fun r ↦ (c r).snd) hc he k).mul ((hg
        k).contDiffOn))
  apply hh.congr
  intro r hr
  change coord i (p r) (S.connection (F j) (p r) (c r).snd) = _
  conv_lhs => rw [frame_decompose e b (he r hr) (c r).snd]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

private lemma exists_linear_coords {ι : Type*} [Fintype ι] {a b : ℝ} (hab : a ≤ b)
    {G : ℝ → Matrix ι ι ℝ} (hG : ∀ i j, ContinuousOn (fun t ↦ G t i j) (Icc a b)) (z : ι → ℝ) :
    ∃ q : ℝ → ι → ℝ, q a = z ∧ ∀ t ∈ Icc a b, ∀ i,
      HasDerivWithinAt (fun r ↦ q r i) (-((G t *ᵥ q t) i)) (Icc a b) t := by
  classical
  let L : Matrix ι ι ℝ →ₗ[ℝ] ((ι → ℝ) →L[ℝ] (ι → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (Matrix.mulVecBilin ℝ ℝ)
  have hmat : ContinuousOn G (Icc a b) := continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr (hG i)
  let A := IccExtend hab (fun t : Icc a b ↦ -(L (G t)))
  have hc : Continuous A := continuous_IccExtend_iff.mpr (L.toContinuousLinearMap.continuous.comp
    (continuousOn_iff_continuous_domRestrict.mp hmat)).neg
  obtain ⟨q, hq, hd⟩ := (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap A a z hc).exists
  refine ⟨q, hq, fun t ht i ↦ ?_⟩
  have HH := hasDerivAt_pi.mp (hd t) i
  simpa only [A, IccExtend_of_mem _ _ ht, neg_apply, Pi.neg_apply] using! HH.hasDerivWithinAt (s :=
      Icc a b)

private lemma vector_balance {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (F C : ι → V) (G : Matrix ι ι ℝ) (q : ι → ℝ) (h : ∀ j, C j = ∑ i, G i j • F i) :
    (∑ i, (-((G *ᵥ q) i)) • F i) + ∑ j, q j • C j = 0 := by
  simp only [h, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun j i ↦ (q j * G i j) • F i)]
  simp only [← Finset.sum_smul, Matrix.mulVec, dotProduct, mul_comm (q _), neg_smul,
    Finset.sum_neg_distrib, neg_add_cancel]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma parallel_sum_pair {ι : Type*} [Fintype ι] {c : ℝ → TangentBundle I M}
    {s : Set ℝ} {t : ℝ} (F : ι → (r : ℝ) → TangentSpace I (c r).proj)
    (C : ι → TangentSpace I (c t).proj) (q : ℝ → ι → ℝ) (d : ι → ℝ)
    (L : (r : ℝ) → TangentSpace I (c r).proj →L[ℝ] ℝ) (P : TangentSpace I (c t).proj →L[ℝ] ℝ)
    (hF : ∀ i, HasDerivWithinAt (fun r ↦ L r (F i r)) (P (F i t) + L t (C i)) s t)
    (hq : ∀ i, HasDerivWithinAt (fun r ↦ q r i) (d i) s t)
    (hB : (∑ i, d i • F i t) + ∑ i, q t i • C i = 0) :
    HasDerivWithinAt (fun r ↦ L r (∑ i, q r i • F i r)) (P (∑ i, q t i • F i t)) s t := by
  have hh := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hq i).fun_mul (hF i))
  simp only [map_sum, map_smul, smul_eq_mul]
  apply hh.congr_deriv
  have he := congrArg (L t) hB
  simp only [map_add, map_sum, map_smul, smul_eq_mul, map_zero] at he
  simp only [mul_add, Finset.sum_add_distrib]
  linarith only [he]

private lemma chart_transport (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    {a b : ℝ} (hab : a ≤ b)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c (Icc a b))
    (hγ : S.IsGeodesicVelocityCurveOn c (Icc a b)) {ι : Type*} [Finite ι]
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (basis : Basis ι ℝ E) (he : ∀ r ∈ Icc a b, (c r).proj ∈ e.baseSet) (v :
        TangentSpace I (c a).proj) :
    ∃ J : (r : ℝ) → TangentSpace I (c r).proj, J a = v ∧ parallelOn S c J (Icc a b) ∧
      ∀ Z : (r : ℝ) → TangentSpace I (c r).proj, parallelOn S c Z (Icc a b) → ∀ r ∈ Icc a b,
        S.g (c r).proj (Z r) (J r) = S.g (c a).proj (Z a) v := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let p r := (c r).proj
  let F := e.localFrame basis
  let G : ℝ → Matrix ι ι ℝ := fun r ↦ Matrix.of (timeConnection S c e basis r)
  let z i := e.localFrameCoeff I basis i (p a) v
  obtain ⟨q, ha, hd⟩ := exists_linear_coords (G := G) hab
    (fun i j ↦ (timeConnection_smooth S c hc e basis he i j).continuousOn) z
  let J (r : ℝ) := ∑ i, q r i • F i (p r)
  have hj : J a = v := by simpa only [J, ha] using! (frame_decompose e basis
      (he a (left_mem_Icc.mpr hab)) v).symm
  have balance t (ht : t ∈ Icc a b) := vector_balance (fun i ↦ F i (p t))
    (fun i ↦ S.connection (F i) (p t) (c t).snd) (G t) (q t)
    (fun i ↦ frame_decompose e basis (he t ht) (S.connection (F i) (p t) (c t).snd))
  have hf t (ht : t ∈ Icc a b) i : MDiffAt (T% (F i)) (p t) :=
    (contMDiffAt_localFrame_of_mem 1 _ basis i (he t ht)).mdifferentiableAt one_ne_zero
  refine ⟨J, hj, ?_, ?_⟩
  · intro t ht W hW
    have H := parallel_sum_pair (fun i r ↦ F i (p r)) _ q _ (fun r ↦ S.g (p r) (W (p r)))
      (S.g (p t) (S.connection W (p t) (c t).snd))
      (fun i ↦ metric_pairing_along S (hγ.hasMFDerivWithinAt_proj t ht) hW (hf t ht i))
      (hd t ht) (balance t ht)
    simpa only [S.symm _ (W _), S.symm _ (S.connection W _ _)] using! H
  · intro Z hZ
    let f r := S.g (p r) (Z r) (J r)
    have dh t (ht : t ∈ Icc a b) : HasDerivWithinAt f 0 (Icc a b) t := by
      have H := parallel_sum_pair (fun i r ↦ F i (p r)) _ q _ (fun r ↦ S.g (p r) (Z r)) 0
        (fun i ↦ by simpa using hZ t ht (F i) (hf t ht i)) (hd t ht) (balance t ht)
      simpa only [zero_apply, f, J] using! H
    intro r hr
    have hh := constant_of_has_deriv_right_zero (f := f) (fun t ht ↦ (dh t ht).continuousWithinAt)
      (fun t ht ↦ (dh t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) r hr
    simpa only [f, hj] using hh

private lemma par_congr {S : Lorentzian.Spacetime I M} {c : ℝ → TangentBundle I M}
    {X Y : (r : ℝ) → TangentSpace I (c r).proj} {s : Set ℝ} (hX : parallelOn S c X s)
    (he : ∀ r ∈ s, Y r = X r) : parallelOn S c Y s := by
  intro t ht W hW
  rw [he t ht]
  exact (hX t ht W hW).congr_of_mem (fun r hr ↦ by rw [he r hr]) ht

private lemma par_join {S : Lorentzian.Spacetime I M} {c : ℝ → TangentBundle I M} {a k b : ℝ}
    {J : (r : ℝ) → TangentSpace I (c r).proj} (hak : a ≤ k) (hkb : k ≤ b)
    (hL : parallelOn S c J (Icc a k)) (hR : parallelOn S c J (Icc k b)) : parallelOn S c J (Icc a
        b) := by
  intro t ht W hW
  rcases lt_trichotomy t k with h | rfl | h
  · apply (hL t ⟨ht.1, h.le⟩ W hW).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with r hr hrk
        using ⟨hr.1, hrk.le⟩
  · rw [← Icc_union_Icc_eq_Icc hak hkb]
    exact (hL t ⟨hak, le_rfl⟩ W hW).union (hR t ⟨le_rfl, hkb⟩ W hW)
  · apply (hR t ⟨h.le, ht.2⟩ W hW).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with r hr hkr
        using ⟨hkr.le, hr.2⟩

/-- A parallel field starting from `v` that preserves its pairings with other parallel fields. -/
private def isTransport (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) (a b : ℝ)
    (v : TangentSpace I (c a).proj) (J : (r : ℝ) → TangentSpace I (c r).proj) : Prop :=
  J a = v ∧ parallelOn S c J (Icc a b) ∧ ∀ Z : (r : ℝ) → TangentSpace I (c r).proj,
    parallelOn S c Z (Icc a b) → ∀ r ∈ Icc a b, S.g (c r).proj (Z r) (J r) = S.g (c a).proj (Z a) v

private lemma extend_transport {S : Lorentzian.Spacetime I M} {c : ℝ → TangentBundle I M} {a k b :
    ℝ}
    {v : TangentSpace I (c a).proj} {X Y : (r : ℝ) → TangentSpace I (c r).proj}
    (hak : a ≤ k) (hkb : k ≤ b) (hX : isTransport S c a k v X) (hY : isTransport S c k b (X k) Y) :
    ∃ J, isTransport S c a b v J := by
  let J r := if r ≤ k then X r else Y r
  have hL r (hr : r ∈ Icc a k) : J r = X r := ite_eq_left hr.2
  have hR r (hr : r ∈ Icc k b) : J r = Y r := by
    rcases hr.1.eq_or_lt with rfl | h
    · simp [J, hY.1]
    · exact ite_eq_right (not_le.mpr h)
  refine ⟨J, (hL a ⟨le_rfl, hak⟩).trans hX.1, par_join hak hkb (par_congr hX.2.1 hL) (par_congr
      hY.2.1 hR), ?_⟩
  intro Z hz r hr
  have hzL := par_mono hz (Icc_subset_Icc_right hkb)
  have hzR := par_mono hz (Icc_subset_Icc_left hak)
  rcases le_total r k with h | h
  · rw [hL r ⟨hr.1, h⟩]
    exact hX.2.2 Z hzL r ⟨hr.1, h⟩
  · rw [hR r ⟨h, hr.2⟩, hY.2.2 Z hzR r ⟨h, hr.2⟩]
    exact hX.2.2 Z hzL k ⟨hak, le_rfl⟩

private lemma global_transport (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {a b : ℝ}
    (hab : a ≤ b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c (Icc a b))
    (hγ : S.IsGeodesicVelocityCurveOn c (Icc a b)) (v : TangentSpace I (c a).proj) :
    ∃ J, isTransport S c a b v J := by
  classical
  let p r := (c r).proj
  let cover (y : M) : Set (Icc a b) := {r | p r ∈ (trivializationAt E (TangentSpace I) y).baseSet}
  have hp : ContinuousOn p (Icc a b) := (FiberBundle.continuous_proj E (TangentSpace
      I)).comp_continuousOn hc.continuousOn
  obtain ⟨τ, hstart, hmono, ⟨N, hN⟩, hpart⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c :=
      cover)
    (fun y ↦ (trivializationAt E (TangentSpace I) y).open_baseSet.preimage
        (continuousOn_iff_continuous_domRestrict.mp hp))
    (fun r _ ↦ mem_iUnion.mpr ⟨p r, FiberBundle.mem_baseSet_trivializationAt' _⟩)
  suffices h : ∀ n, ∃ J, isTransport S c a (τ n) v J by simpa only [hN N le_rfl] using h N
  intro n
  induction n with
  | zero =>
    rw [hstart]
    let J (r : ℝ) := FiberBundle.extend E v (p r)
    refine ⟨J, FiberBundle.extend_apply_self .., ?_, ?_⟩
    · intro t ht W hW
      obtain rfl : t = a := ht.2.antisymm ht.1
      rw [Icc_self]
      exact HasFDerivWithinAt.singleton
    · intro Z _ r hr
      obtain rfl : r = a := hr.2.antisymm hr.1
      simp [J, p]
  | succ n ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨y, hy⟩ := hpart n
    let e := trivializationAt E (TangentSpace I) y
    have hsub : Icc (τ n : ℝ) (τ (n+1) : ℝ) ⊆ Icc a b := Icc_subset_Icc (τ n).2.1 (τ (n+1)).2.2
    have hg : S.IsGeodesicVelocityCurveOn c (Icc (τ n : ℝ) (τ (n+1) : ℝ)) :=
      ⟨fun t ht ↦ (hγ.1 t (hsub ht)).mono hsub, fun t ht W hw ↦ (hγ.2 t (hsub ht) W hw).mono hsub⟩
    obtain ⟨Y, hY⟩ := chart_transport S c (hmono (Nat.le_succ n)) (hc.mono hsub) hg e
        (Module.finBasis ℝ E)
      (fun r hr ↦ hy (show (⟨r, hsub hr⟩ : Icc a b) ∈ Icc (τ n) (τ (n+1)) from hr)) (X (τ n))
    exact extend_transport (τ n).2.1 (hmono (Nat.le_succ n)) hX (show isTransport S c (τ n) (τ
        (n+1)) (X (τ n)) Y from hY)

private lemma chart_neighborhood {p : ℝ → M} {s : Set ℝ} {t : ℝ} (hp : ContinuousWithinAt p s t)
    {U : Set M} (hU : U ∈ 𝓝 (p t)) : ∃ O : Set ℝ, IsOpen O ∧ t ∈ O ∧ MapsTo p (s ∩ O) U := by
  obtain ⟨V, hV, h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hp hU)
  exact ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV, fun _ hr ↦
      h ⟨interior_subset hr.2, hr.1⟩⟩

private lemma ode_smooth_coords {ι : Type*} [Fintype ι] {z : ℝ → ι → ℝ} {A : ℝ → ι → ι → ℝ}
    {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (hA : ∀ i j, ContDiffOn ℝ ∞ (fun t ↦ A t i j) s)
    (hz : ∀ r ∈ s, ∀ i, HasDerivWithinAt (fun t ↦ z t i) (∑ j, A r i j * z r j) s r) :
    ∀ i, ContDiffOn ℝ ∞ (fun r ↦ z r i) s := by
  have hreg (n : ℕ) : ∀ i, ContDiffOn ℝ n (fun t ↦ z t i) s := by
    induction n with
    | zero => exact fun i ↦ contDiffOn_zero.mpr fun r hr ↦ (hz r hr i).continuousWithinAt
    | succ n ih =>
      intro i
      refine (contDiffOn_succ_iff_derivWithin (n := (n : ℕ∞ω)) hs).mpr
        ⟨fun r hr ↦ (hz r hr i).differentiableWithinAt, by simp, ?_⟩
      apply ContDiffOn.congr (f := fun t ↦ ∑ j, A t i j * z t j)
      · exact ContDiffOn.sum fun j _ ↦ ((contDiffOn_infty.mp (hA i j)) n).mul (ih j)
      · exact fun r hr ↦ (hz r hr i).derivWithin (hs r hr)
  exact fun i ↦ contDiffOn_infty.mpr fun n ↦ hreg n i

private lemma smooth_parallel_in_chart {ι : Type*} [Finite ι]
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (he : ∀ r ∈ s, (c r).proj ∈ e.baseSet) (J : (r : ℝ) →
        TangentSpace I (c r).proj)
    (hJ : parallelOn S c J s) : alongSmooth I c J s := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let p r := (c r).proj
  let F := e.localFrame b
  let z r i := S.g (p r) (J r) (F i (p r))
  let q r i := e.localFrameCoeff I b i (p r) (J r)
  let A r := Matrix.of fun i j ↦ S.g (p r) (F i (p r)) (F j (p r))
  let G := timeConnection S c e b
  have hbase : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ p s := (Bundle.contMDiff_proj (TangentSpace
      I)).comp_contMDiffOn hc
  have hF r (hr : r ∈ s) i : CMDiffAt ∞ (T% (F i)) (p r) := contMDiffAt_localFrame_of_mem ∞ _ b i
      (he r hr)
  have dz r (hr : r ∈ s) i : HasDerivWithinAt (fun t ↦ z t i) (∑ j, G r j i * z r j) s r := by
    apply (hJ r hr (F i) ((hF r hr i).mdifferentiableAt (by simp))).congr_deriv
    conv_lhs => arg 2; rw [frame_decompose e b (he r hr) (S.connection (F i) (p r) (c r).snd)]
    simp only [map_sum, map_smul, smul_eq_mul]
    rfl
  have hz := ode_smooth_coords hs (fun i j ↦ timeConnection_smooth S c hc e b he j i) dz
  have hA i j : ContDiffOn ℝ ∞ (fun r ↦ A r i j) s := by
    apply ContMDiffOn.contDiffOn
    exact fun r hr ↦ (smooth_pair S (hF r hr i) (hF r hr j)).comp_contMDiffWithinAt r (hbase r hr)
  have hn r (hr : r ∈ s) : (A r).det ≠ 0 := by
    have hh := gram_det_ne_zero (S.g (p r)) (fun v h ↦ S.toLorentzianMetric.nondegenerate _ v
      (fun w ↦ (S.symm _ _ _).trans (h w))) (e.basisAt b (he r hr))
    have hmem : p r ∈ e.baseSet := he r hr
    simpa only [A, F, e.localFrame_apply_of_mem_baseSet b hmem] using hh
  have eqn r (hr : r ∈ s) : A r *ᵥ q r = z r := by
    ext i
    have h := congrArg (S.g (p r) (F i (p r))) (frame_decompose e b (he r hr) (J r))
    rw [S.symm (p r) (F i (p r)) (J r)] at h
    simpa only [A, q, z, F, Matrix.mulVec, dotProduct, Matrix.of_apply, map_sum, map_smul,
        smul_eq_mul, mul_comm] using! h.symm
  have hq i : ContDiffOn ℝ ∞ (fun t ↦ q t i) s := fun r hr ↦
    (smooth_linear_solve (I := 𝓘(ℝ, ℝ)) hr (fun j k ↦ (hA j k r hr).contMDiffWithinAt)
      (fun j ↦ (hz j r hr).contMDiffWithinAt) (hn r hr) (eventually_of_mem self_mem_nhdsWithin eqn)
      i).contDiffWithinAt
  unfold alongSmooth
  rw [e.contMDiffOn_iff (f := fun r ↦ TotalSpace.mk' E (p r) (J r)) (he := fun r hr ↦
      e.mem_source.mpr (he r hr))]
  refine ⟨hbase, ContDiffOn.contMDiffOn ?_⟩
  apply ContDiffOn.congr (f := fun r ↦ ∑ i, q r i • b i)
  · exact ContDiffOn.sum fun i _ ↦ (hq i).smul contDiffOn_const
  · intro r hr
    have hcq (i : ι) : q r i = b.repr (e ⟨p r, J r⟩).2 i := coeff_along_eq e b (he r hr) (J r) i
    change (e ⟨p r, J r⟩).2 = ∑ i, q r i • b i
    simp only [hcq, b.sum_repr]

private lemma smooth_parallel (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s)
    {J : (r : ℝ) → TangentSpace I (c r).proj} (hJ : parallelOn S c J s) : alongSmooth I c J s := by
  classical
  intro r hr
  let e := trivializationAt E (TangentSpace I) (c r).proj
  have hp := (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hc
  obtain ⟨O, ho, hro, he⟩ := chart_neighborhood ((hp r hr).continuousWithinAt)
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
  exact ((smooth_parallel_in_chart S c (hs.inter ho) (hc.mono inter_subset_left) e
    (Module.finBasis ℝ E) he J (par_mono hJ inter_subset_left)) r ⟨hr, hro⟩).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hro)))

private lemma smooth_curv_pair_chart {ι : Type*} [Finite ι]
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {s : Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s)
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (b : Basis ι ℝ E) (he : ∀ r ∈ s, (c r).proj ∈ e.baseSet)
    (X Y Z W : (r : ℝ) → TangentSpace I (c r).proj) (hX : alongSmooth I c X s) (hY :
        alongSmooth I c Y s)
    (hZ : alongSmooth I c Z s) (hW : alongSmooth I c W s) :
    ContDiffOn ℝ ∞ (fun r ↦ S.g (c r).proj (S.connection.extendCurvature (c r).proj (X r) (Y r) (Z
        r)) (W r)) s := by
  classical
  let instFintype : Fintype ι := Fintype.ofFinite ι
  let p r := (c r).proj
  let F := e.localFrame b
  let T y i j k l := S.g y (S.connection.extendCurvature y (F i y) (F j y) (F k y)) (F l y)
  let C (J : (r : ℝ) → TangentSpace I (c r).proj) r i := e.localFrameCoeff I b i (p r) (J r)
  have hp : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ p s := (Bundle.contMDiff_proj (TangentSpace
      I)).comp_contMDiffOn hc
  have hF i : CMDiff[e.baseSet] ∞ (T% (F i)) := e.contMDiffOn_localFrame_baseSet ∞ b i
  have hT i j k l : ContDiffOn ℝ ∞ (fun r ↦ T (p r) i j k l) s := by
    apply ContMDiffOn.contDiffOn
    intro r hr
    have hx := e.open_baseSet.mem_nhds (he r hr)
    exact (smooth_pair S ((smooth_field_curvature S e.open_baseSet (hF i) (hF j)
        (hF k)).contMDiffAt hx)
      ((hF l).contMDiffAt hx)).comp_contMDiffWithinAt r (hp r hr)
  let expr r := ∑ l, C W r l * (∑ i, C X r i * (∑ k, C Z r k * (∑ j, C Y r j * T (p r) i j k l)))
  have hC (J : (r : ℝ) → TangentSpace I (c r).proj) (hJ : alongSmooth I c J s) i : ContDiffOn ℝ ∞
      (fun r ↦ C J r i) s :=
    smooth_coeff_along e b c J hJ he i
  have hE : ContDiffOn ℝ ∞ expr s := ContDiffOn.sum fun l _ ↦ (hC W hW l).mul
    (ContDiffOn.sum fun i _ ↦ (hC X hX i).mul (ContDiffOn.sum fun k _ ↦ (hC Z hZ k).mul
      (ContDiffOn.sum fun j _ ↦ (hC Y hY j).mul (hT i j k l))))
  apply hE.congr
  intro r hr
  have hh := expanded_curv_pair S (p r) (fun i ↦ F i (p r)) (C X r) (C Y r) (C Z r) (C W r)
  have eqn (J : (r : ℝ) → TangentSpace I (c r).proj) : ∑ i, C J r i • F i (p r) = J r :=
    (frame_decompose e b (he r hr) (J r)).symm
  simpa only [eqn] using! hh

private lemma smooth_tidal_pair (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) {s :
    Set ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s)
    (X W : (r : ℝ) → TangentSpace I (c r).proj) (hX : alongSmooth I c X s) (hW :
        alongSmooth I c W s) :
    ContDiffOn ℝ ∞ (fun r ↦ S.g (c r).proj (tidal S (c r).proj (c r).snd (X r)) (W r)) s := by
  classical
  simp only [tidal_apply]
  intro r hr
  let e := trivializationAt E (TangentSpace I) (c r).proj
  have hp := (Bundle.contMDiff_proj (TangentSpace I)).comp_contMDiffOn hc
  obtain ⟨O, ho, hro, he⟩ := chart_neighborhood ((hp r hr).continuousWithinAt)
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' _))
  have hh := smooth_curv_pair_chart S c (hc.mono inter_subset_left) e (Module.finBasis ℝ E) he
    X (fun t ↦ (c t).snd) (fun t ↦ (c t).snd) W (ContMDiffOn.mono hX inter_subset_left)
    (hc.mono inter_subset_left) (hc.mono inter_subset_left) (ContMDiffOn.mono hW inter_subset_left)
  exact (hh r ⟨hr, hro⟩).mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hro)))

/-! ## F. The spatial matrix Jacobi equation -/

/-- The three-dimensional spatial matrix representation. -/
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private lemma jacobi_inverse {Y : ℝ → Mat} {D : Mat} {t : ℝ} {s : Set ℝ}
    (hY : HasDerivWithinAt Y D s t) (hd : (Y t).det ≠ 0) :
    HasDerivWithinAt (fun r ↦ (Y r)⁻¹) (-((Y t)⁻¹ * D * (Y t)⁻¹)) s t := by
  have hu := (Y t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
  have H := (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivWithinAt_of_eq t hY
      hu.unit_spec.symm
  simpa [Function.comp_def, nonsing_inv_eq_ringInverse, ContinuousLinearMap.mulLeftRight_apply,
    ← Ring.inverse_unit] using! H

private lemma wronskian_constant {Y D K : ℝ → Mat} {a b : ℝ}
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (D t) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (-(K t * Y t)) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, (K t)ᵀ = K t)
    (h0 : (D a)ᵀ * Y a = (Y a)ᵀ * D a) :
    ∀ t ∈ Icc a b, (D t)ᵀ * Y t = (Y t)ᵀ * D t := by
  let W t := (D t)ᵀ * Y t - (Y t)ᵀ * D t
  let trn := (transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have hdW (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt W 0 (Icc a b) t := by
    have hdT : HasDerivWithinAt (fun r ↦ (D r)ᵀ) (-(K t * Y t))ᵀ (Icc a b) t :=
      trn.hasFDerivAt.comp_hasDerivWithinAt t (hD t ht)
    have hyT : HasDerivWithinAt (fun r ↦ (Y r)ᵀ) (D t)ᵀ (Icc a b) t :=
      trn.hasFDerivAt.comp_hasDerivWithinAt t (hY t ht)
    have h := (hdT.fun_mul (hY t ht)).fun_sub (hyT.fun_mul (hD t ht))
    simpa [W, transpose_mul, hK t ht, Matrix.mul_assoc, sub_eq_add_neg, add_comm,
      add_left_comm, add_assoc] using! h
  intro t ht
  have hw := constant_of_has_deriv_right_zero (f := W)
    (fun r hr ↦ (hdW r hr).continuousWithinAt)
    (fun r hr ↦ (hdW r (mem_Icc_of_Ico hr)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hr)) t ht
  exact sub_eq_zero.mp (hw.trans (sub_eq_zero.mpr h0))

set_option maxHeartbeats 900000 in
-- The derivative of the inverse crosses the two real matrix norm instances.
private lemma matrix_riccati {Y D : ℝ → Mat} {K : Mat} {s : Set ℝ} {t : ℝ}
    (hY : HasDerivWithinAt Y (D t) s t) (hD : HasDerivWithinAt D (-(K * Y t)) s t)
    (hd : (Y t).det ≠ 0) :
    let B := fun r ↦ D r * (Y r)⁻¹
    HasDerivWithinAt (fun r ↦ (B r).trace) (-K.trace - ((B t) ^ 2).trace) s t := by
  intro B
  have h := hD.fun_mul (jacobi_inverse hY hd)
  have hr : HasDerivWithinAt B (-K - B t ^ 2) s t := by
    have heq : -(K * Y t) * (Y t)⁻¹ + D t * -((Y t)⁻¹ * D t * (Y t)⁻¹) = -K - B t ^ 2 := by
      simp [B, pow_two, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
          sub_eq_add_neg]
    simpa only [heq] using! h
  let tr := (traceLinearMap (Fin 3) ℝ ℝ).toContinuousLinearMap
  have H : HasDerivWithinAt (fun r ↦ (B r).trace) ((-K - B t ^ 2).trace) s t :=
    tr.hasFDerivAt.comp_hasDerivWithinAt t hr
  simpa using H

private lemma matrix_focal {Y D K : ℝ → Mat} {a b θ₀ : ℝ} (hb : b = a + 3 / |θ₀|)
    (h₀ : θ₀ < 0) (hYa : Y a = 1) (hDa : (D a).trace = θ₀) (hsa : (D a)ᵀ = D a)
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (D t) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (-(K t * Y t)) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, (K t)ᵀ = K t) (hR : ∀ t ∈ Icc a b, 0 ≤ (K t).trace) :
    ∃ t ∈ Ioc a b, ∃ v ≠ 0, Y t *ᵥ v = 0 := by
  by_contra! hno
  have hdet t (ht : t ∈ Icc a b) : (Y t).det ≠ 0 := by
    rcases ht.1.eq_or_lt with rfl | h
    · simp [hYa]
    · intro hz
      obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
      exact hno t ⟨h, ht.2⟩ v hv he
  have hW := wronskian_constant hY hD hK (by simp [hYa, hsa])
  let B t := D t * (Y t)⁻¹
  let θ t := (B t).trace
  have hstart : θ a = θ₀ := by simp [θ, B, hYa, hDa]
  have hθ t (ht : t ∈ Icc a b) : HasDerivWithinAt θ (-(K t).trace - ((B t)^2).trace) (Icc a b) t :=
    matrix_riccati (hY t ht) (hD t ht) (hdet t ht)
  have hlt := riccati_sub_lt_of_neg (d := 3) (u := θ)
    (v := fun t ↦ -(K t).trace - ((B t)^2).trace) (by norm_num) (hstart.trans_lt h₀)
    (fun t ht ↦ (hθ t ht).continuousWithinAt)
    (fun t ht ↦ (hθ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) (by
      intro t ht
      have hm := Ioo_subset_Icc_self ht
      have hHerm : (B t).IsHermitian := isHermitian_iff_isSymm.mpr
        (transpose_mul_inv_eq_of_wronskian (hdet t hm) (hW t hm))
      have hdisp := hHerm.trace_dispersion_nonneg
      change -(K t).trace - ((B t)^2).trace ≤ -((B t).trace ^ 2) / 3
      norm_num at hdisp
      linarith [hR t hm])
  rw [hb, hstart, add_sub_cancel_left] at hlt
  exact lt_irrefl _ hlt
private lemma matrix_jacobi_ivp {K : ℝ → Mat} {a b : ℝ} (hab : a ≤ b)
    (hK : ContinuousOn K (Icc a b)) (A : Mat) :
    ∃ Y D : ℝ → Mat, Y a = 1 ∧ D a = A ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt Y (D t) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt D (-(K t * Y t)) (Icc a b) t := by
  let C := IccExtend hab (fun t : Icc a b ↦ K t)
  have hc : Continuous C := continuous_IccExtend_iff.mpr
      (continuousOn_iff_continuous_domRestrict.mp hK)
  let F := ContinuousLinearMap.fst ℝ Mat Mat
  let G := ContinuousLinearMap.snd ℝ Mat Mat
  let L (t : ℝ) : (Mat × Mat) →L[ℝ] (Mat × Mat) :=
    (ContinuousLinearMap.inl ℝ Mat Mat).comp G - (ContinuousLinearMap.inr ℝ Mat Mat).comp
      (((ContinuousLinearMap.mul ℝ Mat) (C t)).comp F)
  have hL : Continuous L := continuous_const.sub (continuous_const.clm_comp
    (((ContinuousLinearMap.mul ℝ Mat).continuous.comp hc).clm_comp continuous_const))
  obtain ⟨z, hz, hd⟩ := (ODE.existsUnique_hasDerivAt_eq_continuousLinearMap L a (1, A) hL).exists
  refine ⟨fun t ↦ (z t).1, fun t ↦ (z t).2, congrArg Prod.fst hz, congrArg Prod.snd hz, ?_, ?_⟩
  · intro t _
    have hh : HasDerivWithinAt (fun r ↦ (z r).1) ((z t).2 - 0) (Icc a b) t :=
      F.hasFDerivAt.comp_hasDerivWithinAt t (hd t).hasDerivWithinAt
    simpa using hh
  · intro t ht
    have hh : HasDerivWithinAt (fun r ↦ (z r).2) (0 - C t * (z t).1) (Icc a b) t :=
      G.hasFDerivAt.comp_hasDerivWithinAt t (hd t).hasDerivWithinAt
    simpa [C, IccExtend_of_mem _ _ ht] using hh

private lemma matrix_jacobi_smooth {K Y D : ℝ → Mat} {a b : ℝ}
    (hK : ContDiffOn ℝ ∞ K (Icc a b))
    (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (D t) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, HasDerivWithinAt D (-(K t * Y t)) (Icc a b) t) :
    ContDiffOn ℝ ∞ Y (Icc a b) ∧ ContDiffOn ℝ ∞ D (Icc a b) := by
  let f (t : ℝ) (z : Mat × Mat) := (z.2, -(K t * z.1))
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set (Mat × Mat))) :=
    contDiffOn_snd.snd.prodMk
      (((hK.comp contDiffOn_fst (prod_subset_preimage_fst _ _)).mul contDiffOn_snd.fst).neg)
  have h := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) (α := fun t ↦ (Y t, D t)) hf
    (fun t ht ↦ (hY t ht).prodMk (hD t ht)) (mapsTo_univ _ _)
  exact ⟨h.fst, h.snd⟩

private lemma spatial_jacobi_focusing {K : ℝ → Mat} {a θ₀ : ℝ} (A : Mat)
    (hθ : A.trace = θ₀) (h₀ : θ₀ < 0) (hA : Aᵀ = A)
    (hK : ContDiffOn ℝ ∞ K (Icc a (a + 3 / |θ₀|)))
    (hS : ∀ t ∈ Icc a (a + 3 / |θ₀|), (K t)ᵀ = K t)
    (hR : ∀ t ∈ Icc a (a + 3 / |θ₀|), 0 ≤ (K t).trace) :
    let b := a + 3 / |θ₀|
    ∃ Y D : ℝ → Mat, Y a = 1 ∧ D a = A ∧
      ContDiffOn ℝ ∞ Y (Icc a b) ∧ ContDiffOn ℝ ∞ D (Icc a b) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt Y (D t) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt D (-(K t * Y t)) (Icc a b) t) ∧
      ∃ t ∈ Ioc a b, ∃ v ≠ 0, Y t *ᵥ v = 0 := by
  intro b
  have hab : a < b := lt_add_of_pos_right _ (div_pos (by norm_num) (abs_pos.mpr h₀.ne))
  obtain ⟨Y, D, ha, hD₀, hY, hD⟩ := matrix_jacobi_ivp hab.le hK.continuousOn A
  obtain ⟨hsY, hsD⟩ := matrix_jacobi_smooth hK hY hD
  exact ⟨Y, D, ha, hD₀, hsY, hsD, hY, hD, matrix_focal rfl h₀ ha (hD₀ ▸ hθ)
    (hD₀ ▸ hA) hY hD hS hR⟩

/-! ## G. Timelike focal fields -/

@[expose] public section

/-- The Jacobi equation tested against differentiable ambient vector fields on a parameter set. -/
def timelikeJacobiFieldOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (J J' : (t : ℝ) → TangentSpace I (c t).proj) (s : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
    (fun t ↦ TotalSpace.mk' E (c t).proj (J t)) s ∧
  ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
    (fun t ↦ TotalSpace.mk' E (c t).proj (J' t)) s ∧
  ∀ t ∈ s, ∀ W : (x : M) → TangentSpace I x, MDiffAt (T% W) (c t).proj →
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J r) (W (c r).proj))
      (S.g (c t).proj (J' t) (W (c t).proj) +
        S.g (c t).proj (J t) (S.connection W (c t).proj (c t).snd)) s t ∧
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (J' r) (W (c r).proj))
      (-S.g (c t).proj
          (S.connection.extendCurvature (c t).proj (J t) (c t).snd (c t).snd)
          (W (c t).proj) +
        S.g (c t).proj (J' t) (S.connection W (c t).proj (c t).snd)) s t

-- The public predicate retains the boundaryless domain of the focal theorem. Its weak pairing
-- equations do not themselves use this instance; removing it would change the public signature.
attribute [nolint unusedArguments] timelikeJacobiFieldOn

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [I.Boundaryless] [FiniteDimensional ℝ E] in
private lemma smooth_frame_sum {p : ℝ → M} {s : Set ℝ}
    {F : Fin 3 → (t : ℝ) → TangentSpace I (p t)} {q : ℝ → Fin 3 → ℝ}
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun r ↦ TotalSpace.mk' E (p r) (F i r)) s)
    (hq : ∀ i, ContDiffOn ℝ ∞ (fun r ↦ q r i) s) :
    ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun r ↦ TotalSpace.mk' E (p r) (∑ i, q r i • F i r)) s := by
  intro t ht
  let e := trivializationAt E (TangentSpace I) (p t)
  have hp := (contMDiffWithinAt_totalSpace_iff.mp (hF 0 t ht)).1
  have htB : p t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have heq (r : ℝ) (hr : p r ∈ e.baseSet) :
      (e ⟨p r, ∑ i, q r i • F i r⟩).2 = ∑ i, q r i • (e ⟨p r, F i r⟩).2 := by
    simp only [← e.continuousLinearMapAt_apply_of_mem ℝ hr, map_sum, map_smul]
  rw [contMDiffWithinAt_totalSpace_iff]
  refine ⟨hp, ?_⟩
  have hterm i := ((hq i t ht).contMDiffWithinAt).smul ((contMDiffWithinAt_totalSpace_iff.mp
      (hF i t ht)).2)
  apply (ContMDiffWithinAt.sum (t := Finset.univ) (fun i _ ↦ hterm i)).congr_of_eventuallyEq
  · exact (hp.continuousWithinAt.eventually (e.open_baseSet.mem_nhds htB)).mono heq
  · exact heq t htB

omit [I.Boundaryless] in
private lemma frame_pairing_deriv (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (F : Fin 3 → (r : ℝ) → TangentSpace I (c r).proj) (s : Set ℝ) (t : ℝ)
    (W : (p : M) → TangentSpace I p) (q : ℝ → Fin 3 → ℝ) (z : Fin 3 → ℝ)
    (hq : ∀ i, HasDerivWithinAt (fun r ↦ q r i) (z i) s t)
    (hp : ∀ i, HasDerivWithinAt (fun r ↦ S.g (c r).proj (F i r) (W (c r).proj))
      (S.g (c t).proj (F i t) (S.connection W (c t).proj (c t).snd)) s t) :
    HasDerivWithinAt (fun r ↦ S.g (c r).proj (∑ i, q r i • F i r) (W (c r).proj))
      (S.g (c t).proj (∑ i, z i • F i t) (W (c t).proj) +
        S.g (c t).proj (∑ i, q t i • F i t) (S.connection W (c t).proj (c t).snd)) s t := by
  have he (r : ℝ) (v : Fin 3 → ℝ) (w : TangentSpace I (c r).proj) :
      S.g (c r).proj (∑ i, v i • F i r) w = ∑ i, v i * S.g (c r).proj (F i r) w := by
    rw [S.symm]
    simp [map_sum, map_smul, S.symm _ w]
  simpa only [he, Finset.sum_add_distrib] using
    HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hq i).fun_mul (hp i))

private lemma lift_jacobi (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M)
    (F : Fin 3 → (r : ℝ) → TangentSpace I (c r).proj) (s : Set ℝ)
    (hF : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞
      (fun r ↦ TotalSpace.mk' E (c r).proj (F i r)) s)
    (hp : ∀ t ∈ s, ∀ W : (p : M) → TangentSpace I p, MDiffAt (T% W) (c t).proj → ∀ i,
      HasDerivWithinAt (fun r ↦ S.g (c r).proj (F i r) (W (c r).proj))
        (S.g (c t).proj (F i t) (S.connection W (c t).proj (c t).snd)) s t)
    (q d k : ℝ → Fin 3 → ℝ) (hq : ∀ i, ContDiffOn ℝ ∞ (fun r ↦ q r i) s)
    (hd : ∀ i, ContDiffOn ℝ ∞ (fun r ↦ d r i) s)
    (hq' : ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun r ↦ q r i) (d t i) s t)
    (hd' : ∀ t ∈ s, ∀ i, HasDerivWithinAt (fun r ↦ d r i) (-k t i) s t)
    (hK : ∀ t ∈ s, S.connection.extendCurvature (c t).proj (∑ i, q t i • F i t)
      (c t).snd (c t).snd = ∑ i, k t i • F i t) :
    timelikeJacobiFieldOn S c (fun r ↦ ∑ i, q r i • F i r) (fun r ↦ ∑ i, d r i • F i r) s := by
  refine ⟨smooth_frame_sum hF hq, smooth_frame_sum hF hd, fun t ht W hW ↦ ⟨?_, ?_⟩⟩
  · exact frame_pairing_deriv S c F s t W q (d t) (hq' t ht) (hp t ht W hW)
  · rw [hK t ht]
    simpa only [neg_smul, Finset.sum_neg_distrib, map_neg, neg_apply] using
      frame_pairing_deriv S c F s t W d (fun i ↦ -k t i) (hd' t ht) (hp t ht W hW)

private lemma focal_from_parallel_frame
    (S : Lorentzian.Spacetime I M) (c : ℝ → TangentBundle I M) (a θ₀ : ℝ) (h₀ : θ₀ < 0)
    (L : TangentSpace I (c a).proj →L[ℝ] TangentSpace I (c a).proj)
    (F : Fin 3 → (r : ℝ) → TangentSpace I (c r).proj)
    (K : ℝ → Mat) (A : Mat) (hθ : A.trace = θ₀) (hA : Aᵀ = A) :
    let s := Icc a (a + 3 / |θ₀|)
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ (fun r ↦ TotalSpace.mk' E (c r).proj (F i r)) s) →
    (∀ t ∈ s, ∀ W : (p : M) → TangentSpace I p, MDiffAt (T% W) (c t).proj → ∀ i,
      HasDerivWithinAt (fun r ↦ S.g (c r).proj (F i r) (W (c r).proj))
        (S.g (c t).proj (F i t) (S.connection W (c t).proj (c t).snd)) s t) →
    (∀ t ∈ s, ∀ z : Fin 3 → ℝ, S.connection.extendCurvature (c t).proj (∑ i, z i • F i t)
      (c t).snd (c t).snd = ∑ i, (K t *ᵥ z) i • F i t) →
    ContDiffOn ℝ ∞ K s → (∀ t ∈ s, (K t)ᵀ = K t) → (∀ t ∈ s, 0 ≤ (K t).trace) →
    LinearIndependent ℝ (fun i ↦ F i a) → (∀ i, S.g (c a).proj (c a).snd (F i a) = 0) →
    (∀ z : Fin 3 → ℝ, ∑ i, (A *ᵥ z) i • F i a = L (∑ i, z i • F i a)) →
    ∃ t ∈ Ioc a (a + 3 / |θ₀|), ∃ J J' : (r : ℝ) → TangentSpace I (c r).proj,
      timelikeJacobiFieldOn S c J J' s ∧ J a ≠ 0 ∧ S.g (c a).proj (c a).snd (J a) = 0 ∧
        J' a = L (J a) ∧ J t = 0 := by
  intro s hF hp hKcoord hK hs hR hi hperp hL
  obtain ⟨Y, D, ha, hDa, hsY, hsD, hY, hD, t, ht, v, hv, hz⟩ :=
    spatial_jacobi_focusing A hθ h₀ hA hK hs hR
  let q r := Y r *ᵥ v
  let d r := D r *ᵥ v
  let k r := K r *ᵥ q r
  let ev : Mat →L[ℝ] (Fin 3 → ℝ) := ((Matrix.mulVecBilin ℝ ℝ).flip v).toContinuousLinearMap
  have hq : ContDiffOn ℝ ∞ q s := ev.contDiff.comp_contDiffOn hsY
  have hd : ContDiffOn ℝ ∞ d s := ev.contDiff.comp_contDiffOn hsD
  have hq' r (hr : r ∈ s) : HasDerivWithinAt q (d r) s r :=
    ev.hasFDerivAt.comp_hasDerivWithinAt r (hY r hr)
  have hd' r (hr : r ∈ s) : HasDerivWithinAt d (-(k r)) s r := by
    have H : HasDerivWithinAt d ((-(K r * Y r)) *ᵥ v) s r :=
      ev.hasFDerivAt.comp_hasDerivWithinAt r (hD r hr)
    simpa only [k, q, Matrix.neg_mulVec, Matrix.mulVec_mulVec] using H
  refine ⟨t, ht, _, _, lift_jacobi S c F s hF hp q d k (contDiffOn_pi.mp hq) (contDiffOn_pi.mp hd)
    (fun r hr ↦ hasDerivWithinAt_pi.mp (hq' r hr)) (fun r hr ↦ hasDerivWithinAt_pi.mp (hd' r hr))
    (fun r hr ↦ hKcoord r hr (q r)), ?_, ?_, ?_, ?_⟩
  · simp only [q, ha, Matrix.one_mulVec]
    intro heq
    exact hv (funext (Fintype.linearIndependent_iff.mp hi v heq))
  · simp [map_sum, hperp]
  · simpa only [d, q, hDa, ha, Matrix.one_mulVec] using hL v
  · simp [q, hz]

private lemma spatial_block {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (hd : finrank ℝ V = 4) (g : V →L[ℝ] V →L[ℝ] ℝ) (hs : ∀ v w, g v w =
        g w v)
    (u : V) (e : Fin 3 → V) (hu : g u u = -1) (he : ∀ i, g u (e i) = 0)
    (hee : ∀ i j, g (e i) (e j) = if i = j then 1 else 0) (L : V →L[ℝ] V) (hL : L u = 0)
    (hsa : ∀ v w, g (L v) w = g (L w) v) :
    let A : Mat := Matrix.of fun i j ↦ g (L (e j)) (e i)
    Aᵀ = A ∧ A.trace = LinearMap.trace ℝ _ L.toLinearMap ∧ LinearIndependent ℝ e ∧
      ∀ z : Fin 3 → ℝ, ∑ i, (A *ᵥ z) i • e i = L (∑ i, z i • e i) := by
  intro A
  obtain ⟨b, hb, hbi, h0, hi⟩ := orthogonal_coordinates hd g hs u e hu he hee
  have hz (v : V) : g u (L v) = 0 := by rw [hs, hsa, hL]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; exact hsa (e i) (e j)
  · rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_succ, A, LinearMap.toMatrix_apply, hb, hbi, hi,
        hL,
      hs (e _) (L _)]
  · have h := b.linearIndependent.comp Fin.succ (Fin.succ_injective 3)
    simpa only [Function.comp_def, hbi] using h
  · intro z
    let w := L (∑ i, z i • e i)
    have hw := b.sum_repr w
    rw [Fin.sum_univ_succ] at hw
    simp only [h0, hz, w, neg_zero, zero_smul, zero_add, hi, hbi] at hw
    refine Eq.trans (Finset.sum_congr rfl (fun i _ ↦ ?_)) hw
    apply congrArg (fun c : ℝ ↦ c • e i)
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, map_sum, map_smul, smul_eq_mul,
      hs (e i) (L _), mul_comm]

omit [I.Boundaryless] in
private lemma tidal_self (S : Lorentzian.Spacetime I M) (x : M) (v : TangentSpace I x) :
    tidal S x v v = 0 := by
  rw [tidal_apply]
  simp [CovariantDerivative.extendCurvature]

private lemma smooth_mat {K : ℝ → Mat} {s : Set ℝ}
    (h : ∀ i j, ContDiffOn ℝ ∞ (fun r ↦ K r i j) s) : ContDiffOn ℝ ∞ K s := by
  let Φ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Mat :=
    { toFun := fun f ↦ Matrix.of f, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have H : ContDiffOn ℝ ∞ (fun r i j ↦ K r i j) s := contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr
      (h i)
  exact Φ.toContinuousLinearMap.contDiff.comp_contDiffOn H

set_option maxHeartbeats 1000000 in
-- The transported frame and the matrix Jacobi system share dependent tangent-space indices.
private lemma focal_clause {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional
    ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4) (U : Set M)
    (u : (x : M) → TangentSpace I x) (hunit : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hgeodesic : ∀ x ∈ U, S.connection u x (u x) = 0)
    (hsym : ∀ x ∈ U, ∀ v w, S.g x (S.connection u x v) w = S.g x (S.connection u x w) v)
    (e : (x : M) → Fin 3 → TangentSpace I x)
    (he : ∀ x ∈ U, (∀ i, S.g x (u x) (e x i) = 0) ∧ ∀ i j, S.g x (e x i) (e x j) = if i =
        j then 1 else 0)
    (x : M) (hx : x ∈ U) (a : ℝ) (c : ℝ → TangentBundle I M) (hca : c a = ⟨x, u x⟩) :
    let θ := LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap
    let b := a + 3 / |θ|
    let s := Icc a b
    θ < 0 → ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c s → S.IsGeodesicVelocityCurveOn c s →
    (∀ t ∈ s, S.g (c t).proj (c t).snd (c t).snd = -1) →
    (∀ t ∈ s, 0 ≤ S.ricci (c t).proj (c t).snd (c t).snd) →
    ∃ t ∈ Ioc a b, ∃ J J' : (r : ℝ) → TangentSpace I (c r).proj, timelikeJacobiFieldOn S c J J' s ∧
      J a ≠ 0 ∧ S.g (c a).proj (c a).snd (J a) = 0 ∧ J' a = S.connection u (c a).proj (J a) ∧ J t =
          0 := by
  intro θ b s hθ hc hg hnorm hRic
  have hab : a < b := lt_add_of_pos_right _ (div_pos (by norm_num) (abs_pos.mpr hθ.ne))
  let p r := (c r).proj
  let V r := (c r).snd
  have vel : parallelOn S c V s := hg.hasDerivWithinAt_g
  let f := e (p a)
  have hp : p a = x := congrArg TotalSpace.proj hca
  have hx' : p a ∈ U := hp ▸ hx
  have hv : V a = u (p a) := (congrArg (fun z : TangentBundle I M ↦ z.snd = u z.proj) hca).mpr rfl
  let instTangentFD (y : M) : FiniteDimensional ℝ (TangentSpace I y) :=
      VectorBundle.finiteDimensional ℝ E (TangentSpace I) y
  have hdimT (y : M) : Module.finrank ℝ (TangentSpace I y) = 4 := (VectorBundle.finrank_eq ℝ E
      (TangentSpace I) y).trans hdim
  choose F hF using fun i : Fin 3 ↦ global_transport S c hab.le hc hg (f i)
  have hFa i : F i a = f i := (hF i).1
  have hPar i : parallelOn S c (F i) s := (hF i).2.1
  have hSm i : alongSmooth I c (F i) s := smooth_parallel S c (uniqueDiffOn_Icc hab) hc (hPar i)
  have horth r (hr : r ∈ s) i : S.g (p r) (V r) (F i r) = 0 := by
    rw [(hF i).2.2 V vel r hr]
    exact hv ▸ (he _ hx').1 i
  have hff r (hr : r ∈ s) i j : S.g (p r) (F i r) (F j r) = if i = j then 1 else 0 := by
    rw [(hF j).2.2 (F i) (hPar i) r hr, hFa]
    exact (he _ hx').2 i j
  let L := S.connection u (p a)
  let A : Mat := Matrix.of fun i j ↦ S.g (p a) (L (F j a)) (F i a)
  have Hinit := spatial_block (V := TangentSpace I (p a)) (hdimT (p a)) (S.g (p a))
      (S.symm _) (V a) (fun i ↦ F i a)
    (by rw [hv]; exact hunit _ hx') (horth a ⟨le_rfl, hab.le⟩) (hff a ⟨le_rfl, hab.le⟩) L
    (by rw [hv]; exact hgeodesic _ hx') (hsym _ hx')
  have htrA : A.trace = θ := by
    calc A.trace = LinearMap.trace ℝ _ L.toLinearMap := Hinit.2.1
      _ = θ := by dsimp [L, θ]; rw [hp]
  let K (r : ℝ) : Mat := Matrix.of fun i j ↦ S.g (p r) (tidal S (p r) (V r) (F j r)) (F i r)
  have HK r (hr : r ∈ s) := spatial_block (V := TangentSpace I (p r)) (hdimT (p r)) (S.g (p r))
      (S.symm _) (V r)
    (fun i ↦ F i r) (hnorm r hr) (horth r hr) (hff r hr) (tidal S (p r) (V r))
    (tidal_self S (p r) (V r)) (tidal_selfAdjoint S (p r) (V r))
  apply focal_from_parallel_frame S c a θ hθ L F K A htrA Hinit.1 hSm
    (fun t ht W hW i ↦ hPar i t ht W hW)
  · intro t ht z
    exact (tidal_apply S (p t) (V t) _).symm.trans ((HK t ht).2.2.2 z).symm
  · have h (i j : Fin 3) : ContDiffOn ℝ ∞ (fun t ↦ K t i j) s := smooth_tidal_pair S c hc _ _
      (hSm j) (hSm i)
    exact smooth_mat (K := K) h
  · exact fun t ht ↦ (HK t ht).1
  · intro t ht
    have hh : (K t).trace = LinearMap.trace ℝ _ (tidal S (p t) (V t)).toLinearMap := (HK t ht).2.1
    rw [hh, ← ricci_eq_trace_tidal]
    exact hRic t ht
  · exact Hinit.2.2.1
  · exact horth a ⟨le_rfl, hab.le⟩
  · exact Hinit.2.2.2

/-- **Timelike Raychaudhuri equation and focal-point bound.** In a smooth four-dimensional
spacetime without boundary, of signature `(-,+,+,+)`, let `u` be a smooth unit future timelike
geodesic field on an open region `U`. Hypersurface orthogonality is expressed by the symmetry of
`g(∇_v u,w)`; for a unit geodesic field this is equivalent to vanishing projected vorticity.
Choose any pointwise orthonormal frame `e₁,e₂,e₃` of `uᗮ`. Define
`P v = v + g(u,v)u`, `h(v,w) = g(v,w) + g(u,v)g(u,w)`, `θ = tr(v ↦ ∇_v u)`,
`σ(v,w) = g(∇_(P v) u,P w) - (θ/3)h(v,w)`, and
`σ² = ∑ i,j σ(eᵢ,eⱼ)²`. The shear is symmetric and spatially trace-free, `h` is positive
definite on `uᗮ`, and `σ² ≥ 0`.

Along each proper-time integral curve, `θ' = -θ²/3 - σ² - Ric(u,u)`. Timelike convergence
`Ric(v,v) ≥ 0` for every timelike `v`, or just `Ric(u,u) ≥ 0` along the curve,
implies `θ' ≤ -θ²/3`. Under either condition, a closed interval `[a,b]` on which the congruence
remains regular and `θ(a) < 0` satisfies `b-a < 3/|θ(a)|`, so no finite regular expansion can
persist through the indicated time.

If `θ(a) < 0` at its initial point and the unit future timelike normal geodesic extends smoothly
through `a + 3/|θ(a)|` and has `Ric(c',c') ≥ 0` up to that time (in particular under timelike
convergence), it has a focal point to the local orthogonal spacelike leaf through its initial point
in `(a,a + 3/|θ(a)|]`. Focality is stated by a smooth nonzero normal Jacobi field with `J(a) ∈ uᗮ`,
`D J(a) = ∇_(J(a)) u`, and `J(t) = 0`. The helper expresses `D J = J'`, `D J' = -R(J,c')c'` by
metric pairings with every vector field differentiable at the tested point; derivatives on the
closed interval are one-sided at its endpoints.

For the stress endomorphism `A` defined by `T(v,w) = g(A v,w)`, with `T = tr A`, the
trace-reversed Einstein equation without cosmological constant,
`Ric(v,w) = 8π(T(v,w) - (T/2)g(v,w))`, identifies timelike convergence with the strong
energy condition.

Sources: Hawking and Ellis, *The Large Scale Structure of Space-Time* (1973), Chapter 4,
§4.1, eq. (4.26) and Proposition 4.4.3, https://doi.org/10.1017/CBO9780511524646;
Wald, *General Relativity* (1984), Chapter 9, §9.2, eq. (9.2.11) and Lemma 9.2.1,
https://doi.org/10.7208/chicago/9780226870373.001.0001; O'Neill, *Semi-Riemannian Geometry
With Applications to Relativity* (1983), Chapter 10, Proposition 10.37,
ISBN 978-0-12-526740-3. -/
public theorem timelike_raychaudhuri_and_focusing
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (S : Lorentzian.Spacetime I M) (hdim : Module.finrank ℝ E = 4)
    (U : Set M) (hU : IsOpen U) (u : (x : M) → TangentSpace I x)
    (hu : CMDiff[U] ∞ (T% u))
    (hunit : ∀ x ∈ U, S.g x (u x) (u x) = -1)
    (hfuture : ∀ x ∈ U, S.IsFutureTimelike x (u x))
    (hgeodesic : ∀ x ∈ U, S.connection u x (u x) = 0)
    (horthogonal : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      S.g x (S.connection u x v) w = S.g x (S.connection u x w) v)
    (e : (x : M) → Fin 3 → TangentSpace I x)
    (he : ∀ x ∈ U, (∀ i, S.g x (u x) (e x i) = 0) ∧
      ∀ i j, S.g x (e x i) (e x j) = if i = j then 1 else 0) :
    let P := fun (x : M) (v : TangentSpace I x) ↦ v + S.g x (u x) v • u x
    let h := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x v w + S.g x (u x) v * S.g x (u x) w
    let θ := fun x : M ↦ LinearMap.trace ℝ (TangentSpace I x) (S.connection u x).toLinearMap
    let σ := fun (x : M) (v w : TangentSpace I x) ↦
      S.g x (S.connection u x (P x v)) (P x w) - θ x / 3 * h x v w
    let σSq := fun x : M ↦ ∑ i : Fin 3, ∑ j : Fin 3, σ x (e x i) (e x j) ^ 2
    let convergence := ∀ (x : M) (v : TangentSpace I x),
      S.IsTimelike x v → 0 ≤ S.ricci x v v
    (∀ x ∈ U,
      (∀ v w : TangentSpace I x, σ x v w = σ x w v) ∧
      (∑ i : Fin 3, σ x (e x i) (e x i)) = 0 ∧
      (∀ v : TangentSpace I x, S.g x (u x) v = 0 → v ≠ 0 → 0 < h x v v) ∧
      0 ≤ σSq x) ∧
    (∀ (γ : ℝ → M) (s : Set ℝ), IsOpen s → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ s →
      (∀ t ∈ s, γ t ∈ U) →
      (∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        (ContinuousLinearMap.toSpanSingleton ℝ (u (γ t)))) →
      (∀ t ∈ s, HasDerivAt (fun r ↦ θ (γ r))
        (-(θ (γ t) ^ 2) / 3 - σSq (γ t) - S.ricci (γ t) (u (γ t)) (u (γ t))) t) ∧
      (convergence ∨ (∀ t ∈ s, 0 ≤ S.ricci (γ t) (u (γ t)) (u (γ t))) →
        (∀ t ∈ s, deriv (fun r ↦ θ (γ r)) t ≤ -(θ (γ t) ^ 2) / 3) ∧
        ∀ a b : ℝ, Icc a b ⊆ s → θ (γ a) < 0 → b - a < 3 / |θ (γ a)|)) ∧
    (∀ x ∈ U, θ x < 0 → ∀ (a : ℝ) (c : ℝ → TangentBundle I M),
      c a = ⟨x, u x⟩ →
      ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E)) ∞ c (Icc a (a + 3 / |θ x|)) →
      S.IsGeodesicVelocityCurveOn c (Icc a (a + 3 / |θ x|)) →
      (∀ t ∈ Icc a (a + 3 / |θ x|),
        S.g (c t).proj (c t).snd (c t).snd = -1 ∧
        S.IsFutureTimelike (c t).proj (c t).snd) →
      (convergence ∨ (∀ t ∈ Icc a (a + 3 / |θ x|),
        0 ≤ S.ricci (c t).proj (c t).snd (c t).snd)) →
      ∃ t ∈ Ioc a (a + 3 / |θ x|),
        ∃ J J' : (r : ℝ) → TangentSpace I (c r).proj,
          timelikeJacobiFieldOn S c J J' (Icc a (a + 3 / |θ x|)) ∧
          J a ≠ 0 ∧ S.g (c a).proj (c a).snd (J a) = 0 ∧
          J' a = S.connection u (c a).proj (J a) ∧ J t = 0) ∧
    (∀ A : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x,
      (∀ (x : M) (v w : TangentSpace I x),
        S.ricci x v w = 8 * Real.pi *
          (S.g x (A x v) w - LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap / 2 *
            S.g x v w)) →
      (convergence ↔ ∀ (x : M) (v : TangentSpace I x), S.IsTimelike x v →
        0 ≤ S.g x (A x v) v -
          LinearMap.trace ℝ (TangentSpace I x) (A x).toLinearMap / 2 * S.g x v v)) := by
  intro P h θ σ σSq convergence
  refine ⟨?_, congruence_raychaudhuri S hdim U hU u hu hunit hfuture hgeodesic horthogonal e he,
    ?_, stress_equivalence S⟩
  · intro x hx
    exact spatial_algebra hdim (S.g x) (S.symm x) (u x) (e x) (hunit x hx) (he x hx).1
      (he x hx).2 (S.connection u x) (hgeodesic x hx) (horthogonal x hx)
  · intro x hx hneg a c hca hc hg hv hR
    apply focal_clause S hdim U u hunit hgeodesic horthogonal e he x hx a c hca hneg hc hg
      (fun t ht ↦ (hv t ht).1)
    rcases hR with hR | hR
    · exact fun t ht ↦ hR _ _ (hv t ht).2.1
    · exact hR

end WantedExt.Physics
