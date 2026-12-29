/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Relative orthogonal extension of a sphere diffeomorphism family

Hatcher's appendix uses the derivative and normal vector to define the map from
embeddings of Sⁿ⁻¹ in ℝⁿ to GL(n, ℝ). This file adapts that frame construction to
S³ in ℝ⁴, applies orthogonal normalization, and derives a continuous orthogonal
extension for the given joint smooth family, with exact prescribed boundary values.

The final theorem proves the continuous orthogonal extension required in the relative
Smale statement. The smooth relative isotopy through sphere diffeomorphisms is a separate
requirement and is not established here.

## References

* [A. Hatcher, *A proof of the Smale conjecture* (Appendix, p. 604)][hatcher1983smale]
-/
@[expose] public section

noncomputable section

open scoped BigOperators Matrix ContDiff Manifold Topology

namespace MathlibExt.Topology.SmaleOrthogonalExtension

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S3" => Metric.sphere (0 : E4) 1

section

/-- Continuous linearly independent finite frames have continuous Gram–Schmidt
vectors. This is a frame lemma, not the relative Smale isotopy theorem. -/
private theorem continuous_gramSchmidt
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (f : X → Fin n → E)
    (hf : ∀ i, Continuous (fun x => f x i))
    (hlin : ∀ x, LinearIndependent ℝ (f x)) (i : Fin n) :
    Continuous (fun x => InnerProductSpace.gramSchmidt ℝ (f x) i) := by
  induction i using Fin.strong_induction_on with
  | h j ih =>
    have hsum : Continuous (fun x => ∑ k ∈ Finset.Iio j,
        (inner ℝ (InnerProductSpace.gramSchmidt ℝ (f x) k) (f x j) /
          ‖InnerProductSpace.gramSchmidt ℝ (f x) k‖ ^ 2) •
          InnerProductSpace.gramSchmidt ℝ (f x) k) := by
      apply continuous_finsetSum
      intro k hk
      have hg := ih k (Finset.mem_Iio.mp hk)
      exact ((hg.inner (hf j)).div (hg.norm.pow 2) (fun x =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr
          (InnerProductSpace.gramSchmidt_ne_zero k (hlin x))))).smul hg
    convert (hf j).sub hsum using 1
    funext x
    rw [InnerProductSpace.gramSchmidt_def]
    simp [Submodule.starProjection_singleton]

/-- Normalization preserves continuity for a continuous independent frame. -/
private theorem continuous_gramSchmidtNormed
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (f : X → Fin n → E)
    (hf : ∀ i, Continuous (fun x => f x i))
    (hlin : ∀ x, LinearIndependent ℝ (f x)) (i : Fin n) :
    Continuous (fun x => InnerProductSpace.gramSchmidtNormed ℝ (f x) i) := by
  have hg := continuous_gramSchmidt f hf hlin i
  exact (hg.norm.inv₀ (fun x => norm_ne_zero_iff.mpr
    (InnerProductSpace.gramSchmidt_ne_zero i (hlin x)))).smul hg

end

section

set_option backward.isDefEq.respectTransparency false in
/-- Gram–Schmidt sends an independent Euclidean frame to an orthogonal matrix. -/
private def orthogonalFrame {n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin n))
    (hlin : LinearIndependent ℝ f) : Matrix.orthogonalGroup (Fin n) ℝ := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => InnerProductSpace.gramSchmidtNormed ℝ f j i
  refine ⟨M, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr ?_⟩
  ext i j
  have h := orthonormal_iff_ite.mp
    (InnerProductSpace.gramSchmidtNormed_orthonormal hlin) i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ k, (InnerProductSpace.gramSchmidtNormed ℝ f i) k *
    (InnerProductSpace.gramSchmidtNormed ℝ f j) k) = if i = j then 1 else 0
  simpa [PiLp.inner_apply, mul_comm] using h

/-- The orthogonal matrix varies continuously with an independent continuous frame. -/
private theorem continuous_orthogonalFrame {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → Fin n → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i, Continuous (fun x => f x i))
    (hlin : ∀ x, LinearIndependent ℝ (f x)) :
    Continuous (fun x => orthogonalFrame (f x) (hlin x)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j =>
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp (continuous_gramSchmidtNormed f hf hlin j)

/-- Orthogonal frames are fixed exactly, including their orientation. -/
private theorem orthogonalFrame_apply_of_orthonormal {n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin n)) (hlin : LinearIndependent ℝ f)
    (hf : Orthonormal ℝ f) (i j : Fin n) :
    (orthogonalFrame f hlin : Matrix (Fin n) (Fin n) ℝ) i j = f j i := by
  change InnerProductSpace.gramSchmidtNormed ℝ f j i = f j i
  rw [InnerProductSpace.gramSchmidtNormed,
    InnerProductSpace.gramSchmidt_of_orthogonal ℝ hf.2, hf.norm_eq_one j]
  simp

end

section

/-- The columns of an orthogonal matrix as Euclidean vectors. -/
private def orthogonalColumns {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (A : Matrix (Fin n) (Fin n) ℝ) i j)

set_option backward.isDefEq.respectTransparency false in
/-- The column vectors of an orthogonal matrix form an orthonormal family. -/
private theorem orthonormal_orthogonalColumns {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Orthonormal ℝ (orthogonalColumns A) := by
  rw [orthonormal_iff_ite]
  intro i j
  have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp A.property)
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [orthogonalColumns, PiLp.inner_apply, Matrix.transpose_apply, mul_comm] using h

/-- Orthogonal normalization fixes the original matrix, not just its component. -/
private theorem orthogonalFrame_orthogonalColumns {n : ℕ}
    (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (hlin : LinearIndependent ℝ (orthogonalColumns A)) :
    orthogonalFrame (orthogonalColumns A) hlin = A := by
  apply Subtype.ext
  ext i j
  exact orthogonalFrame_apply_of_orthonormal (orthogonalColumns A) hlin
    (orthonormal_orthogonalColumns A) i j

/-- A continuous independent frame that agrees with prescribed orthogonal
columns along a map yields a continuous orthogonal matrix with those same values. -/
private theorem exists_continuous_relative_orthogonalFrame
    {X B : Type*} [TopologicalSpace X] {n : ℕ} (ι : B → X)
    (f : X → Fin n → EuclideanSpace ℝ (Fin n))
    (hf : ∀ i, Continuous (fun x => f x i))
    (hlin : ∀ x, LinearIndependent ℝ (f x))
    (A : B → Matrix.orthogonalGroup (Fin n) ℝ)
    (hbdy : ∀ b j i, f (ι b) j i = (A b : Matrix (Fin n) (Fin n) ℝ) i j) :
    ∃ ψ : X → Matrix.orthogonalGroup (Fin n) ℝ,
      Continuous ψ ∧ ∀ b, ψ (ι b) = A b := by
  refine ⟨fun x => orthogonalFrame (f x) (hlin x), continuous_orthogonalFrame f hf hlin, ?_⟩
  intro b
  have heq : f (ι b) = orthogonalColumns (A b) := by
    funext j
    ext i
    exact hbdy b j i
  have ho : Orthonormal ℝ (f (ι b)) := by
    rw [heq]
    exact orthonormal_orthogonalColumns (A b)
  apply Subtype.ext
  ext i j
  exact (orthogonalFrame_apply_of_orthonormal (f (ι b)) (hlin (ι b)) ho i j).trans
    (hbdy b j i)

end

section
/-- An independent tangent frame remains independent after adjoining a nonzero
normal vector orthogonal to every tangent direction. -/
private theorem linearIndependent_normal_cons
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (normal : V) (v : Fin n → V) (hn : normal ≠ 0)
    (hv : LinearIndependent ℝ v) (ho : ∀ j, inner ℝ normal (v j) = 0) :
    LinearIndependent ℝ (Fin.cons normal v) := by
  apply hv.finCons
  intro hm
  have hs : Submodule.span ℝ (Set.range v) ≤ (ℝ ∙ normal)ᗮ := by
    apply Submodule.span_le.mpr
    rintro w ⟨j, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho j)
  have hzero : inner ℝ normal normal = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hm)
  exact hn (inner_self_eq_zero.mp hzero)

end

section
open ChartedSpace

set_option backward.isDefEq.respectTransparency false in
/-- A joint smooth family has a continuous ambient derivative at a fixed
source point. The parameter manifold may have boundary or corners. -/
theorem continuous_fixed_fiber_mfderiv
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {G : Type*} [TopologicalSpace G] (I : ModelWithCorners ℝ A G)
    {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I 1 X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : X × M → F) (hf : ContMDiff (I.prod J) 𝓘(ℝ, F) ∞ f) (p : M) :
    Continuous (fun x : X => mvfderiv J (fun q => f (x, q)) p) := by
  apply continuous_iff_continuousAt.2
  intro x₀
  let f₂ : X → M → F := fun x q => f (x, q)
  have hunc : ContMDiffAt (I.prod J) 𝓘(ℝ, F) ∞
      (Function.uncurry f₂) (x₀, p) := hf.contMDiffAt
  have hd := hunc.mfderiv f₂ (fun _ : X => p) (m := ∞)
    contMDiffAt_const (by simp)
  have hself : (tangentBundleCore J M).coordChange (achart H p) (achart H p) p =
      ContinuousLinearMap.id ℝ E := by
    ext v
    exact (tangentBundleCore J M).coordChange_self (achart H p) p
      (mem_achart_source H p) v
  have hcoords :
      inTangentCoordinates J 𝓘(ℝ, F) (fun _ : X => p) (fun x => f (x, p))
        (fun x => mfderiv J 𝓘(ℝ, F) (f₂ x) p) x₀ =
      (fun x => (NormedSpace.fromTangentSpace (f (x, p))).toContinuousLinearMap ∘L
        mfderiv J 𝓘(ℝ, F) (f₂ x) p) := by
    funext x
    rw [inTangentCoordinates_eq (fun _ : X => p) (fun x => f (x, p))
      (fun x => mfderiv J 𝓘(ℝ, F) (f₂ x) p) (mem_chart_source H p) (by simp)]
    rw [tangentBundleCore_coordChange_model_space, hself]
    simp
    rfl
  rw [hcoords] at hd
  simpa only [mvfderiv, f₂] using hd.continuousAt

end

section

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {G : Type*} [TopologicalSpace G] (I : ModelWithCorners ℝ A G)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]

/-- The two smooth inverse families define the actual fiber diffeomorphism. -/
def sphereFamilyDiffeomorph (F F' : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F)
    (hF' : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F')
    (h₁ : ∀ x p, F (x, F' (x, p)) = p)
    (h₂ : ∀ x p, F' (x, F (x, p)) = p) (x : X) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toEquiv :=
    { toFun := fun p => F (x, p)
      invFun := fun p => F' (x, p)
      left_inv := h₂ x
      right_inv := h₁ x }
  contMDiff_toFun := hF.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := hF'.comp (contMDiff_const.prodMk contMDiff_id)

omit [IsManifold I ∞ X] in
set_option backward.isDefEq.respectTransparency false in
/-- The ambient differential of each original sphere diffeomorphism is injective. -/
theorem sphere_family_ambient_mfderiv_injective (F F' : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F)
    (hF' : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F')
    (h₁ : ∀ x p, F (x, F' (x, p)) = p)
    (h₂ : ∀ x p, F' (x, F (x, p)) = p) (x : X) (p : S3) :
    Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun q => (F (x, q) : EuclideanSpace ℝ (Fin 4))) p) := by
  let d := sphereFamilyDiffeomorph I F F' hF hF' h₁ h₂ x
  have hd := d.contMDiff.mdifferentiable (by simp) p
  have hdi := d.symm.contMDiff.mdifferentiable (by simp) (d p)
  have hc := mfderiv_comp p hdi hd
  have heq : (d.symm ∘ d) = id := by
    funext q
    exact d.symm_apply_apply q
  rw [heq, mfderiv_id] at hc
  have hleft : Function.LeftInverse
      (mfderiv (𝓡 3) (𝓡 3) d.symm (d p)) (mfderiv (𝓡 3) (𝓡 3) d p) := by
    intro v
    convert! congrArg (fun L => L v) hc.symm using 1
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  have hcoe : Function.Injective
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) (d p)) := by
    convert! injective_mvfderiv_subtypeVal_sphere (d p)
  have hco : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      ((↑) : S3 → EuclideanSpace ℝ (Fin 4)) := contMDiff_coe_sphere
  change Function.Injective
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (((↑) : S3 → EuclideanSpace ℝ (Fin 4)) ∘ d) p)
  rw [mfderiv_comp p (hco.mdifferentiable (by simp) (d p)) hd]
  exact hcoe.comp hleft.injective

end

section

/-- The fixed source point used for the derivative-plus-normal frame. -/
def sphereThreeNorth : S3 :=
  ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single]⟩

set_option backward.isDefEq.respectTransparency false in
/-- The three standard directions orthogonal to the fixed point have fixed
preimages under the actual sphere inclusion differential. -/
theorem sphere_three_standard_tangent_preimages :
    ∃ u : Fin 3 → E3, ∀ j,
      mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) sphereThreeNorth (u j) =
        EuclideanSpace.single j.succ 1 := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  let D : E3 →L[ℝ] E4 :=
    mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) sphereThreeNorth
  have hr : D.range = (ℝ ∙ (sphereThreeNorth : E4))ᗮ := by
    convert! range_mvfderiv_subtypeVal sphereThreeNorth
  have hpre : ∀ j : Fin 3, ∃ v : E3, D v = EuclideanSpace.single j.succ 1 := by
    intro j
    have hm : EuclideanSpace.single j.succ (1 : ℝ) ∈
        (ℝ ∙ (sphereThreeNorth : E4))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hne : j.succ ≠ (0 : Fin 4) := Fin.succ_ne_zero j
      simp [sphereThreeNorth, EuclideanSpace.inner_single_right,
        EuclideanSpace.single, hne.symm]
    rw [← hr] at hm
    rcases hm with ⟨v, hv⟩
    exact ⟨v, hv⟩
  exact ⟨fun j => Classical.choose (hpre j), fun j => Classical.choose_spec (hpre j)⟩

/-- The fixed source preimages can be chosen as an independent tangent frame. -/
theorem sphere_three_independent_standard_tangent_preimages :
    ∃ u : Fin 3 → E3, LinearIndependent ℝ u ∧ ∀ j,
      mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) sphereThreeNorth (u j) =
        EuclideanSpace.single j.succ 1 := by
  obtain ⟨u, hu⟩ := sphere_three_standard_tangent_preimages
  have hsingle : LinearIndependent ℝ
      (fun j : Fin 3 => EuclideanSpace.single j.succ (1 : ℝ)) := by
    simpa only [OrthonormalBasis.coe_toBasis, Function.comp_def,
      EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.linearIndependent.comp
        (Fin.succ : Fin 3 → Fin 4) (Fin.succ_injective 3)
  refine ⟨u, ?_, hu⟩
  let D : E3 →L[ℝ] E4 :=
    mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) sphereThreeNorth
  apply LinearIndependent.of_comp D.toLinearMap
  change LinearIndependent ℝ
    (fun j => mfderiv (𝓡 3) 𝓘(ℝ, E4) ((↑) : S3 → E4) sphereThreeNorth (u j))
  simp only [hu]
  convert! hsingle using 1

end

section

/-- Matrix multiplication as a continuous linear map on the ambient Euclidean space. -/
def matrixEuclideanCLM (M : Matrix (Fin 4) (Fin 4) ℝ) : E4 →L[ℝ] E4 :=
  (Matrix.toEuclideanLin M).toContinuousLinearMap

/-- Ambient matrix multiplication agrees with the linear action in the original Wanted. -/
theorem matrixEuclideanCLM_orthogonal_apply
    (A : Matrix.orthogonalGroup (Fin 4) ℝ) (v : E4) :
    (matrixEuclideanCLM (A : Matrix (Fin 4) (Fin 4) ℝ) v : Fin 4 → ℝ) =
      Matrix.UnitaryGroup.toLinearEquiv A (v : Fin 4 → ℝ) := by
  rfl

/-- Standard ambient directions are sent to the exact matrix columns. -/
theorem matrixEuclideanCLM_single_apply (M : Matrix (Fin 4) (Fin 4) ℝ)
    (i j : Fin 4) : matrixEuclideanCLM M (EuclideanSpace.single j 1) i = M i j := by
  simp [matrixEuclideanCLM, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.single]

/-- A fixed ambient linear action differentiates by composing the actual
ambient derivative, including the canonical normed-space tangent identification. -/
theorem mvfderiv_continuousLinearMap_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (L : E4 →L[ℝ] E4) (f : M → E4) (p : M)
    (hf : MDifferentiableAt J 𝓘(ℝ, E4) f p) :
    mvfderiv J (L ∘ f) p = L.comp (mvfderiv J f p) := by
  have hL : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ L := L.contDiff.contMDiff
  rw [mvfderiv_comp p (hL.mdifferentiable (by simp) (f p)) hf,
    mvfderiv_eq_fderiv, L.fderiv]
  rfl

end

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {G : Type*} [TopologicalSpace G] (I : ModelWithCorners ℝ A G)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]

/-- The ambient differential of a joint smooth sphere family at a fixed point
varies continuously over the original parameter manifold. -/
theorem continuous_sphere_family_ambient_mvfderiv (F : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F) (p : S3) :
    Continuous (fun x : X => mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p) := by
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have hco : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ ((↑) : S3 → E4) := contMDiff_coe_sphere
  exact continuous_fixed_fiber_mfderiv I (𝓡 3) (fun z => (F z : E4)) (hco.comp hF) p

omit [IsManifold I ∞ X] in
/-- The ambient version of the derivative retains actual fiber injectivity. -/
theorem sphere_family_ambient_mvfderiv_injective (F F' : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F)
    (hF' : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F')
    (h₁ : ∀ x p, F (x, F' (x, p)) = p)
    (h₂ : ∀ x p, F' (x, F (x, p)) = p) (x : X) (p : S3) :
    Function.Injective (mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p) := by
  change Function.Injective (fun v => NormedSpace.fromTangentSpace (F (x, p) : E4)
    (mfderiv (𝓡 3) 𝓘(ℝ, E4) (fun q => (F (x, q) : E4)) p v))
  exact (NormedSpace.fromTangentSpace (F (x, p) : E4)).injective.comp
    (sphere_family_ambient_mfderiv_injective I F F' hF hF' h₁ h₂ x p)

omit [IsManifold I ∞ X] in
/-- Every actual ambient tangent derivative is perpendicular to the image
sphere point, with no choice of target chart or approximate normal. -/
theorem sphere_family_ambient_mvfderiv_orthogonal (F : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F) (x : X) (p : S3)
    (v : TangentSpace (𝓡 3) p) :
    inner ℝ (F (x, p) : E4) (mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p v) = 0 := by
  let d : S3 → S3 := fun q => F (x, q)
  have hd : ContMDiff (𝓡 3) (𝓡 3) ∞ d :=
    hF.comp (contMDiff_const.prodMk contMDiff_id)
  let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
  have hco : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ ((↑) : S3 → E4) := contMDiff_coe_sphere
  change inner ℝ (d p : E4) (mvfderiv (𝓡 3) (((↑) : S3 → E4) ∘ d) p v) = 0
  rw [mvfderiv_comp p (hco.mdifferentiable (by simp) (d p))
    (hd.mdifferentiable (by simp) p), ContinuousLinearMap.comp_apply]
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 3) (d p)]
  exact ⟨mfderiv (𝓡 3) (𝓡 3) d p v, rfl⟩

end

section
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {G : Type*} [TopologicalSpace G] (I : ModelWithCorners ℝ A G)
variable {X : Type*} [TopologicalSpace X] [ChartedSpace G X] [IsManifold I ∞ X]

/-- The actual first-jet frame of the sphere family: its unit normal followed
by the ambient derivatives of three fixed source tangent directions. -/
noncomputable def sphereFamilyNormalFrame (F : X × S3 → S3) (p : S3)
    (u : Fin 3 → TangentSpace (𝓡 3) p) (x : X) : Fin 4 → E4 :=
  Fin.cons (F (x, p) : E4) (fun j => mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p (u j))

/-- Each vector of the actual first-jet frame varies continuously in X. -/
theorem continuous_sphereFamilyNormalFrame (F : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F) (p : S3)
    (u : Fin 3 → TangentSpace (𝓡 3) p) :
    ∀ j, Continuous (fun x : X => sphereFamilyNormalFrame F p u x j) := by
  refine Fin.cases ?_ (fun j => ?_)
  · change Continuous (fun x : X => (F (x, p) : E4))
    exact continuous_subtype_val.comp (hF.continuous.comp (continuous_id.prodMk continuous_const))
  · change Continuous (fun x : X => mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p (u j))
    exact (continuous_eval_const (u j)).comp
      (continuous_sphere_family_ambient_mvfderiv I F hF p)

omit [IsManifold I ∞ X] in
/-- The inverse family makes every actual first-jet frame independent. -/
theorem linearIndependent_sphereFamilyNormalFrame (F F' : X × S3 → S3)
    (hF : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F)
    (hF' : ContMDiff (I.prod (𝓡 3)) (𝓡 3) ∞ F')
    (h₁ : ∀ x p, F (x, F' (x, p)) = p)
    (h₂ : ∀ x p, F' (x, F (x, p)) = p) (p : S3)
    (u : Fin 3 → TangentSpace (𝓡 3) p) (hu : LinearIndependent ℝ u) (x : X) :
    LinearIndependent ℝ (sphereFamilyNormalFrame F p u x) := by
  let D := mvfderiv (𝓡 3) (fun q => (F (x, q) : E4)) p
  have hD : Function.Injective D := sphere_family_ambient_mvfderiv_injective I F F' hF hF' h₁ h₂ x p
  have hDu : LinearIndependent ℝ (fun j => D (u j)) :=
    hu.map' D.toLinearMap (LinearMap.ker_eq_bot.mpr hD)
  apply linearIndependent_normal_cons (F (x, p) : E4) (fun j => D (u j))
    (ne_zero_of_mem_unit_sphere (F (x, p))) hDu
  intro j
  exact sphere_family_ambient_mvfderiv_orthogonal I F hF x p (u j)

end

section

/-- The original prescribed orthogonal boundary action gives exactly the
columns of the actual derivative-plus-normal frame. -/
theorem sphereFamilyNormalFrame_boundary_columns
    {X B : Type*} (ι : B → X) (F : X × S3 → S3)
    (A : B → Matrix.orthogonalGroup (Fin 4) ℝ)
    (hbdy : ∀ b q, (F (ι b, q) : E4) =
      Matrix.UnitaryGroup.toLinearEquiv (A b) (q : E4))
    (u : Fin 3 → TangentSpace (𝓡 3) sphereThreeNorth)
    (hu : ∀ j, mvfderiv (𝓡 3) ((↑) : S3 → E4) sphereThreeNorth (u j) =
      EuclideanSpace.single j.succ 1) :
    ∀ b j i, sphereFamilyNormalFrame F sphereThreeNorth u (ι b) j i =
      (A b : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  intro b j
  let M : Matrix (Fin 4) (Fin 4) ℝ := A b
  have heq : (fun q : S3 => (F (ι b, q) : E4)) = matrixEuclideanCLM M ∘ ((↑) : S3 → E4) := by
    funext q
    apply (WithLp.equiv 2 (Fin 4 → ℝ)).injective
    exact (hbdy b q).trans (matrixEuclideanCLM_orthogonal_apply (A b) (q : E4)).symm
  refine Fin.cases ?_ (fun k => ?_) j
  · intro i
    change (F (ι b, sphereThreeNorth) : E4) i = M i 0
    rw [congrFun heq sphereThreeNorth]
    exact matrixEuclideanCLM_single_apply M i 0
  · intro i
    change mvfderiv (𝓡 3) (fun q => (F (ι b, q) : E4)) sphereThreeNorth (u k) i = M i k.succ
    rw [heq]
    let : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
    have hco : ContMDiff (𝓡 3) 𝓘(ℝ, E4) ∞ ((↑) : S3 → E4) := contMDiff_coe_sphere
    rw [mvfderiv_continuousLinearMap_comp (𝓡 3) (matrixEuclideanCLM M)
      ((↑) : S3 → E4) sphereThreeNorth (hco.mdifferentiable (by simp) sphereThreeNorth),
      ContinuousLinearMap.comp_apply, hu k]
    exact matrixEuclideanCLM_single_apply M i k.succ

end

section

/-- The original relative sphere family admits a continuous orthogonal
extension of its prescribed boundary action, obtained from its actual first jet.
This consequence is derived here by adapting the appendix's embedding-frame
construction to S³ in ℝ⁴ and applying orthogonal normalization. The cited passage
does not itself state this relative parametrized orthogonal-extension theorem.

Source: [A. Hatcher, *A proof of the Smale conjecture*
(Appendix, p. 604)][hatcher1983smale]. -/
theorem exists_relative_sphere_family_orthogonal_extension
    {n : ℕ} [NeZero n] (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]
    (F F' : X × S3 → S3)
    (hF : ContMDiff ((𝓡∂ n).prod (𝓡 3)) (𝓡 3) ∞ F)
    (hF' : ContMDiff ((𝓡∂ n).prod (𝓡 3)) (𝓡 3) ∞ F')
    (h₁ : ∀ x p, F (x, F' (x, p)) = p)
    (h₂ : ∀ x p, F' (x, F (x, p)) = p)
    (ψb : (𝓡∂ n).boundary X → Matrix.orthogonalGroup (Fin 4) ℝ)
    (hbdy : ∀ (b : (𝓡∂ n).boundary X) q, (F ((b : X), q) : E4) =
      Matrix.UnitaryGroup.toLinearEquiv (ψb b) (q : E4)) :
    ∃ ψ : X → Matrix.orthogonalGroup (Fin 4) ℝ,
      Continuous ψ ∧ ∀ b : (𝓡∂ n).boundary X, ψ (b : X) = ψb b := by
  obtain ⟨u, hlin, hu⟩ := sphere_three_independent_standard_tangent_preimages
  let uT : Fin 3 → TangentSpace (𝓡 3) sphereThreeNorth := by
    change Fin 3 → E3
    exact u
  have hlinT : LinearIndependent ℝ uT := by
    convert! hlin using 1
  have huT : ∀ j, mvfderiv (𝓡 3) ((↑) : S3 → E4) sphereThreeNorth (uT j) =
      EuclideanSpace.single j.succ 1 := by
    intro j
    convert! hu j using 1
  exact exists_continuous_relative_orthogonalFrame
    (fun b : (𝓡∂ n).boundary X => (b : X))
    (sphereFamilyNormalFrame F sphereThreeNorth uT)
    (continuous_sphereFamilyNormalFrame (𝓡∂ n) F hF sphereThreeNorth uT)
    (linearIndependent_sphereFamilyNormalFrame (𝓡∂ n) F F' hF hF' h₁ h₂
      sphereThreeNorth uT hlinT)
    ψb (sphereFamilyNormalFrame_boundary_columns (fun b : (𝓡∂ n).boundary X => (b : X))
      F ψb hbdy uT huT)

end

end MathlibExt.Topology.SmaleOrthogonalExtension
