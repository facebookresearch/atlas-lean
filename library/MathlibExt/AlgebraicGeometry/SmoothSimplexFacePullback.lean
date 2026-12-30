/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
import MathlibExt.Geometry.Convex.CenteredSimplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.AlgebraicTopology.TopologicalSimplex

/-!
# Faces of smooth singular simplices

In tail coordinates the zeroth face inserts the missing barycentric weight.
Every other face inserts a zero. For a real charted space with `SmoothSingularSource`,
uniqueness of differentiation on the closed parameter simplex lets us compare smooth
witnesses for a simplex and its face, even on the boundary.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels

open CategoryTheory TopologicalSpace Set KahlerClassGeometry ManifoldDifferentialForms
open scoped Simplicial Manifold ContDiff Topology

variable {p : ℕ}

local notation "E" => SimplexCoordinates
local notation "D" => standardParameterDomain

/-- Insert the real coordinate `s` at position `i` of a parameter vector. -/
def insertParameter (i : Fin (p + 1)) (y : E p) (s : ℝ) : E (p + 1) :=
  WithLp.toLp 2 (i.insertNth s (fun j => y j))

/-- Insert the missing weight at `i` to parametrize the hyperplane of coordinate sum one. -/
def upperParameter (i : Fin (p + 1)) (y : E p) : E (p + 1) :=
  insertParameter i y (1 - ∑ j, y j)

/-- Delete coordinate `i` and keep the remaining coordinates in order. -/
def dropParameter (i : Fin (p + 1)) : E (p + 1) →L[ℝ] E p :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => EuclideanSpace.proj (i.succAbove j))

/-- Over a base point in the parameter simplex, the slice runs from zero to the
missing weight. Outside the parameter simplex, the slice is empty. -/
theorem insertParameter_mem (i : Fin (p + 1)) (y : E p) (s : ℝ) :
    insertParameter i y s ∈ D (p + 1) ↔ y ∈ D p ∧ s ∈ Icc 0 (1 - ∑ j, y j) := by
  have hs : (∑ j, insertParameter i y s j) = s + ∑ j, y j := by
    rw [Fin.sum_univ_succAbove _ i]
    simp [insertParameter]
  have ha : (∀ j, 0 ≤ insertParameter i y s j) ↔ 0 ≤ s ∧ ∀ j, 0 ≤ y j := by
    constructor
    · intro h
      exact ⟨by simpa [insertParameter] using h i,
        fun j => by simpa [insertParameter] using h (i.succAbove j)⟩
    · rintro ⟨ht, hy⟩ j
      cases j using Fin.succAboveCases i with
      | p j => simpa [insertParameter] using hy j
      | x => simpa [insertParameter] using ht
  change (∀ j, 0 ≤ insertParameter i y s j) ∧ (∑ j, insertParameter i y s j) ≤ 1 ↔
    ((∀ j, 0 ≤ y j) ∧ (∑ j, y j) ≤ 1) ∧ 0 ≤ s ∧ s ≤ 1 - ∑ j, y j
  rw [ha, hs]
  constructor
  · rintro ⟨⟨ht, h⟩, h'⟩
    exact ⟨⟨h, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨h, _⟩, ht, h'⟩
    exact ⟨⟨ht, h⟩, by linarith⟩

/-- Inserting the missing weight takes the parameter simplex to the next simplex. -/
theorem upperParameter_mem (i : Fin (p + 1)) {y : E p} (hy : y ∈ D p) :
    upperParameter i y ∈ D (p + 1) :=
  (insertParameter_mem ..).2 ⟨hy, sub_nonneg.mpr hy.2, le_rfl⟩

/-- The upper parametrization has coordinate sum one by `Fin.sum_insertNth`. -/
theorem sum_upperParameter (i : Fin (p + 1)) (y : E p) :
    ∑ j, upperParameter i y j = 1 := by
  simp only [upperParameter, insertParameter, WithLp.ofLp_toLp, Fin.sum_insertNth,
    sub_add_cancel]

/-- Deletion inverts the upper parametrization by `Fin.removeNth_insertNth`. -/
theorem dropParameter_upperParameter (i : Fin (p + 1)) (y : E p) :
    dropParameter i (upperParameter i y) = y := by
  exact WithLp.ofLp_injective 2
    (Fin.removeNth_insertNth (α := fun _ => ℝ) i (1 - ∑ j, y j) (fun j => y j))

/-- On the sum-one hyperplane, `Fin.insertNth_eq_iff` recovers the omitted
coordinate using `Fin.sum_univ_succAbove`. -/
theorem upperParameter_dropParameter (i : Fin (p + 1)) {x : E (p + 1)}
    (hx : ∑ j, x j = 1) : upperParameter i (dropParameter i x) = x := by
  rw [Fin.sum_univ_succAbove _ i] at hx
  apply WithLp.ofLp_injective 2
  exact Fin.insertNth_eq_iff.mpr ⟨sub_eq_of_eq_add hx.symm, rfl⟩

/-- Changing the omitted coordinate on the upper face bijects the parameter simplex to itself. -/
theorem upperParameter_bijOn (i k : Fin (p + 1)) :
    BijOn (dropParameter i ∘ upperParameter k) (D p) (D p) := by
  have maps (j l : Fin (p + 1)) : MapsTo (dropParameter j ∘ upperParameter l) (D p) (D p) := by
    intro y hy
    have h := upperParameter_mem l hy
    rw [← upperParameter_dropParameter j (sum_upperParameter l y)] at h
    exact ((insertParameter_mem ..).1 h).1
  have inv (j l : Fin (p + 1)) (y : E p) :
      dropParameter l (upperParameter j (dropParameter j (upperParameter l y))) = y := by
    rw [upperParameter_dropParameter j (sum_upperParameter l y), dropParameter_upperParameter]
  exact ⟨maps i k, (Function.LeftInverse.injective
    (show Function.LeftInverse (dropParameter k ∘ upperParameter i)
      (dropParameter i ∘ upperParameter k) from inv i k)).injOn,
    fun y hy => ⟨_, maps k i hy, inv k i y⟩⟩

/-- The oriented affine face map in tail coordinates, with the slanted face first. -/
def parameterFace (i : Fin (p + 2)) : E p → E (p + 1) :=
  Fin.cases (upperParameter 0) (fun j y => insertParameter j y 0) i

/-- The affine faces take the parameter simplex into the next parameter simplex. -/
theorem parameterFace_mem (i : Fin (p + 2)) {y : E p} (hy : y ∈ D p) :
    parameterFace i y ∈ D (p + 1) := by
  cases i using Fin.cases with
  | zero => exact upperParameter_mem 0 hy
  | succ i => exact (insertParameter_mem i y 0).2 ⟨hy, le_rfl, sub_nonneg.mpr hy.2⟩

/-- The linear part of the oriented face map. -/
def faceLinear (i : Fin (p + 2)) : E p →L[ℝ] E (p + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := Fin.cases (fun y : E p => insertParameter 0 y (-(∑ j, y j)))
        (fun k y => insertParameter k y 0) i
      map_add' := by
        intro y z
        refine PiLp.ext fun j => ?_
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.succAboveCases 0 <;>
            simp [insertParameter, Finset.sum_add_distrib, add_comm]
        | succ i => cases j using Fin.succAboveCases i <;> simp [insertParameter]
      map_smul' := by
        intro c y
        refine PiLp.ext fun j => ?_
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.succAboveCases 0 <;>
            simp [insertParameter, Finset.mul_sum]
        | succ i => cases j using Fin.succAboveCases i <;> simp [insertParameter] }

/-- The derivative of each face map is constant on the ambient parameter space. -/
theorem hasFDerivAt_parameterFace (i : Fin (p + 2)) (y : E p) :
    HasFDerivAt (parameterFace i) (faceLinear i) y := by
  have h : parameterFace i = fun z => faceLinear i z + parameterFace i 0 := by
    funext z
    refine PiLp.ext fun j => ?_
    cases i using Fin.cases with
    | zero =>
      change upperParameter 0 z j =
        insertParameter 0 z (-(∑ k, z k)) j + upperParameter 0 0 j
      cases j using Fin.cases <;> simp [upperParameter, insertParameter, sub_eq_add_neg, add_comm]
    | succ i =>
      change insertParameter i z 0 j = insertParameter i z 0 j + insertParameter i 0 0 j
      cases j using Fin.succAboveCases i <;> simp [insertParameter]
  rw [h]
  exact (faceLinear i).hasFDerivAt.add_const _

/-- The slanted face has edge vectors from vertex zero of the coordinate frame. -/
theorem faceLinear_zero_single (j : Fin p) :
    faceLinear 0 (EuclideanSpace.single j 1) =
      EuclideanSpace.single j.succ 1 - EuclideanSpace.single 0 1 := by
  refine PiLp.ext fun k => ?_
  change insertParameter 0 (EuclideanSpace.single j 1)
    (-(∑ l, (EuclideanSpace.single j (1 : ℝ)) l)) k = _
  cases k using Fin.cases <;> simp [insertParameter, EuclideanSpace.single, PiLp.single_apply]

/-- The coordinate face opposite vertex `i+1` omits the `i`th basis vector in order. -/
theorem faceLinear_succ_single (i : Fin (p + 1)) (j : Fin p) :
    faceLinear i.succ (EuclideanSpace.single j 1) =
      EuclideanSpace.single (i.succAbove j) 1 := by
  refine PiLp.ext fun k => ?_
  change insertParameter i (EuclideanSpace.single j 1) 0 k = _
  cases k using Fin.succAboveCases i <;>
    simp [insertParameter, EuclideanSpace.single, PiLp.single_apply,
      Fin.succAbove_right_injective.eq_iff, Ne.symm (Fin.succAbove_ne i j)]

section Geometry

open MathlibExt.Geometry.CenteredSimplex

-- Forget the Euclidean norm, then apply the centered dilation.
private def centeredCoordinates (p : ℕ) : E p ≃ₜ (Fin p → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).toHomeomorph.trans
    (AffineEquiv.toContinuousAffineEquiv (dilation p)).toHomeomorph

/-- The parameter simplex is the inverse image of the centered simplex by
`Function.Injective.preimage_image` for its dilation. -/
private theorem parameterDomain_preimage (p : ℕ) :
    D p = centeredCoordinates p ⁻¹' centeredSimplex p := by
  change WithLp.ofLp ⁻¹' solidSimplex p =
    WithLp.ofLp ⁻¹' ((dilation p) ⁻¹' ((dilation p) '' solidSimplex p))
  rw [(dilation p).injective.preimage_image]

/-- Transport `isCompact_centeredSimplex` to the closed parameter simplex in every dimension. -/
theorem isCompact_standardParameterDomain (p : ℕ) : IsCompact (D p) := by
  rw [parameterDomain_preimage, Homeomorph.isCompact_preimage]
  exact isCompact_centeredSimplex p

/-- The parameter simplex has nonempty interior in every dimension, by
`interior_centeredSimplex_nonempty` under the centered dilation. -/
theorem interior_standardParameterDomain_nonempty (p : ℕ) : (interior (D p)).Nonempty := by
  rw [parameterDomain_preimage, ← Homeomorph.preimage_interior]
  exact (interior_centeredSimplex_nonempty p).preimage (centeredCoordinates p).surjective

/-- Transport `convex_centeredSimplex` and use `uniqueDiffOn_convex` to get unique
derivatives on the whole parameter simplex, including the corners. -/
theorem uniqueDiffOn_standardParameterDomain (p : ℕ) : UniqueDiffOn ℝ (D p) := by
  refine uniqueDiffOn_convex ?_ (interior_standardParameterDomain_nonempty p)
  rw [parameterDomain_preimage]
  exact ((convex_centeredSimplex p).affine_preimage (dilation p).toAffineMap).linear_preimage
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).toLinearEquiv.toLinearMap

end Geometry

/-- Specialize `Convexity.StdSimplex.range_toFun_comp_weights` to tail parameters. -/
private theorem exists_weights {y : E p} (hy : y ∈ D p) :
    ∃ x : SimplexCategory.toTop.obj ⦋p⦌, ∀ j, x.down.weights j = upperParameter 0 y j := by
  have h : (fun j => upperParameter 0 y j) ∈
      range (fun w : Convexity.StdSimplex ℝ (Fin (p + 1)) => ⇑w.weights) := by
    rw [Convexity.StdSimplex.range_toFun_comp_weights]
    exact ⟨mem_iInter.mpr (upperParameter_mem 0 hy).1, sum_upperParameter 0 y⟩
  obtain ⟨w, hw⟩ := h
  exact ⟨⟨w⟩, fun j => congrFun hw j⟩

/-- Compute the native face weights using `Finsupp.mapDomain_apply_of_injective` and
`Finsupp.mapDomain_of_notMem_range` at the skipped vertex. -/
private theorem face_coordinates (i : Fin (p + 2)) (x : SimplexCategory.toTop.obj ⦋p⦌)
    (y : E p) (hx : ∀ j, x.down.weights j = upperParameter 0 y j) :
    simplexCoordinates (p + 1) ((SimplexCategory.toTop.map (SimplexCategory.δ i)).hom x) =
      parameterFace i y := by
  refine PiLp.ext fun j => ?_
  change (Convexity.StdSimplex.map i.succAbove x.down).weights j.succ = _
  rw [Convexity.StdSimplex.weights_map]
  cases i using Fin.cases with
  | zero =>
    rw [← Fin.zero_succAbove j, Finsupp.mapDomain_apply_of_injective
      Fin.succAbove_right_injective, hx]
    rfl
  | succ i =>
    change Finsupp.mapDomain i.succ.succAbove x.down.weights j.succ = insertParameter i y 0 j
    cases j using Fin.succAboveCases i with
    | x =>
      rw [Finsupp.mapDomain_of_notMem_range]
      · simp [insertParameter]
      · rintro ⟨a, ha⟩
        exact Fin.succAbove_ne _ _ ha
    | p j =>
      rw [← Fin.succ_succAbove_succ, Finsupp.mapDomain_apply_of_injective
        Fin.succAbove_right_injective, hx]
      simp [upperParameter, insertParameter]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [SmoothSingularSource (n := n) (M := M)]

local notation "S" => smoothSingularSet (n := n) (M := M)
local notation "𝕀" => 𝓘(ℝ, Coordinates n)

/-- For a global smooth real form and a simplex witness, express `pullback` along its
extension as a form on the ambient parameter space. -/
def SmoothSimplexModel.parameterForm {q : ℕ} {σ : nativeSingularSet (M := M) _⦋q⦌}
    (s : SmoothSimplexModel (n := n) q σ) (α : GlobalForms ℝ (Coordinates n) M p)
    (x : E q) : E q [⋀^Fin p]→L[ℝ] ℝ :=
  pullback ℝ (E q) (E q) (Coordinates n) M s.map α.val ⟨x, trivial⟩

/-- In a real charted space with `SmoothSingularSource`, arbitrary smooth witnesses for a
simplex and one of its native faces agree after restriction in tail coordinates, including
on the boundary of the face. -/
theorem SmoothSimplexModel.face_eqOn {σ : S _⦋p + 1⦌} (i : Fin (p + 2))
    (s : SmoothSimplexModel (n := n) (p + 1) σ.val)
    (t : SmoothSimplexModel (n := n) p ((S).δ i σ).val) :
    EqOn t.map (s.map ∘ parameterFace i) (D p) := by
  intro y hy
  obtain ⟨x, hx⟩ := exists_weights hy
  have hxy : simplexCoordinates p x = y := by
    refine PiLp.ext fun j => ?_
    change x.down.weights j.succ = _
    rw [hx]
    simp [upperParameter, insertParameter]
  have h := t.normalized x
  rw [hxy] at h
  have hs := s.normalized ((SimplexCategory.toTop.map (SimplexCategory.δ i)).hom x)
  rw [face_coordinates i x y hx] at hs
  exact h.symm.trans hs

/-- In a real charted space with `SmoothSingularSource`, given smooth witnesses for a simplex
and its native face, the pullback of a global smooth real form along the face witness equals
the affine face pullback of the simplex witness's parameter form on the closed face domain. -/
theorem SmoothSimplexModel.parameterForm_face {σ : S _⦋p + 1⦌} (i : Fin (p + 2))
    (s : SmoothSimplexModel (n := n) (p + 1) σ.val)
    (t : SmoothSimplexModel (n := n) p ((S).δ i σ).val)
    {r : ℕ} (α : GlobalForms ℝ (Coordinates n) M r) {y : E p} (hy : y ∈ D p) :
    t.parameterForm α y =
      (s.parameterForm α (parameterFace i y)).compContinuousLinearMap (faceLinear i) := by
  have ht := (t.smooth.contMDiffAt
    (t.open_neighborhood.mem_nhds (t.contains hy))).mdifferentiableAt (by simp)
  have hs := (s.smooth.contMDiffAt (s.open_neighborhood.mem_nhds
    (s.contains (parameterFace_mem i hy)))).mdifferentiableAt (by simp)
  have hf := (hasFDerivAt_parameterFace i y).differentiableAt.mdifferentiableAt
  have hu := (uniqueDiffOn_standardParameterDomain p).uniqueMDiffOn y hy
  have he := SmoothSimplexModel.face_eqOn (σ := σ) i s t
  have hd := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, E p)) (I' := 𝕀) he hy
  rw [mfderivWithin_eq_mfderiv hu ht, mfderivWithin_eq_mfderiv hu (hs.comp y hf),
    mfderiv_comp y hs hf, mfderiv_eq_fderiv, (hasFDerivAt_parameterFace i y).fderiv] at hd
  let a : M → Coordinates n [⋀^Fin r]→L[ℝ] ℝ := fun z => α.val ⟨z, trivial⟩
  change (a (t.map y)).compContinuousLinearMap
    (show E p →L[ℝ] Coordinates n from mfderiv 𝓘(ℝ, E p) 𝕀 t.map y) = _
  rw [hd, he hy]
  rfl

end MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
