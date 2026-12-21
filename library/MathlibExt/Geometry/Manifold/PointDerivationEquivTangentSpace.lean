/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.MFDeriv.Defs

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import MathlibExt.Analysis.Calculus.HadamardLemma

/-!
# Point derivations are tangent vectors

Let `M` be a Hausdorff smooth manifold modelled on a finite-dimensional real normed space `E`, with
a model with corners `I` that has no boundary (`I.Boundaryless`, so that the range of `I` is all of
`E`); locality of point derivations is proved without this assumption. This file proves that the
space `PointDerivation I p` of derivations at `p` of the algebra `C^∞⟮I, M; ℝ⟯` of smooth real
functions is linearly equivalent to the tangent space `TangentSpace I p`: a tangent vector `v`
corresponds to the derivation `f ↦ mfderiv I 𝓘(ℝ) f p v` (differentiation in the direction `v`), and
every point derivation arises in this way from exactly one tangent vector.

The proof goes through the following ingredients, which are stated separately:

* every point derivation kills constant functions and satisfies the Leibniz rule
  `D (f * g) = f p * D g + g p * D f` (`PointDerivation.apply_const`,
  `PointDerivation.apply_mul`);
* differentiation in a fixed direction is a point derivation, for any model and any nontrivially
  normed field (`PointDerivation.ofTangentSpace`), and it is compatible with Mathlib's
  differential of point derivations (`PointDerivation.hfdifferential_ofTangentSpace`);
* locality: by multiplying with a smooth bump function, a point derivation only depends on the
  germ of a function at `p` (`PointDerivation.apply_eq_of_eventuallyEq`);
* in a chart, Hadamard's lemma (`Convex.exists_contDiffOn_eq_add_sum_basis`) writes a smooth
  function near `p` as `f p + ∑ i, xⁱ gᵢ` with coordinates `xⁱ` vanishing at `p`, so that the
  Leibniz rule computes `D f` as a directional derivative of `f`
  (`PointDerivation.ofTangentSpace_surjective`).

## Main declarations

* `PointDerivation.ofTangentSpace I p : TangentSpace I p →ₗ[𝕜] PointDerivation I p`.
* `PointDerivation.equivTangentSpace I p : PointDerivation I p ≃ₗ[ℝ] TangentSpace I p`, with
  `PointDerivation.equivTangentSpace_symm_apply_apply` and
  `PointDerivation.mfderiv_equivTangentSpace` describing both directions.
* `PointDerivation.equivTangentSpace_hfdifferential`: the equivalence turns the differential
  `𝒅ₕ` of point derivations into `mfderiv`.
* `PointDerivation.existsUnique_eq_fderiv`: the vector-space case.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Lemma 3.4(a), Proposition 3.8 and
  Proposition 3.13; the manifold statement implies Proposition 3.10.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Filter Function
open scoped Manifold ContDiff Topology Derivation

noncomputable section

namespace PointDerivation

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p : M}

/-- The Leibniz rule of a point derivation `D` at `p`, written with ordinary products:
`D (f * g) = f p * D g + g p * D f` for smooth functions `f` and `g`. -/
theorem apply_mul (D : PointDerivation I p) (f g : C^∞⟮I, M; 𝕜⟯) :
    D (f * g) = f p * D g + g p * D f :=
  D.leibniz (M := 𝕜) (A := C^∞⟮I, M; 𝕜⟯⟨p⟩) f g

/-- A point derivation vanishes on every constant function. -/
@[simp]
theorem apply_const (D : PointDerivation I p) (c : 𝕜) :
    D (ContMDiffMap.const c : C^∞⟮I, M; 𝕜⟯) = 0 :=
  D.map_algebraMap c

/-- A point derivation sends the zero function to `0`. -/
@[simp]
theorem apply_zero (D : PointDerivation I p) : D (0 : C^∞⟮I, M; 𝕜⟯) = 0 :=
  D.map_zero

/-- A point derivation is additive on smooth functions. -/
theorem apply_add (D : PointDerivation I p) (f g : C^∞⟮I, M; 𝕜⟯) : D (f + g) = D f + D g :=
  D.map_add f g

/-- A point derivation commutes with subtraction of smooth functions. -/
theorem apply_sub (D : PointDerivation I p) (f g : C^∞⟮I, M; 𝕜⟯) : D (f - g) = D f - D g :=
  D.map_sub f g

/-- A point derivation is `𝕜`-linear: `D (c • f) = c * D f`. -/
theorem apply_smul (D : PointDerivation I p) (c : 𝕜) (f : C^∞⟮I, M; 𝕜⟯) :
    D (c • f) = c * D f :=
  D.map_smul c f

/-- A point derivation commutes with finite sums of smooth functions. -/
theorem apply_sum (D : PointDerivation I p) {ι : Type*} (s : Finset ι) (f : ι → C^∞⟮I, M; 𝕜⟯) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) :=
  map_sum D f s

variable (I p) in
/-- Differentiation in the direction of a tangent vector: the tangent vector `v` at `p` gives
the point derivation `f ↦ mfderiv I 𝓘(𝕜) f p v` at `p`. This map is linear in `v`. -/
def ofTangentSpace : TangentSpace I p →ₗ[𝕜] PointDerivation I p where
  toFun v := Derivation.mk'
    { toFun f := mfderiv I 𝓘(𝕜) f p v
      map_add' f g :=
        DFunLike.congr_fun (mfderiv_add (f.contMDiff.mdifferentiableAt (by simp))
          (g.contMDiff.mdifferentiableAt (by simp))) v
      map_smul' c f :=
        DFunLike.congr_fun
          ((f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul c).mfderiv v }
    fun f g ↦
      DFunLike.congr_fun
        ((f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.mul
          (g.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v
  map_add' v w := Derivation.ext fun f ↦ map_add (mfderiv I 𝓘(𝕜) f p) v w
  map_smul' c v := Derivation.ext fun f ↦ map_smul (mfderiv I 𝓘(𝕜) f p) c v

/-- The point derivation given by a tangent vector `v` at `p` sends a smooth function `f` to its
derivative `mfderiv I 𝓘(𝕜) f p v` in the direction `v`. -/
@[simp]
theorem ofTangentSpace_apply_apply (v : TangentSpace I p) (f : C^∞⟮I, M; 𝕜⟯) :
    ofTangentSpace I p v f = mfderiv I 𝓘(𝕜) f p v :=
  rfl

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M']

/-- For a smooth map `F : M → M'` with `F x = y`, the differential `𝒅ₕ` of point derivations
sends the derivative in the direction `v` at `x` to the derivative in the direction
`mfderiv I I' F x v` at `y`. -/
theorem hfdifferential_ofTangentSpace {F : C^∞⟮I, M; I', M'⟯} {x : M} {y : M'} (h : F x = y)
    (v : TangentSpace I x) :
    𝒅ₕ h (ofTangentSpace I x v) = ofTangentSpace I' y (mfderiv I I' F x v) := by
  ext g
  subst h
  change mfderiv I 𝓘(𝕜) (g ∘ F) x v = mfderiv I' 𝓘(𝕜) g (F x) (mfderiv I I' F x v)
  exact DFunLike.congr_fun (mfderiv_comp x (g.contMDiff.mdifferentiableAt (by simp))
    (F.contMDiff.mdifferentiableAt (by simp))) v

end General

section Locality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {p : M}

/-- **Locality of point derivations.** On a Hausdorff smooth manifold modelled on a
finite-dimensional real space (possibly with boundary), a point derivation at `p` vanishes on
every smooth function that vanishes on a neighbourhood of `p`. -/
theorem apply_eq_zero_of_eventuallyEq_zero (D : PointDerivation I p) {f : C^∞⟮I, M; ℝ⟯}
    (hf : ⇑f =ᶠ[𝓝 p] 0) : D f = 0 := by
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hf
  let Ψ : C^∞⟮I, M; ℝ⟯ := ⟨ψ, ψ.contMDiff⟩
  have hprod : Ψ * f = 0 := by
    ext x
    by_cases hx : x ∈ tsupport ψ
    · change ψ x * f x = 0
      rw [show f x = 0 from hψ hx, mul_zero]
    · change ψ x * f x = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hψp : ψ p = 1 := ψ.eventuallyEq_one.eq_of_nhds
  have hfp : f p = 0 := hf.eq_of_nhds
  have h := D.apply_mul Ψ f
  rw [hprod, apply_zero] at h
  simpa [Ψ, hψp, hfp] using h.symm

/-- **Locality of point derivations.** On a Hausdorff smooth manifold modelled on a
finite-dimensional real space (possibly with boundary), two smooth functions that agree on a
neighbourhood of `p` have the same image under every point derivation at `p`. -/
theorem apply_eq_of_eventuallyEq (D : PointDerivation I p) {f g : C^∞⟮I, M; ℝ⟯}
    (h : ⇑f =ᶠ[𝓝 p] ⇑g) : D f = D g := by
  have h0 : D (f - g) = 0 :=
    D.apply_eq_zero_of_eventuallyEq_zero (h.mono fun x hx ↦ by simp [hx])
  rw [apply_sub] at h0
  exact sub_eq_zero.mp h0

/-- Composing with the extended chart at `p` a function that is smooth on a neighbourhood of
`extChartAt I p p` gives a germ at `p` that is the germ of some smooth function on all of `M`
(cut off by a bump function). -/
private theorem exists_eventuallyEq_comp_extChartAt {s : Set E}
    (hs : s ∈ 𝓝 (extChartAt I p p)) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g s) :
    ∃ G : C^∞⟮I, M; ℝ⟯, ⇑G =ᶠ[𝓝 p] g ∘ extChartAt I p := by
  have hU : (extChartAt I p).source ∩ extChartAt I p ⁻¹' interior s ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((continuousAt_extChartAt p).preimage_mem_nhds (interior_mem_nhds.mpr hs))
  obtain ⟨ψ, -, hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p).mem_iff.mp hU
  refine ⟨⟨fun x ↦ ψ x * g (extChartAt I p x), ?_⟩, ?_⟩
  · refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hx' := hψ (tsupport_mul_subset_left hx)
    have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) x :=
      contMDiffAt_extChartAt' (by simpa [extChartAt_source] using hx'.1)
    have hg' : ContDiffAt ℝ ∞ g (extChartAt I p x) :=
      hg.contDiffAt (mem_interior_iff_mem_nhds.mp hx'.2)
    exact (ψ.contMDiff x).mul (hg'.contMDiffAt.comp x hφ)
  · filter_upwards [ψ.eventuallyEq_one] with x hx
    simp [hx]

end Locality

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] {p : M}

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- On a manifold whose model with corners `I` has no boundary (`I.Boundaryless`, so that the range
of `I` is all of `E`), the derivative of a smooth function at `p` is the derivative of the function
read in the extended chart at `p`. -/
private theorem mfderiv_apply_eq_fderiv_comp_extChartAt_symm (f : C^∞⟮I, M; ℝ⟯)
    (v : TangentSpace I p) :
    mfderiv I 𝓘(ℝ) f p v = fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p p) v := by
  refine (DFunLike.congr_fun (f.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ)
    f p).mfderiv_abuse v).trans ?_
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_comp,
    I.range_eq_univ, fderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem contDiffOn_comp_extChartAt_symm (f : C^∞⟮I, M; ℝ⟯) :
    ContDiffOn ℝ ∞ (f ∘ (extChartAt I p).symm) (extChartAt I p).target :=
  contMDiffOn_iff_contDiffOn.mp (f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm p))

/-- On a Hausdorff smooth manifold modelled on a finite-dimensional real space, whose model with
corners `I` has no boundary (`I.Boundaryless`, so that the range of `I` is all of `E`), every point
derivation at `p` is the derivative in the direction of some tangent vector:
`PointDerivation.ofTangentSpace I p` is surjective. -/
theorem ofTangentSpace_surjective : Surjective (ofTangentSpace I p) := by
  intro D
  set φ := extChartAt I p
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := I) p)
  let b := Module.finBasis ℝ E
  have hcoord : ∀ i, ∃ X : C^∞⟮I, M; ℝ⟯,
      ⇑X =ᶠ[𝓝 p] (fun y ↦ b.repr (y - φ p) i) ∘ φ := fun i ↦ by
    refine exists_eventuallyEq_comp_extChartAt univ_mem ?_
    have : ContDiff ℝ ∞ fun y : E ↦ LinearMap.toContinuousLinearMap (b.coord i) (y - φ p) :=
      (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.comp (contDiff_id.sub contDiff_const)
    simpa using this.contDiffOn
  choose X hX using hcoord
  refine ⟨∑ i, D (X i) • b i, Derivation.ext fun (f : C^∞⟮I, M; ℝ⟯) ↦ ?_⟩
  have hF : ContDiffOn ℝ ∞ (f ∘ φ.symm) (Metric.ball (φ p) r) :=
    (contDiffOn_comp_extChartAt_symm f).mono hball
  obtain ⟨g, hg, hga, hfg⟩ := (convex_ball (φ p) r).exists_contDiffOn_eq_add_sum_basis b
    (n := ⊤) Metric.isOpen_ball (Metric.mem_ball_self hr) (by simpa using hF)
  have hY : ∀ i, ∃ Y : C^∞⟮I, M; ℝ⟯, ⇑Y =ᶠ[𝓝 p] g i ∘ φ := fun i ↦
    exists_eventuallyEq_comp_extChartAt (Metric.ball_mem_nhds _ hr) (hg i)
  choose Y hY using hY
  have hgerm : ⇑f =ᶠ[𝓝 p] ⇑(ContMDiffMap.const (f p) + ∑ i, X i * Y i : C^∞⟮I, M; ℝ⟯) := by
    have hball' : φ ⁻¹' Metric.ball (φ p) r ∈ 𝓝 p :=
      (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [extChartAt_source_mem_nhds (I := I) p, hball', eventually_all.mpr hX,
      eventually_all.mpr hY] with x hxs hxb hXx hYx
    have h := hfg (φ x) hxb
    simp only [comp_apply, φ.left_inv hxs, φ, extChartAt_to_inv] at h
    change f x = ContMDiffMap.evalRingHom (R := ℝ) (I := I) (I' := 𝓘(ℝ)) (n := ∞) x
      (ContMDiffMap.const (f p) + ∑ i, X i * Y i)
    rw [map_add, map_sum]
    simp only [map_mul]
    change f x = f p + ∑ i, X i x * Y i x
    simp only [hXx, hYx, comp_apply, smul_eq_mul] at h ⊢
    exact h
  have hXp : ∀ i, X i p = 0 := fun i ↦ by simpa using (hX i).eq_of_nhds
  have hYp : ∀ i, Y i p = fderiv ℝ (f ∘ φ.symm) (φ p) (b i) := fun i ↦ by
    rw [(hY i).eq_of_nhds]
    exact hga i
  have hD : D f = ∑ i, Y i p * D (X i) := by
    refine (D.apply_eq_of_eventuallyEq hgerm).trans ?_
    refine (D.apply_add _ _).trans ?_
    rw [apply_const, zero_add]
    refine (D.apply_sum _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine (D.apply_mul (X i) (Y i)).trans ?_
    rw [hXp, zero_mul, zero_add]
  have hv : fderiv ℝ (f ∘ φ.symm) (φ p) (∑ i, D (X i) • b i : E) =
      ∑ i, D (X i) * fderiv ℝ (f ∘ φ.symm) (φ p) (b i) := by
    simp [map_sum, map_smul]
  rw [ofTangentSpace_apply_apply, mfderiv_apply_eq_fderiv_comp_extChartAt_symm, hD]
  exact hv.trans (Finset.sum_congr rfl fun i _ ↦ by rw [hYp, mul_comm])

/-- On a Hausdorff smooth manifold modelled on a finite-dimensional real space, whose model with
corners `I` has no boundary (`I.Boundaryless`, so that the range of `I` is all of `E`), a tangent
vector at `p` is determined by the derivatives in its direction of the smooth functions:
`PointDerivation.ofTangentSpace I p` is injective. -/
theorem ofTangentSpace_injective : Injective (ofTangentSpace I p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) (V := E) fun ℓ ↦ ?_
  set φ := extChartAt I p
  obtain ⟨X, hX⟩ := exists_eventuallyEq_comp_extChartAt (I := I) (p := p) univ_mem
    (g := fun y ↦ ℓ (y - φ p)) (ℓ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have h0 : ofTangentSpace I p v X = 0 := by rw [hv]; rfl
  rw [ofTangentSpace_apply_apply, mfderiv_apply_eq_fderiv_comp_extChartAt_symm] at h0
  have ht : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
    have := (continuousAt_extChartAt_symm (I := I) p).tendsto
    rwa [extChartAt_to_inv] at this
  have hloc : ⇑X ∘ φ.symm =ᶠ[𝓝 (φ p)] fun y ↦ ℓ (y - φ p) := by
    filter_upwards [ht.eventually hX, extChartAt_target_mem_nhds (I := I) p] with y hy hyt
    change X (φ.symm y) = _
    rw [hy, comp_apply, φ.right_inv hyt]
  have hℓ : HasFDerivAt (fun y ↦ ℓ (y - φ p)) (ℓ.comp (ContinuousLinearMap.id ℝ E)) (φ p) :=
    ℓ.hasFDerivAt.comp (φ p) ((hasFDerivAt_id (φ p)).sub_const (φ p))
  rw [hloc.fderiv_eq, hℓ.fderiv] at h0
  simpa using h0

variable (I p) in
/-- On a Hausdorff smooth manifold `M` modelled on a finite-dimensional real space, whose model with
corners `I` has no boundary (`I.Boundaryless`, so that the range of `I` is all of `E`), the point
derivations at `p` of the algebra of smooth real functions form a real vector space linearly
equivalent to the tangent space at `p`. The inverse equivalence sends a tangent vector `v` to the
derivation `f ↦ mfderiv I 𝓘(ℝ) f p v` (`PointDerivation.equivTangentSpace_symm_apply_apply`), and
the equivalence sends a point derivation `D` to the unique tangent vector `v` with
`D f = mfderiv I 𝓘(ℝ) f p v` for every smooth `f` (`PointDerivation.mfderiv_equivTangentSpace`). -/
def equivTangentSpace : PointDerivation I p ≃ₗ[ℝ] TangentSpace I p :=
  (LinearEquiv.ofBijective (ofTangentSpace I p)
    ⟨ofTangentSpace_injective, ofTangentSpace_surjective⟩).symm

/-- The inverse of `PointDerivation.equivTangentSpace I p` is
`PointDerivation.ofTangentSpace I p`, differentiation in the direction of a tangent vector. -/
theorem equivTangentSpace_symm_apply (v : TangentSpace I p) :
    (equivTangentSpace I p).symm v = ofTangentSpace I p v :=
  rfl

/-- The inverse of `PointDerivation.equivTangentSpace I p` sends a tangent vector `v` to the
derivation `f ↦ mfderiv I 𝓘(ℝ) f p v`. -/
@[simp]
theorem equivTangentSpace_symm_apply_apply (v : TangentSpace I p) (f : C^∞⟮I, M; ℝ⟯) :
    (equivTangentSpace I p).symm v f = mfderiv I 𝓘(ℝ) f p v :=
  rfl

/-- The tangent vector attached to a point derivation `D` at `p` by
`PointDerivation.equivTangentSpace` is a direction in which every smooth function `f` has
derivative `D f`. -/
@[simp]
theorem mfderiv_equivTangentSpace (D : PointDerivation I p) (f : C^∞⟮I, M; ℝ⟯) :
    mfderiv I 𝓘(ℝ) f p (equivTangentSpace I p D) = D f := by
  rw [← equivTangentSpace_symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- A point derivation `D` at `p` corresponds to the tangent vector `v` under
`PointDerivation.equivTangentSpace` if and only if `D f = mfderiv I 𝓘(ℝ) f p v` for every smooth
function `f`. -/
theorem equivTangentSpace_eq_iff {D : PointDerivation I p} {v : TangentSpace I p} :
    equivTangentSpace I p D = v ↔ ∀ f : C^∞⟮I, M; ℝ⟯, D f = mfderiv I 𝓘(ℝ) f p v := by
  rw [← (equivTangentSpace I p).symm.injective.eq_iff, LinearEquiv.symm_apply_apply]
  constructor
  · rintro rfl f
    rfl
  · exact fun h ↦ Derivation.ext fun f ↦ h f

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']

/-- Let `F : M → M'` be a smooth map between Hausdorff smooth manifolds modelled on
finite-dimensional real spaces, both with models with corners without boundary (`I.Boundaryless` and
`I'.Boundaryless`), with `F x = y`. Under the identifications `PointDerivation.equivTangentSpace` of
point derivations with tangent vectors at `x` and at `y`, the differential `𝒅ₕ` of point derivations
becomes the derivative `mfderiv I I' F x`. -/
theorem equivTangentSpace_hfdifferential {F : C^∞⟮I, M; I', M'⟯} {x : M} {y : M'}
    (h : F x = y) (D : PointDerivation I x) :
    equivTangentSpace I' y (𝒅ₕ h D) = mfderiv I I' F x (equivTangentSpace I x D) := by
  subst h
  apply (equivTangentSpace I' (F x)).symm.injective
  rw [LinearEquiv.symm_apply_apply, equivTangentSpace_symm_apply,
    ← hfdifferential_ofTangentSpace rfl, ← equivTangentSpace_symm_apply,
    LinearEquiv.symm_apply_apply]

end Chart

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a : E}

/-- **Point derivations on a vector space.** On a finite-dimensional real normed space `E`, for
every point derivation `D` at `a` of the algebra of smooth real functions on `E` there is a
unique vector `v : E` such that `D f = fderiv ℝ f a v` for every smooth `f`. -/
theorem existsUnique_eq_fderiv (D : PointDerivation 𝓘(ℝ, E) a) :
    ∃! v : E, ∀ f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯, D f = fderiv ℝ f a v := by
  have hm : ∀ (f : C^∞⟮𝓘(ℝ, E), E; ℝ⟯) (v : E),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a v = fderiv ℝ f a v := fun f v ↦
    DFunLike.congr_fun mfderiv_eq_fderiv v
  refine ⟨equivTangentSpace 𝓘(ℝ, E) a D, fun f ↦ ?_, fun w hw ↦ ?_⟩
  · exact (mfderiv_equivTangentSpace D f).symm.trans (hm f _)
  · exact (equivTangentSpace_eq_iff.mpr fun f ↦ (hw f).trans (hm f w).symm).symm

end VectorSpace

end PointDerivation
