/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.MorseFunction
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Dual.Lemmas
import MathlibExt.Geometry.Manifold.MorseChartLemma
import MathlibExt.Geometry.Manifold.Sard
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

open scoped Manifold ContDiff Topology

namespace MathlibExt.Geometry.Manifold.MorseExistenceWanted

open MathlibExt.Geometry.Manifold.ReebSphereWanted
open MathlibExt.Geometry.Manifold.MorseTheoryWanted
open MathlibExt.Geometry.Manifold.SardWanted

open Set

universe uM

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
variable [T2Space M] [SecondCountableTopology M]

/-- Chart-critical: the derivative of `g` in the chart at `c` vanishes at `y`. -/
private def mfe_crit (g : M → ℝ) (c y : M) : Prop :=
  fderiv ℝ (g ∘ (extChartAt I c).symm) ((extChartAt I c) y) = 0

/-- Chart-nondegenerate: the chart Hessian of `g` at `y` has trivial kernel. -/
private def mfe_nondeg (g : M → ℝ) (c y : M) : Prop :=
  ∀ v : E, (∀ w : E, fderiv ℝ (fderiv ℝ (g ∘ (extChartAt I c).symm))
    ((extChartAt I c) y) v w = 0) → v = 0

omit [I.Boundaryless] [IsManifold I (⊤ : ℕ∞) M] in
/-- A countable smooth bump covering of `M`. -/
private lemma mfe_cover :
    ∃ (ι : Type uM) (_ : Countable ι), Nonempty (SmoothBumpCovering ι I M univ) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨ι, fs, -⟩ := SmoothBumpCovering.exists_isSubordinate I
    (isClosed_univ (X := M)) (fun x _ => Filter.univ_mem)
  refine ⟨ι, ?_, ⟨fs⟩⟩
  have hne : ∀ i, (Function.support (fs i)).Nonempty := fun i => (fs i).nonempty_support
  have hcount := fs.locallyFinite.countable_univ hne
  rwa [Set.countable_univ_iff] at hcount

section MFEparam

variable {ι : Type uM} [Countable ι] (fs : SmoothBumpCovering ι I M univ)

/-- The parametrized function `F a x = ∑ᶠ i, ψ i x * a i (χ i x)`. -/
private noncomputable def mfe_F (a : ι → (E →L[ℝ] ℝ)) (x : M) : ℝ :=
  ∑ᶠ i, (fs i x) * (a i ((extChartAt I (fs.c i)) x))

omit [I.Boundaryless] [SecondCountableTopology M] [Countable ι] in
/-- The vector version of each term is smooth. -/
private lemma mfe_vec_smooth (i : ι) :
    ContMDiff I 𝓘(ℝ, E) ∞
      (fun x => (fs i x) • ((extChartAt I (fs.c i)) x)) := by
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ ⇑(extChartAt I (fs.c i))
      (chartAt H (fs.c i)).source :=
    contMDiffOn_extChartAt
  exact (fs i).contMDiff_smul hchart

omit [I.Boundaryless] [SecondCountableTopology M] [Countable ι] in
/-- Each term of `F` is smooth. -/
private lemma mfe_term_smooth (a : ι → (E →L[ℝ] ℝ)) (i : ι) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => (fs i x) * (a i ((extChartAt I (fs.c i)) x))) := by
  simpa [Function.comp_def] using (a i).contMDiff.comp (mfe_vec_smooth fs i)

omit [I.Boundaryless] [SecondCountableTopology M] [Countable ι] in
/-- `F a` is smooth. -/
private lemma mfe_F_smooth (a : ι → (E →L[ℝ] ℝ)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (mfe_F fs a) := by
  unfold mfe_F
  apply contMDiff_finsum (fun i => mfe_term_smooth fs a i)
  refine fs.locallyFinite.subset ?_
  intro i x hx
  simp only [Function.mem_support, ne_eq] at hx ⊢
  exact left_ne_zero_of_mul hx

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [Countable ι] in
/-- Linearity in the parameter at a point. -/
private lemma mfe_F_update [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ)) (i : ι) (v : E →L[ℝ] ℝ)
    (x : M) :
    mfe_F fs (Function.update a i v) x =
      mfe_F fs (Function.update a i 0) x +
        (fs i x) * (v ((extChartAt I (fs.c i)) x)) := by
  have hfin (b : ι → (E →L[ℝ] ℝ)) :
      (Function.support fun j => fs j x * b j (extChartAt I (fs.c j) x)).Finite :=
    (fs.point_finite x).subset fun j hj => left_ne_zero_of_mul hj
  have hsplit : Function.update a i v = Function.update a i 0 + Pi.single i v := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  simp only [mfe_F, hsplit, Pi.add_apply, add_apply, mul_add]
  rw [finsum_add_distrib (hfin _) (hfin _),
    finsum_eq_single (fun j => fs j x * (Pi.single i v : ι → (E →L[ℝ] ℝ)) j _) i
      fun j hj => by simp [hj], Pi.single_eq_same]

/-- Index of the bump equal to `1` near `x`. -/
private noncomputable def mfe_idx (x : M) : ι := fs.ind x (Set.mem_univ x)

/-- Open neighbourhood of `x` on which the bump at `mfe_idx x` equals `1`. -/
private noncomputable def mfe_O (x : M) : Set M :=
  interior {y | fs (mfe_idx fs x) y = 1}

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [Countable ι] in
/-- Properties of `mfe_O`. -/
private lemma mfe_O_props (x : M) :
    IsOpen (mfe_O fs x) ∧ x ∈ mfe_O fs x ∧
    (∀ y ∈ mfe_O fs x, fs (mfe_idx fs x) y = 1) ∧
    mfe_O fs x ⊆ (extChartAt I (fs.c (mfe_idx fs x))).source := by
  have heq : (fs (mfe_idx fs x)) =ᶠ[𝓝 x] 1 :=
    fs.eventuallyEq_one x (Set.mem_univ x)
  have hS : {y | fs (mfe_idx fs x) y = 1} ∈ 𝓝 x := heq
  have h1 : ∀ y ∈ mfe_O fs x, fs (mfe_idx fs x) y = 1 := fun y hy => interior_subset hy
  exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr hS, h1,
    fun y hy => fs.mem_extChartAt_source_of_eq_one (h1 y hy)⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- Compact pieces `K x ⊆ interior (L x)` inside `O x`. -/
private lemma mfe_KL_exists (x : M) :
    ∃ K L : Set M, IsCompact K ∧ IsCompact L ∧ x ∈ interior K ∧ K ⊆ interior L ∧
      L ⊆ mfe_O fs x := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨hOopen, hxO, -, -⟩ := mfe_O_props fs x
  obtain ⟨K, hKc, hxK, hKO⟩ := exists_compact_subset hOopen hxO
  obtain ⟨L, hLc, hKL, hLO⟩ := exists_compact_between hKc hOopen hKO
  exact ⟨K, L, hKc, hLc, hxK, hKL, hLO⟩

/-- The inner compact piece. -/
private noncomputable def mfe_K (x : M) : Set M :=
  Classical.choose (mfe_KL_exists fs x)

/-- The outer compact piece. -/
private noncomputable def mfe_L (x : M) : Set M :=
  Classical.choose (Classical.choose_spec (mfe_KL_exists fs x))

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- Properties of the compact pieces. -/
private lemma mfe_KL_props (x : M) :
    IsCompact (mfe_K fs x) ∧ IsCompact (mfe_L fs x) ∧ x ∈ interior (mfe_K fs x) ∧
    mfe_K fs x ⊆ interior (mfe_L fs x) ∧ mfe_L fs x ⊆ mfe_O fs x :=
  Classical.choose_spec (Classical.choose_spec (mfe_KL_exists fs x))

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [Countable ι] in
/-- Countably many interiors cover `M`. -/
private lemma mfe_T_exists :
    ∃ T : Set M, T.Countable ∧ ⋃ x ∈ T, interior (mfe_K fs x) = univ := by
  obtain ⟨T, hTc, hTeq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x => interior (mfe_K fs x)) (fun x => isOpen_interior)
  refine ⟨T, hTc, ?_⟩
  rw [hTeq]
  apply Set.eq_univ_of_forall
  intro x
  apply Set.mem_iUnion.mpr
  exact ⟨x, (mfe_KL_props fs x).2.2.1⟩

/-- The countable index set. -/
private noncomputable def mfe_T : Set M := Classical.choose (mfe_T_exists fs)

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [Countable ι] in
/-- `mfe_T` is countable. -/
private lemma mfe_T_countable : (mfe_T fs).Countable :=
  (Classical.choose_spec (mfe_T_exists fs)).1

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [Countable ι] in
/-- The interiors over `mfe_T` cover `M`. -/
private lemma mfe_T_cover : ⋃ x ∈ mfe_T fs, interior (mfe_K fs x) = univ :=
  (Classical.choose_spec (mfe_T_exists fs)).2

/-- The finite set of indices meeting `L x`. -/
private noncomputable def mfe_J (x : M) : Finset ι :=
  (fs.locallyFinite.finite_nonempty_inter_compact (mfe_KL_props fs x).2.1).toFinset

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- On `interior (L x)`, `F a` is a finite sum over `J x`. -/
private lemma mfe_sum_formula (x : M) (a : ι → (E →L[ℝ] ℝ)) (y : M)
    (hy : y ∈ interior (mfe_L fs x)) :
    mfe_F fs a y = ∑ j ∈ mfe_J fs x, (fs j y) * (a j ((extChartAt I (fs.c j)) y)) := by
  have hL : y ∈ mfe_L fs x := interior_subset hy
  have hsupp : Function.support
      (fun j => (fs j y) * (a j ((extChartAt I (fs.c j)) y))) ⊆ ↑(mfe_J fs x) := by
    intro j hj
    rw [Finset.mem_coe]
    unfold mfe_J
    rw [Set.Finite.mem_toFinset]
    change ((Function.support ↑(fs.toFun j)) ∩ mfe_L fs x).Nonempty
    have hj0 : fs j y ≠ 0 := left_ne_zero_of_mul hj
    exact ⟨y, hj0, hL⟩
  unfold mfe_F
  exact finsum_eq_sum_of_support_subset _ hsupp

/-- Chart points over `interior (L x)`. -/
private noncomputable def mfe_Omega (x : M) : Set E :=
  (extChartAt I (fs.c (mfe_idx fs x))).target ∩
    (extChartAt I (fs.c (mfe_idx fs x))).symm ⁻¹' interior (mfe_L fs x)

omit [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- `mfe_Omega x` is open. -/
private lemma mfe_Omega_open (x : M) : IsOpen (mfe_Omega fs x) :=
  (continuousOn_extChartAt_symm _).isOpen_inter_preimage
    (isOpen_extChartAt_target _) isOpen_interior

/-- The `j`-th vector piece composed with the chart inverse. -/
private noncomputable def mfe_h (x : M) (j : ι) : E → E :=
  (fun y => (fs j y) • ((extChartAt I (fs.c j)) y)) ∘
    (extChartAt I (fs.c (mfe_idx fs x))).symm

omit [I.Boundaryless] [SecondCountableTopology M] [Countable ι] in
/-- Each `mfe_h x j` is smooth on the chart target. -/
private lemma mfe_h_smooth (x : M) (j : ι) :
    ContDiffOn ℝ ∞ (mfe_h fs x j)
      (extChartAt I (fs.c (mfe_idx fs x))).target := by
  have hv : ContMDiff I 𝓘(ℝ, E) ∞
      (fun y => (fs j y) • ((extChartAt I (fs.c j)) y)) :=
    mfe_vec_smooth fs j
  have hcomp := hv.comp_contMDiffOn
    (contMDiffOn_extChartAt_symm (fs.c (mfe_idx fs x)))
  have hiff := contMDiffOn_iff_contDiffOn.mp hcomp
  unfold mfe_h
  exact hiff

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- `K x` lies in `O x` and in the chart source. -/
private lemma mfe_K_sub (x : M) :
    mfe_K fs x ⊆ mfe_O fs x ∧
    mfe_K fs x ⊆ (extChartAt I (fs.c (mfe_idx fs x))).source := by
  obtain ⟨-, -, -, hKL, hLO⟩ := mfe_KL_props fs x
  obtain ⟨-, -, -, hOsrc⟩ := mfe_O_props fs x
  have hKO : mfe_K fs x ⊆ mfe_O fs x :=
    fun y hy => hLO (interior_subset (hKL hy))
  exact ⟨hKO, fun y hy => hOsrc (hKO hy)⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- Chart values at `K x` lie in `mfe_Omega x`. -/
private lemma mfe_chi_mem (x : M) (y : M) (hy : y ∈ mfe_K fs x) :
    (extChartAt I (fs.c (mfe_idx fs x))) y ∈ mfe_Omega fs x := by
  have hysrc := (mfe_K_sub fs x).2 hy
  refine ⟨(extChartAt I (fs.c (mfe_idx fs x))).map_source hysrc, ?_⟩
  rw [Set.mem_preimage, (extChartAt I (fs.c (mfe_idx fs x))).left_inv hysrc]
  exact (mfe_KL_props fs x).2.2.2.1 hy

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- On `mfe_Omega x`, `F a ∘ symm` is the finite linear combination. -/
private lemma mfe_sum_Omega (x : M) (a : ι → (E →L[ℝ] ℝ)) (z : E)
    (hz : z ∈ mfe_Omega fs x) :
    ((mfe_F fs a) ∘ (extChartAt I (fs.c (mfe_idx fs x))).symm) z =
      ∑ j ∈ mfe_J fs x, (a j) ((mfe_h fs x j) z) := by
  have hzL : (extChartAt I (fs.c (mfe_idx fs x))).symm z ∈ interior (mfe_L fs x) :=
    hz.2
  have hsum := mfe_sum_formula fs x a _ hzL
  rw [Function.comp_apply, hsum]
  apply Finset.sum_congr rfl
  intro j _
  show (fs j _) * _ = (a j) ((mfe_h fs x j) z)
  unfold mfe_h
  rw [Function.comp_apply, map_smul, smul_eq_mul]

omit [SecondCountableTopology M] [Countable ι] in
/-- First-derivative formula on `mfe_Omega x`. -/
private lemma mfe_D1 (x : M) (a : ι → (E →L[ℝ] ℝ)) (z : E)
    (hz : z ∈ mfe_Omega fs x) :
    fderiv ℝ ((mfe_F fs a) ∘ (extChartAt I (fs.c (mfe_idx fs x))).symm) z =
      ∑ j ∈ mfe_J fs x, (a j).comp (fderiv ℝ (mfe_h fs x j) z) := by
  have hOopen := mfe_Omega_open fs x
  have hmem : mfe_Omega fs x ∈ 𝓝 z := hOopen.mem_nhds hz
  unfold mfe_Omega at hz
  obtain ⟨hzT, -⟩ := hz
  have hevent : ((mfe_F fs a) ∘ (extChartAt I (fs.c (mfe_idx fs x))).symm)
      =ᶠ[𝓝 z] (fun z' => ∑ j ∈ mfe_J fs x, (a j) ((mfe_h fs x j) z')) := by
    filter_upwards [hmem] with z' hz'
    exact mfe_sum_Omega fs x a z' hz'
  have hdiff : ∀ j, DifferentiableAt ℝ (mfe_h fs x j) z := fun j =>
    ((mfe_h_smooth fs x j).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hzT)).differentiableAt (by simp)
  rw [hevent.fderiv_eq]
  exact (HasFDerivAt.fun_sum fun j _ =>
    (a j).hasFDerivAt.comp z (hdiff j).hasFDerivAt).fderiv

omit [SecondCountableTopology M] [Countable ι] in
/-- Joint continuity of a first-derivative term. -/
private lemma mfe_D1term_cont (x : M) (j : ι) :
    ContinuousOn (fun p : (ι → (E →L[ℝ] ℝ)) × E =>
      (p.1 j).comp (fderiv ℝ (mfe_h fs x j) p.2))
      (Set.univ ×ˢ mfe_Omega fs x) := by
  have hcont : ContinuousOn (fderiv ℝ (mfe_h fs x j))
      (extChartAt I (fs.c (mfe_idx fs x))).target :=
    (mfe_h_smooth fs x j).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target _) (by simp)
  have hD : ContinuousOn ((fderiv ℝ (mfe_h fs x j)) ∘ Prod.snd)
      (Set.univ ×ˢ mfe_Omega fs x) :=
    hcont.comp continuous_snd.continuousOn
      fun (_ : (ι → (E →L[ℝ] ℝ)) × E) hp => hp.2.1
  have hj : Continuous (fun p : (ι → (E →L[ℝ] ℝ)) × E => p.1 j) :=
    (continuous_apply j).comp continuous_fst
  exact hj.continuousOn.clm_comp hD

omit [SecondCountableTopology M] [Countable ι] in
/-- Second-derivative formula on `mfe_Omega x`. -/
private lemma mfe_D2 (x : M) (a : ι → (E →L[ℝ] ℝ)) (z : E)
    (hz : z ∈ mfe_Omega fs x) :
    fderiv ℝ (fderiv ℝ ((mfe_F fs a) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)) z =
      ∑ j ∈ mfe_J fs x, (ContinuousLinearMap.compL ℝ E E ℝ (a j)).comp
        (fderiv ℝ (fderiv ℝ (mfe_h fs x j)) z) := by
  have hOopen := mfe_Omega_open fs x
  have hmem : mfe_Omega fs x ∈ 𝓝 z := hOopen.mem_nhds hz
  unfold mfe_Omega at hz
  obtain ⟨hzT, -⟩ := hz
  have hevent1 : fderiv ℝ ((mfe_F fs a) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)
      =ᶠ[𝓝 z] (fun z' => ∑ j ∈ mfe_J fs x,
        (a j).comp (fderiv ℝ (mfe_h fs x j) z')) := by
    filter_upwards [hmem] with z' hz'
    exact mfe_D1 fs x a z' hz'
  have hDf : ∀ j, ContDiffOn ℝ ∞ (fderiv ℝ (mfe_h fs x j))
      (extChartAt I (fs.c (mfe_idx fs x))).target := fun j =>
    (mfe_h_smooth fs x j).fderiv_of_isOpen (isOpen_extChartAt_target _) (by simp)
  have hdiff2 : ∀ j, DifferentiableAt ℝ (fderiv ℝ (mfe_h fs x j)) z := fun j =>
    ((hDf j).contDiffAt ((isOpen_extChartAt_target _).mem_nhds hzT)).differentiableAt
      (by simp)
  rw [hevent1.fderiv_eq]
  exact (HasFDerivAt.fun_sum fun j _ =>
    (ContinuousLinearMap.compL ℝ E E ℝ (a j)).hasFDerivAt.comp z
      (hdiff2 j).hasFDerivAt).fderiv

omit [SecondCountableTopology M] [Countable ι] in
/-- Joint continuity of a second-derivative term. -/
private lemma mfe_D2term_cont (x : M) (j : ι) :
    ContinuousOn (fun p : (ι → (E →L[ℝ] ℝ)) × E =>
      (ContinuousLinearMap.compL ℝ E E ℝ (p.1 j)).comp
        (fderiv ℝ (fderiv ℝ (mfe_h fs x j)) p.2))
      (Set.univ ×ˢ mfe_Omega fs x) := by
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ (mfe_h fs x j))
      (extChartAt I (fs.c (mfe_idx fs x))).target :=
    (mfe_h_smooth fs x j).fderiv_of_isOpen (isOpen_extChartAt_target _) (by simp)
  have hcont : ContinuousOn (fderiv ℝ (fderiv ℝ (mfe_h fs x j)))
      (extChartAt I (fs.c (mfe_idx fs x))).target :=
    hDf.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target _) (by simp)
  have hD : ContinuousOn ((fderiv ℝ (fderiv ℝ (mfe_h fs x j))) ∘ Prod.snd)
      (Set.univ ×ˢ mfe_Omega fs x) :=
    hcont.comp continuous_snd.continuousOn
      fun (_ : (ι → (E →L[ℝ] ℝ)) × E) hp => hp.2.1
  have hj1 : Continuous (fun a : (ι → (E →L[ℝ] ℝ)) => a j) := continuous_apply j
  have hinner : Continuous (fun p : (ι → (E →L[ℝ] ℝ)) × E =>
      ContinuousLinearMap.compL ℝ E E ℝ (p.1 j)) :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).continuous.comp hj1).comp continuous_fst
  exact hinner.continuousOn.clm_comp hD

omit [SecondCountableTopology M] [Countable ι] in
/-- Joint continuity of the second-derivative sum. -/
private lemma mfe_D2_cont (x : M) :
    ContinuousOn (fun p : (ι → (E →L[ℝ] ℝ)) × E =>
      ∑ j ∈ mfe_J fs x, (ContinuousLinearMap.compL ℝ E E ℝ (p.1 j)).comp
        (fderiv ℝ (fderiv ℝ (mfe_h fs x j)) p.2))
      (Set.univ ×ˢ mfe_Omega fs x) := by
  apply continuousOn_finsetSum
  intro j _
  exact mfe_D2term_cont fs x j

/-- Good parameters at `x`: every chart-critical point in `K x` is nondegenerate. -/
private noncomputable def mfe_Good (x : M) : Set (ι → (E →L[ℝ] ℝ)) :=
  { a | ∀ y ∈ mfe_K fs x, mfe_crit (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) y →
    mfe_nondeg (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) y }

omit [SecondCountableTopology M] [Countable ι] in
/-- Chart-criticality on `K x` is the vanishing of the `D1` sum. -/
private lemma mfe_crit_iff (x : M) (a : ι → (E →L[ℝ] ℝ)) (y : M)
    (hy : y ∈ mfe_K fs x) :
    mfe_crit (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) y ↔
      (∑ j ∈ mfe_J fs x, (a j).comp
        (fderiv ℝ (mfe_h fs x j) ((extChartAt I (fs.c (mfe_idx fs x))) y))) = 0 := by
  unfold mfe_crit
  rw [mfe_D1 fs x a _ (mfe_chi_mem fs x y hy)]

omit [SecondCountableTopology M] [Countable ι] in
/-- Degeneracy on `K x` is a unit kernel vector of the `D2` sum. -/
private lemma mfe_not_nondeg_iff (x : M) (a : ι → (E →L[ℝ] ℝ)) (y : M)
    (hy : y ∈ mfe_K fs x) :
    ¬ mfe_nondeg (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) y ↔
      ∃ v : E, ‖v‖ = 1 ∧
        ((∑ j ∈ mfe_J fs x, (ContinuousLinearMap.compL ℝ E E ℝ (a j)).comp
          (fderiv ℝ (fderiv ℝ (mfe_h fs x j))
            ((extChartAt I (fs.c (mfe_idx fs x))) y))) v = 0) := by
  have hD2 := mfe_D2 fs x a _ (mfe_chi_mem fs x y hy)
  unfold mfe_nondeg
  rw [hD2]
  constructor
  · intro hneg
    push Not at hneg
    obtain ⟨v, hv, hne⟩ := hneg
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hne, ?_⟩
    rw [map_smul, smul_eq_zero_of_right _ (ContinuousLinearMap.ext hv)]
  · rintro ⟨u, hnorm, hSu⟩ hall
    have hu0 : u = 0 := hall u fun w => by rw [hSu]; rfl
    rw [hu0, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- The chart is continuous on the subtype `K x`. -/
private lemma mfe_chi_cont (x : M) :
    Continuous (fun y : ↥(mfe_K fs x) => (extChartAt I (fs.c (mfe_idx fs x))) (y : M)) := by
  have hcont : ContinuousOn ⇑(extChartAt I (fs.c (mfe_idx fs x))) (mfe_K fs x) :=
    (continuousOn_extChartAt _).mono (mfe_K_sub fs x).2
  exact continuousOn_iff_continuous_domRestrict.mp hcont

omit [I.Boundaryless] [IsManifold I ∞ M] [SecondCountableTopology M] [Countable ι] in
/-- First-derivative map on `P × (K × sphere)`. -/
private noncomputable def mfe_F1 (x : M) :
    (ι → (E →L[ℝ] ℝ)) × (↥(mfe_K fs x) × ↥(Metric.sphere (0 : E) 1)) →
      (E →L[ℝ] ℝ) :=
  fun p => ∑ j ∈ mfe_J fs x, (p.1 j).comp
    (fderiv ℝ (mfe_h fs x j) ((extChartAt I (fs.c (mfe_idx fs x))) (p.2.1 : M)))

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- If `G` is continuous on `univ ×ˢ mfe_Omega x`, then `p ↦ G (p.1, chart p.2.1)` is
continuous on `P × (K x × sphere)`. -/
private lemma mfe_chart_param_cont (x : M) {β : Type*} [TopologicalSpace β]
    {G : (ι → (E →L[ℝ] ℝ)) × E → β} (hG : ContinuousOn G (Set.univ ×ˢ mfe_Omega fs x)) :
    Continuous (fun p : (ι → (E →L[ℝ] ℝ)) ×
      (↥(mfe_K fs x) × ↥(Metric.sphere (0 : E) 1)) =>
        G (p.1, (extChartAt I (fs.c (mfe_idx fs x))) (p.2.1 : M))) := by
  have e_cont : Continuous (fun p : (ι → (E →L[ℝ] ℝ)) ×
      (↥(mfe_K fs x) × ↥(Metric.sphere (0 : E) 1)) =>
        (p.1, (extChartAt I (fs.c (mfe_idx fs x))) (p.2.1 : M))) :=
    continuous_fst.prodMk
      ((mfe_chi_cont fs x).comp (continuous_fst.comp continuous_snd))
  exact hG.comp_continuous e_cont
    fun p => ⟨Set.mem_univ _, mfe_chi_mem fs x _ p.2.1.property⟩

omit [SecondCountableTopology M] [Countable ι] in
/-- `mfe_F1 x` is continuous. -/
private lemma mfe_F1_cont (x : M) : Continuous (mfe_F1 fs x) := by
  unfold mfe_F1
  apply continuous_finsetSum
  intro j _
  exact mfe_chart_param_cont fs x (mfe_D1term_cont fs x j)

omit [SecondCountableTopology M] [Countable ι] in
/-- Second-derivative map on `P × (K × sphere)`, evaluated at the sphere vector. -/
private noncomputable def mfe_F2 (x : M) :
    (ι → (E →L[ℝ] ℝ)) × (↥(mfe_K fs x) × ↥(Metric.sphere (0 : E) 1)) →
      (E →L[ℝ] ℝ) :=
  fun p => ((∑ j ∈ mfe_J fs x, (ContinuousLinearMap.compL ℝ E E ℝ (p.1 j)).comp
    (fderiv ℝ (fderiv ℝ (mfe_h fs x j))
      ((extChartAt I (fs.c (mfe_idx fs x))) (p.2.1 : M)))) (p.2.2 : E))

omit [SecondCountableTopology M] [Countable ι] in
/-- `mfe_F2 x` is continuous. -/
private lemma mfe_F2_cont (x : M) : Continuous (mfe_F2 fs x) :=
  (mfe_chart_param_cont fs x (mfe_D2_cont fs x)).clm_apply
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

omit [SecondCountableTopology M] [Countable ι] in
/-- The complement of `Good` is the projection of the zero set. -/
private lemma mfe_compl_eq (x : M) :
    (mfe_Good fs x)ᶜ =
      Prod.fst '' (mfe_F1 fs x ⁻¹' {0} ∩ mfe_F2 fs x ⁻¹' {0}) := by
  ext a
  constructor
  · intro ha
    simp only [mfe_Good, Set.mem_compl_iff, Set.mem_ofPred_eq] at ha
    push Not at ha
    obtain ⟨y, hyK, hcrit, hndeg⟩ := ha
    obtain ⟨v, hnorm, hD2v⟩ := (mfe_not_nondeg_iff fs x a y hyK).mp hndeg
    exact ⟨(a, ⟨y, hyK⟩, ⟨v, mem_sphere_zero_iff_norm.mpr hnorm⟩),
      ⟨(mfe_crit_iff fs x a y hyK).mp hcrit, hD2v⟩, rfl⟩
  · rintro ⟨p, ⟨hF1, hF2⟩, rfl⟩ hgood
    have hyK : (p.2.1 : M) ∈ mfe_K fs x := p.2.1.property
    exact (mfe_not_nondeg_iff fs x p.1 _ hyK).mpr
      ⟨_, mem_sphere_zero_iff_norm.mp p.2.2.property, hF2⟩
      (hgood _ hyK ((mfe_crit_iff fs x p.1 _ hyK).mpr hF1))

omit [SecondCountableTopology M] [Countable ι] in
/-- `Good x` is open. -/
private lemma mfe_Good_isOpen (x : M) : IsOpen (mfe_Good fs x) := by
  have : CompactSpace ↥(mfe_K fs x) := isCompact_iff_compactSpace.mp (mfe_KL_props fs x).1
  have hclosed : IsClosed (mfe_F1 fs x ⁻¹' {0} ∩ mfe_F2 fs x ⁻¹' {0}) :=
    (isClosed_singleton.preimage (mfe_F1_cont fs x)).inter
      (isClosed_singleton.preimage (mfe_F2_cont fs x))
  rw [← isClosed_compl_iff, mfe_compl_eq]
  exact isClosedMap_fst_of_compactSpace _ hclosed

/-- Chart points over `O x` (for the Sard argument). -/
private noncomputable def mfe_Omega' (x : M) : Set E :=
  (extChartAt I (fs.c (mfe_idx fs x))).target ∩
    (extChartAt I (fs.c (mfe_idx fs x))).symm ⁻¹' mfe_O fs x

omit [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- `mfe_Omega' x` is open. -/
private lemma mfe_Omega'_open (x : M) : IsOpen (mfe_Omega' fs x) := by
  unfold mfe_Omega'
  exact (continuousOn_extChartAt_symm _).isOpen_inter_preimage
    (isOpen_extChartAt_target _) (mfe_O_props fs x).1

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- Chart values at `K x` lie in `mfe_Omega' x`. -/
private lemma mfe_Omega'_mem (x : M) (y : M) (hy : y ∈ mfe_K fs x) :
    (extChartAt I (fs.c (mfe_idx fs x))) y ∈ mfe_Omega' fs x :=
  have hz := mfe_chi_mem fs x y hy
  ⟨hz.1, (mfe_KL_props fs x).2.2.2.2 (interior_subset hz.2)⟩

omit [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M] [Countable ι] in
/-- On `Omega'`, updating the `i`-th parameter adds the linear function. -/
private lemma mfe_update_Omega' (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ))
    (v : E →L[ℝ] ℝ)
    (z : E) (hz : z ∈ mfe_Omega' fs x) :
    ((mfe_F fs (Function.update a (mfe_idx fs x) v)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm) z =
      ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
        (extChartAt I (fs.c (mfe_idx fs x))).symm) z + v z := by
  classical
  obtain ⟨hzT, hzO⟩ := hz
  set i := mfe_idx fs x with hi
  set y := (extChartAt I (fs.c i)).symm z with hy
  have hyO : y ∈ mfe_O fs x := hzO
  have hψ : fs i y = 1 := (mfe_O_props fs x).2.2.1 y hyO
  have hχ : (extChartAt I (fs.c i)) y = z :=
    (extChartAt I (fs.c i)).right_inv hzT
  have hupd := mfe_F_update fs a i v y
  rw [Function.comp_apply, Function.comp_apply, hupd, hψ, hχ, one_mul]

omit [I.Boundaryless] [SecondCountableTopology M] [Countable ι] in
/-- `F a` in chart coordinates is smooth on the target. -/
private lemma mfe_g_contDiffOn (x : M) (a : ι → (E →L[ℝ] ℝ)) :
    ContDiffOn ℝ ∞ ((mfe_F fs a) ∘ (extChartAt I (fs.c (mfe_idx fs x))).symm)
      (extChartAt I (fs.c (mfe_idx fs x))).target := by
  exact contMDiffOn_iff_contDiffOn.mp
    ((mfe_F_smooth fs a).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm (fs.c (mfe_idx fs x))))

omit [SecondCountableTopology M] [Countable ι] in
/-- First derivative after updating the parameter. -/
private lemma mfe_update_D1 (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ))
    (v : E →L[ℝ] ℝ) (z : E) (hz : z ∈ mfe_Omega' fs x) :
    fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) v)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm) z =
      fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
        (extChartAt I (fs.c (mfe_idx fs x))).symm) z + v := by
  have hOopen := mfe_Omega'_open fs x
  have hmem : mfe_Omega' fs x ∈ 𝓝 z := hOopen.mem_nhds hz
  have hevent : ((mfe_F fs (Function.update a (mfe_idx fs x) v)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)
      =ᶠ[𝓝 z] (fun z' =>
        ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
          (extChartAt I (fs.c (mfe_idx fs x))).symm) z' + v z') := by
    filter_upwards [hmem] with z' hz'
    exact mfe_update_Omega' fs x a v z' hz'
  have hg_diff : DifferentiableAt ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm) z :=
    ((mfe_g_contDiffOn fs x _).contDiffAt
      ((isOpen_extChartAt_target _).mem_nhds hz.1)).differentiableAt (by simp)
  rw [hevent.fderiv_eq, fderiv_fun_add hg_diff v.differentiableAt, v.fderiv]

omit [SecondCountableTopology M] [Countable ι] in
/-- Second derivative after updating the parameter. -/
private lemma mfe_update_D2 (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ))
    (v : E →L[ℝ] ℝ) (z : E) (hz : z ∈ mfe_Omega' fs x) :
    fderiv ℝ (fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) v)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)) z =
      fderiv ℝ (fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
        (extChartAt I (fs.c (mfe_idx fs x))).symm)) z := by
  have hOopen := mfe_Omega'_open fs x
  have hmem : mfe_Omega' fs x ∈ 𝓝 z := hOopen.mem_nhds hz
  have hevent1 : fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) v)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)
      =ᶠ[𝓝 z] (fun z' =>
        fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
          (extChartAt I (fs.c (mfe_idx fs x))).symm) z' + v) := by
    filter_upwards [hmem] with z' hz'
    rw [mfe_update_D1 fs x a v z' hz']
  rw [hevent1.fderiv_eq, fderiv_add_const]

/-- The dual has the same finrank. -/
private lemma mfe_finrank_dual :
    Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E)).symm.finrank_eq.trans
    Subspace.dual_finrank_eq

/-- The values of `z ↦ -D(F a₀ ∘ χ⁻¹)(z)` at the points of `mfe_Omega' x` where the derivative of
this map is not surjective. Here `χ` is the chart at the centre of the bump `mfe_idx x`, and `a₀` is
`a` with its parameter at `mfe_idx x` set to `0`. -/
private noncomputable def mfe_S (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ)) :
    Set (E →L[ℝ] ℝ) :=
  let D := fun z => -(fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
    (extChartAt I (fs.c (mfe_idx fs x))).symm) z)
  D '' {z | z ∈ mfe_Omega' fs x ∧ ¬ Function.Surjective (fderiv ℝ D z)}

omit [SecondCountableTopology M] [Countable ι] in
/-- The set `mfe_S x a` of critical values is null for the additive Haar measure on the dual of
`E`. -/
private lemma mfe_sard_null (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ)) :
    (MeasureTheory.Measure.addHaar : MeasureTheory.Measure (E →L[ℝ] ℝ)) (mfe_S fs x a) = 0 :=
  sard_euclidean_open E (E →L[ℝ] ℝ) _ (mfe_Omega' fs x) (mfe_Omega'_open fs x) _
    (((mfe_g_contDiffOn fs x _).fderiv_of_isOpen (isOpen_extChartAt_target _)
      (by simp)).mono Set.inter_subset_left).neg

omit [SecondCountableTopology M] [Countable ι] in
/-- Every bad parameter value is a Sard critical value. -/
private lemma mfe_bad_mem_S (x : M) [DecidableEq ι] (a : ι → (E →L[ℝ] ℝ))
    (v : E →L[ℝ] ℝ)
    (hbadv : Function.update a (mfe_idx fs x) v ∉ mfe_Good fs x) :
    v ∈ mfe_S fs x a := by
  simp only [mfe_Good, Set.mem_ofPred_eq] at hbadv
  push Not at hbadv
  obtain ⟨y, hyK, hcrit, hndeg⟩ := hbadv
  have hzm := mfe_Omega'_mem fs x y hyK
  unfold mfe_crit at hcrit
  rw [mfe_update_D1 fs x a v _ hzm, add_comm] at hcrit
  unfold mfe_nondeg at hndeg
  rw [mfe_update_D2 fs x a v _ hzm] at hndeg
  push Not at hndeg
  obtain ⟨u, hu, hne⟩ := hndeg
  refine ⟨_, ⟨hzm, fun hsurj => hne ?_⟩, (eq_neg_of_add_eq_zero_left hcrit).symm⟩
  rw [fderiv_fun_neg] at hsurj
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (-(fderiv ℝ (fderiv ℝ ((mfe_F fs (Function.update a (mfe_idx fs x) 0)) ∘
      (extChartAt I (fs.c (mfe_idx fs x))).symm)) _)).toLinearMap)
    mfe_finrank_dual.symm).mpr hsurj ?_
  ext w
  simpa using hu w

omit [SecondCountableTopology M] [Countable ι] in
/-- `Good x` is dense. -/
private lemma mfe_Good_dense (x : M) : Dense (mfe_Good fs x) := by
  classical
  rw [dense_iff_inter_open]
  rintro U hUopen ⟨a, ha⟩
  have hVopen : IsOpen (Function.update a (mfe_idx fs x) ⁻¹' U) :=
    hUopen.preimage (continuous_const.update _ continuous_id)
  have hSdense : Dense (mfe_S fs x a)ᶜ := interior_eq_empty_iff_dense_compl.mp
    (MeasureTheory.Measure.interior_eq_empty_of_null (mfe_sard_null fs x a))
  obtain ⟨v, hvU, hvS⟩ := hSdense.inter_open_nonempty _ hVopen
    ⟨a (mfe_idx fs x), by simpa using ha⟩
  exact ⟨_, hvU, by_contra fun hbadv => hvS (mfe_bad_mem_S fs x a v hbadv)⟩

/-- One parameter is good on every member of the countable compact cover. -/
private lemma mfe_exists_good :
    ∃ a : ι → (E →L[ℝ] ℝ), ∀ x ∈ mfe_T fs, a ∈ mfe_Good fs x := by
  let _ : Countable ↥(mfe_T fs) := (mfe_T_countable fs).to_subtype
  have hdense : Dense (⋂ x : ↥(mfe_T fs), mfe_Good fs x) :=
    dense_iInter_of_isOpen (fun x => mfe_Good_isOpen fs x) (fun x => mfe_Good_dense fs x)
  obtain ⟨a, ha⟩ := hdense.nonempty
  exact ⟨a, fun x hx => Set.mem_iInter.mp ha ⟨x, hx⟩⟩

end MFEparam

end MathlibExt.Geometry.Manifold.MorseExistenceWanted

@[expose] public section

/-!
# Existence of Morse functions

Wishlist global existence of a `C^∞` Morse function on every Hausdorff
second-countable boundaryless finite-dimensional real manifold.
-/

noncomputable section

open scoped Manifold ContDiff

namespace MathlibExt.Geometry.Manifold.MorseExistenceWanted

open MathlibExt.Geometry.Manifold.ReebSphereWanted

/--
**Existence of Morse functions.** Every Hausdorff, second-countable $C^\infty$ manifold $M$
without boundary, modelled on a finite-dimensional real normed space, admits a Morse function
$f \colon M \to \mathbb{R}$.

Proves `Wanted` entry `morse_function_exists`.

Source: J. Milnor, Morse Theory, Ann. of Math. Studies 51 (1963); M.
Hirsch, Differential Topology; J. Lee, Intro to Smooth Manifolds, 2nd ed.; Lean states
boundaryless finite-dimensional second-countable specialization.
-/
public theorem morse_function_exists
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [SecondCountableTopology M]
    : ∃ f : M → ℝ, IsMorseFunction (I := I) f := by
  obtain ⟨ι, hι, ⟨fs⟩⟩ := mfe_cover (I := I) (M := M)
  let _ : Countable ι := hι
  obtain ⟨a, ha⟩ := mfe_exists_good fs
  refine ⟨mfe_F fs a, ?_⟩
  unfold IsMorseFunction
  refine ⟨mfe_F_smooth fs a, fun p hp => ?_⟩
  have hpcover : p ∈ ⋃ x ∈ mfe_T fs, interior (mfe_K fs x) := by
    rw [mfe_T_cover fs]
    exact Set.mem_univ p
  simp only [Set.mem_iUnion] at hpcover
  obtain ⟨x, hxT, hpKint⟩ := hpcover
  have hpK : p ∈ mfe_K fs x := interior_subset hpKint
  have hpSource : p ∈ (extChartAt I (fs.c (mfe_idx fs x))).source :=
    (mfe_K_sub fs x).2 hpK
  have hcrit : mfe_crit (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) p :=
    fderiv_comp_extChartAt_symm_eq_zero (mfe_F_smooth fs a) hpSource hp
  have hnd : mfe_nondeg (I := I) (mfe_F fs a) (fs.c (mfe_idx fs x)) p :=
    ha x hxT p hpK hcrit
  obtain ⟨k, hk, ψ, -, hψ0, -, hφ, U, hU, hpU, hform⟩ :=
    exists_morseQuadratic_normalForm_extChartAt (mfe_F_smooth fs a) hpSource hcrit hnd
  exact ⟨k, hk, ψ ∘ extChartAt I (fs.c (mfe_idx fs x)), hφ, hψ0, U, hU, hpU, hform⟩

end MathlibExt.Geometry.Manifold.MorseExistenceWanted
