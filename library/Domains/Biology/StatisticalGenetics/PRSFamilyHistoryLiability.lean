/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.LDScoreLiability
public import MathlibExt.Probability.BerryEsseenModel
public import MathlibExt.Probability.Distributions.GaussianConditioning
public import MathlibExt.Probability.Statistics.GaussianSelection
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.LinearAlgebra.Matrix.Notation

import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Liability risk from a polygenic score and family history

`liabilityRisk_prs_familyHistory` gives population calibration, Gaussian score conditioning,
posterior selection moments, and the moment-matched normal risk formula of Hujoel et al.
(STAR Methods, equations (3)–(5), DOI: 10.1016/j.xgen.2022.100152).
-/

@[expose] public section

namespace WantedExt.Biology.PRSFamilyHistoryLiabilityWanted

open MeasureTheory ProbabilityTheory Matrix
open MathlibExt.Biology.StatisticalGenetics.LDScoreLiability
open BerryEsseenModel
open scoped ENNReal NNReal ProbabilityTheory

/-- The 5 × 5 matrix indexed by target liability, target score, first parent, second parent and
sibling, in that order, with rows `(1, V, a/2, b/2, c/2)`, `(V, V, V/2, V/2, V/2)`,
`(a/2, V/2, 1, 0, a/2)`, `(b/2, V/2, 0, 1, b/2)` and `(c/2, V/2, a/2, b/2, 1)`. The entries `a`,
`b`, `c` are the pseudo-heritability parameters of the first parent, the second parent and the
sibling. -/
noncomputable def familyCovariance (V a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, V, a / 2, b / 2, c / 2;
     V, V, V / 2, V / 2, V / 2;
     a / 2, V / 2, 1, 0, a / 2;
     b / 2, V / 2, 0, 1, b / 2;
     c / 2, V / 2, a / 2, b / 2, 1]

/-- The four liability coordinates in the five-coordinate family vector. -/
def liabilityCoordinate (i : Fin 4) : Fin 5 := ![0, 2, 3, 4] i

/-- Schur-complement covariance after observing the target score. -/
noncomputable def scoreCovariance (S : Matrix (Fin 5) (Fin 5) ℝ) (V : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => S (liabilityCoordinate i) (liabilityCoordinate j) -
    S (liabilityCoordinate i) 1 * S 1 (liabilityCoordinate j) / V

/-- Conditional liability means after observing the target score. -/
noncomputable def scoreMean (S : Matrix (Fin 5) (Fin 5) ℝ) (V s : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i => S (liabilityCoordinate i) 1 / V * s

/-- For a set `R` of observed relatives among the first parent, the second parent and the sibling
(indices `0`, `1`, `2`), thresholds `T` and statuses `affected`, the set of vectors `x` of the four
liabilities (target, first parent, second parent, sibling) such that, for every `j` in `R`,
`T j ≤ x (j + 1)` when `affected j` holds and `x (j + 1) < T j` otherwise. Relatives outside `R`
impose no condition; for empty `R` the set is the whole space. -/
def historyEvent (R : Finset (Fin 3)) (T : Fin 3 → ℝ) (affected : Fin 3 → Bool) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∀ j : R, if affected j then T j ≤ x j.val.succ else x j.val.succ < T j}

open MetaMathlibExt MathlibExt.Probability.Causality.MissingData
open scoped RealInnerProductSpace Topology

private def coordinateMatrix {ι κ : Type*} [DecidableEq κ] (f : ι → κ) :
    Matrix ι κ ℝ := fun i j => if f i = j then 1 else 0

private lemma coordinateMatrix_apply_vec {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (x : κ → ℝ) (i : ι) :
    (coordinateMatrix f *ᵥ x) i = x (f i) := by
  simp [coordinateMatrix, Matrix.mulVec, dotProduct, ite_mul]

private lemma coordinateMatrix_mul {ι κ ν : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (S : Matrix κ ν ℝ) (i : ι) (j : ν) :
    (coordinateMatrix f * S) i j = S (f i) j := by
  simp [coordinateMatrix, Matrix.mul_apply, ite_mul]

private lemma mul_coordinateMatrix_transpose {ι κ ν : Type*} [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (S : Matrix ν κ ℝ) (i : ν) (j : ι) :
    (S * (coordinateMatrix f)ᵀ) i j = S i (f j) := by
  simp [coordinateMatrix, Matrix.mul_apply, mul_ite]

private lemma map_coordinates {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι → κ) (m : EuclideanSpace ℝ κ)
    {S : Matrix κ κ ℝ} (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (fun x => WithLp.toLp 2 fun i => x (f i)) =
      multivariateGaussian (WithLp.toLp 2 fun i => m (f i)) (S.submatrix f f) := by
  have heq (x : EuclideanSpace ℝ κ) :
      toEuclideanLin (coordinateMatrix f) x = WithLp.toLp 2 (fun i => x (f i)) := by
    apply WithLp.ofLp_injective
    funext i
    exact coordinateMatrix_apply_vec f x.ofLp i
  rw [← funext heq, map_toEuclideanLin_multivariateGaussian _ _ hS, heq]
  congr 1
  ext i j
  rw [mul_coordinateMatrix_transpose, coordinateMatrix_mul]
  rfl

private lemma covariance_coordinate {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}
    (hX : Measurable X) {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hlaw : P.map X = multivariateGaussian m S) (i j : ι) :
    cov[fun ω => X ω i, fun ω => X ω j; P] = S i j := by
  have hi : Measurable fun x : EuclideanSpace ℝ ι => x i := by fun_prop
  have hj : Measurable fun x : EuclideanSpace ℝ ι => x j := by fun_prop
  rw [← covariance_map_fun hi.aestronglyMeasurable hj.aestronglyMeasurable hX.aemeasurable,
    hlaw, covariance_eval_multivariateGaussian hS]

private lemma prevalence_eq (t : ℝ) : prevalence t = 1 - normalCDF t :=
  cdf_gaussianReal_neg t

private lemma inverse_threshold (K : ℝ) (hK : 0 < K) (hK' : K < 1) :
    normalCDF (Function.invFun normalCDF (1 - K)) = 1 - K ∧
      prevalence (Function.invFun normalCDF (1 - K)) = K := by
  have hq := cdf_cdfQuantile_eq_of_continuous
    (gaussianReal 0 1) (continuous_cdf_gaussianReal 0 one_ne_zero)
    (u := 1 - K) ⟨by linarith, by linarith⟩
  have h := Function.invFun_eq (f := normalCDF)
    (show ∃ x, normalCDF x = 1 - K from ⟨_, hq⟩)
  exact ⟨h, by rw [prevalence_eq, h]; ring⟩

private lemma gaussian_risk (m v : ℝ) (hv : 0 < v) (t : ℝ) :
    (gaussianReal m v.toNNReal).real (Set.Ici t) = 1 - normalCDF ((t - m) / Real.sqrt v) := by
  have hnn : v.toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr hv)
  rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    measureReal_Iio_gaussianReal _ _ hnn, Real.coe_toNNReal _ hv.le]
  rfl

private lemma map_cond_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {A : Set β} (hA : MeasurableSet A) :
    (μ[|f ⁻¹' A]).map f = (μ.map f)[|A] := by
  ext B hB
  rw [Measure.map_apply hf hB, cond_apply (hf hA), cond_apply hA,
    Measure.map_apply hf hA, Measure.map_apply hf (hA.inter hB), Set.preimage_inter]

private lemma measurable_rectangle {ι : Type*} [Countable ι] {κ : Type*}
    (f : ι → κ) (T : ι → ℝ) (affected : ι → Bool) :
    MeasurableSet {x : EuclideanSpace ℝ κ |
      ∀ j, if affected j then T j ≤ x (f j) else x (f j) < T j} := by
  rw [show {x : EuclideanSpace ℝ κ | ∀ j, if affected j then T j ≤ x (f j) else x (f j) < T j}
      = ⋂ j, {x | if affected j then T j ≤ x (f j) else x (f j) < T j} by ext; simp]
  apply MeasurableSet.iInter
  intro j
  cases affected j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact measurableSet_lt (by fun_prop) measurable_const
  · simp only [↓reduceIte]
    exact measurableSet_le measurable_const (by fun_prop)

private lemma score_conditioning {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin 5)} (hX : Measurable X)
    {S : Matrix (Fin 5) (Fin 5) ℝ} (hS : S.PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 S) {V : ℝ} (hV : V ≠ 0) (hVV : S 1 1 = V) :
    (scoreCovariance S V).PosSemidef ∧
      ∀ᵐ s ∂P.map (fun ω => X ω 1),
        condDistrib (fun ω => WithLp.toLp 2 fun i => X ω (liabilityCoordinate i))
          (fun ω => X ω 1) P s =
          multivariateGaussian (scoreMean S V s) (scoreCovariance S V) := by
  let g : Fin 4 → ℝ := fun i => S (liabilityCoordinate i) 1 / V
  let F := coordinateMatrix liabilityCoordinate
  let J := coordinateMatrix (fun _ : Unit => (1 : Fin 5))
  let H : Matrix (Fin 4) Unit ℝ := fun i _ => g i
  -- Subtract the linear prediction from each liability coordinate.
  let M := F - H * J
  have hH (x : ℝ) : H *ᵥ (fun _ => x) = fun i => g i * x := by
    ext i
    simp [H, Matrix.mulVec, dotProduct]
  have hM (x : EuclideanSpace ℝ (Fin 5)) :
      toEuclideanLin M x = WithLp.toLp 2 (fun i => x (liabilityCoordinate i) - g i * x 1) := by
    apply WithLp.ofLp_injective
    change M *ᵥ x.ofLp = _
    have hJ : J *ᵥ x.ofLp = fun _ => x 1 := funext (coordinateMatrix_apply_vec _ x.ofLp)
    rw [sub_mulVec, ← mulVec_mulVec, hJ, hH]
    funext i
    exact congrArg (· - g i * x 1) (coordinateMatrix_apply_vec _ x.ofLp i)
  have hMS (i : Fin 4) (j : Fin 5) :
      (M * S) i j = S (liabilityCoordinate i) j - g i * S 1 j := by
    rw [show M = F - H * J from rfl, Matrix.sub_mul, Matrix.mul_assoc, Matrix.sub_apply]
    simp [F, H, J, Matrix.mul_apply (M := H), coordinateMatrix_mul]
  have horth (i : Fin 4) : (M * S) i 1 = 0 := by
    rw [hMS, hVV, show g i = S (liabilityCoordinate i) 1 / V from rfl,
      div_mul_cancel₀ _ hV, sub_self]
  have hC : M * S * Mᵀ = scoreCovariance S V := by
    ext i j
    change (M * S * (F - H * J)ᵀ) i j = _
    rw [transpose_sub, transpose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.sub_apply]
    simp only [F, J, mul_coordinateMatrix_transpose, Matrix.mul_apply (M := M * S * Jᵀ),
      mul_coordinateMatrix_transpose, horth, zero_mul, Finset.sum_const_zero, sub_zero,
      hMS, scoreCovariance, g]
    ring
  have hCpos : (scoreCovariance S V).PosSemidef := by
    rw [← hC]
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  refine ⟨hCpos, ?_⟩
  let Z := fun ω => toEuclideanLin M (X ω)
  let Y := fun ω => X ω 1
  let L := fun ω => WithLp.toLp 2 fun i => X ω (liabilityCoordinate i)
  let A : ℝ → EuclideanSpace ℝ (Fin 4) := scoreMean S V
  have hZm : Measurable Z := (continuous_toEuclideanLin M).measurable.comp hX
  have hYm : Measurable Y := by dsimp [Y]; fun_prop
  have hA : Measurable A := by
    change Measurable (fun s : ℝ => WithLp.toLp 2 fun i => g i * s)
    fun_prop
  have hsplit : L = fun ω => A (Y ω) + Z ω := by
    funext ω
    rw [show Z ω = _ from hM (X ω)]
    apply WithLp.ofLp_injective
    funext i
    change X ω (liabilityCoordinate i) = g i * Y ω + (X ω (liabilityCoordinate i) - g i * Y ω)
    ring
  have hG : HasGaussianLaw X P := by
    have : IsGaussian (P.map X) := by rw [hlaw]; infer_instance
    exact IsGaussian.hasGaussianLaw hX.aemeasurable
  have hZY : HasGaussianLaw (fun ω => (Z ω, Y ω)) P :=
    hG.map_fun ((toEuclideanLin M).toContinuousLinearMap.prod (EuclideanSpace.proj 1))
  have hind : IndepFun Z Y P := by
    apply hZY.indepFun_of_covariance_strongDual
    intro u w
    have hu : ∀ ω, u (Z ω) = ⟪toEuclideanLin Mᵀ ((InnerProductSpace.toDual ℝ _).symm u), X ω⟫ := by
      intro ω
      rw [show u (Z ω) = ⟪(InnerProductSpace.toDual ℝ _).symm u, Z ω⟫ by simp]
      rw [real_inner_comm, show Z ω = toEuclideanLin M (X ω) from rfl,
        inner_toEuclideanLin, real_inner_comm]
    have hw : ∀ ω, w (Y ω) = ⟪WithLp.toLp 2 (Pi.single 1 (w 1)), X ω⟫ := by
      intro ω
      simp [PiLp.inner_apply, apply_ite, Y,
        show w (X ω 1) = X ω 1 * w 1 by simpa [smul_eq_mul] using w.map_smul (X ω 1) (1 : ℝ)]
    change cov[fun ω => u (Z ω), fun ω => w (Y ω); P] = 0
    rw [funext hu, funext hw, covariance_inner_of_map_eq hX hS hlaw]
    change (Mᵀ *ᵥ _) ⬝ᵥ S *ᵥ Pi.single 1 (w 1) = 0
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
    have hz : (M * S) *ᵥ Pi.single 1 (w 1) = 0 := by
      ext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, horth]
    rw [hz, dotProduct_zero]
  have hzlaw : P.map Z = multivariateGaussian 0 (scoreCovariance S V) := by
    rw [show Z = (toEuclideanLin M) ∘ X from rfl,
      ← Measure.map_map (continuous_toEuclideanLin M).measurable hX, hlaw,
      map_toEuclideanLin_multivariateGaussian _ _ hS, map_zero, hC]
  have := (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2
    (inferInstance : IsProbabilityMeasure P)
  change ∀ᵐ s ∂P.map Y, condDistrib L Y P s = multivariateGaussian (A s) (scoreCovariance S V)
  rw [hsplit]
  filter_upwards [condDistrib_add_of_indepFun hYm hZm hind.symm hA] with s hs
  rw [hs, noiseKernel_apply, hzlaw, map_add_multivariateGaussian, add_zero]

private lemma memLp_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A : Set Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hA : P A ≠ 0) : MemLp f 2 P[|A] :=
  (hf.restrict A).smul_measure (ENNReal.inv_ne_top.mpr hA)

private lemma indepFun_cond_preimage {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → E} {Z : Ω → F}
    (hU : Measurable U) (hZ : Measurable Z) (hind : IndepFun U Z P)
    {A : Set E} (hA : MeasurableSet A) (hprob : P (U ⁻¹' A) ≠ 0) :
    IndepFun U Z P[|U ⁻¹' A] ∧ (P[|U ⁻¹' A]).map Z = P.map Z := by
  have hrect (s : Set E) (t : Set F) (hs : MeasurableSet s) (ht : MeasurableSet t) :
      P[U ⁻¹' s ∩ Z ⁻¹' t | U ⁻¹' A] = P[U ⁻¹' s | U ⁻¹' A] * P (Z ⁻¹' t) := by
    rw [cond_apply (hU hA), cond_apply (hU hA), ← Set.inter_assoc,
      ← Set.preimage_inter, indepFun_iff_measure_inter_preimage_eq_mul.mp hind _ _ (hA.inter hs) ht,
      Set.preimage_inter, mul_assoc]
  have hres (t : Set F) (ht : MeasurableSet t) :
      P[Z ⁻¹' t | U ⁻¹' A] = P (Z ⁻¹' t) := by
    have h := hrect Set.univ t MeasurableSet.univ ht
    have : IsProbabilityMeasure P[|U ⁻¹' A] := cond_isProbabilityMeasure hprob
    simpa using h
  exact ⟨indepFun_iff_measure_inter_preimage_eq_mul.mpr (fun s t hs ht => by
      rw [hrect s t hs ht, hres t ht]),
    Measure.ext fun t ht => by rw [Measure.map_apply hZ ht, Measure.map_apply hZ ht, hres t ht]⟩

private lemma selected_moments {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (i : ι) (f : κ → ι)
    (m : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (A : Set (EuclideanSpace ℝ κ)) (hA : MeasurableSet A) :
    let Q := multivariateGaussian m C
    let U : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x => WithLp.toLp 2 fun j => x (f j)
    let D := C.submatrix f f
    let B := (fun j => C i (f j)) ᵥ* D⁻¹
    let ν := Q[|U ⁻¹' A]
    let Gstar := (Q.map U)[|A]
    IsUnit D.det → Q (U ⁻¹' A) ≠ 0 →
      (∫ x, x i ∂ν) = m i + ∑ j, B j * ((∫ u, u j ∂Gstar) - m (f j)) ∧
      Var[fun x => x i; ν] = C i i - (∑ j, B j * C (f j) i) +
        ∑ j, ∑ k, B j * cov[fun u => u j, fun u => u k; Gstar] * B k := by
  dsimp only
  intro hdet hprob
  set Q := multivariateGaussian m C
  let U : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x => WithLp.toLp 2 fun j => x (f j)
  set D := C.submatrix f f
  set B := (fun j => C i (f j)) ᵥ* D⁻¹
  set ν := Q[|U ⁻¹' A]
  set Gstar := (Q.map U)[|A]
  let Y : EuclideanSpace ℝ ι → ℝ := fun x => x i
  let L : EuclideanSpace ℝ ι → ℝ := fun x => ∑ j, B j * x (f j)
  let Z : EuclideanSpace ℝ ι → ℝ := fun x => Y x - L x
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hνmap : ν.map U = Gstar := map_cond_preimage hU hA
  have hZ : Measurable Z := by dsimp [Z, Y, L]; fun_prop
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hprob
  have hQ (l : ι) : MemLp (fun x : EuclideanSpace ℝ ι => x l) 2 Q := by
    have he := measurePreserving_eval_multivariateGaussian (μ := m) hC (i := l)
    exact (show HasLaw (fun x : EuclideanSpace ℝ ι => x l) _ Q from
      ⟨he.measurable.aemeasurable, he.map_eq⟩).memLp (memLp_id_gaussianReal 2)
  have hterm (j : κ) : MemLp (fun x : EuclideanSpace ℝ ι => B j * x (f j)) 2 Q :=
    (hQ (f j)).const_mul _
  have hLQ : MemLp L 2 Q := by
    convert memLp_finsetSum' Finset.univ (fun j _ => hterm j) using 1
    funext x
    simp only [L, Finset.sum_apply]
  have hZQ : MemLp Z 2 Q := (hQ i).sub hLQ
  have hnormal (k : κ) : ∑ j, B j * C (f j) (f k) = C i (f k) := by
    change (B ᵥ* D) k = _
    change ((((fun j => C i (f j)) ᵥ* D⁻¹) ᵥ* D) k) = _
    rw [vecMul_vecMul, nonsing_inv_mul _ hdet, vecMul_one]
  have horth (k : κ) : cov[Z, fun x : EuclideanSpace ℝ ι => x (f k); Q] = 0 := by
    rw [show Z = fun x => Y x - L x from rfl, covariance_fun_sub_left (hQ i) hLQ (hQ (f k)),
      show L = (fun x => ∑ j, B j * x (f j)) from rfl, covariance_fun_sum_left hterm (hQ (f k))]
    simp_rw [covariance_const_mul_left]
    simp only [Q, covariance_eval_multivariateGaussian hC]
    rw [hnormal, sub_self]
  let F : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun j => EuclideanSpace.proj (f j)
  let E : EuclideanSpace ℝ ι →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi fun _ =>
      EuclideanSpace.proj i - ∑ j, B j • EuclideanSpace.proj (f j)
  have hpair : HasGaussianLaw
      (fun x : EuclideanSpace ℝ ι => ((fun j => x (f j)), fun _ : Unit => Z x)) Q := by
    have h := (IsGaussian.hasGaussianLaw_id (μ := Q)).map_fun (F.prod E)
    simpa [F, E, Z, Y, L, sum_apply, smul_eq_mul] using h
  have hind : IndepFun U Z Q := by
    have h := hpair.indepFun_of_covariance_eval fun j _ => by
      rw [covariance_comm, horth j]
    exact h.comp (by fun_prop : Measurable (WithLp.toLp 2 : (κ → ℝ) → _)) (measurable_pi_apply ())
  -- Selection on the regressors preserves both independence and the residual law.
  obtain ⟨hinden, hZmap⟩ := indepFun_cond_preimage hU hZ hind hA hprob
  have hZmean : (∫ x, Z x ∂ν) = ∫ x, Z x ∂Q := by
    change (∫ x, id (Z x) ∂ν) = ∫ x, id (Z x) ∂Q
    rw [← integral_map (μ := ν) hZ.aemeasurable (by fun_prop), hZmap,
      integral_map hZ.aemeasurable (by fun_prop)]
  have hZvar : Var[Z; ν] = Var[Z; Q] := by
    change Var[id ∘ Z; ν] = Var[id ∘ Z; Q]
    rw [← variance_map (μ := ν) (X := id) (by fun_prop) hZ.aemeasurable, hZmap,
      variance_map (by fun_prop) hZ.aemeasurable]
  have hmean (l : ι) : (∫ x : EuclideanSpace ℝ ι, x l ∂Q) = m l := by
    have he := measurePreserving_eval_multivariateGaussian (μ := m) hC (i := l)
    exact (show HasLaw (fun x : EuclideanSpace ℝ ι => x l) _ Q from
      ⟨he.measurable.aemeasurable, he.map_eq⟩).integral_eq.trans integral_id_gaussianReal
  have hLmean (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
      (h : ∀ j, MemLp (fun x : EuclideanSpace ℝ ι => x (f j)) 2 μ) :
      (∫ x, L x ∂μ) = ∑ j, B j * ∫ x : EuclideanSpace ℝ ι, x (f j) ∂μ := by
    rw [show L = (fun x => ∑ j, B j * x (f j)) from rfl,
      integral_finsetSum _ (fun j _ => ((h j).const_mul (B j)).integrable one_le_two)]
    simp only [integral_const_mul]
  have hν2 (l : ι) : MemLp (fun x : EuclideanSpace ℝ ι => x l) 2 ν := memLp_cond (hQ l) hprob
  have hsplit : Y = fun x => Z x + L x := by funext x; simp [Z]
  have hZν := memLp_cond hZQ hprob
  have hLν := memLp_cond hLQ hprob
  have hUmean (j : κ) : (∫ x : EuclideanSpace ℝ ι, x (f j) ∂ν) = ∫ u, u j ∂Gstar := by
    rw [← hνmap, integral_map hU.aemeasurable (by fun_prop)]
  constructor
  · change (∫ x, Y x ∂ν) = _
    rw [hsplit, integral_add (hZν.integrable one_le_two) (hLν.integrable one_le_two),
      hZmean, show Z = (fun x => Y x - L x) from rfl,
      integral_sub ((hQ i).integrable one_le_two) (hLQ.integrable one_le_two),
      hLmean Q (fun j => hQ (f j)), hLmean ν (fun j => hν2 (f j))]
    simp only [hmean, hUmean, mul_sub, Finset.sum_sub_distrib]
    ring
  · change Var[Y; ν] = _
    rw [hsplit, IndepFun.variance_fun_add hZν hLν, hZvar]
    · have hZYL : cov[Z, L; Q] = 0 := by
        rw [show L = (fun x => ∑ j, B j * x (f j)) from rfl, covariance_fun_sum_right hterm hZQ]
        simp_rw [covariance_const_mul_right, horth, mul_zero, Finset.sum_const_zero]
      have hZvarQ : Var[Z; Q] = C i i - ∑ j, B j * C (f j) i := by
        rw [← covariance_self hZQ.aemeasurable]
        conv_lhs => arg 2; change fun x => Y x - L x
        rw [covariance_fun_sub_right hZQ (hQ i) hLQ, hZYL, sub_zero]
        change cov[(fun x => Y x - L x), Y; Q] = _
        rw [covariance_fun_sub_left (hQ i) hLQ (hQ i),
          show L = (fun x => ∑ j, B j * x (f j)) from rfl, covariance_fun_sum_left hterm (hQ i)]
        simp only [covariance_const_mul_left, Q, covariance_eval_multivariateGaussian hC]
      have hcovU (j k : κ) :
          cov[fun x : EuclideanSpace ℝ ι => x (f j), fun x => x (f k); ν] =
            cov[fun u => u j, fun u => u k; Gstar] := by
        rw [← hνmap, covariance_map_fun (by fun_prop) (by fun_prop) hU.aemeasurable]
      rw [hZvarQ, show L = (fun x => ∑ j, B j * x (f j)) from rfl,
        variance_fun_sum (fun j => (hν2 (f j)).const_mul (B j))]
      simp_rw [covariance_const_mul_left, covariance_const_mul_right, hcovU]
      congr 1
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    · exact hinden.symm.comp measurable_id
        (by fun_prop : Measurable fun u : EuclideanSpace ℝ κ => ∑ j, B j * u j)

private lemma std_second_moment_upper (z : ℝ) :
    ∫ x in Set.Ici z, x ^ 2 ∂gaussianReal 0 1 = prevalence z + z * thresholdDensity z := by
  have hpdf (x : ℝ) : thresholdDensity x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    simp [thresholdDensity, gaussianPDFReal_def]
  have hd (x : ℝ) : HasDerivAt thresholdDensity (-x * thresholdDensity x) x := by
    have h : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
      convert ((hasDerivAt_id' x).fun_pow 2).neg.div_const (2 : ℝ) using 1
      simp
      ring
    rw [show thresholdDensity = _ from funext hpdf]
    convert h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1
    ring
  -- The derivative of the cdf minus the density times its argument is the second-moment integrand.
  have hd' (x : ℝ) : HasDerivAt (fun y => normalCDF y - y * thresholdDensity y)
      (x ^ 2 * thresholdDensity x) x := by
    convert (hasDerivAt_stdNormal_cdf x).sub ((hasDerivAt_id' x).mul (hd x)) using 1
    · rfl
    · change _ = thresholdDensity x - (1 * thresholdDensity x + x * (-x * thresholdDensity x))
      ring
  have hint : Integrable (fun x => x ^ 2 * thresholdDensity x) := by
    have h := (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := 2) (by norm_num)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h using 1
    ext x
    rw [hpdf, Real.rpow_two]
    ring_nf
  have hlim : Filter.Tendsto (fun x => x * thresholdDensity x) Filter.atTop (𝓝 0) := by
    have he := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := 1 / 2) (by norm_num) 1
    have hneg : -(1 / 2 : ℝ) < 0 := by norm_num
    have h := he.tendsto_zero_of_tendsto
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg hneg))
    have h' := h.const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simp only [mul_zero] at h'
    apply h'.congr
    intro x
    rw [Real.rpow_one, hpdf]
    ring_nf
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := z)
    (fun x _ => hd' x) hint.integrableOn ((tendsto_cdf_atTop (gaussianReal 0 1)).sub hlim)
  rw [sub_zero] at h
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have heq : (fun x : ℝ => gaussianPDFReal 0 1 x • (Set.Ioi z).indicator (fun y => y ^ 2) x) =
      (Set.Ioi z).indicator (fun y => y ^ 2 * thresholdDensity y) := by
    funext x
    by_cases hx : x ∈ Set.Ioi z <;> simp [hx, thresholdDensity, smul_eq_mul, mul_comm]
  rw [heq, integral_indicator measurableSet_Ioi]
  change (∫ x in Set.Ioi z, x ^ 2 * thresholdDensity x) = _
  rw [h, prevalence_eq]
  ring

private def tailEvent (z : ℝ) (affected : Bool) : Set ℝ :=
  if affected then Set.Ici z else Set.Iio z

private lemma measurableSet_tailEvent (z : ℝ) (affected : Bool) :
    MeasurableSet (tailEvent z affected) := by
  cases affected <;> simp [tailEvent]

private lemma std_truncated (z : ℝ) (affected : Bool) :
    let ν := (gaussianReal 0 1)[|tailEvent z affected]
    let lam := if affected then thresholdDensity z / prevalence z
      else -thresholdDensity z / (1 - prevalence z)
    (∫ x, x ∂ν) = lam ∧ Var[id; ν] = 1 + z * lam - lam ^ 2 := by
  let N := gaussianReal 0 1
  let ν := N[|tailEvent z affected]
  let p := if affected then prevalence z else 1 - prevalence z
  let d := if affected then thresholdDensity z else -thresholdDensity z
  have hmassUpper : N.real (Set.Ici z) = prevalence z := measureReal_case HasLaw.id z
  have hmass : N.real (tailEvent z affected) = p := by
    cases affected
    · simp [tailEvent, p, ← Set.compl_Ici, measureReal_compl measurableSet_Ici, hmassUpper]
    · exact hmassUpper
  have hp : 0 < p := by
    cases affected
    · exact sub_pos.mpr (prevalence_lt_one z)
    · exact prevalence_pos z
  have hn : N (tailEvent z affected) ≠ 0 := by
    intro h
    simp [Measure.real_def, h] at hmass
    linarith
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hn
  have hm : (∫ x, x ∂ν) = d / p := by
    cases affected
    · have h := integral_cond_selectionError_lt_eq (c := -z) (HasLaw.id (μ := N)) measurable_id
      simp only [neg_neg] at h
      change (∫ x, x ∂ν) = -thresholdDensity z / (1 - prevalence z)
      rw [neg_div, ← thresholdDensity_neg z]
      exact h
    · have h := integral_cond_selectionError_eq (c := -z) (HasLaw.id (μ := N)) measurable_id
      simp only [neg_neg] at h
      change (∫ x, x ∂ν) = thresholdDensity z / prevalence z
      rw [← thresholdDensity_neg z]
      exact h
  have h2 : MemLp (id : ℝ → ℝ) 2 N := memLp_id_gaussianReal 2
  have htot : (∫ x, x ^ 2 ∂N) = 1 := by
    have h := variance_eq_sub h2
    rw [variance_id_gaussianReal] at h
    change 1 = (∫ x, x ^ 2 ∂N) - (∫ x, x ∂gaussianReal 0 1) ^ 2 at h
    simpa [integral_id_gaussianReal] using h.symm
  have hsq : (∫ x in tailEvent z affected, x ^ 2 ∂N) = p + z * d := by
    cases affected
    · have hint : Integrable (fun x : ℝ => x ^ 2) N := h2.integrable_sq
      have h := integral_add_compl (s := Set.Ici z) measurableSet_Ici hint
      change (∫ x in Set.Ici z, x ^ 2 ∂gaussianReal 0 1) +
        (∫ x in (Set.Ici z)ᶜ, x ^ 2 ∂N) = (∫ x, x ^ 2 ∂N) at h
      rw [std_second_moment_upper, htot, Set.compl_Ici] at h
      change (∫ x in Set.Iio z, x ^ 2 ∂N) = (1 - prevalence z) + z * -thresholdDensity z
      linarith
    · exact std_second_moment_upper z
  have hm2 : (∫ x, x ^ 2 ∂ν) = 1 + z * (d / p) := by
    change (∫ x, x ^ 2 ∂(N (tailEvent z affected))⁻¹ • N.restrict (tailEvent z affected)) = _
    rw [integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def, smul_eq_mul, hmass, hsq]
    field_simp
  have hl : d / p = (if affected then thresholdDensity z / prevalence z
      else -thresholdDensity z / (1 - prevalence z)) := by cases affected <;> rfl
  refine ⟨hm.trans hl, ?_⟩
  change Var[id; ν] = _
  rw [variance_eq_sub (show MemLp id 2 ν from memLp_cond h2 hn)]
  change (∫ x, x ^ 2 ∂ν) - (∫ x, x ∂ν) ^ 2 = _
  rw [hm2, hm, hl]

private lemma gaussian_truncated {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : Measurable Y) {m d : ℝ}
    (hlaw : HasLaw Y (gaussianReal m d.toNNReal) P) (hd : 0 < d)
    (t : ℝ) (affected : Bool) (hprob : P (Y ⁻¹' tailEvent t affected) ≠ 0) :
    let ν := P[|Y ⁻¹' tailEvent t affected]
    let z := (t - m) / Real.sqrt d
    let lam := if affected then thresholdDensity z / prevalence z
      else -thresholdDensity z / (1 - prevalence z)
    (∫ x, Y x ∂ν) = m + Real.sqrt d * lam ∧
      Var[Y; ν] = d * (1 + z * lam - lam ^ 2) := by
  let σ := Real.sqrt d
  let z := (t - m) / σ
  let F := fun x => (Y x - m) / σ
  let ν := P[|Y ⁻¹' tailEvent t affected]
  have hσ : 0 < σ := Real.sqrt_pos.2 hd
  have hσ2 : σ ^ 2 = d := Real.sq_sqrt hd.le
  have hF : Measurable F := (hY.sub_const m).div_const σ
  have hstd : HasLaw F (gaussianReal 0 1) P := by
    have hnn : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = d.toNNReal := by
      apply NNReal.eq
      exact hσ2.trans (Real.coe_toNNReal _ hd.le).symm
    have h := gaussianReal_div_const (gaussianReal_sub_const hlaw m) σ
    rw [show (NNReal.mk (σ ^ 2) (sq_nonneg _) : ℝ≥0) = d.toNNReal from hnn,
      div_self (ne_of_gt (Real.toNNReal_pos.mpr hd)), sub_self, zero_div] at h
    exact h
  have hpre : F ⁻¹' tailEvent z affected = Y ⁻¹' tailEvent t affected := by
    ext x
    have hupper : (t - m) / σ ≤ (Y x - m) / σ ↔ t ≤ Y x := by
      rw [div_le_div_iff_of_pos_right hσ, sub_le_sub_iff_right]
    have hlower : (Y x - m) / σ < (t - m) / σ ↔ Y x < t := by
      rw [div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right]
    cases affected <;> simp [tailEvent, z, F, hupper, hlower]
  have hmap : ν.map F = (gaussianReal 0 1)[|tailEvent z affected] := by
    rw [show ν = P[|F ⁻¹' tailEvent z affected] by rw [hpre],
      map_cond_preimage hF (measurableSet_tailEvent z affected), hstd.map_eq]
  have : IsProbabilityMeasure P := hlaw.isProbabilityMeasure
  let : IsProbabilityMeasure ν := cond_isProbabilityMeasure hprob
  have h2 : MemLp F 2 ν := memLp_cond (memLp_of_hasLaw_std hstd) hprob
  have hsplit : Y = fun x => m + σ * F x := by
    funext x
    dsimp [F]
    field_simp
    ring
  obtain ⟨hm, hv⟩ := std_truncated z affected
  rw [← hmap, integral_map hF.aemeasurable (by fun_prop)] at hm
  rw [← hmap, variance_map (by fun_prop) hF.aemeasurable] at hv
  change (∫ x, F x ∂ν) = _ at hm
  change Var[F; ν] = _ at hv
  change (∫ x, Y x ∂ν) = _ ∧ Var[Y; ν] = _
  constructor
  · rw [hsplit, integral_add (integrable_const _) ((h2.const_mul σ).integrable one_le_two),
      integral_const_mul, integral_const, probReal_univ, one_smul, hm]
  · rw [hsplit, variance_const_add (h2.const_mul σ).aestronglyMeasurable,
      variance_const_mul, hσ2, hv]

/-- Liability-threshold prediction from a polygenic score and family history. The population
law is the zero-mean five-coordinate Gaussian with covariance `familyCovariance`. The score
is scaled to have variance and covariance with target liability equal to `V`; calibration
uses the population case indicator. Score conditioning is an almost-everywhere identity.

For every observed-relative subset, the relative moments are normalized multivariate
truncated-Gaussian integrals, and the target moments obey Pearson–Aitken selection formulas.
The singleton refinement gives the upper- and lower-truncated normal moments explicitly.
Missing relatives are marginalized by projecting onto retained coordinates and taking the
corresponding covariance submatrix. Setting `a = b = c = h2` gives the matrix with rows
`(1, V, h2/2, h2/2, h2/2)`, `(V, V, V/2, V/2, V/2)`, `(h2/2, V/2, 1, 0, h2/2)`,
`(h2/2, V/2, 0, 1, h2/2)` and `(h2/2, V/2, h2/2, h2/2, 1)`.

The risk is the upper tail of the normal distribution matching the posterior moments;
normality of the exact posterior after threshold selection is not asserted. The offspring
threshold can be any covariate-dependent real value, or `Function.invFun normalCDF (1 - K)`,
the inverse-CDF threshold for `0 < K < 1`.

Positive semidefiniteness, positive score variance, invertibility of the observed-relative
conditioning block, positive history-event probability, and positive posterior variance for
the normal-tail formula make the conditioning and standardization well-defined.

Source: M. L. A. Hujoel, P.-R. Loh, B. M. Neale and A. L. Price, "Incorporating family history
of disease improves polygenic risk scores in diverse populations", Cell Genomics 2 (2022),
100152, STAR Methods, "PRS-FHliab", equations (3)–(5), DOI: 10.1016/j.xgen.2022.100152. -/
public theorem liabilityRisk_prs_familyHistory
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → EuclideanSpace ℝ (Fin 5)) (hX : Measurable X)
    (V a b c : ℝ) (hV : 0 < V)
    (hS : (familyCovariance V a b c).PosSemidef)
    (hlaw : P.map X = multivariateGaussian 0 (familyCovariance V a b c)) :
    let S := familyCovariance V a b c
    let L : Ω → EuclideanSpace ℝ (Fin 4) :=
      fun ω => WithLp.toLp 2 fun i => X ω (liabilityCoordinate i)
    let score : Ω → ℝ := fun ω => X ω 1
    let C := scoreCovariance S V
    (∀ i : Fin 4, HasLaw (fun ω => L ω i) (gaussianReal 0 1) P) ∧
    (∀ i : Fin 4, ∀ t : ℝ,
      (∀ ω, caseInd (fun ω => L ω i) t ω = 1 ↔ t ≤ L ω i) ∧
      P.real {ω | t ≤ L ω i} = prevalence t ∧
      prevalence t = 1 - normalCDF t) ∧
    Var[score; P] = V ∧ cov[score, fun ω => L ω 0; P] = V ∧
    (∀ t : ℝ, V = corrSq P score (caseInd (fun ω => L ω 0) t) *
      (prevalence t * (1 - prevalence t) / thresholdDensity t ^ 2)) ∧
    (∀ K : ℝ, 0 < K → K < 1 →
      normalCDF (Function.invFun normalCDF (1 - K)) = 1 - K ∧
      prevalence (Function.invFun normalCDF (1 - K)) = K) ∧
    C.PosSemidef ∧
    (∀ᵐ s ∂P.map score,
      condDistrib L score P s = multivariateGaussian (scoreMean S V s) C ∧
      ∀ (R : Finset (Fin 3)) (T : Fin 3 → ℝ) (affected : Fin 3 → Bool),
        let m := scoreMean S V s
        let Q := multivariateGaussian m C
        let keep : Unit ⊕ R → Fin 4 := Sum.elim (fun _ => 0) (fun j => j.val.succ)
        let project : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Unit ⊕ R) :=
          fun x => WithLp.toLp 2 fun i => x (keep i)
        let retained := multivariateGaussian (WithLp.toLp 2 fun i => m (keep i))
          (C.submatrix keep keep)
        let retainedEvent : Set (EuclideanSpace ℝ (Unit ⊕ R)) :=
          {x | ∀ j : R, if affected j then T j ≤ x (Sum.inr j)
            else x (Sum.inr j) < T j}
        let mR : EuclideanSpace ℝ R := WithLp.toLp 2 fun j => m j.val.succ
        let D : Matrix R R ℝ := C.submatrix (fun j => j.val.succ) (fun j => j.val.succ)
        let G := multivariateGaussian mR D
        let A : Set (EuclideanSpace ℝ R) :=
          {u | ∀ j : R, if affected j then T j ≤ u j else u j < T j}
        let Gstar := G[|A]
        let eta : R → ℝ := fun j => ∫ u, u j ∂Gstar
        let W : Matrix R R ℝ := fun j k => cov[fun u => u j, fun u => u k; Gstar]
        let B : R → ℝ := fun j => ∑ k, C 0 k.val.succ * D⁻¹ k j
        let posterior := Q[|historyEvent R T affected]
        let mu := s + ∑ j, B j * (eta j - mR j)
        let v := 1 - V - (∑ j, B j * C j.val.succ 0) +
          ∑ j, ∑ k, B j * W j k * B k
        Q.map project = retained ∧
        Q.map (fun x => WithLp.toLp 2 fun j : R => x j.val.succ) = G ∧
        (IsUnit D.det → Q (historyEvent R T affected) ≠ 0 →
          posterior.map project = retained[|retainedEvent] ∧
          (∫ x, x 0 ∂posterior) = mu ∧ Var[fun x => x 0; posterior] = v ∧
          (∀ j : R, R.card = 1 → 0 < D j j →
            let z := (T j - mR j) / Real.sqrt (D j j)
            let lambda := if affected j then thresholdDensity z / prevalence z
              else -thresholdDensity z / (1 - prevalence z)
            eta j = mR j + Real.sqrt (D j j) * lambda ∧
            W j j = D j j * (1 + z * lambda - lambda ^ 2)) ∧
          (0 < v → ∀ t : ℝ,
            let risk := 1 - normalCDF ((t - mu) / Real.sqrt v)
            (gaussianReal mu v.toNNReal).real (Set.Ici t) = risk ∧
            0 ≤ risk ∧ risk ≤ 1 ∧
            (∀ K : ℝ, 0 < K → K < 1 → normalCDF t = 1 - K →
              prevalence t = K)))) ∧
    (∀ h2 : ℝ, familyCovariance V h2 h2 h2 =
      !![1, V, h2 / 2, h2 / 2, h2 / 2;
         V, V, V / 2, V / 2, V / 2;
         h2 / 2, V / 2, 1, 0, h2 / 2;
         h2 / 2, V / 2, 0, 1, h2 / 2;
         h2 / 2, V / 2, h2 / 2, h2 / 2, 1])
    := by
  let S := familyCovariance V a b c
  let L : Ω → EuclideanSpace ℝ (Fin 4) :=
    fun ω => WithLp.toLp 2 fun i => X ω (liabilityCoordinate i)
  let score : Ω → ℝ := fun ω => X ω 1
  have hscore : Measurable score := by dsimp [score]; fun_prop
  have hdiag (i : Fin 4) : S (liabilityCoordinate i) (liabilityCoordinate i) = 1 := by
    fin_cases i <;> rfl
  have hL (i : Fin 4) : HasLaw (fun ω => L ω i) (gaussianReal 0 1) P := by
    have he := measurePreserving_eval_multivariateGaussian (μ := 0) hS
      (i := liabilityCoordinate i)
    refine ⟨(he.measurable.comp hX).aemeasurable, ?_⟩
    change P.map ((fun x : EuclideanSpace ℝ (Fin 5) => x (liabilityCoordinate i)) ∘ X) = _
    rw [← Measure.map_map he.measurable hX, hlaw, he.map_eq]
    change gaussianReal 0 (S (liabilityCoordinate i) (liabilityCoordinate i)).toNNReal = _
    rw [hdiag]
    simp
  have hvar : Var[score; P] = V := by
    rw [← covariance_self hscore.aemeasurable]
    exact covariance_coordinate hX hS hlaw 1 1
  have hcov : cov[score, fun ω => L ω 0; P] = V :=
    covariance_coordinate hX hS hlaw 1 0
  have hg : HasGaussianLaw X P := by
    have : IsGaussian (P.map X) := by rw [hlaw]; infer_instance
    exact IsGaussian.hasGaussianLaw hX.aemeasurable
  have hpair : HasGaussianLaw (fun ω => (score ω, L ω 0)) P :=
    hg.map_fun ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 0))
  obtain ⟨hC, hcond⟩ := score_conditioning P hX hS hlaw hV.ne' rfl
  refine ⟨hL, ?_, hvar, hcov, ?_, fun K => inverse_threshold K, hC, ?_, fun _ => rfl⟩
  · intro i t
    refine ⟨fun ω => ?_, measureReal_case (hL i) t, prevalence_eq t⟩
    simp [caseInd, Set.indicator_apply]
  · intro t
    rw [← show corrSq P score (fun ω => L ω 0) = V by
      rw [corrSq, hvar, hcov, variance_of_hasLaw_std (hL 0), mul_one, sq,
        mul_div_cancel_right₀ _ hV.ne']]
    exact corrSq_liability_eq hpair (hL 0) (by dsimp [L]; fun_prop) t
  · filter_upwards [hcond] with s hs
    refine ⟨hs, ?_⟩
    intro R T affected
    dsimp only
    refine ⟨map_coordinates _ _ hC, map_coordinates _ _ hC, ?_⟩
    intro hdet hprob
    let f : R → Fin 4 := fun j => j.val.succ
    let A : Set (EuclideanSpace ℝ R) :=
      {u | ∀ j : R, if affected j then T j ≤ u j else u j < T j}
    have hAm := measurable_rectangle (id : R → R) (fun j => T j) (fun j => affected j)
    have hmoments := selected_moments 0 f (scoreMean S V s) hC A hAm hdet hprob
    rw [map_coordinates f _ hC] at hmoments
    have hm : scoreMean S V s 0 = s := by
      change V / V * s = s
      rw [div_self hV.ne', one_mul]
    have hc : scoreCovariance S V 0 0 = 1 - V := by
      change 1 - V * V / V = 1 - V
      rw [mul_div_cancel_right₀ _ hV.ne']
    rw [hm, hc] at hmoments
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_coordinates (Sum.elim (fun _ => 0) (fun j : R => j.val.succ)) _ hC]
      exact map_cond_preimage
        (f := fun x : EuclideanSpace ℝ (Fin 4) => WithLp.toLp 2 fun i : Unit ⊕ R =>
          x (Sum.elim (fun _ => 0) (fun j : R => j.val.succ) i))
        (by fun_prop) (measurable_rectangle (Sum.inr : R → Unit ⊕ R)
          (fun j => T j) (fun j => affected j))
    · exact hmoments.1
    · exact hmoments.2
    · intro j hj hd
      let C := scoreCovariance S V
      let m := scoreMean S V s
      let mR : EuclideanSpace ℝ R := WithLp.toLp 2 fun j => m (f j)
      let D := C.submatrix f f
      let G := multivariateGaussian mR D
      let Y : EuclideanSpace ℝ R → ℝ := fun u => u j
      have hsub := Finset.card_le_one_iff_subsingleton_coe.mp hj.le
      have hA : A = Y ⁻¹' tailEvent (T j) (affected j) := by
        ext u
        have hsingle : (∀ k : R, if affected k then T k ≤ u k else u k < T k) ↔
            (if affected j then T j ≤ u j else u j < T j) := by
          refine ⟨fun h => h j, fun h k => ?_⟩
          rwa [hsub.elim k j]
        change _ ↔ _
        rw [show u ∈ A ↔ _ from hsingle]
        cases affected j <;> simp [tailEvent, Y]
      have hAprob : G A ≠ 0 := by
        let U : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ R :=
          fun x => WithLp.toLp 2 fun j => x (f j)
        have he : (multivariateGaussian m C).map U = G := map_coordinates f m hC
        have hU : Measurable U := by dsimp [U]; fun_prop
        rw [← he, Measure.map_apply hU (show MeasurableSet A from hAm)]
        exact hprob
      have he := measurePreserving_eval_multivariateGaussian (μ := mR) (hC.submatrix f) (i := j)
      have hlaw : HasLaw Y (gaussianReal (mR j) (D j j).toNNReal) G :=
        ⟨he.measurable.aemeasurable, he.map_eq⟩
      rw [hA] at hAprob
      obtain ⟨hm, hv⟩ := gaussian_truncated he.measurable hlaw hd (T j) (affected j) hAprob
      have hcov := covariance_self (μ := G[|A]) he.measurable.aemeasurable
      rw [hA] at hcov
      change ((∫ u, Y u ∂G[|A]) = _) ∧ cov[Y, Y; G[|A]] = _
      rw [hA, hm, hcov, hv]
      exact ⟨rfl, rfl⟩
    · intro hv t
      refine ⟨gaussian_risk _ _ hv t, sub_nonneg.mpr (cdf_le_one _ _), ?_, ?_⟩
      · exact sub_le_self 1 (cdf_nonneg _ _)
      · intro K _ _ h
        rw [prevalence_eq, h]
        ring

end WantedExt.Biology.PRSFamilyHistoryLiabilityWanted
