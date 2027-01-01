/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.SobolevMorrey
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.Convex.Combination

import MathlibExt.Analysis.SobolevMorrey.BoxKernel
import MathlibExt.Geometry.Euclidean.SimplexInscribedBall
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shape-regular triangulations and affine scaling of Sobolev seminorms

For an affine bijection `F x = e x + b` of `ℝᵈ` carrying a reference simplex onto a simplex `S`,
the exact-order Sobolev seminorms on the two simplices bound each other up to a constant
`C(d, m)` times the factors `‖e⁻¹‖^m |det e|^{1/p}` and `‖e‖^m |det e|^{-1/p}`, and the operator
norms of `e` and `e⁻¹` are bounded by quotients of diameters and inradii.

The seminorm bounds hold for the preimage of any compact set. A mixed partial derivative of
`ψ ∘ F` of order `m` is a finite combination of the mixed partial derivatives of `ψ` of order `m`,
composed with `F`, whose coefficients have absolute sum at most `(d ‖e‖)^m`. Testing against
`ψ = φ ∘ F⁻¹` transfers this expansion to weak derivatives. The operator norm bounds move the
two ends of a diameter of the inscribed ball by `F`.
-/

@[expose] public section

namespace MathlibExt.Analysis.ShapeRegularAffineScalingWanted

open Affine
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (weakDerivNorm multiIndices MemSobolevOn)

/-- **Filled simplex.** The convex hull of the vertices of the simplex `S`. -/
noncomputable def simplexSet {d : ℕ} (S : Simplex ℝ (E d) d) : Set (E d) :=
  convexHull ℝ (Set.range S.points)

/-- **Exact-order Sobolev seminorm.** The sum of `‖D^α v‖_{L^p(U)}` (`weakDerivNorm`) over the
multi-indices `α` of order exactly `m`. -/
noncomputable def sobolevSeminorm {d : ℕ} (m : ℕ) (p : ℝ≥0∞) (U : Set (E d))
    (v : E d → ℝ) : ℝ≥0∞ :=
  ∑ α ∈ (multiIndices d m).filter (fun α => ∑ i, α i = m),
    weakDerivNorm U p α v

/-- **Shape-regular family.** `0 < σ`, and every simplex `S` of every triangulation in `𝒯` has
positive inradius and `diam S / inradius S ≤ σ`. -/
def IsShapeRegular {d : ℕ} [NeZero d] (𝒯 : Set (Set (Simplex ℝ (E d) d)))
    (σ : ℝ) : Prop :=
  0 < σ ∧ ∀ 𝒯_h ∈ 𝒯, ∀ S ∈ 𝒯_h, 0 < S.inradius ∧
    Metric.diam (simplexSet S) / S.inradius ≤ σ

open MeasureTheory Function
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem
  (partialDeriv mixedDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (IsWeakDerivOn sobolevNorm)

variable {n : ℕ}

/-! ### Mixed partial derivatives of smooth functions -/

private abbrev Smooth (n : ℕ) := {φ : E n → ℝ // ContDiff ℝ ∞ φ}

private noncomputable def smoothPartial (i : Fin n) (φ : Smooth n) : Smooth n :=
  ⟨partialDeriv i φ.1, (φ.2.fderiv_right (by simp)).clm_apply contDiff_const⟩

private lemma smoothPartial_commute (i j : Fin n) :
    Function.Commute (smoothPartial i) (smoothPartial j) := by
  intro φ
  apply Subtype.ext
  funext x
  simp only [smoothPartial]
  unfold partialDeriv
  have hd := (φ.2.fderiv_right (m := 1) (by norm_num)).differentiable_one x
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using φ.2.contDiffAt.isSymmSndFDerivAt (by simp) (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1)

private noncomputable abbrev smoothFold (m : Fin n → ℕ) (l : List (Fin n)) (φ : Smooth n) :
    Smooth n := l.foldr (fun i => (smoothPartial i)^[m i]) φ

private lemma smoothPartial_commute_fold (i : Fin n) (m : Fin n → ℕ) (l : List (Fin n)) :
    Function.Commute (smoothPartial i) (smoothFold m l) := by
  induction l with
  | nil => exact fun _ => rfl
  | cons j l ih => exact ((smoothPartial_commute i j).iterate_right (m j)).comp_right ih

private lemma smoothFold_add (a b : Fin n → ℕ) (l : List (Fin n)) (φ : Smooth n) :
    smoothFold (a + b) l φ = smoothFold a l (smoothFold b l φ) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (smoothPartial i)^[(a + b) i] (smoothFold (a + b) l φ) =
      (smoothPartial i)^[a i] (smoothFold a l ((smoothPartial i)^[b i] (smoothFold b l φ)))
    rw [Pi.add_apply, iterate_add_apply, ih,
      (smoothPartial_commute_fold i a l).iterate_left (b i) _]

private lemma coe_smoothFold (m : Fin n → ℕ) (l : List (Fin n)) (φ : Smooth n) :
    (smoothFold m l φ).1 = l.foldr (fun i => (partialDeriv i)^[m i]) φ.1 := by
  have h (i : Fin n) : Semiconj (Subtype.val : Smooth n → E n → ℝ) (smoothPartial i)
      (partialDeriv i) := fun _ => rfl
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact ((h i).iterate_right (m i) _).trans (congrArg ((partialDeriv i)^[m i]) ih)

private lemma contDiff_mixedDeriv (m : Fin n → ℕ) {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (mixedDeriv m ψ) := by
  have h := (smoothFold m (List.finRange n) ⟨ψ, hψ⟩).2
  rwa [coe_smoothFold] at h

private lemma partialDeriv_mixedDeriv (i : Fin n) (m : Fin n → ℕ) {ψ : E n → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) :
    partialDeriv i (mixedDeriv m ψ) = mixedDeriv (Pi.single i 1 + m) ψ := by
  have h := congrArg Subtype.val (smoothFold_add (Pi.single i 1) m (List.finRange n) ⟨ψ, hψ⟩)
  rw [coe_smoothFold, coe_smoothFold, coe_smoothFold] at h
  exact ((BoxKernel.mixedDeriv_pure i 1 (mixedDeriv m ψ)).symm.trans h.symm)

private lemma mixedDeriv_zero (ψ : E n → ℝ) : mixedDeriv (0 : Fin n → ℕ) ψ = ψ := by
  rw [mixedDeriv]
  induction (List.finRange n) with
  | nil => rfl
  | cons j l ih => simp

/-! ### Mixed partial derivatives of an affine pullback -/

-- `T (ψ ∘ F)` is a combination of the order-`k` partials of `ψ` composed with `F x = L x + b`,
-- whose coefficients have absolute sum at most `(n ‖L‖) ^ k`.
private def Expands (L : E n →L[ℝ] E n) (b : E n) (T : (E n → ℝ) → E n → ℝ) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (β : ι → Fin n → ℕ),
    (∀ t, ∑ i, β t i = k) ∧ ∑ t, |c t| ≤ (n * ‖L‖) ^ k ∧
    ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ →
      T (fun x => ψ (L x + b)) = fun x => ∑ t, c t * mixedDeriv (β t) ψ (L x + b)

private lemma partialDeriv_sum_pullback (L : E n →L[ℝ] E n) (b : E n) {ι : Type} [Fintype ι]
    (c : ι → ℝ) (g : ι → E n → ℝ) (hg : ∀ t, Differentiable ℝ (g t)) (i : Fin n) :
    partialDeriv i (fun x => ∑ t, c t * g t (L x + b)) = fun x =>
      ∑ q : Fin n × ι, (L (EuclideanSpace.single i 1) q.1 * c q.2) *
        partialDeriv q.1 (g q.2) (L x + b) := by
  funext x
  have hF : HasFDerivAt (fun x => L x + b) L x := L.hasFDerivAt.add_const b
  have hsum : HasFDerivAt (fun x => ∑ t, c t * g t (L x + b))
      (∑ t, c t • (fderiv ℝ (g t) (L x + b)).comp L) x :=
    HasFDerivAt.fun_sum fun t _ =>
      ((hg t (L x + b)).hasFDerivAt.comp x hF).const_mul (c t)
  have hv (v : E n) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  rw [partialDeriv, hsum.fderiv, Fintype.sum_prod_type_right]
  simp only [sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [hv (L (EuclideanSpace.single i 1)), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, partialDeriv]
  ring

private lemma Expands.partial {L : E n →L[ℝ] E n} {b : E n} {T : (E n → ℝ) → E n → ℝ} {k : ℕ}
    (h : Expands L b T k) (i : Fin n) : Expands L b (fun φ => partialDeriv i (T φ)) (k + 1) := by
  obtain ⟨ι, _, c, β, hβ, hc, hT⟩ := h
  refine ⟨Fin n × ι, inferInstance, fun q => L (EuclideanSpace.single i 1) q.1 * c q.2,
    fun q => Pi.single q.1 1 + β q.2, fun q => ?_, ?_, fun ψ hψ => ?_⟩
  · simp [Finset.sum_add_distrib, hβ, add_comm]
  · have hentry (j : Fin n) : |L (EuclideanSpace.single i 1) j| ≤ ‖L‖ := by
      refine (PiLp.norm_apply_le (L (EuclideanSpace.single i 1)) j).trans ?_
      simpa using L.le_opNorm (EuclideanSpace.single i 1)
    simp only [abs_mul]
    rw [Fintype.sum_prod_type, pow_succ']
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    refine mul_le_mul ?_ hc (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hentry j
  · change partialDeriv i (T _) = _
    rw [hT ψ hψ, partialDeriv_sum_pullback L b c _
      (fun t => (contDiff_mixedDeriv (β t) hψ).differentiable (by simp)) i]
    simp only [partialDeriv_mixedDeriv _ _ hψ]

private lemma Expands.iterate {L : E n →L[ℝ] E n} {b : E n} {T : (E n → ℝ) → E n → ℝ} {k : ℕ}
    (h : Expands L b T k) (i : Fin n) (j : ℕ) :
    Expands L b (fun φ => (partialDeriv i)^[j] (T φ)) (j + k) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h' := ih.partial i
    simp only [iterate_succ_apply']
    rwa [Nat.succ_add]

private lemma expands_mixedDeriv (L : E n →L[ℝ] E n) (b : E n) (m : Fin n → ℕ) :
    Expands L b (mixedDeriv m) (∑ i, m i) := by
  have hl (l : List (Fin n)) : Expands L b
      (fun φ => l.foldr (fun i ψ => (partialDeriv i)^[m i] ψ) φ) (l.map m).sum := by
    induction l with
    | nil =>
      refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, by simp, by simp, fun ψ _ => ?_⟩
      simp [mixedDeriv_zero]
    | cons i l ih => simpa using ih.iterate i (m i)
  rw [Fin.sum_univ_def]
  exact hl _

/-! ### Change of variables -/

private noncomputable def affineHomeo (e : E n ≃L[ℝ] E n) (b : E n) : E n ≃ₜ E n :=
  e.toHomeomorph.trans (Homeomorph.addRight b)

private lemma affineHomeo_apply (e : E n ≃L[ℝ] E n) (b x : E n) :
    affineHomeo e b x = e x + b := rfl

-- `|det e|`, the factor by which `F x = e x + b` multiplies the volume of a set.
private noncomputable def jac (e : E n ≃L[ℝ] E n) : ℝ≥0∞ :=
  ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|

private lemma det_ne_zero (e : E n ≃L[ℝ] E n) :
    LinearMap.det (e.toLinearEquiv.toLinearMap) ≠ 0 :=
  e.toLinearEquiv.isUnit_det'.ne_zero

private lemma jac_ne_zero (e : E n ≃L[ℝ] E n) : jac e ≠ 0 := by
  simpa [jac] using det_ne_zero e

private lemma jac_ne_top (e : E n ≃L[ℝ] E n) : jac e ≠ ⊤ := ENNReal.ofReal_ne_top

private lemma jac_symm (e : E n ≃L[ℝ] E n) : jac e.symm = (jac e)⁻¹ := by
  have h : LinearMap.det (e.symm.toLinearEquiv.toLinearMap) =
      (LinearMap.det (e.toLinearEquiv.toLinearMap))⁻¹ :=
    eq_inv_of_mul_eq_one_left e.toLinearEquiv.det_symm_mul_det
  rw [jac, jac, h, abs_inv, ENNReal.ofReal_inv_of_pos (abs_pos.mpr (det_ne_zero e))]

private lemma map_restrict (e : E n ≃L[ℝ] E n) (b : E n) (K : Set (E n)) :
    (volume.restrict (affineHomeo e b ⁻¹' K)).map (affineHomeo e b) =
      (jac e)⁻¹ • volume.restrict K := by
  have hdet := det_ne_zero e
  have h1 : (volume : Measure (E n)).map (affineHomeo e b) = (jac e)⁻¹ • volume := by
    have hcomp : (affineHomeo e b : E n → E n) =
        (fun x => x + b) ∘ (e.toLinearEquiv.toLinearMap : E n → E n) := rfl
    have he : Measurable (e.toLinearEquiv.toLinearMap : E n → E n) := e.continuous.measurable
    rw [hcomp, ← Measure.map_map (measurable_add_const b) he,
      Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
      Measure.map_smul _ (measurable_add_const b).aemeasurable, map_add_right_eq_self, abs_inv,
      ENNReal.ofReal_inv_of_pos (abs_pos.mpr hdet), jac]
  rw [← (affineHomeo e b).measurableEmbedding.restrict_map, h1, Measure.restrict_smul]

private lemma eLpNorm_pullback (e : E n ≃L[ℝ] E n) (b : E n) (K : Set (E n)) (p : ℝ≥0∞)
    (g : E n → ℝ) :
    eLpNorm (fun x => g (e x + b)) p (volume.restrict (affineHomeo e b ⁻¹' K)) =
      jac e ^ (-(p.toReal)⁻¹ : ℝ) * eLpNorm g p (volume.restrict K) := by
  have h := (affineHomeo e b).measurableEmbedding.eLpNorm_map_measure
    (μ := volume.restrict (affineHomeo e b ⁻¹' K)) (g := g) (p := p)
  rw [map_restrict, eLpNorm_smul_measure_of_ne_zero (ENNReal.inv_ne_zero.mpr (jac_ne_top e)),
    smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.inv_rpow, ← ENNReal.rpow_neg] at h
  exact h.symm

private lemma setIntegral_pullback (e : E n ≃L[ℝ] E n) (b : E n) (K : Set (E n))
    (h : E n → ℝ) :
    ∫ x in affineHomeo e b ⁻¹' K, h (e x + b) = ((jac e)⁻¹).toReal * ∫ y in K, h y := by
  have h' := (affineHomeo e b).measurableEmbedding.integral_map
    (μ := volume.restrict (affineHomeo e b ⁻¹' K)) h
  rw [map_restrict, integral_smul_measure, smul_eq_mul] at h'
  exact h'.symm

private lemma integrableOn_pullback (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    {g : E n → ℝ} (hg : IntegrableOn g K) :
    IntegrableOn (fun x => g (e x + b)) (affineHomeo e b ⁻¹' K) := by
  refine (affineHomeo e b).measurableEmbedding.integrable_map_iff.mp ?_
  rw [map_restrict]
  exact Integrable.smul_measure hg (ENNReal.inv_ne_top.mpr (jac_ne_zero e))

private lemma aestronglyMeasurable_pullback (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    {g : E n → ℝ} (hg : AEStronglyMeasurable g (volume.restrict K)) :
    AEStronglyMeasurable (fun x => g (e x + b)) (volume.restrict (affineHomeo e b ⁻¹' K)) := by
  refine (affineHomeo e b).measurableEmbedding.aestronglyMeasurable_map_iff.mp ?_
  rw [map_restrict]
  exact hg.smul_measure _

/-! ### Weak derivatives of an affine pullback -/

private lemma isTestFunctionOn_pushforward (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    {φ : E n → ℝ} (hφ : IsTestFunctionOn (affineHomeo e b ⁻¹' K) φ) :
    IsTestFunctionOn K (φ ∘ (affineHomeo e b).symm) := by
  refine ⟨hφ.1.comp ?_, hφ.2.1.comp_homeomorph _, ?_⟩
  · change ContDiff ℝ ∞ fun y => e.symm (y + -b)
    exact e.symm.contDiff.comp (contDiff_id.add contDiff_const)
  · have hsub : tsupport (φ ∘ (affineHomeo e b).symm) ⊆
        (affineHomeo e b).symm ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (affineHomeo e b).symm.continuous)
    intro y hy
    simpa using hφ.2.2 (hsub hy)

private lemma isWeakDerivOn_pullback (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    (hK : IsCompact K) {α : Fin n → ℕ} {v : E n → ℝ} {ι : Type} [Fintype ι] {c : ι → ℝ}
    {β : ι → Fin n → ℕ} (hβ : ∀ t, ∑ i, β t i = ∑ i, α i)
    (hT : ∀ ψ : E n → ℝ, ContDiff ℝ ∞ ψ → mixedDeriv α (fun x => ψ (e x + b)) =
      fun x => ∑ t, c t * mixedDeriv (β t) ψ (e x + b))
    {g : ι → E n → ℝ} (hv : LocallyIntegrableOn v K)
    (hg : ∀ t, IsWeakDerivOn K (β t) v (g t)) :
    IsWeakDerivOn (affineHomeo e b ⁻¹' K) α (fun x => v (e x + b))
      (fun x => ∑ t, c t * g t (e x + b)) := by
  have hvK := hv.integrableOn_isCompact hK
  have hgK (t : ι) := (hg t).2.1.integrableOn_isCompact hK
  refine ⟨(integrableOn_pullback e b hvK).locallyIntegrableOn,
    IntegrableOn.locallyIntegrableOn (integrable_finsetSum _ fun t _ =>
      (integrableOn_pullback e b (hgK t)).const_mul (c t)), fun φ hφ => ?_⟩
  obtain ⟨ψ, hψ, hφψ⟩ : ∃ ψ, IsTestFunctionOn K ψ ∧ φ = fun x => ψ (e x + b) := by
    refine ⟨_, isTestFunctionOn_pushforward e b hφ, funext fun x => ?_⟩
    rw [← affineHomeo_apply e b x, comp_apply, Homeomorph.symm_apply_apply]
  rw [hφψ, hT ψ hψ.1,
    setIntegral_pullback e b K (fun y => v y * ∑ t, c t * mixedDeriv (β t) ψ y),
    setIntegral_pullback e b K (fun y => (∑ t, c t * g t y) * ψ y), mul_left_comm]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun t _ => ?_, integral_finsetSum _ fun t _ => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [mul_left_comm (v _) (c t), mul_assoc (c t)]
    rw [integral_const_mul, integral_const_mul, (hg t).2.2 ψ hψ, hβ t, mul_left_comm]
  · simp only [mul_assoc (c t)]
    exact ((hgK t).mul_continuousOn hψ.1.continuous.continuousOn hK).const_mul (c t)
  · simp only [mul_left_comm (v _) (c t)]
    exact (hvK.mul_continuousOn (contDiff_mixedDeriv (β t) hψ.1).continuous.continuousOn
      hK).const_mul (c t)

private lemma mem_multiIndices {k : ℕ} {m : Fin n → ℕ} :
    m ∈ multiIndices n k ↔ ∑ i, m i ≤ k := by
  simp only [multiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h i => Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h)

private lemma weakDerivNorm_le_sobolevSeminorm {K : Set (E n)} {p : ℝ≥0∞} {v : E n → ℝ}
    {m : ℕ} {β : Fin n → ℕ} (hβ : ∑ i, β i = m) :
    weakDerivNorm K p β v ≤ sobolevSeminorm m p K v :=
  Finset.single_le_sum (f := fun β => weakDerivNorm K p β v) (fun _ _ => zero_le)
    (Finset.mem_filter.mpr ⟨mem_multiIndices.mpr hβ.le, hβ⟩)

private lemma weakDerivNorm_pullback_le (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    (hK : IsCompact K) {p : ℝ≥0∞} (hp : 1 ≤ p) {v : E n → ℝ} (hv : LocallyIntegrableOn v K)
    (α : Fin n → ℕ)
    (hfin : ∀ β : Fin n → ℕ, ∑ i, β i = ∑ i, α i → weakDerivNorm K p β v < ⊤) :
    weakDerivNorm (affineHomeo e b ⁻¹' K) p α (fun x => v (e x + b)) ≤
      ENNReal.ofReal ((n * ‖e.toContinuousLinearMap‖) ^ (∑ i, α i)) *
        jac e ^ (-(p.toReal)⁻¹ : ℝ) * sobolevSeminorm (∑ i, α i) p K v := by
  obtain ⟨ι, _, c, β, hβ, hc, hT⟩ := expands_mixedDeriv e.toContinuousLinearMap b α
  set J := jac e ^ (-(p.toReal)⁻¹ : ℝ) with hJ
  set s := sobolevSeminorm (∑ i, α i) p K v
  have hJtop : J ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (jac_ne_zero e) (jac_ne_top e)
  set A := ENNReal.ofReal ((n * ‖e.toContinuousLinearMap‖) ^ (∑ i, α i)) * J with hA
  have hAtop : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJtop
  -- Near-minimal weak derivatives of `v` give a weak derivative of the pullback.
  have key (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
      weakDerivNorm (affineHomeo e b ⁻¹' K) p α (fun x => v (e x + b)) ≤ A * (s + δ) := by
    have hex (t : ι) : ∃ g, (AEStronglyMeasurable g (volume.restrict K) ∧
        IsWeakDerivOn K (β t) v g) ∧ eLpNorm g p (volume.restrict K) < s + δ := by
      have h : weakDerivNorm K p (β t) v < s + δ :=
        (ENNReal.lt_add_right (hfin _ (hβ t)).ne hδ).trans_le
          (add_le_add_left (weakDerivNorm_le_sobolevSeminorm (hβ t)) δ)
      simp only [weakDerivNorm, iInf_lt_iff] at h
      obtain ⟨g, hg, hlt⟩ := h
      exact ⟨g, hg, hlt⟩
    choose g hg hlt using hex
    have hmeas : AEStronglyMeasurable (fun x => ∑ t, c t * g t (e x + b))
        (volume.restrict (affineHomeo e b ⁻¹' K)) :=
      Finset.aestronglyMeasurable_fun_sum _ fun t _ =>
        (aestronglyMeasurable_pullback e b (hg t).1).const_mul (c t)
    refine (iInf₂_le _ ⟨hmeas, isWeakDerivOn_pullback e b hK hβ hT hv fun t => (hg t).2⟩).trans ?_
    have hsum : (fun x => ∑ t, c t * g t (e x + b)) =
        ∑ t, c t • fun x => g t (e x + b) := by
      funext x
      simp
    rw [hsum]
    calc eLpNorm (∑ t, c t • fun x => g t (e x + b)) p _
        ≤ ∑ t, eLpNorm (c t • fun x => g t (e x + b)) p
            (volume.restrict (affineHomeo e b ⁻¹' K)) := eLpNorm_sum_le hp
      _ ≤ ∑ t, ENNReal.ofReal |c t| * (J * (s + δ)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [eLpNorm_const_smul, eLpNorm_pullback, Real.eNorm_eq_ofReal_abs]
          gcongr
          exact (hlt t).le
      _ = ENNReal.ofReal (∑ t, |c t|) * (J * (s + δ)) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      _ ≤ A * (s + δ) := by
          rw [hA, mul_assoc]
          gcongr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨δ, hδ, hlt⟩ := ENNReal.exists_nnreal_pos_mul_lt hAtop (ENNReal.coe_ne_zero.mpr hε.ne')
  refine (key δ (ENNReal.coe_ne_zero.mpr hδ.ne')).trans ?_
  rw [mul_add]
  gcongr
  rw [mul_comm]
  exact hlt.le

-- The scaling constant: the number of multi-indices of order `m` times `n ^ m`.
private noncomputable def scalingConst (n m : ℕ) : ℝ :=
  ((multiIndices n m).filter (fun α => ∑ i, α i = m)).card * (n : ℝ) ^ m

private lemma memSobolevOn_weakDerivNorm_lt_top {m : ℕ} {p : ℝ≥0∞} {K : Set (E n)}
    {v : E n → ℝ} (hv : MemSobolevOn m p K v) (β : Fin n → ℕ) (hβ : ∑ i, β i ≤ m) :
    weakDerivNorm K p β v < ⊤ :=
  ENNReal.sum_lt_top.mp hv.2 β (mem_multiIndices.mpr hβ)

private lemma sobolev_pullback (e : E n ≃L[ℝ] E n) (b : E n) {K : Set (E n)}
    (hK : IsCompact K) {m : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {v : E n → ℝ}
    (hv : MemSobolevOn m p K v) :
    MemSobolevOn m p (affineHomeo e b ⁻¹' K) (fun x => v (e x + b)) ∧
    sobolevSeminorm m p (affineHomeo e b ⁻¹' K) (fun x => v (e x + b)) ≤
      ENNReal.ofReal (scalingConst n m) * ENNReal.ofReal ‖e.toContinuousLinearMap‖ ^ m *
        jac e ^ (-(p.toReal)⁻¹ : ℝ) * sobolevSeminorm m p K v := by
  have hJtop : jac e ^ (-(p.toReal)⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (jac_ne_zero e) (jac_ne_top e)
  have hloc : LocallyIntegrableOn v K :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hv.1.locallyIntegrable hp)
  have hle (α : Fin n → ℕ) (hα : ∑ i, α i ≤ m) :=
    weakDerivNorm_pullback_le e b hK hp hloc α fun β hβ =>
      memSobolevOn_weakDerivNorm_lt_top hv β (hβ.trans_le hα)
  refine ⟨⟨?_, ENNReal.sum_lt_top.mpr fun α hα => ?_⟩, ?_⟩
  · refine lt_of_eq_of_lt (eLpNorm_pullback e b K p v) ?_
    exact ENNReal.mul_lt_top hJtop.lt_top hv.1
  · have hα' := mem_multiIndices.mp hα
    refine (hle α hα').trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJtop.lt_top) (ENNReal.sum_lt_top.mpr ?_))
    intro β hβ
    exact memSobolevOn_weakDerivNorm_lt_top hv β ((Finset.mem_filter.mp hβ).2.trans_le hα')
  · have hterm : ∀ α ∈ (multiIndices n m).filter (fun α => ∑ i, α i = m),
        weakDerivNorm (affineHomeo e b ⁻¹' K) p α (fun x => v (e x + b)) ≤
          ENNReal.ofReal ((n * ‖e.toContinuousLinearMap‖) ^ m) *
            jac e ^ (-(p.toReal)⁻¹ : ℝ) * sobolevSeminorm m p K v := by
      intro α hα
      have hα' := (Finset.mem_filter.mp hα).2
      simpa only [hα'] using hle α hα'.le
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [scalingConst, nsmul_eq_mul, mul_pow, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    ring

/-! ### Affine maps between simplices -/

variable {d : ℕ}

private lemma isCompact_simplexSet (S : Simplex ℝ (E d) d) : IsCompact (simplexSet S) :=
  (Set.finite_range S.points).isCompact_convexHull ℝ

private lemma preimage_simplexSet {S_hat S : Simplex ℝ (E d) d} {e : E d ≃L[ℝ] E d} {b : E d}
    (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)) :
    affineHomeo e b ⁻¹' simplexSet S = simplexSet S_hat := by
  rw [← hmap.image_eq]
  exact Set.preimage_image_eq _ (affineHomeo e b).injective

private lemma symm_apply (e : E d ≃L[ℝ] E d) (b x : E d) :
    e.symm (e x + b) + -e.symm b = x := by simp

private lemma apply_symm (e : E d ≃L[ℝ] E d) (b y : E d) :
    e (e.symm y + -e.symm b) + b = y := by simp

private lemma bijOn_symm {S_hat S : Simplex ℝ (E d) d} {e : E d ≃L[ℝ] E d} {b : E d}
    (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)) :
    Set.BijOn (fun y => e.symm y + -e.symm b) (simplexSet S) (simplexSet S_hat) :=
  Set.BijOn.symm ⟨fun y _ => apply_symm e b y, fun x _ => symm_apply e b x⟩ hmap

private lemma opNorm_le [NeZero d] {S_hat S : Simplex ℝ (E d) d} {e : E d ≃L[ℝ] E d} {b : E d}
    (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)) :
    ‖e.toContinuousLinearMap‖ ≤ Metric.diam (simplexSet S) / (2 * S_hat.inradius) := by
  have hball : Metric.closedBall S_hat.incenter S_hat.inradius ⊆ simplexSet S_hat := by
    rw [simplexSet, Simplex.convexHull_eq_closedInterior]
    exact (S_hat.largest_closedBall
      (S_hat.affineSpan_eq_top finrank_euclideanSpace_fin)).2.1
  have hr := S_hat.inradius_pos
  set r := S_hat.inradius
  set o := S_hat.incenter
  refine ContinuousLinearMap.opNorm_le_bound' _ (by positivity) fun x hx => ?_
  have hx0 : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
  -- The ends of the diameter of the inscribed ball parallel to `x`.
  set u : E d := (r / ‖x‖) • x with hu
  have hun : ‖u‖ = r := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx]
  have h1 := hmap.mapsTo (hball (show o + u ∈ Metric.closedBall o r by simp [hun]))
  have h2 := hmap.mapsTo (hball (show o - u ∈ Metric.closedBall o r by simp [hun]))
  have hd := Metric.dist_le_diam_of_mem (isCompact_simplexSet S).isBounded h1 h2
  have hdiff : (e (o + u) + b) - (e (o - u) + b) = (2 * (r / ‖x‖)) • e x := by
    rw [hu, map_add, map_sub, map_smul]
    module
  simp only [dist_eq_norm] at hd
  rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)] at hd
  have hd' : 2 * r * ‖e x‖ ≤ Metric.diam (simplexSet S) * ‖x‖ := by
    calc 2 * r * ‖e x‖ = 2 * (r / ‖x‖) * ‖e x‖ * ‖x‖ := by field_simp
      _ ≤ _ := by gcongr
  change ‖e x‖ ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

-- The statement names its hypotheses; those its conclusions do not mention are kept as stated.
set_option linter.unusedVariables false in
/-- **Shape-regular triangulations and affine reference-element Sobolev scaling.** Let `d ≥ 1`
(`[NeZero d]`) and write `simplexSet S = convexHull ℝ (Set.range S.points)` for the filled simplex,
`Metric.diam` for its diameter, and `S.inradius` (Mathlib's insphere radius) for the inradius
(radius of the largest inscribed ball). Let `F x = e x + b` with `e : (E d) ≃L[ℝ] (E d)` and
`b : E d` map a reference `d`-simplex `S_hat` in `E d` with `0 < S_hat.inradius` bijectively onto a
`d`-simplex `S` with `0 < S.inradius` (`Set.BijOn`), so `e` is `B_T`, `e.symm` is `B_T⁻¹`,
`‖e.toContinuousLinearMap‖` and `‖e.symm.toContinuousLinearMap‖` are the spectral norms `‖B_T‖₂`
and `‖B_T⁻¹‖₂`, and `|LinearMap.det (e.toLinearEquiv.toLinearMap)|` is `|det B_T|`. For `m : ℕ`
(`m ≥ 0`), `1 ≤ p : ℝ≥0∞` (`p ≤ ∞` automatic), and `v ∈ W^{m,p}(S)` (`MemSobolevOn`), with
`v̂ x = v (e x + b)` (`v ∘ F_T`) and exact-order seminorm
`sobolevSeminorm m p U v = ∑_{|α| = m} ‖D^α v‖_{L^p(U)}` (`weakDerivNorm` over the
`multiIndices` of exact order `m`): then `v̂ ∈ W^{m,p}(S_hat)`, and with a constant `C = C(m, d)`
(`∃ C` before `S_hat`, `p`, `S`, `e`, `b`, `v`, so depending only on `m` and `d`)
`|v|_{W^{m,p}(S)} ≤ C ‖B_T⁻¹‖₂^m |det B_T|^{1/p} |v̂|_{W^{m,p}(S_hat)}` and symmetrically
`|v̂|_{W^{m,p}(S_hat)} ≤ C ‖B_T‖₂^m |det B_T|^{-1/p} |v|_{W^{m,p}(S)}`, where `|det|^{1/p}` is
`(ENNReal.ofReal |det|) ^ ((p.toReal)⁻¹ : ℝ)` (so `1` for `p = ∞`) and `|det|^{-1/p}` uses the
negated exponent. Moreover `‖B_T‖₂ ≤ h_T / (2 hat_ρ)` and `‖B_T⁻¹‖₂ ≤ hat_h / (2 ρ_T)` (Ciarlet
writes `h_T / hat_ρ_C` with the inscribed-ball diameter `hat_ρ_C = 2 hat_ρ`). A family `𝒯` of
triangulations (a set of sets of simplices, the `{𝒯_h}`) is shape regular (`IsShapeRegular 𝒯 σ`)
if `0 < σ` and `h_T / ρ_T ≤ σ` for every `T` (with `0 < inradius`, so the quotient is
meaningful); on such a family, with a constant `Cref = C(S_hat)` (`∀ S_hat` before `∃ Cref`),
`‖B_T‖₂ ‖B_T⁻¹‖₂ ≤ Cref σ`. `Simplex` (affinely independent vertices) encodes nondegeneracy.

Sources: P. G. Ciarlet, *The Finite Element Method for Elliptic Problems*, SIAM Classics, 2002,
Chapter 3, Theorems 3.1.2 and 3.1.3, pp. 117–120, https://doi.org/10.1137/1.9780898719208;
S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
Springer, 2008, Chapter 4, Section 4.4, pp. 105–110,
https://doi.org/10.1007/978-0-387-75934-0. -/
theorem shape_regular_affine_scaling {d : ℕ} [NeZero d] :
    (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (S_hat : Simplex ℝ (E d) d) (h_hat_pos : 0 < S_hat.inradius)
        (p : ℝ≥0∞) (hp : (1 : ℝ≥0∞) ≤ p)
        (S : Simplex ℝ (E d) d) (hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S))
        (v : E d → ℝ) (hv : MemSobolevOn m p (simplexSet S) v),
        MemSobolevOn m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S) v ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.symm.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            ((p.toReal)⁻¹ : ℝ)) *
          sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b))
        ∧ sobolevSeminorm m p (simplexSet S_hat) (fun x => v (e x + b)) ≤
          (ENNReal.ofReal C) * ((ENNReal.ofReal ‖e.toContinuousLinearMap‖) ^ m) *
          ((ENNReal.ofReal |LinearMap.det (e.toLinearEquiv.toLinearMap)|) ^
            (-((p.toReal)⁻¹) : ℝ)) *
          sobolevSeminorm m p (simplexSet S) v)
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (h_hat_pos : 0 < S_hat.inradius)
        (S : Simplex ℝ (E d) d) (hS : 0 < S.inradius)
        (e : (E d) ≃L[ℝ] (E d)) (b : E d)
        (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
        ‖e.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S) / (2 * S_hat.inradius)
        ∧ ‖e.symm.toContinuousLinearMap‖ ≤
          Metric.diam (simplexSet S_hat) / (2 * S.inradius))
    ∧ (∀ (S_hat : Simplex ℝ (E d) d) (_h_hat_pos : 0 < S_hat.inradius),
        ∃ Cref : ℝ, 0 ≤ Cref ∧
        ∀ (𝒯 : Set (Set (Simplex ℝ (E d) d))) (σ : ℝ)
          (hreg : IsShapeRegular 𝒯 σ)
          (𝒯_h : Set (Simplex ℝ (E d) d)) (hmem : 𝒯_h ∈ 𝒯)
          (S : Simplex ℝ (E d) d) (hS : S ∈ 𝒯_h)
          (e : (E d) ≃L[ℝ] (E d)) (b : E d)
          (hmap : Set.BijOn (fun x => e x + b) (simplexSet S_hat) (simplexSet S)),
          ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖ ≤ Cref * σ) := by
  refine ⟨fun m => ⟨scalingConst d m, by unfold scalingConst; positivity, ?_⟩, ?_, ?_⟩
  · intro S_hat _ p hp S _ e b hmap v hv
    have h1 := sobolev_pullback e b (isCompact_simplexSet S) hp hv
    rw [preimage_simplexSet hmap] at h1
    have h2 := (sobolev_pullback e.symm (-e.symm b) (isCompact_simplexSet S_hat) hp h1.1).2
    rw [preimage_simplexSet (bijOn_symm hmap), jac_symm, ENNReal.inv_rpow, ENNReal.rpow_neg,
      inv_inv] at h2
    simp only [apply_symm] at h2
    exact ⟨h1.1, h2, h1.2⟩
  · intro S_hat _ S _ e b hmap
    exact ⟨opNorm_le hmap, opNorm_le (bijOn_symm hmap)⟩
  · intro S_hat hpos
    refine ⟨Metric.diam (simplexSet S_hat) / (4 * S_hat.inradius), by positivity, ?_⟩
    intro 𝒯 σ hreg 𝒯_h hmem S hS e b hmap
    obtain ⟨hρ, hσ⟩ := hreg.2 𝒯_h hmem S hS
    calc ‖e.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖
        ≤ (Metric.diam (simplexSet S) / (2 * S_hat.inradius)) *
          (Metric.diam (simplexSet S_hat) / (2 * S.inradius)) :=
          mul_le_mul (opNorm_le hmap) (opNorm_le (bijOn_symm hmap)) (norm_nonneg _)
            (by positivity)
      _ = Metric.diam (simplexSet S_hat) / (4 * S_hat.inradius) *
          (Metric.diam (simplexSet S) / S.inradius) := by
          field_simp
          ring
      _ ≤ _ := by gcongr

end MathlibExt.Analysis.ShapeRegularAffineScalingWanted
