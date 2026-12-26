/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.LinearAlgebra.Matrix.PositiveVectorSpectralBound
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Stability and positive-vector characterizations of the basic reproduction number

We use the sign convention $x'=(F+V)x$ for the infected subsystem. The transition matrix
passed to `NextGenerationMatrix.R0` is therefore $-V$. The two infima concern fixed matrices,
not the optimization of a resource allocation.
-/

public section

open Matrix
open scoped Pointwise ENNReal NNReal

namespace MathlibExt.Biology.Epidemiology

open NextGenerationMatrix

/-- **Linearized infected subsystem with stable transitions.** On a finite set of infected
compartments the linearization at a disease-free equilibrium is $x'=(F+V)x$. The real matrix
$F$ of new infections is entrywise nonnegative. The real transition matrix $V$ has nonnegative
off-diagonal entries and all its eigenvalues have negative real part.

Source: [K. D. Smith and F. Bullo, *Convex Optimization of the Basic Reproduction Number*
(Definition 1 and Theorem 1) (not read; unverified)][smithBullo2021convex]. -/
structure InfectionLinearization (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- **New infection matrix.** The nonnegative matrix $F$ in $x'=(F+V)x$. -/
  F : Matrix ι ι ℝ
  /-- **Transition matrix without new infections.** The Metzler Hurwitz matrix $V$ in
  $x'=(F+V)x$. -/
  V : Matrix ι ι ℝ
  /-- **Nonnegativity of new infections.** Every entry of $F$ is nonnegative. -/
  infection_nonneg : ∀ i j, 0 ≤ F i j
  /-- **Stable transitions.** The negative of $V$ is a nonsingular M-matrix. -/
  stable : (-V).IsNonsingularMMatrix

namespace InfectionLinearization

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : InfectionLinearization ι)

private lemma scaled_spectrum (A : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    spectrum ℂ ((r • A).map (algebraMap ℝ ℂ)) =
      (fun z : ℂ => (r : ℂ) * z) '' spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have he : (r • A).map (algebraMap ℝ ℂ) = (r : ℂ) • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [he]
  have hu : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  exact spectrum.unit_smul_eq_smul _ (Units.mk0 (r : ℂ) hu)

/-- **Stability threshold for scaled transitions.** For a finite infected subsystem $F+V$
with $F$ entrywise nonnegative and $V$ Metzler and Hurwitz, and any $r>0$, all eigenvalues
of $F+rV$ have negative real part exactly when $R_0=\rho(F(-V)^{-1})<r$.

Source: derived here. -/
theorem isHurwitz_add_smul_iff {r : ℝ} (hr : 0 < r) :
    (p.F + r • p.V).IsHurwitz ↔ R0 p.F (-p.V) < r := by
  have hM : (r • (-p.V)).IsNonsingularMMatrix := by
    refine ⟨fun i j hij => mul_nonpos_of_nonneg_of_nonpos hr.le (p.stable.1 i j hij), ?_⟩
    rw [← smul_neg]
    intro z hz
    rw [scaled_spectrum _ hr] at hz
    obtain ⟨μ, hμ, rfl⟩ := hz
    simpa using mul_neg_of_pos_of_neg hr (p.stable.2 μ hμ)
  have hinv : (r • (-p.V))⁻¹ = r⁻¹ • (-p.V)⁻¹ :=
    Matrix.inv_smul' (-p.V) (Units.mk0 r hr.ne') ((isUnit_iff_isUnit_det _).mp p.stable.isUnit)
  have hscale : R0 p.F (r • (-p.V)) = R0 p.F (-p.V) / r := by
    rw [R0, hinv, Matrix.mul_smul, spectralRadius_eq_of_unital,
      scaled_spectrum _ (inv_pos.mpr hr), iSup_image, R0, spectralRadius_eq_of_unital]
    simp only [eNorm_eq_nnNorm, nnNorm_mul, ENNReal.coe_mul, ← ENNReal.mul_iSup,
      ENNReal.toReal_mul,
      ENNReal.coe_toReal, coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      inv_mul_eq_div]
  rw [show p.F + r • p.V = p.F - r • (-p.V) by rw [smul_neg, sub_neg_eq_add],
    isHurwitz_sub_iff_R0_lt_one p.infection_nonneg hM, hscale, div_lt_iff₀ hr, one_mul]

/-- **Basic reproduction number as a stability infimum.** For a finite infected subsystem
$F+V$ with $F$ entrywise nonnegative and $V$ Metzler and Hurwitz, $R_0=\rho(F(-V)^{-1})$
is the infimum of the positive $r$ for which every eigenvalue of $F+rV$ has negative real
part. This includes $R_0=0$.

Source: [K. D. Smith and F. Bullo, *Convex Optimization of the Basic Reproduction Number*
(Theorem 1) (not read; unverified)][smithBullo2021convex]. -/
theorem R0_eq_stability_infimum :
    R0 p.F (-p.V) = sInf {r : ℝ | 0 < r ∧ (p.F + r • p.V).IsHurwitz} := by
  have he : {r : ℝ | 0 < r ∧ (p.F + r • p.V).IsHurwitz} = Set.Ioi (R0 p.F (-p.V)) := by
    ext r
    exact ⟨fun ⟨hr, h⟩ => (p.isHurwitz_add_smul_iff hr).mp h, fun h => by
      have hr := lt_of_le_of_lt (show 0 ≤ R0 p.F (-p.V) from ENNReal.toReal_nonneg) h
      exact ⟨hr, (p.isHurwitz_add_smul_iff hr).mpr h⟩⟩
  rw [he, csInf_Ioi]

-- The inverse applied to the vector of ones is nonnegative. Each row of the product
-- has a positive entry in its sum, which must come from the diagonal.
private lemma positive_certificate {A : Matrix ι ι ℝ} (hA : A.IsNonsingularMMatrix) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (∀ i, 0 < A i i) ∧ A *ᵥ w = 1 := by
  let w := A⁻¹ *ᵥ (1 : ι → ℝ)
  have hw : ∀ i, 0 ≤ w i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hA.inv_nonneg i j) zero_le_one
  have he : A *ᵥ w = 1 := by
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA.isUnit), one_mulVec]
  have hpos (i : ι) : 0 < A i i ∧ 0 < w i := by
    have hi : 0 < ∑ j, A i j * w j := by
      change 0 < (A *ᵥ w) i
      rw [he]
      exact one_pos
    have hd : 0 < A i i * w i := by
      by_contra! hn
      apply hi.not_ge
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hij : i = j
      · exact hij ▸ hn
      · exact mul_nonpos_of_nonpos_of_nonneg (hA.1 i j hij) (hw j)
    exact (mul_pos_iff.mp hd).resolve_right fun h => (hw i).not_gt h.2
  exact ⟨w, fun i => (hpos i).2, fun i => (hpos i).1, he⟩

private lemma exists_certificate {r : ℝ} (hr : R0 p.F (-p.V) < r) :
    ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧ (p.F + r • p.V) *ᵥ w ≤ 0 := by
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  have hM : (-(p.F + r • p.V)).IsNonsingularMMatrix := by
    refine ⟨fun i j hij => ?_, by rw [neg_neg]; exact (p.isHurwitz_add_smul_iff hr0).mpr hr⟩
    have hv : 0 ≤ p.V i j := neg_nonpos.mp (p.stable.1 i j hij)
    exact neg_nonpos.mpr (add_nonneg (p.infection_nonneg i j) (mul_nonneg hr0.le hv))
  obtain ⟨w, hw, _, he⟩ := positive_certificate hM
  rw [neg_mulVec] at he
  refine ⟨w, hw, neg_nonneg.mp ?_⟩
  rw [he]
  exact fun _ => zero_le_one

-- Apply the positive-vector bound to (-V)⁻¹ F, not F (-V)⁻¹: the two radii agree.
private lemma bound_of_certificate {r : ℝ} (hr : 0 < r) {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (hle : (p.F + r • p.V) *ᵥ w ≤ 0) : R0 p.F (-p.V) ≤ r := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    rw [R0, spectrum.SpectralRadius.of_subsingleton, ENNReal.toReal_zero]
    exact hr.le
  | inr h =>
    have hfw : p.F *ᵥ w ≤ r • ((-p.V) *ᵥ w) := by
      rw [neg_mulVec, smul_neg, ← zero_sub, le_sub_iff_add_le]
      rwa [add_mulVec, smul_mulVec] at hle
    have hbound := MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted.mulVec_mono
      _ p.stable.inv_nonneg _ _ hfw
    rw [mulVec_mulVec, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _
      ((isUnit_iff_isUnit_det _).mp p.stable.isUnit), one_mulVec] at hbound
    have hK : ∀ i j, 0 ≤ ((-p.V)⁻¹ * p.F) i j := fun i j =>
      Finset.sum_nonneg fun k _ => mul_nonneg (p.stable.inv_nonneg i k) (p.infection_nonneg k j)
    have hρ := spectralRadius_le_of_mulVec_le_smul hK hw (β := ⟨r, hr.le⟩) hbound
    rw [R0, Matrix.map_mul, spectralRadius_mul_comm, ← Matrix.map_mul]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hρ

/-- **Basic reproduction number as a positive-vector infimum.** For a finite infected
subsystem $F+V$ with nonnegative $F$ and Metzler Hurwitz $V$, write $d_i=-V_{ii}$ and
$B=V+\operatorname{diag}(d)$. Then $R_0=\rho(F(-V)^{-1})$ is the infimum of the positive
$r$ admitting a strictly positive vector $w$ with $((F+rB)w)_i/(r d_i w_i)\le 1$ for each
$i$. The denominators are positive. No irreducibility condition is required.

Source: [K. D. Smith and F. Bullo, *Convex Optimization of the Basic Reproduction Number*
(Theorem 1) (not read; unverified)][smithBullo2021convex]. -/
theorem R0_eq_positive_vector_infimum :
    R0 p.F (-p.V) = sInf {r : ℝ | 0 < r ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, ((p.F + r • (p.V + diagonal (fun j => -p.V j j))) *ᵥ w) i /
        (r * (-p.V i i) * w i) ≤ 1} := by
  obtain ⟨_, _, hd, _⟩ := positive_certificate p.stable
  have hiff {r : ℝ} (hr : 0 < r) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
      (∀ i, ((p.F + r • (p.V + diagonal (fun j => -p.V j j))) *ᵥ w) i /
        (r * (-p.V i i) * w i) ≤ 1) ↔ (p.F + r • p.V) *ᵥ w ≤ 0 := by
    refine forall_congr' fun i => ?_
    have hi : 0 < -p.V i i := hd i
    rw [div_le_one (mul_pos (mul_pos hr hi) (hw i)), smul_add, ← add_assoc, add_mulVec,
      Pi.add_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec_diagonal, ← mul_assoc]
    exact add_le_iff_nonpos_left
  have hfeas (r : ℝ) (hlt : R0 p.F (-p.V) < r) :
      0 < r ∧ ∃ w : ι → ℝ, (∀ i, 0 < w i) ∧
        ∀ i, ((p.F + r • (p.V + diagonal (fun j => -p.V j j))) *ᵥ w) i /
          (r * (-p.V i i) * w i) ≤ 1 := by
    have hr : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hlt
    obtain ⟨w, hw, hle⟩ := p.exists_certificate hlt
    exact ⟨hr, w, hw, (hiff hr hw).mpr hle⟩
  symm
  refine IsGLB.csInf_eq ⟨?_, ?_⟩ ⟨_, hfeas _ (lt_add_one _)⟩
  · rintro r ⟨hr, w, hw, hle⟩
    exact p.bound_of_certificate hr hw ((hiff hr hw).mp hle)
  · exact fun _ hb => le_of_forall_gt_imp_ge_of_dense fun r hr => hb (hfeas r hr)

/-- **Comparison of reproduction numbers under intervention.** Consider two finite infected
subsystems on the same compartments, each with a nonnegative infection matrix and a Metzler
Hurwitz transition matrix. If both matrices of the second system are entrywise at most those
of the first, its basic reproduction number is no greater. For the transition matrix this
means smaller or equal off-diagonal rates and larger or equal diagonal loss rates.

Source: [K. D. Smith and F. Bullo, *Convex Optimization of the Basic Reproduction Number*
(Lemma 4) (not read; unverified)][smithBullo2021convex]. -/
theorem R0_le_of_entrywise_le (q : InfectionLinearization ι)
    (hF : ∀ i j, q.F i j ≤ p.F i j) (hV : ∀ i j, q.V i j ≤ p.V i j) :
    R0 q.F (-q.V) ≤ R0 p.F (-p.V) := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  have hr0 : 0 < r := lt_of_le_of_lt ENNReal.toReal_nonneg hr
  obtain ⟨w, hw, hle⟩ := p.exists_certificate hr
  refine q.bound_of_certificate hr0 hw (le_trans ?_ hle)
  exact fun i => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (add_le_add (hF i j) (mul_le_mul_of_nonneg_left (hV i j) hr0.le)) (hw j).le

end InfectionLinearization

end MathlibExt.Biology.Epidemiology
