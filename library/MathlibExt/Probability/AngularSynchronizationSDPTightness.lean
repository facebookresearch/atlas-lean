/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.AngularSynchronizationShared
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Probability.Moments.SubGaussian
import MathlibExt.Analysis.CoveringNumbers
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Tightness of the angular synchronization SDP (Bandeira, Open Problem 10.2)

Bandeira, Ten Lectures and Forty-Two Open Problems, Open Problem 10.2: is the semidefinite
relaxation `max tr(C X)` over `X ⪰ 0` with `X_ii = 1` of angular synchronization tight with high
probability for noise levels `σ` essentially until the solution of angular synchronization no longer
correlates with the ground truth (in the notes: as long as `σ = Õ(n^{1/2})`)?

Source: A. S. Bandeira, Ten Lectures and Forty-Two Open Problems in the Mathematics of Data Science
(2015-2016), Section 10.2, Open Problem 10.2,
https://afonsobandeira.wordpress.com/2015/12/09/42l10psynchronization/. UnsolvedMath record
UM-02801002 (`AMR-027-1002`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The noise model and problem (P) are those of
`MathlibExt/Probability/AngularSynchronizationShared.lean`. The relaxation is Zhong-Boumal's (SDP),
`max Re tr(C X)` over Hermitian positive semidefinite `X ∈ ℂ^{n × n}` with `X_kk = 1`; tight means
that it has the unique solution `x̂ x̂*`, with `x̂` the optimum of (P), unique up to phase. 'With
high probability' is stated for every noise sequence `0 ≤ σ_n ≤ c √(n / log n)` and all signals
`z_n`: the outer measure of the failure event tends to `0`. Bandeira's `Õ(n^{1/2})` (the correlation
threshold is `σ ≈ √n`) is formalized at Zhong and Boumal's scale `√(n / log n)`.
-/

@[expose] public section

namespace MathlibExt.Probability.AngularSynchronizationSDPTightnessAMR27Problem1002Wanted

open MeasureTheory Matrix Filter Topology
open MathlibExt.Probability.AngularSynchronizationShared
open scoped ComplexOrder

/-- `X` is feasible for the semidefinite relaxation of (P): Hermitian positive semidefinite with
unit diagonal. -/
def IsSDPFeasible {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  X.PosSemidef ∧ ∀ k, X k k = 1

/-- The semidefinite relaxation `max Re tr(C X)` over feasible `X` is tight with a unique solution:
for some `xhat` that is the optimum of (P), unique up to phase, the rank-one matrix `xhat xhat*` is
the only maximizer. -/
def SDPIsTight {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ xhat, IsUniqueOptimumUpToPhase C xhat ∧ ∀ X, IsSDPFeasible X →
    (C * X).trace.re ≤ (C * vecMulVec xhat (star xhat)).trace.re ∧
      ((C * X).trace.re = (C * vecMulVec xhat (star xhat)).trace.re →
        X = vecMulVec xhat (star xhat))

/-- Bandeira's Open Problem 10.2, with a positive answer at the noise scale of Zhong and Boumal:
there is `c > 0` such that whenever `0 ≤ σ_n ≤ c √(n / log n)`, for any signals `z_n` the
probability that the semidefinite relaxation of angular synchronization is not tight (unique
rank-one solution `xhat xhat*`, `xhat` the optimum of (P)) tends to `0`. -/
def angularSynchronizationSDPTight : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (σ : ℕ → ℝ) (z : (n : ℕ) → Fin n → ℂ),
    (∀ n, 0 ≤ σ n ∧ σ n ≤ c * Real.sqrt (n / Real.log n)) → (∀ n, IsPhaseVector (z n)) →
      Tendsto (fun n => noiseMeasure n
        {ω | ¬ SDPIsTight (measurementMatrix (z n) (σ n) ω)}) atTop (𝓝 0)

/-! ## The deterministic SDP certificate -/

private theorem phase_diag {n : ℕ} {x : Fin n → ℂ} (hx : IsPhaseVector x) (i : Fin n) :
    vecMulVec x (star x) i i = 1 := by
  change x i * (starRingEnd ℂ) (x i) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hx i]
  norm_num

private theorem phase_dot {n : ℕ} {x : Fin n → ℂ} (hx : IsPhaseVector x) :
    star x ⬝ᵥ x = (n : ℂ) := by
  have hunit (i : Fin n) : (starRingEnd ℂ) (x i) * x i = 1 :=
    (mul_comm _ _).trans (phase_diag hx i)
  simp [dotProduct, Pi.star_apply, hunit]

private theorem trace_outer {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (M * vecMulVec v (star v)).trace.re = quadForm M v := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  rfl

-- Remove the component along the null vector; the quadratic form does not see it.
private theorem certificate_energy {n : ℕ} (i₀ : Fin n) {S : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} (hx : IsPhaseVector x) (hH : S.IsHermitian) (hSx : S *ᵥ x = 0)
    (hpos : ∀ w : Fin n → ℂ, w ≠ 0 → star x ⬝ᵥ w = 0 → 0 < quadForm S w)
    (u : Fin n → ℂ) : 0 ≤ quadForm S u ∧ (quadForm S u = 0 → ∃ a : ℂ, u = a • x) := by
  have hxx : star x ⬝ᵥ x ≠ 0 := by
    rw [phase_dot hx]
    exact Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt i₀.isLt).ne'
  let a := (star x ⬝ᵥ u) / (star x ⬝ᵥ x)
  let w := u - a • x
  have hw : star x ⬝ᵥ w = 0 := by
    simp [w, a, dotProduct_sub, dotProduct_smul, hxx]
  have hleft : star x ᵥ* S = 0 := by
    simpa only [star_mulVec, hH.eq, star_zero] using congrArg star hSx
  have hxSu : star x ⬝ᵥ (S *ᵥ u) = 0 := by rw [dotProduct_mulVec, hleft, zero_dotProduct]
  have hSw : S *ᵥ w = S *ᵥ u := by simp [w, mulVec_sub, mulVec_smul, hSx]
  have hq : quadForm S w = quadForm S u := by
    simp only [quadForm, hSw, w, star_sub, star_smul, sub_dotProduct, smul_dotProduct,
      hxSu, smul_zero, sub_zero]
  by_cases hz : w = 0
  · have hu : quadForm S u = 0 := by rw [← hq, hz]; simp [quadForm]
    exact ⟨hu.ge, fun _ => ⟨a, sub_eq_zero.mp hz⟩⟩
  · have h := hq ▸ hpos w hz hw
    exact ⟨h.le, fun hzero => (h.ne' hzero).elim⟩

-- Each term in a Gram decomposition has nonnegative energy. Equality puts all
-- Gram vectors on the same line; the unit diagonal then fixes their total weight.
private theorem certificate_gram {n : ℕ} (i₀ : Fin n) {S X : Matrix (Fin n) (Fin n) ℂ}
    {x : Fin n → ℂ} (hx : IsPhaseVector x) (hX : IsSDPFeasible X)
    (he : ∀ u : Fin n → ℂ, 0 ≤ quadForm S u ∧ (quadForm S u = 0 → ∃ a : ℂ, u = a • x)) :
    0 ≤ (S * X).trace.re ∧ ((S * X).trace.re = 0 → X = vecMulVec x (star x)) := by
  obtain ⟨k, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX.1
  have hsum : (S * X).trace.re = ∑ j, quadForm S (v j) := by
    rw [hv, Matrix.mul_sum, trace_sum, Complex.re_sum]
    simp only [trace_outer]
  rw [hsum]
  refine ⟨Finset.sum_nonneg (fun j _ => (he (v j)).1), fun h => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (he (v j)).1)).mp h
  choose a ha using fun j => (he (v j)).2 (hz j (Finset.mem_univ _))
  let b : ℂ := ∑ j, a j * star (a j)
  have hb (i l : Fin n) : X i l = b * vecMulVec x (star x) i l := by
    rw [hv, Matrix.sum_apply]
    simp only [b, Finset.sum_mul, ha, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h1 := hb i₀ i₀
  rw [phase_diag hx, mul_one, hX.2] at h1
  ext i l
  rw [hb, ← h1, one_mul]

private theorem tight_of_certificate {n : ℕ} (i₀ : Fin n) (C : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n → ℂ) (hx : IsPhaseVector x) (d : Fin n → ℝ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hdef : S = diagonal (fun k => (d k : ℂ)) - C)
    (hH : S.IsHermitian) (hSx : S *ᵥ x = 0)
    (hpos : ∀ w : Fin n → ℂ, w ≠ 0 → star x ⬝ᵥ w = 0 → 0 < quadForm S w) :
    SDPIsTight C := by
  have he := certificate_energy i₀ hx hH hSx hpos
  have gap (X : Matrix (Fin n) (Fin n) ℂ) (hdiag : ∀ i, X i i = 1) :
      (S * X).trace.re = (∑ i, d i) - (C * X).trace.re := by
    rw [hdef, Matrix.sub_mul, trace_sub, Complex.sub_re]
    simp [Matrix.trace, Matrix.diag, diagonal_mul, hdiag]
  have px : quadForm C x = ∑ i, d i := by
    have h := gap _ (phase_diag hx)
    rw [trace_outer, trace_outer, quadForm, hSx, dotProduct_zero, Complex.zero_re] at h
    linarith
  refine ⟨x, ⟨hx, ?_, ?_⟩, ?_⟩
  · intro y hy
    have h := gap _ (phase_diag hy)
    rw [trace_outer, trace_outer] at h
    linarith [(he y).1]
  · intro y hy hyx
    have h := gap _ (phase_diag hy)
    rw [trace_outer, trace_outer, hyx, px, sub_self] at h
    obtain ⟨a, ha⟩ := (he y).2 h
    have ha1 := hy i₀
    rw [ha, Pi.smul_apply, smul_eq_mul, norm_mul, hx i₀, mul_one] at ha1
    have harg := Complex.norm_mul_exp_arg_mul_I a
    rw [ha1, Complex.ofReal_one, one_mul] at harg
    exact ⟨a.arg, harg.symm ▸ ha⟩
  · intro X hX
    have hg := gap X hX.2
    have ht := certificate_gram i₀ hx hX he
    rw [trace_outer, px]
    exact ⟨by linarith [ht.1], fun h => ht.2 (by linarith)⟩

private abbrev eucl {n : ℕ} (u : Fin n → ℂ) : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 u

private lemma eucl_inner {n : ℕ} (u v : Fin n → ℂ) :
    inner ℂ (eucl u) (eucl v) = star u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

private lemma signal_on_perp {n : ℕ} (z x w : Fin n → ℂ) (ho : star x ⬝ᵥ w = 0) :
    quadForm (vecMulVec z (star z)) w ≤ ‖eucl (z - x)‖ ^ 2 * ‖eucl w‖ ^ 2 := by
  have he : star (z - x) ⬝ᵥ w = star z ⬝ᵥ w := by simp [star_sub, sub_dotProduct, ho]
  have h : ‖star z ⬝ᵥ w‖ ≤ ‖eucl (z - x)‖ * ‖eucl w‖ := by
    rw [← he, ← eucl_inner]
    exact norm_inner_le_norm _ _
  have hsym : ‖star w ⬝ᵥ z‖ = ‖star z ⬝ᵥ w‖ := by
    simp only [← eucl_inner]
    exact norm_inner_symm _ _
  calc
    _ ≤ ‖(star z ⬝ᵥ w) * (star w ⬝ᵥ z)‖ := by
      simp only [quadForm, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
      exact Complex.re_le_norm _
    _ = ‖star z ⬝ᵥ w‖ ^ 2 := by rw [norm_mul, hsym, sq]
    _ ≤ _ := by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

private lemma noise_form_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    quadForm A w ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖eucl w‖ ^ 2 := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  calc
    _ ≤ ‖inner ℂ (eucl w) (T (eucl w))‖ := by
      change (star w ⬝ᵥ (A *ᵥ w)).re ≤ ‖inner ℂ (eucl w) (eucl (A *ᵥ w))‖
      rw [eucl_inner]
      exact Complex.re_le_norm _
    _ ≤ ‖eucl w‖ * ‖T (eucl w)‖ := norm_inner_le_norm _ _
    _ ≤ ‖eucl w‖ * (‖T‖ * ‖eucl w‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
    _ = _ := by dsimp only [T]; ring

private lemma diag_form_ge {n : ℕ} (d : Fin n → ℝ) (K : ℝ) (h : ∀ k, K ≤ d k) (w : Fin n → ℂ) :
    K * ‖eucl w‖ ^ 2 ≤ quadForm (diagonal (fun k => (d k : ℂ))) w := by
  have hform : quadForm (diagonal (fun k => (d k : ℂ))) w = ∑ i, d i * ‖w i‖ ^ 2 := by
    unfold quadForm
    simp only [dotProduct, Complex.re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hi : (diagonal (fun k => (d k : ℂ)) *ᵥ w) i = (d i : ℂ) * w i := by
      simp [mulVec, dotProduct, diagonal_apply]
    rw [hi, mul_left_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hform, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

-- A uniform lower bound on the coordinate multipliers pays for the misalignment
-- of the signal and the operator norm of the additive perturbation.
private theorem tight_of_alignment_gap {n : ℕ} (i₀ : Fin n) (A C : Matrix (Fin n) (Fin n) ℂ)
    (z x : Fin n → ℂ) (hdef : C = vecMulVec z (star z) + A) (hC : C.IsHermitian)
    (hx : IsPhaseVector x) (hstat : ∀ k, (C *ᵥ x) k = (‖(C *ᵥ x) k‖ : ℂ) * x k) (K : ℝ)
    (hK : ∀ k, K ≤ ‖(C *ᵥ x) k‖)
    (hgap : ‖eucl (z - x)‖ ^ 2 + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ < K) : SDPIsTight C := by
  let d (k : Fin n) := ‖(C *ᵥ x) k‖
  let D := diagonal (fun k => (d k : ℂ))
  have hD : D.PosSemidef := PosSemidef.diagonal (fun _ => Complex.zero_le_real.mpr (norm_nonneg _))
  refine tight_of_certificate i₀ C x hx d (D - C) rfl (hD.isHermitian.sub hC) ?_ ?_
  · rw [sub_mulVec, sub_eq_zero]
    funext k
    simpa [D, Matrix.mulVec, dotProduct, diagonal_apply, d] using (hstat k).symm
  · intro w hw ho
    have hw' : eucl w ≠ 0 := by intro h; exact hw (congrArg WithLp.ofLp h)
    have hpos := mul_lt_mul_of_pos_right hgap (sq_pos_of_pos (norm_pos_iff.mpr hw'))
    have hdiff : quadForm (D - C) w = quadForm D w - (quadForm (vecMulVec z (star z)) w +
        quadForm A w) := by
      rw [hdef]
      simp only [quadForm, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
        Complex.sub_re, Complex.add_re]
    rw [hdiff]
    linarith [signal_on_perp z x w ho, noise_form_le A w, diag_form_ge d K hK w]

private lemma phase_eucl_sq {n : ℕ} {v : Fin n → ℂ} (h : IsPhaseVector v) :
    ‖eucl v‖ ^ 2 = (n : ℝ) := by
  change ∀ i, ‖v i‖ = 1 at h
  simp [eucl, EuclideanSpace.norm_sq_eq, h]

-- A stationary phase vector close to the signal needs no prior optimality proof.
private theorem tight_of_close_stationary {n : ℕ} (i₀ : Fin n) (A C : Matrix (Fin n) (Fin n) ℂ)
    (z x : Fin n → ℂ) (hdef : C = vecMulVec z (star z) + A) (hC : C.IsHermitian)
    (hz : IsPhaseVector z) (hx : IsPhaseVector x)
    (hstat : ∀ k, (C *ᵥ x) k = (‖(C *ᵥ x) k‖ : ℂ) * x k)
    (hclose : ‖eucl (z - x)‖ ^ 2 ≤ n / 16) (hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ n / 16)
    (hrow : ∀ k, ‖(A *ᵥ x) k‖ ≤ n / 4) : SDPIsTight C := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i₀.isLt
  have hdist := norm_sub_sq (𝕜 := ℂ) (eucl z) (eucl x)
  rw [phase_eucl_sq hz, phase_eucl_sq hx, eucl_inner] at hdist
  change ‖eucl (z - x)‖ ^ 2 = (n : ℝ) - 2 * (star z ⬝ᵥ x).re + n at hdist
  apply tight_of_alignment_gap i₀ A C z x hdef hC hx hstat (n / 2)
  · intro k
    have he : (star z ⬝ᵥ x) * z k = (C *ᵥ x) k - (A *ᵥ x) k := by
      rw [hdef, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
      simp
    have hk := norm_sub_le ((C *ᵥ x) k) ((A *ᵥ x) k)
    rw [← he, norm_mul, hz k, mul_one] at hk
    linarith [Complex.re_le_norm (star z ⬝ᵥ x), hrow k]
  · linarith

open ProbabilityTheory

/-! ## Gaussian tests independent of a deleted row -/

private abbrev NoiseIndex (n : ℕ) := Fin n × Fin n × Fin 2

private def incident {n : ℕ} (m : Fin n) : Finset (NoiseIndex n) :=
  Finset.univ.filter fun p => p.1 = m ∨ p.2.1 = m

private def extendBlock {n : ℕ} (s : Finset (NoiseIndex n)) (u : s → ℝ) (p : NoiseIndex n) : ℝ :=
  if h : p ∈ s then u ⟨p, h⟩ else 0

private def mask {n : ℕ} (s : Finset (NoiseIndex n)) (ω : NoiseIndex n → ℝ) : NoiseIndex n → ℝ :=
  extendBlock s (fun p => ω p)

private lemma measurable_extendBlock {n : ℕ} (s : Finset (NoiseIndex n)) :
    Measurable (extendBlock s) := by
  apply Measurable.of_eval
  intro p
  by_cases h : p ∈ s
  · simp only [extendBlock, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [extendBlock, dite_eq_right h]
    exact measurable_const

private lemma indep_masks {n : ℕ} (s : Finset (NoiseIndex n)) :
    IndepFun (mask s) (mask sᶜ) (noiseMeasure n) := by
  have hi : iIndepFun (fun (p : NoiseIndex n) (ω : NoiseIndex n → ℝ) => ω p) (noiseMeasure n) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  exact (hi.indepFun_finset s sᶜ disjoint_compl_right fun p => measurable_pi_apply p).comp
    (measurable_extendBlock s) (measurable_extendBlock sᶜ)

private lemma row_mask {n : ℕ} (m : Fin n) (ω : NoiseIndex n → ℝ) :
    noiseMatrix (mask (incident m) ω) m = noiseMatrix ω m := by
  funext j
  simp [noiseMatrix, mask, extendBlock, incident]

private lemma erased_matrix {n : ℕ} (m i j : Fin n) (ω : NoiseIndex n → ℝ) :
    noiseMatrix (mask (incident m)ᶜ ω) i j = if i = m ∨ j = m then 0 else noiseMatrix ω i j := by
  by_cases hi : i = m <;> by_cases hj : j = m <;>
    simp [noiseMatrix, mask, extendBlock, incident, hi, hj,
      show (⟨0, 0⟩ : ℂ) = 0 from rfl]

private lemma measurable_noise_entry {n : ℕ} (i j : Fin n) :
    Measurable (fun ω : NoiseIndex n → ℝ => noiseMatrix ω i j) := by
  have mk (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  by_cases hij : i < j
  · simp only [noiseMatrix, hij, ite_true, mk]
    fun_prop
  · by_cases hji : j < i
    · simp only [noiseMatrix, hij, ite_false, hji, ite_true, mk]
      fun_prop
    · simp only [noiseMatrix, hij, ite_false, hji]
      exact measurable_const

-- The row may depend on both orientations of an upper-triangular entry. Erase
-- both endpoints before applying independence of the original product coordinates.
private lemma row_indep_erased {n : ℕ} (m : Fin n) {E : Type*} [MeasurableSpace E]
    {f : (NoiseIndex n → ℝ) → E} (hf : Measurable f) :
    IndepFun (fun ω => noiseMatrix ω m) (fun ω => f (mask (incident m)ᶜ ω)) (noiseMeasure n) := by
  have hm : Measurable (fun ω : NoiseIndex n → ℝ => noiseMatrix ω m) :=
    Measurable.of_eval (measurable_noise_entry m)
  have h := (indep_masks (incident m)).comp hm hf
  simpa only [Function.comp_def, row_mask] using h

private def rowKey {n : ℕ} (m : Fin n) (p : Fin n × Fin 2) : NoiseIndex n :=
  if m < p.1 then (m, p.1, p.2) else (p.1, m, p.2)

private lemma rowKey_injective {n : ℕ} (m : Fin n) : Function.Injective (rowKey m) := by
  let decode (p : NoiseIndex n) : Fin n × Fin 2 := (if p.1 = m then p.2.1 else p.1, p.2.2)
  apply Function.LeftInverse.injective (g := decode)
  rintro ⟨j, b⟩
  by_cases h : m < j
  · simp [decode, rowKey, h]
  · by_cases hj : j = m <;> simp [decode, rowKey, h, hj]

private def rowWeight {n : ℕ} (m : Fin n) (v : Fin n → ℂ) (p : Fin n × Fin 2) : ℝ :=
  if p.1 = m then 0 else if p.2 = 0 then (v p.1).re else
    if m < p.1 then -(v p.1).im else (v p.1).im

private lemma row_re_expand {n : ℕ} (m : Fin n) (v : Fin n → ℂ) (ω : NoiseIndex n → ℝ) :
    (noiseMatrix ω m ⬝ᵥ v).re = ∑ p, rowWeight m v p * ω (rowKey m p) := by
  rw [dotProduct, Complex.re_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy m j with h | h | h
  · simp [rowKey, rowWeight, noiseMatrix, h, h.ne', Fin.sum_univ_two, Complex.mul_re]
    ring
  · subst j
    simp [rowWeight, noiseMatrix]
  · simp [rowKey, rowWeight, noiseMatrix, h, h.ne, h.asymm, Fin.sum_univ_two, Complex.mul_re]
    ring

private lemma rowWeight_sq_le {n : ℕ} (m : Fin n) (v : Fin n → ℂ) :
    ∑ p, (rowWeight m v p) ^ 2 ≤ ‖eucl v‖ ^ 2 := by
  rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro j _
  change (∑ b, rowWeight m v (j, b) ^ 2) ≤ ‖v j‖ ^ 2
  by_cases h : j = m
  · simp [rowWeight, h]
  · rw [Complex.sq_norm, Complex.normSq_apply]
    by_cases hj : m < j <;> simp [rowWeight, h, hj, Fin.sum_univ_two, sq]

private lemma noise_linear_mgf {n : ℕ} {ι : Type*} [Fintype ι]
    (e : ι → NoiseIndex n) (he : Function.Injective e) (a : ι → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ i, a i * ω (e i))
      (∑ i, (NNReal.mk (a i ^ 2) (sq_nonneg _)) * 2⁻¹) (noiseMeasure n) := by
  let G := gaussianReal 0 (2⁻¹ : NNReal)
  have hG : HasSubgaussianMGF id 2⁻¹ G := by
    constructor
    · intro t
      exact integrable_exp_mul_gaussianReal t
    · intro t
      simp [G, mgf_id_gaussianReal]
  have hi : iIndepFun (fun (p : NoiseIndex n) (ω : NoiseIndex n → ℝ) => ω p) (noiseMeasure n) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  apply HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    ((hi.precomp he).comp (fun i y => a i * y) (fun _ => measurable_const.mul measurable_id))
  intro i _
  have hiG : HasSubgaussianMGF (fun ω : NoiseIndex n → ℝ => ω (e i)) 2⁻¹ (noiseMeasure n) := by
    rw [← HasSubgaussianMGF.id_map_iff (measurable_pi_apply (e i)).aemeasurable]
    have hm : (noiseMeasure n).map (fun ω => ω (e i)) = G :=
      (measurePreserving_eval (fun _ : NoiseIndex n => G) (e i)).map_eq
    rw [hm]
    exact hG
  exact hiG.const_mul _

private lemma row_re_mgf {n : ℕ} (m : Fin n) (v : Fin n → ℂ) :
    HasSubgaussianMGF (fun ω => (noiseMatrix ω m ⬝ᵥ v).re)
      (‖eucl v‖₊ ^ 2 * 2⁻¹) (noiseMeasure n) := by
  simp_rw [row_re_expand]
  have h := noise_linear_mgf (rowKey m) (rowKey_injective m) (rowWeight m v)
  refine ⟨h.integrable_exp_mul, fun t => (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  push_cast
  rw [← Finset.sum_mul]
  gcongr
  exact rowWeight_sq_le m v

private lemma independent_section_bound {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace F] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} {Y : Ω → F}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y μ) {S : Set (E × F)}
    (hS : MeasurableSet S) {b : ENNReal} (hb : ∀ y, μ {ω | (X ω, y) ∈ S} ≤ b) :
    μ {ω | (X ω, Y ω) ∈ S} ≤ b := by
  change μ ((fun ω => (X ω, Y ω)) ⁻¹' S) ≤ b
  rw [← Measure.map_apply (hX.prodMk hY) hS,
    h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable, Measure.prod_apply_symm hS]
  calc
    _ ≤ ∫⁻ _, b ∂(μ.map Y) := by
      apply lintegral_mono
      intro y
      have hs : MeasurableSet ((fun x : E => (x, y)) ⁻¹' S) :=
        hS.preimage (measurable_id.prodMk measurable_const)
      change (μ.map X) ((fun x => (x, y)) ⁻¹' S) ≤ b
      rw [Measure.map_apply hX hs]
      exact hb y
    _ = b := by simp

private instance noise_probability (n : ℕ) : IsProbabilityMeasure (noiseMeasure n) := by
  unfold noiseMeasure
  infer_instance

private lemma row_abs_re_tail {n : ℕ} (m : Fin n) (v : Fin n → ℂ) {u : ℝ} (hu : 0 < u)
    (hv : 0 < ‖eucl v‖) : (noiseMeasure n).real
      {ω | u * ‖eucl v‖ / 2 ≤ |(noiseMatrix ω m ⬝ᵥ v).re|} ≤ 2 * Real.exp (-u ^ 2 / 4) := by
  let t := u * ‖eucl v‖ / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h := row_re_mgf m v
  have ha := h.measure_ge_le ht
  have hb := h.neg.measure_ge_le ht
  have hc : -(t ^ 2) / (2 * ((‖eucl v‖₊ ^ 2 * 2⁻¹ : NNReal) : ℝ)) = -u ^ 2 / 4 := by
    push_cast
    dsimp [t]
    field_simp [hv.ne']
    ring
  rw [hc] at ha hb
  let r (ω : NoiseIndex n → ℝ) := (noiseMatrix ω m ⬝ᵥ v).re
  have he : {ω | t ≤ |r ω|} = {ω | t ≤ r ω} ∪ {ω | t ≤ -r ω} := by
    ext ω
    simp [abs_eq_max_neg, le_max_iff]
  change (noiseMeasure n).real {ω | t ≤ |r ω|} ≤ _
  rw [he, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add ha hb)

private lemma fixed_row_tail {n : ℕ} (m : Fin n) (v : Fin n → ℂ) {u : ℝ} (hu : 0 < u) :
    noiseMeasure n {ω | u * ‖eucl v‖ < ‖noiseMatrix ω m ⬝ᵥ v‖} ≤
      ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 4)) := by
  by_cases hv : eucl v = 0
  · have h0 : v = 0 := congrArg WithLp.ofLp hv
    simp [h0, eucl]
  have hp := norm_pos_iff.mpr hv
  have hre := row_abs_re_tail m v hu hp
  let w := (-Complex.I) • v
  have hw : ‖eucl w‖ = ‖eucl v‖ := by
    change ‖(-Complex.I) • eucl v‖ = ‖eucl v‖
    simp [norm_smul]
  have hi := row_abs_re_tail m w hu (hw ▸ hp)
  rw [hw] at hi
  have him (ω : NoiseIndex n → ℝ) : (noiseMatrix ω m ⬝ᵥ w).re = (noiseMatrix ω m ⬝ᵥ v).im := by
    simp [w, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  simp_rw [him] at hi
  let Z (ω : NoiseIndex n → ℝ) := noiseMatrix ω m ⬝ᵥ v
  let t := u * ‖eucl v‖ / 2
  have hsub : {ω | u * ‖eucl v‖ < ‖Z ω‖} ⊆ {ω | t ≤ |(Z ω).re|} ∪ {ω | t ≤ |(Z ω).im|} := by
    intro ω hω
    change t ≤ |(Z ω).re| ∨ t ≤ |(Z ω).im|
    change u * ‖eucl v‖ < ‖Z ω‖ at hω
    by_contra! hh
    dsimp [t] at hh
    linarith [Complex.norm_le_abs_re_add_abs_im (Z ω)]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (noiseMeasure n) _)]
  apply ENNReal.ofReal_le_ofReal
  have hm := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hre hi))
  change (noiseMeasure n).real {ω | u * ‖eucl v‖ < ‖Z ω‖} ≤ _
  linarith

private lemma independent_row_tail {n : ℕ} (m : Fin n) {Y : (NoiseIndex n → ℝ) → Fin n → ℂ}
    (hY : Measurable Y) (hi : IndepFun (fun ω => noiseMatrix ω m) Y (noiseMeasure n))
    {u : ℝ} (hu : 0 < u) : noiseMeasure n {ω | u * ‖eucl (Y ω)‖ < ‖noiseMatrix ω m ⬝ᵥ Y ω‖} ≤
      ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 4)) := by
  let S : Set ((Fin n → ℂ) × (Fin n → ℂ)) := {p | u * ‖eucl p.2‖ < ‖p.1 ⬝ᵥ p.2‖}
  have hs : MeasurableSet S := by
    have hn (v : Fin n → ℂ) : ‖eucl v‖ = Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (eucl v)), EuclideanSpace.norm_sq_eq]
    dsimp only [S]
    simp_rw [hn]
    unfold dotProduct
    apply measurableSet_lt <;> fun_prop
  exact independent_section_bound (Measurable.of_eval (measurable_noise_entry m)) hY hi hs
    (fun y => fixed_row_tail m y hu)

private lemma measurable_mask {n : ℕ} (s : Finset (NoiseIndex n)) : Measurable (mask s) :=
  (measurable_extendBlock s).comp (Measurable.of_eval fun i => measurable_pi_apply i.val)

-- A single union bound suffices even though the iterates at different times
-- use the same row. The only independence needed is within each one-row test.
private theorem finite_erased_row_tail {n : ℕ} (T : ℕ) (u : ℝ) (hu : 0 < u)
    (v : Fin n → Fin (T + 1) → (NoiseIndex n → ℝ) → Fin n → ℂ)
    (hv : ∀ m j, Measurable (v m j)) :
    let y := fun m j ω => v m j (mask (incident m)ᶜ ω)
    noiseMeasure n {ω | ∃ m j, u * ‖eucl (y m j ω)‖ < ‖noiseMatrix ω m ⬝ᵥ y m j ω‖} ≤
      (n : ENNReal) * (T + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 4)) := by
  let y := fun m j ω => v m j (mask (incident m)ᶜ ω)
  let E (p : Fin n × Fin (T + 1)) := {ω | u * ‖eucl (y p.1 p.2 ω)‖ <
    ‖noiseMatrix ω p.1 ⬝ᵥ y p.1 p.2 ω‖}
  have hp (p) : noiseMeasure n (E p) ≤ ENNReal.ofReal (4 * Real.exp (-u ^ 2 / 4)) :=
    independent_row_tail p.1 ((hv p.1 p.2).comp (measurable_mask _))
      (row_indep_erased p.1 (hv p.1 p.2)) hu
  have he : {ω | ∃ m j, u * ‖eucl (y m j ω)‖ < ‖noiseMatrix ω m ⬝ᵥ y m j ω‖} = ⋃ p, E p := by
    ext ω
    simp [E]
  change noiseMeasure n {ω | ∃ m j, u * ‖eucl (y m j ω)‖ < ‖noiseMatrix ω m ⬝ᵥ y m j ω‖} ≤ _
  rw [he]
  exact (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (fun i _ => hp i)).trans_eq
    (by simp [nsmul_eq_mul]))

/-! ## The phase-corrected map and its fixed points -/

private noncomputable def phaseProjection {n : ℕ} (a : Fin n → ℂ) : Fin n → ℂ :=
  fun k => if a k = 0 then 1 else a k / (‖a k‖ : ℂ)

private lemma phase_norm {n : ℕ} (v : Fin n → ℂ) (k : Fin n) : ‖phaseProjection v k‖ = 1 := by
  by_cases hk : v k = 0
  · simp [phaseProjection, hk]
  · simp [phaseProjection, hk]

private lemma phase_reconstruct {n : ℕ} (v : Fin n → ℂ) (k : Fin n) :
    (‖v k‖ : ℂ) * phaseProjection v k = v k := by
  by_cases hk : v k = 0
  · simp [hk, phaseProjection]
  · simp [phaseProjection, hk, mul_div_cancel₀, norm_ne_zero_iff.mpr hk]

-- Only the first point must be away from zero; the second projection can even
-- use the convention at zero. This is important for the row-deleted iterates.
private lemma phase_diff {n : ℕ} (a b : Fin n → ℂ) (k : Fin n) :
    ‖a k‖ * ‖phaseProjection a k - phaseProjection b k‖ ≤ 2 * ‖a k - b k‖ := by
  let x := phaseProjection a k
  let y := phaseProjection b k
  have ha : (‖a k‖ : ℂ) * x = a k := phase_reconstruct a k
  have hb : (‖b k‖ : ℂ) * y = b k := phase_reconstruct b k
  have he : (‖a k‖ : ℂ) * (x - y) = a k - b k + ((‖b k‖ - ‖a k‖ : ℝ) : ℂ) * y := by
    push_cast
    linear_combination ha - hb
  calc
    _ = ‖(‖a k‖ : ℂ) * (x - y)‖ := by simp [x, y]
    _ ≤ ‖a k - b k‖ + ‖((‖b k‖ - ‖a k‖ : ℝ) : ℂ) * y‖ := he ▸ norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul, show ‖y‖ = 1 from phase_norm b k, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_norm_sub_norm_le (b k) (a k), norm_sub_rev (a k) (b k)]

private lemma projection_lipschitz_at {n : ℕ} (a b : Fin n → ℂ) {s : ℝ} (hs : 0 < s)
    (ha : ∀ k, s ≤ ‖a k‖) :
    ‖eucl (phaseProjection a - phaseProjection b)‖ ≤ 2 / s * ‖eucl (a - b)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  change ‖phaseProjection a k - phaseProjection b k‖ ^ 2 ≤ (2 / s) ^ 2 * ‖a k - b k‖ ^ 2
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs, mul_comm _ s]
  exact (mul_le_mul_of_nonneg_right (ha k) (norm_nonneg _)).trans (phase_diff a b k)

private abbrev corr {n : ℕ} (z x : Fin n → ℂ) := star z ⬝ᵥ x

private lemma phase_length {n : ℕ} {x : Fin n → ℂ} (hx : IsPhaseVector x) :
    ‖eucl x‖ = Real.sqrt n :=
  (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (phase_eucl_sq hx))

private lemma corr_inv_bound {n : ℕ} (hn : 0 < (n : ℝ)) {q : ℂ} (hq : n / 2 ≤ ‖q‖) :
    ‖q⁻¹‖ ≤ 2 / n := by
  rw [norm_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) hn]
  linarith

private lemma normalized_lipschitz {n : ℕ} (hn : 0 < (n : ℝ)) (z x y : Fin n → ℂ)
    (hz : IsPhaseVector z) (hy : IsPhaseVector y)
    (hxq : n / 2 ≤ ‖corr z x‖) (hyq : n / 2 ≤ ‖corr z y‖) :
    ‖(corr z x)⁻¹ • eucl x - (corr z y)⁻¹ • eucl y‖ ≤ 6 / n * ‖eucl (x - y)‖ := by
  let a := corr z x
  let b := corr z y
  let s := Real.sqrt n
  let d := ‖eucl (x - y)‖
  have hab : ‖b - a‖ ≤ s * d := by
    have h : ‖inner ℂ (eucl z) (eucl (y - x))‖ ≤ ‖eucl z‖ * ‖eucl (y - x)‖ :=
      norm_inner_le_norm _ _
    rw [eucl_inner, dotProduct_sub, phase_length hz] at h
    exact h.trans_eq (congrArg (s * ·) (norm_sub_rev (eucl y) (eucl x)))
  have ha : a ≠ 0 := norm_ne_zero_iff.mp (by change ‖corr z x‖ ≠ 0; linarith)
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by change ‖corr z y‖ ≠ 0; linarith)
  have hrec : a⁻¹ - b⁻¹ = a⁻¹ * (b - a) * b⁻¹ := by field_simp
  have hr : ‖a⁻¹ - b⁻¹‖ ≤ 2 / n * (s * d) * (2 / n) := by
    rw [hrec, norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (corr_inv_bound hn hxq) hab (norm_nonneg _) (by positivity))
      (corr_inv_bound hn hyq) (by positivity) (by positivity)
  have hv : a⁻¹ • eucl x - b⁻¹ • eucl y =
      a⁻¹ • (eucl x - eucl y) + (a⁻¹ - b⁻¹) • eucl y := by rw [smul_sub, sub_smul]; abel
  calc
    _ ≤ ‖a⁻¹ • (eucl x - eucl y)‖ + ‖(a⁻¹ - b⁻¹) • eucl y‖ := hv ▸ norm_add_le _ _
    _ ≤ 2 / n * d + (2 / n * (s * d) * (2 / n)) * s := by
      simp only [norm_smul, phase_length hy]
      exact add_le_add (mul_le_mul_of_nonneg_right (corr_inv_bound hn hxq) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _))
    _ = _ := by
      change _ = 6 / n * d
      have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn.le
      field_simp
      linear_combination 4 * d * hsq

private noncomputable def correctedInput {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (z x : Fin n → ℂ) := z + A *ᵥ ((corr z x)⁻¹ • x)

private theorem corrected_perturbation {n : ℕ} (hn : 0 < (n : ℝ))
    (A B : Matrix (Fin n) (Fin n) ℂ) (z x y : Fin n → ℂ) (hz : IsPhaseVector z)
    (hy : IsPhaseVector y) (hxq : n / 2 ≤ ‖corr z x‖) (hyq : n / 2 ≤ ‖corr z y‖)
    (hmin : ∀ k, 1 / 2 ≤ ‖correctedInput A z x k‖)
    (hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ n / 48) :
    ‖eucl (phaseProjection (correctedInput A z x) - phaseProjection (correctedInput B z y))‖ ≤
      1 / 2 * ‖eucl (x - y)‖ + (8 / n) * ‖eucl ((A - B) *ᵥ y)‖ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) A
  let u := (corr z x)⁻¹ • eucl x - (corr z y)⁻¹ • eucl y
  let v := (corr z y)⁻¹ • eucl ((A - B) *ᵥ y)
  have he : eucl (correctedInput A z x - correctedInput B z y) = T u + v := by
    change eucl (_ - _) = eucl ((A *ᵥ ((corr z x)⁻¹ • x - (corr z y)⁻¹ • y)) +
      (corr z y)⁻¹ • ((A - B) *ᵥ y))
    congr 1
    simp only [correctedInput, add_sub_add_left_eq_sub, mulVec_sub, sub_mulVec, mulVec_smul,
      smul_sub]
    abel
  have h := projection_lipschitz_at _ (correctedInput B z y) (by norm_num : (0 : ℝ) < 1 / 2) hmin
  rw [he, show (2 : ℝ) / (1 / 2) = 4 by norm_num] at h
  have h₁ := (T.le_opNorm u).trans (mul_le_mul hop (normalized_lipschitz hn z x y hz hy hxq hyq)
    (norm_nonneg _) (by positivity))
  have hc : (n : ℝ) / 48 * (6 / n * ‖eucl (x - y)‖) = ‖eucl (x - y)‖ / 8 := by
    field_simp
    ring
  rw [hc] at h₁
  have h₂ : ‖v‖ ≤ 2 / n * ‖eucl ((A - B) *ᵥ y)‖ := by
    rw [show ‖v‖ = ‖(corr z y)⁻¹‖ * ‖eucl ((A - B) *ᵥ y)‖ from norm_smul _ _]
    exact mul_le_mul_of_nonneg_right (corr_inv_bound hn hyq) (norm_nonneg _)
  calc
    _ ≤ 4 * ‖T u + v‖ := h
    _ ≤ 4 * (‖T u‖ + ‖v‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 4 * (‖eucl (x - y)‖ / 8 + 2 / n * ‖eucl ((A - B) *ᵥ y)‖) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num)
    _ = _ := by ring

private theorem corrected_contraction {n : ℕ} (hn : 0 < (n : ℝ)) (A : Matrix (Fin n) (Fin n) ℂ)
    (z x y : Fin n → ℂ) (hz : IsPhaseVector z) (hy : IsPhaseVector y)
    (hxq : n / 2 ≤ ‖corr z x‖) (hyq : n / 2 ≤ ‖corr z y‖)
    (hmin : ∀ k, 1 / 2 ≤ ‖correctedInput A z x k‖)
    (hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ n / 48) :
    ‖eucl (phaseProjection (correctedInput A z x) - phaseProjection (correctedInput A z y))‖ ≤
      1 / 2 * ‖eucl (x - y)‖ := by
  simpa [eucl] using corrected_perturbation hn A A z x y hz hy hxq hyq hmin hop

private lemma corrected_input_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z x : Fin n → ℂ)
    (hq : corr z x ≠ 0) : (vecMulVec z (star z) + A) *ᵥ x = corr z x • correctedInput A z x := by
  simp [correctedInput, add_mulVec, vecMulVec_mulVec, op_smul_eq_smul, corr, smul_add,
    mulVec_smul, smul_smul, hq]

-- The residual common phase at a fixed point of the corrected map is real by
-- Hermiticity. Positive correlation with the signal fixes its sign.
private theorem tight_of_corrected_fixed {n : ℕ} (i₀ : Fin n) (A C : Matrix (Fin n) (Fin n) ℂ)
    (z x : Fin n → ℂ) (hdef : C = vecMulVec z (star z) + A) (hC : C.IsHermitian)
    (hz : IsPhaseVector z) (hfix : phaseProjection (correctedInput A z x) = x)
    (hclose : ‖eucl (z - x)‖ ^ 2 ≤ n / 16) (hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ n / 16)
    (hrow : ∀ k, ‖(A *ᵥ x) k‖ ≤ n / 4) (hmin : ∀ k, 1 / 2 ≤ ‖correctedInput A z x k‖) :
    SDPIsTight C := by
  let w := correctedInput A z x
  let q := corr z x
  have hx : IsPhaseVector x := hfix ▸ phase_norm _
  have hd := norm_sub_sq (𝕜 := ℂ) (eucl z) (eucl x)
  rw [phase_eucl_sq hz, phase_eucl_sq hx, eucl_inner] at hd
  change ‖eucl (z - x)‖ ^ 2 = (n : ℝ) - 2 * q.re + n at hd
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i₀.isLt
  have hq : 0 < q.re := by linarith
  have hnq : q ≠ 0 := by intro h; rw [h] at hq; exact (lt_irrefl _ hq)
  have hm := hdef ▸ corrected_input_mul A z x hnq
  have hentry (k : Fin n) : (C *ᵥ x) k = q * ((‖w k‖ : ℂ) * x k) := by
    change C *ᵥ x = q • w at hm
    rw [hm, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact (phase_reconstruct w k).symm.trans (congrArg (_ * ·) (congrFun hfix k))
  let r := ∑ k, ‖w k‖
  have hr : 0 < r := Finset.sum_pos' (fun k _ => norm_nonneg _) ⟨i₀, Finset.mem_univ _,
    show 0 < ‖w i₀‖ from lt_of_lt_of_le (by norm_num) (hmin _)⟩
  have he : star x ⬝ᵥ (C *ᵥ x) = q * (r : ℂ) := by
    simp only [dotProduct, Pi.star_apply, r, Complex.ofReal_sum, Finset.mul_sum, hentry]
    apply Finset.sum_congr rfl
    intro k _
    have hunit := phase_diag hx k
    change x k * star (x k) = 1 at hunit
    linear_combination q * (‖w k‖ : ℂ) * hunit
  have him := congrArg Complex.im (hC.star_dotProduct_mulVec_comm x x)
  simp only [he, Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add,
    Complex.star_def, Complex.conj_im] at him
  have hqi : q.im = 0 := by
    rcases mul_eq_zero.mp (by linarith : q.im * r = 0) with h | h
    · exact h
    · exact (hr.ne' h).elim
  have hqr : q = (q.re : ℂ) := Complex.ext rfl (by simpa using hqi)
  apply tight_of_close_stationary i₀ A C z x hdef hC hz hx _ hclose hop hrow
  intro k
  rw [hentry k, hqr, norm_mul, norm_mul, hx k]
  simp [Complex.norm_real, abs_of_pos hq, mul_assoc]

private def eraseRC {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (m : Fin n) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i = m ∨ j = m then 0 else W i j

private lemma erased_action {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (m : Fin n) (y : Fin n → ℂ)
    (h0 : W m m = 0) (hy : ‖y m‖ = 1) :
    ‖eucl ((W - eraseRC W m) *ᵥ y)‖ ≤ ‖(W *ᵥ y) m‖ + ‖Matrix.toEuclideanCLM (𝕜 := ℂ) W‖ := by
  let u : Fin n → ℂ := Pi.single m 1
  let a := (W *ᵥ y) m
  have he : (W - eraseRC W m) *ᵥ y = Pi.single m a + y m • (W *ᵥ u) := by
    funext k
    by_cases hk : k = m
    · subst k
      simp [mulVec, a, dotProduct, eraseRC, u, h0]
    · have hsum : (∑ j, (W k j - (if j = m then 0 else W k j)) * y j) = W k m * y m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      simpa [mulVec, dotProduct, eraseRC, u, hk, mul_comm] using hsum
  have single_norm (b : ℂ) : ‖eucl (Pi.single m b)‖ = ‖b‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ j, ‖(Pi.single m b : Fin n → ℂ) j‖ ^ 2) = ‖b‖ ^ 2
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he]
  apply (norm_add_le (eucl (Pi.single m a)) (y m • eucl (W *ᵥ u))).trans
  rw [single_norm, norm_smul, hy, one_mul]
  apply add_le_add le_rfl
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) W).le_opNorm (eucl u)
  rw [show ‖eucl u‖ = 1 from (single_norm 1).trans norm_one, mul_one] at h
  exact h

private theorem finite_erased_row_tail_log {n : ℕ} (hn : 1 < n) (T : ℕ)
    (v : Fin n → Fin (T + 1) → (NoiseIndex n → ℝ) → Fin n → ℂ)
    (hv : ∀ m j, Measurable (v m j)) :
    let y := fun m j ω => v m j (mask (incident m)ᶜ ω)
    noiseMeasure n {ω | ∃ m j, 4 * Real.sqrt (Real.log n) * ‖eucl (y m j ω)‖ <
      ‖noiseMatrix ω m ⬝ᵥ y m j ω‖} ≤
      (n : ENNReal) * (T + 1 : ℕ) * ENNReal.ofReal (4 / (n : ℝ) ^ 4) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hs := Real.sq_sqrt hl.le
  have he : Real.exp (-(4 * Real.sqrt (Real.log n)) ^ 2 / 4) = ((n : ℝ) ^ 4)⁻¹ := by
    rw [show -(4 * Real.sqrt (Real.log n)) ^ 2 / 4 = -(4 * Real.log n) by nlinarith,
      Real.exp_neg, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have h := finite_erased_row_tail T (4 * Real.sqrt (Real.log n))
    (mul_pos (by norm_num) (Real.sqrt_pos.mpr hl)) v hv
  rw [he] at h
  simpa only [div_eq_mul_inv] using h

/-! ## The Gaussian operator norm -/

open scoped InnerProductSpace

private abbrev CV (n : ℕ) := EuclideanSpace ℂ (Fin n)
private noncomputable abbrev op {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A

private lemma complex_net {n : ℕ} : ∃ N : Finset (CV n), (∀ a ∈ N, ‖a‖ ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → ∃ a ∈ N, dist x a ≤ 1 / 4) ∧ (N.card : ℝ) ≤ 9 ^ (2 * n) := by
  classical
  let e := (stdOrthonormalBasis ℝ (CV n)).repr
  obtain ⟨S, hS, hc, hk⟩ := euclidean_ball_net (m := Module.finrank ℝ (CV n))
    (R := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
  refine ⟨S.image e.symm, ?_, ?_, ?_⟩
  · rintro _ ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa using hS b hb
  · intro x hx
    obtain ⟨b, hb, hd⟩ := hc (e x) (by simpa using hx)
    exact ⟨_, Finset.mem_image_of_mem _ hb, by simpa using (e.symm.dist_map (e x) b).le.trans hd⟩
  · have hdim : Module.finrank ℝ (CV n) = 2 * n := by
      rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
    norm_num [hdim] at hk
    have hcard : ((S.image e.symm).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_image_le
    exact hcard.trans hk

private lemma net_pair {n : ℕ} (N : Finset (CV n)) (hN : ∀ a ∈ N, ‖a‖ ≤ 1)
    (hc : ∀ x, ‖x‖ ≤ 1 → ∃ a ∈ N, dist x a ≤ 1 / 4) (T : CV n →L[ℂ] CV n)
    {t : ℝ} (ht : 0 ≤ t) (hT : t < ‖T‖) : ∃ p ∈ N ×ˢ N, t / 2 < (inner ℂ p.1 (T p.2)).re := by
  by_contra! h
  have hbound : ‖T‖ ≤ t / 2 + ‖T‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro x y hx hy
    obtain ⟨a, ha, hxa⟩ := hc x hx.le
    obtain ⟨b, hb, hyb⟩ := hc y hy.le
    rw [dist_eq_norm] at hxa hyb
    have he₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm y (T (x - a)))
    rw [hy, one_mul] at he₁
    have h₁ := he₁.trans ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxa (norm_nonneg T)))
    have han : ‖T a‖ ≤ ‖T‖ := (T.le_opNorm a).trans
      (by simpa using mul_le_mul_of_nonneg_left (hN a ha) (norm_nonneg T))
    have h₂ := ((Complex.re_le_norm _).trans (norm_inner_le_norm (y - b) (T a))).trans
      (mul_le_mul hyb han (norm_nonneg _) (by norm_num))
    have hp := h (b, a) (Finset.mem_product.mpr ⟨hb, ha⟩)
    simp only [map_sub, inner_sub_right, inner_sub_left, Complex.sub_re] at h₁ h₂
    change (inner ℂ (T x) y).re ≤ _
    rw [← inner_conj_symm, Complex.conj_re]
    linarith
  linarith

private def upper {n : ℕ} (ω : NoiseIndex n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if i < j then ⟨ω (i, j, 0), ω (i, j, 1)⟩ else 0

private lemma noise_split {n : ℕ} (ω : NoiseIndex n → ℝ) :
    noiseMatrix ω = upper ω + (upper ω).conjTranspose := by
  ext i j : 1
  rcases lt_trichotomy i j with h | rfl | h
  · simp [noiseMatrix, upper, h, h.asymm]
  · simp [noiseMatrix, upper]
  · simp [noiseMatrix, upper, h, h.asymm, conjTranspose_apply]
    rfl

private def coeff {n : ℕ} (x y : CV n) (p : NoiseIndex n) : ℝ :=
  if p.1 < p.2.1 then
    let h := star (x p.1) * y p.2.1
    if p.2.2 = 0 then h.re else -h.im
  else 0

private lemma upper_mgf {n : ℕ} (x y : CV n) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    HasSubgaussianMGF (fun ω => (inner ℂ x (op (upper ω) y)).re) 1 (noiseMeasure n) := by
  classical
  have he (ω : NoiseIndex n → ℝ) : (inner ℂ x (op (upper ω) y)).re =
      ∑ p, coeff x y p * ω p := by
    rw [show inner ℂ x (op (upper ω) y) = star (WithLp.ofLp x) ⬝ᵥ
      ((upper ω) *ᵥ WithLp.ofLp y) from eucl_inner _ _]
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j <;> simp [upper, coeff, h, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, Pi.star_apply]
    ring
  have hsq : ∑ p, (coeff x y p) ^ 2 ≤ 1 := calc
    (∑ p, coeff x y p ^ 2) ≤ ∑ i, ∑ j, ‖x i‖ ^ 2 * ‖y j‖ ^ 2 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro i _
      rw [Fintype.sum_prod_type]
      apply Finset.sum_le_sum
      intro j _
      by_cases h : i < j
      · simp only [coeff, h, ite_true, Fin.sum_univ_two, Fin.isValue,
          one_ne_zero, ite_false, neg_sq]
        rw [← mul_pow, ← norm_star (x i), ← norm_mul, Complex.sq_norm, Complex.normSq_apply]
        ring_nf
        exact le_rfl
      · simp [coeff, h, mul_nonneg]
    _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ ≤ 1 := by
      simpa using mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx 2)
        (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _) (by positivity)
  simp_rw [he]
  have h := noise_linear_mgf id Function.injective_id (coeff x y)
  refine ⟨h.integrable_exp_mul, fun s => (h.mgf_le s).trans ?_⟩
  apply Real.exp_le_exp.mpr
  push_cast
  rw [← Finset.sum_mul]
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsq)]

private theorem noise_op_tail (n : ℕ) : noiseMeasure n {ω | 128 * Real.sqrt n <
    ‖op (noiseMatrix ω)‖} ≤ ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  classical
  obtain ⟨N, hN, hc, hk⟩ := complex_net (n := n)
  let t := 64 * Real.sqrt n
  let E (p : CV n × CV n) := {ω | t / 2 ≤ (inner ℂ p.1 (op (upper ω) p.2)).re}
  have hsub : {ω | 128 * Real.sqrt n < ‖op (noiseMatrix ω)‖} ⊆ ⋃ p ∈ N ×ˢ N, E p := by
    intro ω hω
    have hnorm : ‖op (noiseMatrix ω)‖ ≤ 2 * ‖op (upper ω)‖ := by
      simp only [noise_split, op, map_add]
      apply (norm_add_le _ _).trans
      change ‖op (upper ω)‖ + ‖op (star (upper ω))‖ ≤ _
      simp only [op, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint.norm_map, two_mul, le_refl]
    obtain ⟨p, hp, hv⟩ := net_pair N hN hc (op (upper ω)) (show 0 ≤ t by dsimp [t]; positivity)
      (by change 128 * Real.sqrt n < _ at hω; dsimp [t]; linarith)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hv.le⟩
  have ht (p) (hp : p ∈ N ×ˢ N) : (noiseMeasure n).real (E p) ≤ Real.exp (-(t / 2) ^ 2 / 2) := by
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp
    simpa [E] using (upper_mgf p.1 p.2 (hN _ ha) (hN _ hb)).measure_ge_le
      (ε := t / 2) (by dsimp [t]; positivity)
  rw [← ENNReal.ofReal_toReal (measure_ne_top (noiseMeasure n) _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (noiseMeasure n).real (⋃ p ∈ N ×ˢ N, E p) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ p ∈ N ×ˢ N, (noiseMeasure n).real (E p) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ N ×ˢ N, Real.exp (-(t / 2) ^ 2 / 2) := Finset.sum_le_sum ht
    _ = (N.card : ℝ) ^ 2 * Real.exp (-(t / 2) ^ 2 / 2) := by simp [sq, nsmul_eq_mul]
    _ ≤ (Real.exp 8 ^ (2 * n)) ^ 2 * Real.exp (-(t / 2) ^ 2 / 2) := by
      gcongr
      exact hk.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (8 : ℝ)]) _)
    _ ≤ Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      dsimp [t]
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

/-! ## Finite iterates and a contracting neighborhood -/

private noncomputable abbrev delta {n : ℕ} (u v : Fin n → ℂ) := ‖eucl (u - v)‖

private lemma delta_dist {n : ℕ} (u v : Fin n → ℂ) : delta u v = dist (eucl u) (eucl v) :=
  (dist_eq_norm _ _).symm
private noncomputable abbrev step {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z x : Fin n → ℂ) :=
  phaseProjection (correctedInput A z x)

private noncomputable def orbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ) :
    ℕ → Fin n → ℂ
  | 0 => z
  | t + 1 => step A z (orbit A z t)

private lemma orbit_phase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) {z : Fin n → ℂ}
    (hz : IsPhaseVector z) (t : ℕ) : IsPhaseVector (orbit A z t) := by
  cases t with
  | zero => exact hz
  | succ t => exact phase_norm _

private lemma orbit_meas {n : ℕ} (z : Fin n → ℂ) (σ : ℝ) (t : ℕ) :
    Measurable (fun ω : NoiseIndex n → ℝ => orbit ((σ : ℂ) • noiseMatrix ω) z t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    let x := fun ω : NoiseIndex n → ℝ => orbit ((σ : ℂ) • noiseMatrix ω) z t
    have hx (j : Fin n) : Measurable (fun ω => x ω j) := (measurable_pi_apply j).comp ih
    have hq : Measurable (fun ω => corr z (x ω)) := Finset.measurable_fun_sum _
      (fun j _ => measurable_const.mul (hx j))
    let u := fun ω : NoiseIndex n → ℝ => correctedInput ((σ : ℂ) • noiseMatrix ω) z (x ω)
    have hu (k : Fin n) : Measurable (fun ω => u ω k) := by
      change Measurable (fun ω => z k + ∑ j, ((σ : ℂ) * noiseMatrix ω k j) *
        ((corr z (x ω))⁻¹ * x ω j))
      exact measurable_const.add (Finset.measurable_fun_sum _ fun j _ =>
        (measurable_const.mul (measurable_noise_entry k j)).mul (hq.inv.mul (hx j)))
    apply Measurable.of_eval
    intro k
    change Measurable (fun ω => if u ω k = 0 then (1 : ℂ) else u ω k / (‖u ω k‖ : ℂ))
    exact Measurable.ite (measurableSet_eq_fun (hu k) measurable_const) measurable_const
      ((hu k).div (Complex.continuous_ofReal.measurable.comp (hu k).norm))

private lemma overlap {n : ℕ} {z x : Fin n → ℂ} (hz : IsPhaseVector z)
    (hd : delta x z ≤ Real.sqrt n / 2) : (n : ℝ) / 2 ≤ ‖corr z x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (eucl z) (eucl (z - x))
  rw [eucl_inner, dotProduct_sub, phase_dot hz, phase_length hz] at h
  have he : ‖eucl (z - x)‖ = delta x z := norm_sub_rev (eucl z) (eucl x)
  rw [he] at h
  have ht := h.trans (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _))
  have ht' := norm_sub_norm_le (n : ℂ) (corr z x)
  simp only [Complex.norm_natCast] at ht'
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]

private lemma step_close {n : ℕ} (hn : 0 < (n : ℝ)) {A : Matrix (Fin n) (Fin n) ℂ}
    {z x : Fin n → ℂ} (hz : IsPhaseVector z) (hx : IsPhaseVector x)
    (hq : n / 2 ≤ ‖corr z x‖) (hop : ‖op A‖ ≤ n / 256) :
    delta (step A z x) z ≤ Real.sqrt n / 16 := by
  have hp : phaseProjection z = z := by
    funext k
    have h := phase_reconstruct z k
    simpa [hz k] using h
  have h := projection_lipschitz_at z (correctedInput A z x) zero_lt_one
    (fun k => (hz k).ge)
  have hs : eucl (correctedInput A z x - z) = (corr z x)⁻¹ • op A (eucl x) := by
    simp only [correctedInput, add_sub_cancel_left, mulVec_smul]
    rfl
  rw [hp] at h
  change ‖eucl z - eucl (step A z x)‖ ≤ _ at h
  rw [norm_sub_rev] at h
  have hs' : ‖eucl (z - correctedInput A z x)‖ = ‖(corr z x)⁻¹ • op A (eucl x)‖ :=
    (norm_sub_rev _ _).trans (congrArg norm hs)
  rw [hs', norm_smul, div_one] at h
  have he := (op A).le_opNorm (eucl x)
  rw [phase_length hx] at he
  have hb := mul_le_mul (corr_inv_bound hn hq)
    (he.trans (mul_le_mul_of_nonneg_right hop (Real.sqrt_nonneg _))) (norm_nonneg _) (by positivity)
  have hsimp : (2 / (n : ℝ)) * (n / 256 * Real.sqrt n) = Real.sqrt n / 128 := by field_simp; ring
  rw [hsimp] at hb
  change ‖eucl (step A z x) - eucl z‖ ≤ _
  linarith [Real.sqrt_nonneg (n : ℝ)]

private lemma row_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) (m : Fin n) :
    ‖(A *ᵥ x) m‖ ≤ ‖(A *ᵥ y) m‖ + ‖op A‖ * delta x y := by
  have h : ‖(A *ᵥ (x - y)) m‖ ≤ ‖op A‖ * delta x y :=
    (PiLp.norm_apply_le (eucl (A *ᵥ (x - y))) m).trans ((op A).le_opNorm (eucl (x - y)))
  rw [mulVec_sub, Pi.sub_apply] at h
  linarith [norm_sub_norm_le ((A *ᵥ x) m) ((A *ᵥ y) m)]

private lemma input_min {n : ℕ} (hn : 0 < (n : ℝ)) {A : Matrix (Fin n) (Fin n) ℂ}
    {z x : Fin n → ℂ} (hz : IsPhaseVector z) (hq : n / 2 ≤ ‖corr z x‖)
    (hr : ∀ k, ‖(A *ᵥ x) k‖ ≤ n / 4) (k : Fin n) : 1 / 2 ≤ ‖correctedInput A z x k‖ := by
  let v := (corr z x)⁻¹ * (A *ᵥ x) k
  have hv : ‖v‖ ≤ 1 / 2 := calc
    _ = ‖(corr z x)⁻¹‖ * ‖(A *ᵥ x) k‖ := norm_mul _ _
    _ ≤ (2 / n) * (n / 4) :=
      mul_le_mul (corr_inv_bound hn hq) (hr k) (norm_nonneg _) (by positivity)
    _ = _ := by field_simp; ring
  have h := norm_sub_norm_le (z k) (-v)
  rw [hz k, norm_neg, sub_neg_eq_add] at h
  change 1 / 2 ≤ ‖(z + A *ᵥ ((corr z x)⁻¹ • x)) k‖
  rw [mulVec_smul]
  change 1 / 2 ≤ ‖z k + v‖
  linarith

private theorem certificate_of_finite_tests {n : ℕ} (i₀ : Fin n) (hn : 0 < (n : ℝ))
    (hs : 16 ≤ Real.sqrt n) (A C : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ)
    (hz : IsPhaseVector z) (hdef : C = vecMulVec z (star z) + A) (hC : C.IsHermitian)
    (hdiag : ∀ m, A m m = 0) (hop : ‖op A‖ ≤ n / 256)
    (htest : ∀ m t, t ≤ n → ‖(A *ᵥ orbit (eraseRC A m) z t) m‖ ≤ n / 256) : SDPIsTight C := by
  let x := orbit A z
  let y := fun m => orbit (eraseRC A m) z
  have hpx t : IsPhaseVector (x t) := orbit_phase A hz t
  have hpy m t : IsPhaseVector (y m t) := orbit_phase _ hz t
  have close (t : ℕ) : delta (x t) z ≤ Real.sqrt n / 16 := by
    induction t with
    | zero => simpa [x, orbit, delta] using (show 0 ≤ Real.sqrt n / 16 by positivity)
    | succ t ih => exact step_close hn hz (hpx t) (overlap hz (by linarith)) hop
  have qx (t : ℕ) : n / 2 ≤ ‖corr z (x t)‖ := overlap hz (by linarith [close t])
  have row (t : ℕ) (ht : t ≤ n) (hd : ∀ m, delta (x t) (y m t) ≤ 1 / 4) (m : Fin n) :
      ‖(A *ᵥ x t) m‖ ≤ n / 32 := by
    have hb := mul_le_mul hop (hd m) (norm_nonneg _) (by positivity)
    linarith [row_shift A (x t) (y m t) m, htest m t ht]
  have del (t : ℕ) (ht : t ≤ n) : ∀ m, delta (x t) (y m t) ≤ 1 / 4 := by
    induction t with
    | zero => intro m; simp [x, y, orbit, delta]
    | succ t ih =>
      have ht' : t ≤ n := by omega
      have hd := ih ht'
      intro m
      have hdy : delta (y m t) z ≤ Real.sqrt n / 2 := by
        have htri := dist_triangle (eucl (y m t)) (eucl (x t)) (eucl z)
        rw [dist_comm (eucl (y m t)) (eucl (x t))] at htri
        simp only [← delta_dist] at htri
        linarith [hd m, close t]
      have hm := input_min hn hz (qx t) (fun k => (row t ht' hd k).trans (by linarith))
      have he := corrected_perturbation hn A (eraseRC A m) z (x t) (y m t) hz (hpy m t)
        (qx t) (overlap hz hdy) hm (by linarith)
      have ha := (erased_action A m (y m t) (hdiag m) (hpy m t m)).trans
        (add_le_add (htest m t ht') hop)
      have hb := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 8 / (n : ℝ))
      have hc : 8 / (n : ℝ) * (n / 256 + n / 256) = 1 / 16 := by field_simp; ring
      rw [hc] at hb
      change delta (x (t + 1)) (y m (t + 1)) ≤ 1 / 2 * delta (x t) (y m t) + _ at he
      linarith [hd m]
  have rows (t : ℕ) (ht : t ≤ n) := row t ht (del t ht)
  have inc (t : ℕ) (ht : t ≤ n) : delta (x (t + 1)) (x t) ≤ (1 / 2 : ℝ) ^ t * Real.sqrt n / 16 := by
    induction t with
    | zero =>
      rw [pow_zero, one_mul]
      change delta (x 1) z ≤ _
      exact close 1
    | succ t ih =>
      have ht' : t ≤ n := by omega
      have hm := input_min hn hz (qx (t + 1)) (fun k => (rows (t + 1) ht k).trans (by linarith))
      have hb : delta (x (t + 2)) (x (t + 1)) ≤ 1 / 2 * delta (x (t + 1)) (x t) :=
        corrected_contraction hn A z _ _ hz (hpx t) (qx (t + 1)) (qx t) hm (by linarith)
      rw [pow_succ]
      linarith [ih ht']
  have hsmall : delta (x (n + 1)) (x n) ≤ 1 / 2 := by
    have hpow : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self.le : n ≤ 2 ^ n)
    have hroot := Real.sq_sqrt hn.le
    have hlt : Real.sqrt n ≤ (2 : ℝ) ^ n := by nlinarith
    have had := inc n le_rfl
    rw [_root_.one_div_pow, one_div_mul_eq_div] at had
    linarith [(div_le_one (by positivity : 0 < (2 : ℝ) ^ n)).mpr hlt]
  -- After the finite tests, an invariant closed ball around the last iterate suffices.
  let a := x n
  let K : Set (CV n) := {v | IsPhaseVector v.ofLp ∧ dist v (eucl a) ≤ 1}
  have haK : eucl a ∈ K := ⟨hpx n, by simp⟩
  have hK : IsClosed K := by
    change IsClosed ({v : CV n | IsPhaseVector v.ofLp} ∩ {v : CV n | dist v (eucl a) ≤ 1})
    refine IsClosed.inter ?_ (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    change IsClosed {v : CV n | ∀ k, ‖v k‖ = 1}
    have hset : {v : CV n | ∀ k, ‖v k‖ = 1} = ⋂ k : Fin n, {v : CV n | ‖v k‖ = 1} := by
      ext v
      simp
    rw [hset]
    exact isClosed_iInter fun k => isClosed_eq (PiLp.continuous_apply 2 _ k).norm continuous_const
  have near {v : CV n} (hv : v ∈ K) : delta v.ofLp z ≤ Real.sqrt n / 4 := by
    have hc := close n
    rw [delta_dist] at hc
    have h := (dist_triangle v (eucl a) (eucl z)).trans (add_le_add hv.2 hc)
    rw [delta_dist]
    change dist v (eucl z) ≤ 1 + Real.sqrt n / 16 at h
    linarith
  have hr {v : CV n} (hv : v ∈ K) (m : Fin n) : ‖(A *ᵥ v.ofLp) m‖ ≤ n / 4 := by
    have hb := mul_le_mul hop hv.2 dist_nonneg (by positivity)
    have h := row_shift A v.ofLp a m
    rw [delta_dist] at h
    change _ ≤ ‖(A *ᵥ x n) m‖ + ‖op A‖ * dist v (eucl a) at h
    linarith [rows n le_rfl m]
  let F (v : CV n) := eucl (step A z v.ofLp)
  have con {v w : CV n} (hv : v ∈ K) (hw : w ∈ K) : dist (F v) (F w) ≤ 1 / 2 * dist v w := by
    have q {u : CV n} (hu : u ∈ K) : n / 2 ≤ ‖corr z u.ofLp‖ := overlap hz (by linarith [near hu])
    simp only [dist_eq_norm]
    exact corrected_contraction hn A z v.ofLp w.ofLp hz hw.1 (q hv) (q hw)
      (input_min hn hz (q hv) (hr hv)) (by linarith)
  have maps : Set.MapsTo F K K := by
    intro v hv
    refine ⟨phase_norm _, ?_⟩
    rw [delta_dist] at hsmall
    have h := (dist_triangle (F v) (F (eucl a)) (eucl a)).trans (add_le_add (con hv haK) hsmall)
    linarith [hv.2]
  have hc : ContractingWith (1 / 2 : NNReal) (Set.MapsTo.restrict F K K maps) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    exact con v.2 w.2
  obtain ⟨v, hv, hfix, _, _⟩ := hc.exists_fixedPoint' hK.isComplete maps haK (edist_ne_top _ _)
  have hfix' : step A z v.ofLp = v.ofLp := congrArg WithLp.ofLp (show F v = v from hfix)
  have hclose : ‖eucl (z - v.ofLp)‖ ^ 2 ≤ n / 16 := by
    have he : ‖eucl (z - v.ofLp)‖ = delta v.ofLp z := norm_sub_rev _ _
    rw [he]
    have h := pow_le_pow_left₀ (norm_nonneg _) (near hv) 2
    nlinarith [Real.sq_sqrt hn.le]
  exact tight_of_corrected_fixed i₀ A C z v.ofLp hdef hC hz hfix' hclose (by linarith) (hr hv)
    (input_min hn hz (overlap hz (by linarith [near hv])) (hr hv))

private lemma scale_bounds {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hσ' : σ ≤ 1 / 32768 * Real.sqrt (n / Real.log n)) (hl : 1 ≤ Real.log n) :
    σ * (128 * Real.sqrt n) ≤ n / 256 ∧
      σ * (4 * Real.sqrt (Real.log n) * Real.sqrt n) ≤ n / 256 := by
  let s := Real.sqrt n
  let r := Real.sqrt (Real.log n)
  have hs : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr : r ^ 2 = Real.log n := Real.sq_sqrt (by linarith)
  have hrpos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hrone : 1 ≤ r := by nlinarith
  rw [Real.sqrt_div (Nat.cast_nonneg n), ← mul_div_assoc] at hσ'
  have hb : σ * r ≤ 1 / 32768 * s := (le_div_iff₀ hrpos).mp hσ'
  have hσs : σ ≤ 1 / 32768 * s := by nlinarith [mul_nonneg hσ (sub_nonneg.mpr hrone)]
  have h₁ := mul_le_mul_of_nonneg_right hσs (Real.sqrt_nonneg (n : ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (n : ℝ))
  change σ * (128 * s) ≤ n / 256 ∧ σ * (4 * r * s) ≤ n / 256
  change σ * s ≤ _ * s at h₁
  change σ * r * s ≤ _ * s at h₂
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma dim_failure {n : ℕ} (hn : 256 ≤ n) (hl : 1 ≤ Real.log n) (z : Fin n → ℂ)
    (hz : IsPhaseVector z) (σ : ℝ) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1 / 32768 * Real.sqrt (n / Real.log n)) :
    noiseMeasure n {ω | ¬ SDPIsTight (measurementMatrix z σ ω)} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) + ENNReal.ofReal (8 / (n : ℝ) ^ 2) := by
  classical
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hs := Real.sq_sqrt hnpos.le
  obtain ⟨hsop, hsrow⟩ := scale_bounds hσ hσ' hl
  let v := fun (_ : Fin n) (j : Fin (n + 1)) (ω : NoiseIndex n → ℝ) =>
    orbit ((σ : ℂ) • noiseMatrix ω) z j.val
  let y := fun m j ω => v m j (mask (incident m)ᶜ ω)
  let B := {ω : NoiseIndex n → ℝ | ∃ m j, 4 * Real.sqrt (Real.log n) * ‖eucl (y m j ω)‖ <
    ‖noiseMatrix ω m ⬝ᵥ y m j ω‖}
  let D := {ω : NoiseIndex n → ℝ | 128 * Real.sqrt n < ‖op (noiseMatrix ω)‖}
  have hsub : {ω | ¬ SDPIsTight (measurementMatrix z σ ω)} ⊆ D ∪ B := by
    intro ω hbad
    by_contra h
    have hd : ‖op (noiseMatrix ω)‖ ≤ 128 * Real.sqrt n := le_of_not_gt fun h' => h (Or.inl h')
    let A := (σ : ℂ) • noiseMatrix ω
    have herm : (noiseMatrix ω).IsHermitian := by
      change (noiseMatrix ω).conjTranspose = _
      rw [noise_split]; simp [add_comm]
    have hC : (measurementMatrix z σ ω).IsHermitian := by
      apply (posSemidef_vecMulVec_self_star z).isHermitian.add
      change ((σ : ℂ) • noiseMatrix ω).conjTranspose = _
      simp [herm.eq]
    apply hbad
    apply certificate_of_finite_tests ⟨0, by omega⟩ hnpos (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
      A _ z hz rfl hC
    · intro m
      simp [A, noiseMatrix]
    · have he : op A = (σ : ℂ) • op (noiseMatrix ω) := by
        ext1 u
        change eucl (((σ : ℂ) • noiseMatrix ω) *ᵥ u.ofLp) =
          eucl ((σ : ℂ) • ((noiseMatrix ω) *ᵥ u.ofLp))
        rw [smul_mulVec]
      rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg hσ]
      exact (mul_le_mul_of_nonneg_left hd hσ).trans hsop
    · intro m t ht
      let j : Fin (n + 1) := ⟨t, by omega⟩
      have he : (σ : ℂ) • noiseMatrix (mask (incident m)ᶜ ω) = eraseRC A m := by
        ext k l : 1
        simp only [Matrix.smul_apply, erased_matrix, eraseRC, A]
        split <;> simp_all
      have hy : y m j ω = orbit (eraseRC A m) z t :=
        congrArg (fun M => orbit M z t) he
      have hpy : IsPhaseVector (y m j ω) := hy ▸ orbit_phase _ hz t
      have hr : ‖noiseMatrix ω m ⬝ᵥ y m j ω‖ ≤ 4 * Real.sqrt (Real.log n) * ‖eucl (y m j ω)‖ :=
        le_of_not_gt fun hb => h (Or.inr ⟨m, j, hb⟩)
      rw [phase_length hpy] at hr
      rw [← hy, show A *ᵥ y m j ω = (σ : ℂ) • (noiseMatrix ω *ᵥ y m j ω) from smul_mulVec ..,
        Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ]
      exact (mul_le_mul_of_nonneg_left hr hσ).trans hsrow
  have hB : noiseMeasure n B ≤ (n : ENNReal) * (n + 1 : ℕ) * ENNReal.ofReal (4 / (n : ℝ) ^ 4) :=
    finite_erased_row_tail_log (by omega) n v (fun _ j => orbit_meas z σ j.val)
  apply (measure_mono hsub).trans ((measure_union_le D B).trans (add_le_add (noise_op_tail n) ?_))
  apply hB.trans
  have hr : (n : ℝ) * (n + 1) * (4 / (n : ℝ) ^ 4) ≤ 8 / (n : ℝ) ^ 2 := by
    field_simp
    nlinarith [mul_nonneg hnpos.le (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have he := ENNReal.ofReal_le_ofReal hr
  simpa only [ENNReal.ofReal_mul (by positivity : 0 ≤ (n : ℝ) * (n + 1)),
    ENNReal.ofReal_mul hnpos.le, ENNReal.ofReal_natCast, ENNReal.ofReal_add hnpos.le zero_le_one,
    ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one] using he

/--
Resolved true: Zhong and Boumal (Theorem 5) prove that for `σ ≤ c₀ √(n / log n)`, with probability
`1 - O(n^{-2})`, the semidefinite relaxation has the unique solution `x̂ x̂*`, `x̂` being the global
optimum of (P), unique up to phase; they present this as closing the gap between the earlier
`O(n^{1/4})` analyses and the `Õ(n^{1/2})` regime seen in experiments. Source: A. S. Bandeira, Ten
Lectures and Forty-Two Open Problems in the Mathematics of Data Science (2015-2016), Section 10.2,
Open Problem 10.2, https://afonsobandeira.wordpress.com/2015/12/09/42l10psynchronization/;
resolution: Y. Zhong and N. Boumal, Near-optimal bounds for phase synchronization, SIAM J. Optim. 28
(2018), 989-1016; arXiv:1703.06605, Theorem 5 (Theorem 1 of the introduction): there is an absolute
c₀ > 0 such that if σ ≤ c₀ √(n / log n), then with probability 1 - O(n^{-2}) the semidefinite
program (SDP) max trace(CX) subject to diag(X) = 1, X ⪰ 0 admits a unique solution x̂x̂*, where x̂
is the unique global optimum of (P) up to phase; abstract: 'we bridge the gap, by proving SDP is
tight for σ = O(√(n/log n))', https://doi.org/10.1137/17M1122025.
-/
public theorem angularSynchronizationSDPTight_holds : angularSynchronizationSDPTight := by
  refine ⟨1 / 32768, by norm_num, ?_⟩
  intro σ z hσ hz
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hnat
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hnat
  have hp : Tendsto (fun n : ℕ => 8 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hi.pow 2).const_mul (8 : ℝ)
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp he
  have hlim' := (ENNReal.continuous_ofReal.tendsto 0).comp hp
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-(n : ℝ))) +
      ENNReal.ofReal (8 / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, add_zero] using hlim.add hlim'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop 256, (Real.tendsto_log_atTop.comp hnat).eventually_ge_atTop 1]
    with n hn hl
  exact dim_failure hn hl (z n) (hz n) (σ n) (hσ n).1 (hσ n).2

end MathlibExt.Probability.AngularSynchronizationSDPTightnessAMR27Problem1002Wanted
