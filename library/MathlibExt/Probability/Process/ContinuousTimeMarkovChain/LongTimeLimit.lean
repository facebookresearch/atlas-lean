/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Logic.Relation
import MathlibExt.Analysis.ODE.LinearFlow
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.ScalarLinearPositivity
import MathlibExt.Analysis.ODE.WeightedColumnDecay
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ForwardFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Projection

/-!
# Long-time limits of the forward equation of a finite rate matrix

Let `Q` be a rate matrix on a finite state space, irreducible or not. Every solution of the
forward equation `p' = p Q` on `[0, ∞)` converges, and the limit is the projection of `p(0)` onto
the row vectors `v` with `v Q = 0` along the row vectors `v Q`. If every entry of `p(0)` is
positive, the limit is positive exactly at the states of the closed classes. Throughout, the
equation holds for every `t ≥ 0`, with the derivative taken within `[0, ∞)`, so from the right at
time `0`.

## Main results

* `IsRateMatrix.sum_abs_le_of_hasDerivWithinAt`: the forward equation contracts the `ℓ¹` norm.
* `IsRateMatrix.pos_of_hasDerivWithinAt`: positive entries of a nonnegative solution stay positive.
* `IsRateMatrix.exists_limit_projection`: convergence to the projection of the initial value.
* `IsRateMatrix.pos_iff_of_tendsto`: the support of the limit from a positive initial value.

## Implementation notes

The kernel and the range of `v ↦ v Q` meet only in `0`, since `w + t v` with `v = w Q` and
`v Q = 0` solves the forward equation and must stay bounded. The projection `T` onto the kernel
along the range commutes with the flow, and `Qᵀ - T` is Hurwitz: by Gershgorin's theorem `Q` has no
eigenvalue with nonnegative real part other than `0`.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997.

The convergence is classical, for reducible chains as well. It is formalized here with the proof
sketched above, which makes no claim of independence or priority.
-/

public section

open Finset Matrix Set Filter
open scoped Topology

namespace ProbabilityTheory.IsRateMatrix

variable {ι : Type*} [Fintype ι] {Q : Matrix ι ι ℝ}

/-! ### The forward flow -/

-- The operator `v ↦ v Q` as a continuous linear map.
private noncomputable def opL (Q : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.vecMulLinear Q)

private theorem opL_apply (v : ι → ℝ) : opL Q v = v ᵥ* Q := rfl

open MathlibExt.Analysis.ODE.LinearFlow in
private theorem eq_linearFlow {p : ℝ → ι → ℝ}
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    p t = linearFlow (opL Q) t (p 0) :=
  MathlibExt.Analysis.ODE.eqOn_Ici_of_isIntegralCurveOn (F := opL Q)
    (opL Q).lipschitzWith.locallyLipschitz hp
    (fun s _ => (hasDerivAt_linearFlow _ _ s).hasDerivWithinAt) (linearFlow_zero _ _).symm ht

open MathlibExt.Analysis.ODE.LinearFlow in
/-- **The forward equation contracts the `ℓ¹` norm.** Let `Q` be a rate matrix on a finite state
space and let `p`, with entries of any sign, solve `p' = p Q` on `[0, ∞)`. Then
`∑ i, |p(t) i| ≤ ∑ i, |p(0) i|` for every `t ≥ 0`. This is
`MathlibExt.Analysis.ODE.weighted_l1_le_exp_of_column_sum` with weights `1` and rate `0`, for a
derivative that is one-sided at time `0`. -/
theorem sum_abs_le_of_hasDerivWithinAt (hQ : IsRateMatrix Q) {p : ℝ → ι → ℝ}
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ∑ i, |p t i| ≤ ∑ i, |p 0 i| := by
  have h := MathlibExt.Analysis.ODE.weighted_l1_le_exp_of_column_sum (a := 0) (b := t) (k := 0) ht
    (w := fun _ : ι => 1) (fun _ => one_pos) (A := fun _ i j => Q j i)
    (z := fun t => linearFlow (opL Q) t (p 0))
    (fun s _ i => by
      have h1 := hasDerivAt_pi.1 (hasDerivAt_linearFlow (opL Q) (p 0) s) i
      convert h1 using 1
      simp only [opL_apply, vecMul, dotProduct]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
    (fun _ _ i j hij => hQ.nonneg_of_ne hij.symm)
    (fun _ _ j => by simp [hQ.sum_row j])
  simpa [linearFlow_zero, ← eq_linearFlow hp ht] using h

private theorem nonneg_of_hasDerivWithinAt (hQ : IsRateMatrix Q) {p : ℝ → ι → ℝ}
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : ∀ i, 0 ≤ p 0 i) {t : ℝ}
    (ht : 0 ≤ t) (i : ι) : 0 ≤ p t i := by
  have hflow : IsForwardFlow (fun _ => Q) 0 t p :=
    ⟨fun s hs => (hp s hs.1).continuousWithinAt.mono Icc_subset_Ici_self,
      fun s hs => (hp s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)⟩
  refine hflow.nonneg (M := ∑ i, ∑ j, |Q i j|) (fun _ _ i j hij => hQ.nonneg_of_ne hij)
    (fun _ _ i j => ?_) h0 t ⟨ht, le_rfl⟩ i
  exact (Finset.single_le_sum (f := fun j => |Q i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |Q i j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- **Positive initial values stay positive.** Let `Q` be a rate matrix on a finite state space and
let `p` solve `p' = p Q` on `[0, ∞)` with every `p(0) k ≥ 0`. If `p(0) i > 0`, then `p(t) i > 0` for
every `t ≥ 0`. -/
theorem pos_of_hasDerivWithinAt (hQ : IsRateMatrix Q) {p : ℝ → ι → ℝ}
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : ∀ i, 0 ≤ p 0 i) {i : ι}
    (hi : 0 < p 0 i) {t : ℝ} (ht : 0 ≤ t) : 0 < p t i := by
  classical
  refine MathlibExt.Analysis.ODE.ScalarLinearPositivity.pos_of_neg_mul_le_hasDerivWithinAt
    (u := fun s => p s i) (k := -Q i i) (fun s hs => hasDerivWithinAt_pi.1 (hp s hs) i)
    (fun s hs => ?_) hi ht
  simp only [vecMul, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have : 0 ≤ ∑ k ∈ Finset.univ.erase i, p s k * Q k i := Finset.sum_nonneg fun k hk =>
    mul_nonneg (hQ.nonneg_of_hasDerivWithinAt hp h0 hs k)
      (hQ.nonneg_of_ne (Finset.ne_of_mem_erase hk))
  linarith

/-! ### Convergence -/

-- The kernel and the range of `v ↦ v Q` meet only in `0`.
private theorem disjoint_ker_range (hQ : IsRateMatrix Q) :
    Disjoint (LinearMap.ker (Matrix.vecMulLinear Q)) (LinearMap.range (Matrix.vecMulLinear Q)) := by
  rw [Submodule.disjoint_def]
  rintro y hy ⟨w, hw⟩
  have hy' : y ᵥ* Q = 0 := hy
  have hw' : w ᵥ* Q = y := hw
  have hsol : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t : ℝ => w + t • y)
      ((w + t • y) ᵥ* Q) (Ici 0) t := fun t _ => by
    rw [Matrix.add_vecMul, Matrix.smul_vecMul, hy', smul_zero, add_zero, hw']
    simpa using (((hasDerivAt_id t).smul_const y).const_add w).hasDerivWithinAt
  set B := ∑ i, |w i| with hB
  have hbound : ∀ t : ℝ, 0 ≤ t → ∀ i, t * |y i| ≤ 2 * B := fun t ht i => by
    have h1 := hQ.sum_abs_le_of_hasDerivWithinAt hsol ht
    simp only [zero_smul, Pi.zero_apply, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : |w i + t * y i| ≤ B := (Finset.single_le_sum
      (f := fun i => |w i + t * y i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans h1
    have h3 : |w i| ≤ B := Finset.single_le_sum (f := fun i => |w i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h4 : |t * y i| ≤ |w i + t * y i| + |w i| := by
      have := abs_sub (w i + t * y i) (w i)
      simpa using this
    rw [abs_mul, abs_of_nonneg ht] at h4
    linarith
  funext i
  by_contra hne
  have hpos : 0 < |y i| := abs_pos.2 hne
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := hbound ((2 * B + 1) / |y i|) (by positivity) i
  rw [div_mul_cancel₀ _ hpos.ne'] at h
  linarith

private theorem isCompl_ker_range (hQ : IsRateMatrix Q) :
    IsCompl (LinearMap.ker (Matrix.vecMulLinear Q)) (LinearMap.range (Matrix.vecMulLinear Q)) := by
  refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 hQ.disjoint_ker_range
  rw [← LinearMap.finrank_range_add_finrank_ker (Matrix.vecMulLinear Q), add_comm]

-- A rate matrix has no complex eigenvalue with nonnegative real part other than `0`.
private theorem eq_zero_of_mem_spectrum [DecidableEq ι] (hQ : IsRateMatrix Q) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (Q.map (algebraMap ℝ ℂ))) (hre : 0 ≤ μ.re) : μ = 0 := by
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [Metric.mem_closedBall, dist_eq_norm] at hi
  have hsum : ∑ j ∈ Finset.univ.erase i, ‖(Q.map (algebraMap ℝ ℂ)) i j‖ = -Q i i := by
    rw [hQ.diag_eq i, neg_neg]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [Complex.norm_real, abs_of_nonneg (hQ.nonneg_of_ne (Finset.ne_of_mem_erase hj).symm)]
  rw [hsum] at hi
  have hd := hQ.diag_nonpos i
  have hsq : ‖μ - (Q.map (algebraMap ℝ ℂ)) i i‖ ^ 2 ≤ (-Q i i) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Matrix.map_apply, Complex.coe_algebraMap, Complex.sub_re, Complex.ofReal_re,
    Complex.sub_im, Complex.ofReal_im, sub_zero] at hsq
  have h1 : μ.re * μ.re + μ.im * μ.im ≤ 0 := by nlinarith [mul_nonneg hre (neg_nonneg.2 hd)]
  refine Complex.ext ?_ ?_
  · simpa using mul_self_eq_zero.1 (le_antisymm (by nlinarith [mul_self_nonneg μ.im])
      (mul_self_nonneg μ.re))
  · simpa using mul_self_eq_zero.1 (le_antisymm (by nlinarith [mul_self_nonneg μ.re])
      (mul_self_nonneg μ.im))

-- Real and imaginary parts of a real matrix applied to a complex vector.
private theorem map_mulVec_eq (A : Matrix ι ι ℝ) (z : ι → ℂ) (i : ι) :
    (A.map (algebraMap ℝ ℂ) *ᵥ z) i =
      ((A *ᵥ fun j => (z j).re) i : ℂ) + ((A *ᵥ fun j => (z j).im) i : ℂ) * Complex.I := by
  refine Complex.ext ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

/-- **The forward equation converges.** Let `Q` be a rate matrix on a finite state space,
irreducible or not. There is a linear map `T` with values in the row vectors `v` with `v Q = 0`,
fixing them and vanishing on every `v Q` (the projection onto the former along the latter), such
that every solution of `p' = p Q` on `[0, ∞)` tends to `T (p 0)` as `t → ∞`. -/
theorem exists_limit_projection (hQ : IsRateMatrix Q) :
    ∃ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ v, T v ᵥ* Q = 0) ∧ (∀ v, v ᵥ* Q = 0 → T v = v) ∧
      (∀ v, T (v ᵥ* Q) = 0) ∧
      ∀ p : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) →
        Tendsto p atTop (𝓝 (T (p 0))) := by
  classical
  set f := Matrix.vecMulLinear Q with hf
  set T := (LinearMap.ker f).projection (LinearMap.range f) hQ.isCompl_ker_range with hT
  have hfix : ∀ v, v ᵥ* Q = 0 → T v = v := fun v hv =>
    Submodule.projection_apply_of_mem_left _ (show v ∈ LinearMap.ker f from hv)
  have hker : ∀ v, T v ᵥ* Q = 0 := fun v => by
    have : T v ∈ LinearMap.ker f := Submodule.projection_apply_mem _ v
    exact this
  have hrange : ∀ v, T (v ᵥ* Q) = 0 := fun v =>
    Submodule.projection_apply_of_mem_right _ (show v ᵥ* Q ∈ LinearMap.range f from ⟨v, rfl⟩)
  refine ⟨T, hker, hfix, hrange, fun p hp => ?_⟩
  -- the matrix of `v ↦ v Q - T v`
  set PM := LinearMap.toMatrix' T with hPM
  have hPMv : ∀ v, PM *ᵥ v = T v := fun v => by
    rw [hPM, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hPQ : PM * Qᵀ = 0 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hPMv, Matrix.mulVec_transpose, hrange]
    simp
  have hPP : PM * PM = PM := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hPMv, hPMv,
      hfix _ (hker v)]
  have hH : (Qᵀ - PM).IsHurwitz := by
    intro μ hμ
    by_contra hre
    push Not at hre
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
    have hz0 := hz.2
    have hzeq : (Qᵀ - PM).map (algebraMap ℝ ℂ) *ᵥ z = μ • z := by
      simpa [Matrix.toLin'_apply] using hz.apply_eq_smul
    rw [Matrix.map_sub _ (fun a b => by simp), Matrix.sub_mulVec] at hzeq
    -- the projection kills the eigenvector
    have hPz : PM.map (algebraMap ℝ ℂ) *ᵥ z = 0 := by
      have h1 := congrArg (fun w => PM.map (algebraMap ℝ ℂ) *ᵥ w) hzeq
      simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_smul] at h1
      rw [← Matrix.map_mul, ← Matrix.map_mul, hPQ, hPP] at h1
      have h2 : (μ + 1) • (PM.map (algebraMap ℝ ℂ) *ᵥ z) = 0 := by
        rw [add_smul, one_smul, ← h1]
        simp
      refine (smul_eq_zero.1 h2).resolve_left fun h3 => ?_
      have := congrArg Complex.re h3
      simp at this
      linarith
    rw [hPz, sub_zero] at hzeq
    -- so it is an eigenvector of `Qᵀ`, for the eigenvalue `0`
    have hμQ : μ ∈ spectrum ℂ (Q.map (algebraMap ℝ ℂ)) := by
      rw [← Matrix.spectrum_transpose, ← Matrix.transpose_map, ← Matrix.spectrum_toLin',
        ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa [Matrix.toLin'_apply] using hzeq), hz0⟩
    have hμ0 := hQ.eq_zero_of_mem_spectrum hμQ hre
    rw [hμ0, zero_smul] at hzeq
    have hre0 : (fun j => (z j).re) ᵥ* Q = 0 := by
      funext i
      have := congrArg Complex.re (congrFun hzeq i)
      rw [map_mulVec_eq] at this
      simpa [Matrix.mulVec_transpose] using this
    have him0 : (fun j => (z j).im) ᵥ* Q = 0 := by
      funext i
      have := congrArg Complex.im (congrFun hzeq i)
      rw [map_mulVec_eq] at this
      simpa [Matrix.mulVec_transpose] using this
    refine hz0 (funext fun i => ?_)
    have h1 := congrFun hPz i
    rw [map_mulVec_eq, hPMv, hPMv, hfix _ hre0, hfix _ him0] at h1
    simpa [Complex.re_add_im] using h1
  -- the difference to the limit solves the Hurwitz system
  open MathlibExt.Analysis.ODE.LinearFlow in
  set x : ℝ → ι → ℝ := fun t => linearFlow (opL Q) t (p 0) with hx
  have hx' : ∀ t, HasDerivAt x (x t ᵥ* Q) t := fun t =>
    MathlibExt.Analysis.ODE.LinearFlow.hasDerivAt_linearFlow (opL Q) (p 0) t
  have hTx : ∀ t, T (x t) = T (p 0) := fun t => by
    funext i
    exact MathlibExt.Analysis.ODE.LinearFlow.apply_linearFlow_eq (L := opL Q)
      (φ := (ContinuousLinearMap.proj i).comp (LinearMap.toContinuousLinearMap T))
      (fun g => by simp [opL_apply, hrange]) (p 0) t
  obtain ⟨K, α, hK, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.linear_globalSolution_decay hH
  have hy : ∀ t, 0 ≤ t → HasDerivAt (fun t => x t - T (p 0))
      ((Qᵀ - PM) *ᵥ (x t - T (p 0))) t := fun t _ => by
    convert (hx' t).sub_const (T (p 0)) using 1
    rw [Matrix.sub_mulVec, hPMv, map_sub, hTx, hfix _ (hker _), sub_self, sub_zero,
      Matrix.mulVec_transpose, Matrix.sub_vecMul, hker, sub_zero]
  have hlim : Tendsto (fun t => x t - T (p 0)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t => K * Real.exp (-(α * t)) * ‖x 0 - T (p 0)‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact hdecay _ hy t ht
    · have h1 : Tendsto (fun t : ℝ => Real.exp (-(α * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hα)
      simpa using (h1.const_mul K).mul_const ‖x 0 - T (p 0)‖
  have hlim' : Tendsto x atTop (𝓝 (T (p 0))) := by simpa using hlim.add_const (T (p 0))
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (eq_linearFlow hp ht).symm

/-! ### The support of the limit -/

-- The support of a nonnegative stationary vector is closed.
private theorem pos_of_reachable (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hs : π ᵥ* Q = 0) {i j : ι}
    (hij : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j) (hi : 0 < π i) :
    0 < π j := by
  classical
  induction hij with
  | refl => exact hi
  | @tail k l _ hkl ih =>
    refine (hπ l).lt_of_ne fun h0 => ?_
    have h1 := congrFun hs l
    simp only [vecMul, dotProduct, Pi.zero_apply] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← h0, zero_mul, zero_add] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg (hπ a)
      (hQ.nonneg_of_ne (Finset.ne_of_mem_erase ha))).1 h1 k
      (Finset.mem_erase.2 ⟨hkl.1, Finset.mem_univ k⟩)
    exact (mul_pos ih hkl.2).ne' h2

-- The rates out of the set of states reachable from `i` vanish, so its rows sum to zero there.
private theorem sum_reachable_eq_zero (hQ : IsRateMatrix Q) {i l : ι} [DecidablePred
    fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k]
    (hl : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i l) :
    ∑ k ∈ Finset.univ.filter
      (fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k), Q l k = 0 := by
  refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_).trans (hQ.sum_row l)
  have hk' : ¬ Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k := fun h =>
    hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)
  have hne : l ≠ k := fun h => hk' (h ▸ hl)
  by_contra h0
  exact hk' (hl.tail ⟨hne, lt_of_le_of_ne (hQ.nonneg_of_ne hne) (Ne.symm h0)⟩)

private theorem sum_reachable_nonneg (hQ : IsRateMatrix Q) {i : ι} [DecidablePred
    fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k] (l : ι) :
    0 ≤ ∑ k ∈ Finset.univ.filter
      (fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k), Q l k := by
  by_cases hl : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i l
  · exact (hQ.sum_reachable_eq_zero hl).ge
  · refine Finset.sum_nonneg fun k hk => hQ.nonneg_of_ne fun h => hl ?_
    rw [h]
    exact (Finset.mem_filter.1 hk).2

private theorem sum_filter_vecMul (v : ι → ℝ) (s : Finset ι) :
    ∑ k ∈ s, (v ᵥ* Q) k = ∑ l, v l * ∑ k ∈ s, Q l k := by
  simp only [vecMul, dotProduct, Finset.mul_sum]
  exact Finset.sum_comm

-- A nonnegative stationary vector is supported on the closed classes.
private theorem reachable_symm_of_pos (hQ : IsRateMatrix Q) {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i)
    (hs : π ᵥ* Q = 0) {i j : ι} (hi : 0 < π i)
    (hij : Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) j i := by
  classical
  by_contra hji
  -- no mass flows into the set of states reachable from `j`
  have hzero : ∀ l, π l * ∑ k ∈ Finset.univ.filter
      (fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) j k), Q l k = 0 := by
    have h1 := sum_filter_vecMul (Q := Q) π (Finset.univ.filter
      (fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) j k))
    simp only [hs, Pi.zero_apply, Finset.sum_const_zero] at h1
    exact fun l => (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (hπ l) (hQ.sum_reachable_nonneg l)).1 h1.symm l (Finset.mem_univ l)
  -- the path from `i` to `j` enters that set through an edge `l → k`
  have key : ∀ k, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k →
      ¬ Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) j k := by
    intro k hk
    induction hk with
    | refl => exact hji
    | @tail l k hl hlk ih =>
      intro hjk
      have hπl := hQ.pos_of_reachable hπ hs hl hi
      have h2 := (mul_eq_zero.1 (hzero l)).resolve_left hπl.ne'
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k' hk' => hQ.nonneg_of_ne fun h => ih (by
        rw [h]; exact (Finset.mem_filter.1 hk').2)).1 h2 k
          (Finset.mem_filter.2 ⟨Finset.mem_univ k, hjk⟩)
      exact hlk.2.ne' h3
  exact key j hij .refl

/-- **The limit is positive exactly on the closed classes.** Let `Q` be a rate matrix on a finite
state space and let `p` solve `p' = p Q` on `[0, ∞)` with every `p(0) k > 0` and `p(t) → π` as
`t → ∞`. Then `π i > 0` if and only if every state that is reachable from `i` along positive rates
also reaches `i`. -/
theorem pos_iff_of_tendsto (hQ : IsRateMatrix Q) {p : ℝ → ι → ℝ} {π : ι → ℝ}
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (p t ᵥ* Q) (Ici 0) t) (h0 : ∀ k, 0 < p 0 k)
    (hlim : Tendsto p atTop (𝓝 π)) {i : ι} :
    0 < π i ↔ ∀ j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j →
      Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) j i := by
  classical
  have hs : π ᵥ* Q = 0 := by
    obtain ⟨T, hT, -, -, hT'⟩ := hQ.exists_limit_projection
    rw [tendsto_nhds_unique hlim (hT' p hp)]
    exact hT _
  have hnn : ∀ t, 0 ≤ t → ∀ k, 0 ≤ p t k := fun t ht k =>
    hQ.nonneg_of_hasDerivWithinAt hp (fun k => (h0 k).le) ht k
  have hπ : ∀ k, 0 ≤ π k := fun k => ge_of_tendsto ((tendsto_pi_nhds.1 hlim) k)
    ((eventually_ge_atTop 0).mono fun t ht => hnn t ht k)
  refine ⟨fun hi j hij => hQ.reachable_symm_of_pos hπ hs hi hij, fun hi => ?_⟩
  set s := Finset.univ.filter
    (fun k => Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i k) with hsdef
  -- the mass of the set of states reachable from `i` does not decrease
  have hmono : MonotoneOn (fun t => ∑ k ∈ s, p t k) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => ∑ k ∈ s, (p t ᵥ* Q) k)
      (convex_Ici 0) ?_ ?_ ?_
    · exact continuousOn_finsetSum _ fun k _ t ht =>
        (hasDerivWithinAt_pi.1 (hp t ht) k).continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht ⊢
      exact HasDerivWithinAt.fun_sum fun k _ =>
        (hasDerivWithinAt_pi.1 (hp t (le_of_lt ht)) k).mono Ioi_subset_Ici_self
    · intro t ht
      rw [interior_Ici] at ht
      rw [sum_filter_vecMul]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hnn t (le_of_lt ht) l)
        (hQ.sum_reachable_nonneg l)
  have hsum : ∑ k ∈ s, p 0 k ≤ ∑ k ∈ s, π k := by
    refine ge_of_tendsto (tendsto_finsetSum s fun k _ => (tendsto_pi_nhds.1 hlim) k) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact hmono (mem_Ici.2 le_rfl) ht ht
  have hpos : 0 < ∑ k ∈ s, π k := lt_of_lt_of_le (Finset.sum_pos (fun k _ => h0 k)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, .refl⟩⟩) hsum
  obtain ⟨k, hk, hk0⟩ := Finset.exists_lt_of_sum_lt (s := s) (f := fun _ => (0 : ℝ)) (g := π)
    (by simpa using hpos)
  exact hQ.pos_of_reachable hπ hs (hi k (Finset.mem_filter.1 hk).2) hk0

end ProbabilityTheory.IsRateMatrix
