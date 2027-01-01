/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.HadamardProduct.NormalizedJets
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Positive real part and finite circle averages

Sample a holomorphic function on the unit disk at equally spaced points of a circle
of radius `0 < r < 1` about zero. Orthogonality recovers the coefficient of order `k`
times `r^k` in the limit as the grid is refined. For functions with nonnegative real
part on the disk and value one at zero, the real part supplies nonnegative weights.
-/

noncomputable section

namespace MathlibExt.Analysis.Complex.HadamardProduct

local notation "𝔻" => Metric.ball (0 : ℂ) 1
local notation "J" => Complex.wimanTaylorCoefficient
local notation "cj" => starRingEnd ℂ

/-- For `N > 0`, one can choose `N` points on the unit circle so the sum of `z^k z^(-l)`
over these points equals `N` for `k = l` and zero otherwise, for `0 ≤ k,l < N`. -/
public theorem exists_circle_grid (N : ℕ) (hN : 0 < N) :
    ∃ u : ℕ → ℂ, (∀ j, ‖u j‖ = 1) ∧ ∀ k l : ℕ, k < N → l < N →
      ∑ j ∈ Finset.range N, u j ^ k * (u j)⁻¹ ^ l = if k = l then (N : ℂ) else 0 := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN.ne'
  have hn := hz.ne_zero hN.ne'
  refine ⟨fun j => ζ ^ j, fun j => ?_, fun k l hk hl => ?_⟩
  · rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one hN.ne', one_pow]
  by_cases h : k = l
  · subst l
    simp [inv_pow, pow_ne_zero _ hn]
  rw [ite_eq_right h]
  have he : ζ ^ k / ζ ^ l ≠ 1 := fun he => h
    (hz.pow_inj hk hl ((div_eq_one_iff_eq (pow_ne_zero _ hn)).mp he))
  have hs : ∑ j ∈ Finset.range N, (ζ ^ k / ζ ^ l) ^ j = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr he)
    rw [geom_sum_mul, div_pow, pow_right_comm ζ k, pow_right_comm ζ l, hz.pow_eq_one]
    simp
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hs
  rw [div_pow, div_eq_mul_inv, inv_pow, pow_right_comm ζ k, pow_right_comm ζ l]

variable {p : ℂ → ℂ} {r : ℝ}

private def grid (n : ℕ) := (exists_circle_grid (n + 1) (Nat.succ_pos _)).choose

private lemma grid_norm (n j : ℕ) : ‖grid n j‖ = 1 :=
  (exists_circle_grid (n + 1) (Nat.succ_pos _)).choose_spec.1 j

private def mean (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  (∑ j ∈ Finset.range (n + 1), f (grid n j)) / ((n + 1 : ℕ) : ℂ)

private lemma mean_bound {f : ℂ → ℂ} (n : ℕ) (C : ℝ)
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ C) : ‖mean n f‖ ≤ C := by
  rw [mean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun j _ => hf _ (grid_norm n j))).trans ?_)
  simp [mul_comm]

private lemma tendsto_power_mean (hp : DifferentiableOn ℂ p 𝔻) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (k l : ℕ) :
    Filter.Tendsto (fun n => mean n (fun z => p (r * z⁻¹) * (z ^ k * z⁻¹ ^ l)))
      Filter.atTop (nhds (∑' i : ℕ, if k = i + l then J p i * r ^ i else 0)) := by
  let a := fun i : ℕ => J p i * (r : ℂ) ^ i
  let b := fun n i : ℕ => mean n (fun z => a i * (z ^ k * z⁻¹ ^ (i + l)))
  have hr' : (r : ℂ) ∈ 𝔻 := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1] using hr.2
  have ha : Summable (fun i => ‖a i‖) := by
    refine (Complex.hasSum_taylorSeries_on_ball hp hr').summable.norm.congr fun i => ?_
    simp only [a, smul_eq_mul, sub_zero, Complex.wimanTaylorCoefficient]
    congr 1
    ring
  have hb (i : ℕ) : Filter.Tendsto (fun n => b n i) Filter.atTop
      (nhds (if k = i + l then a i else 0)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Filter.eventually_ge_atTop (k + i + l)] with n hn
    have hs := (exists_circle_grid (n + 1) (Nat.succ_pos _)).choose_spec.2 k (i + l)
      (by omega) (by omega)
    unfold b mean grid
    rw [← Finset.mul_sum, hs]
    split
    · exact (mul_div_cancel_right₀ _ (by exact_mod_cast Nat.succ_ne_zero n :
        ((n + 1 : ℕ) : ℂ) ≠ 0)).symm
    · simp
  have hlim := tendsto_tsum_of_dominated_convergence (f := b) ha hb
    (Filter.Eventually.of_forall fun n i => mean_bound n _ fun z hz => by simp [hz])
  refine hlim.congr' (Filter.Eventually.of_forall fun n => ?_)
  have hsum (j : ℕ) : HasSum
      (fun i => a i * (grid n j ^ k * (grid n j)⁻¹ ^ (i + l)))
      (p (r * (grid n j)⁻¹) * (grid n j ^ k * (grid n j)⁻¹ ^ l)) := by
    have hj : (r : ℂ) * (grid n j)⁻¹ ∈ 𝔻 := by
      simpa [Metric.mem_ball, norm_mul, grid_norm, abs_of_pos hr.1] using hr.2
    refine ((Complex.hasSum_taylorSeries_on_ball hp hj).mul_right _).congr_fun fun i => ?_
    simp only [a, Complex.wimanTaylorCoefficient, smul_eq_mul, sub_zero, mul_pow, pow_add]
    ring
  exact ((hasSum_sum (s := Finset.range (n + 1)) (fun j _ => hsum j)).div_const
    ((n + 1 : ℕ) : ℂ)).tsum_eq

/-- The sequence starting with one and continuing with `2 ξ^k` for `k ≥ 1`. -/
@[expose] public def kernelCoeffs (ξ : ℂ) (k : ℕ) : ℂ := if k = 0 then 1 else 2 * ξ ^ k

private def sample (p : ℂ → ℂ) (r : ℝ) (n k : ℕ) : ℂ :=
  mean n (fun z => (p (r * z⁻¹)).re * kernelCoeffs z k)

private lemma sample_identity (p : ℂ → ℂ) (r : ℝ) (n k : ℕ) :
    sample p r n k =
      (mean n (fun z => p (r * z⁻¹) * (z ^ k * z⁻¹ ^ 0)) +
        cj (mean n (fun z => p (r * z⁻¹) * (z ^ 0 * z⁻¹ ^ k)))) /
      (if k = 0 then 2 else 1) := by
  simp only [sample, mean, map_div₀, map_sum, map_natCast, ← add_div, ← Finset.sum_add_distrib]
  rw [div_right_comm]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc : cj (grid n j)⁻¹ = grid n j := by
    rw [Complex.inv_eq_conj (grid_norm n j), starRingEnd_self_apply]
  simp only [pow_zero, one_mul, mul_one, map_mul, map_pow, hc]
  rw [← add_mul, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat, kernelCoeffs]
  split
  · subst k; rw [pow_zero]; ring
  · ring

private lemma sample_limit (hp : DifferentiableOn ℂ p 𝔻) (hp₀ : p 0 = 1)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (sample p r) Filter.atTop (nhds (fun k => J p k * r ^ k)) := by
  apply tendsto_pi_nhds.mpr
  intro k
  have h1 := tendsto_power_mean hp hr k 0
  simp only [add_zero] at h1
  have h2 := (Complex.continuous_conj.tendsto _).comp (tendsto_power_mean hp hr 0 k)
  have h := (h1.add h2).div_const (if k = 0 then 2 else 1)
  simp only [Function.comp_def, ← sample_identity] at h
  by_cases hk : k = 0
  · subst k
    simpa [tsum_ite_eq, coeff_zero, hp₀] using h
  · have he (i : ℕ) : (0 : ℕ) ≠ i + k := by omega
    simpa [he, hk] using h

/-- Every closed subset of complex sequences containing zero and the sequences
`kernelCoeffs ξ` for all `‖ξ‖ = 1`, and stable under addition and nonnegative real
scaling, contains the Taylor coefficients of each holomorphic function on the open unit
disk with value one at zero and nonnegative real part on the disk. -/
public theorem coeff_mem_of_nonneg_re (hp : DifferentiableOn ℂ p 𝔻) (hp₀ : p 0 = 1)
    (hpos : ∀ z ∈ 𝔻, 0 ≤ (p z).re) {S : Set (ℕ → ℂ)} (hs : IsClosed S) (hz : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hm : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ S, c • x ∈ S)
    (hu : ∀ ξ : ℂ, ‖ξ‖ = 1 → kernelCoeffs ξ ∈ S) : J p ∈ S := by
  have hr (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (fun k => J p k * (t : ℂ) ^ k) ∈ S := by
    apply hs.mem_of_tendsto (sample_limit hp hp₀ ht)
    refine Filter.Eventually.of_forall fun n => ?_
    let c := fun j => (p (t * (grid n j)⁻¹)).re / ((n + 1 : ℕ) : ℝ)
    have hc (j : ℕ) : 0 ≤ c j := by
      refine div_nonneg (hpos _ ?_) (by positivity)
      simpa [Metric.mem_ball, grid_norm, abs_of_pos ht.1] using ht.2
    have he : sample p t n = ∑ j ∈ Finset.range (n + 1), c j • kernelCoeffs (grid n j) := by
      ext k
      simp only [sample, mean, Finset.sum_apply, Pi.smul_apply, Complex.real_smul, c,
        Complex.ofReal_div, Complex.ofReal_natCast, Finset.sum_div, div_mul_eq_mul_div]
    rw [he]
    generalize Finset.range (n + 1) = s
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact ha _ (hm _ (hc i) _ (hu _ (grid_norm n i))) _ ih
  have hcont : Continuous (fun t : ℝ => fun k => J p k * (t : ℂ) ^ k) := by fun_prop
  have h := closure_minimal (show Set.Ioo (0 : ℝ) 1 ⊆
      (fun t : ℝ => fun k => J p k * (t : ℂ) ^ k) ⁻¹' S from fun t ht => hr t ht)
    (hs.preimage hcont)
  rw [closure_Ioo zero_ne_one] at h
  simpa using h (Set.right_mem_Icc.mpr zero_le_one)

/-- A holomorphic function with nonnegative real part on the open unit disk and
value one at zero has every Taylor coefficient at zero bounded in norm by two. -/
public theorem coeff_norm_le_two (hp : DifferentiableOn ℂ p 𝔻) (hp₀ : p 0 = 1)
    (hpos : ∀ z ∈ 𝔻, 0 ≤ (p z).re) (k : ℕ) : ‖J p k‖ ≤ 2 := by
  let S := {x : ℕ → ℂ | ‖x k‖ ≤ 2 * (x 0).re}
  suffices J p ∈ S by simpa [S, coeff_zero, hp₀] using this
  unfold S
  refine coeff_mem_of_nonneg_re hp hp₀ hpos (isClosed_le (by fun_prop) (by fun_prop))
    (by simp) ?_ ?_ ?_
  · intro x hx y hy
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Complex.add_re, mul_add] at *
    exact (norm_add_le _ _).trans (add_le_add hx hy)
  · intro c hc x hx
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hc,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at *
    exact (mul_le_mul_of_nonneg_left hx hc).trans_eq (mul_left_comm _ _ _)
  · intro ξ he
    by_cases h : k = 0 <;> simp [kernelCoeffs, h, he]

end MathlibExt.Analysis.Complex.HadamardProduct
