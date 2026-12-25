/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Complex.MilinInequality.UnivalentSelfMap
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import MathlibExt.Analysis.Complex.MilinInequality.Weights

/-!
# Milin's inequality for bounded univalent functions

Let `ω` be a holomorphic injective map of the open unit disc into itself with `ω 0 = 0` and
`ω' 0 = α > 0`, and write `ω z = α z exp (ℓ z)` near `0`. We prove that the Taylor coefficients
`c k` of `ℓ` at `0` satisfy `∑_{k=1}^{N} (N + 1 - k) (k |c k|² - 4 / k) ≤ 0` for every `N`.

## Main result

* `MathlibExt.Analysis.Complex.MilinInequality.IsUnivalentSelfMap.sum_logCoeff_nonpos`

## Implementation notes

Fix Milin weights `τ` for `N`, and let `Φ t x = ∑_{k=1}^{N} τ k t (k |x k|² - 4 / k)` (`milinSum`)
for a vector `x` of coefficients. Let `r < 1`. As long as the image of `ω` does not contain the disc
of radius `r`, we have `ω = s ∘ ω₁` with a quadratic Blaschke product `s` whose derivative at `0` is
`exp (-δ)`, where `δ` depends only on `r` and tends to `0` as `r → 1`. Composition with `s` acts on
the coefficients by an explicit map (`coeffStep`), along which `Φ (t - δ)` exceeds `Φ t` by at most
`C δ²` (`one_step`): to first order in `δ` the difference is minus a sum of squares, by the
differential equation of the weights and the sign of their rates. After at most `(-log α) / δ` steps
the image contains the disc of radius `r`, and the map that is left is close to the identity
(`last_step`). Adding up and letting `r → 1` gives `Φ t₀ x ≤ 0` for the coefficients `x` of `ℓ` and
every `t₀ > 0`, and `t₀ → 0` gives the result.

The ingredients are known ones: chains of univalent functions go back to Loewner, quadratic steps to
Koebe, and the weights are usually named after de Branges. No source was read for this file, and the
discrete form of the argument used here and its proofs are derived here.

## References

* L. de Branges, *A proof of the Bieberbach conjecture*, Acta Math. 154 (1985), 137–152 (not read;
  unverified), credited with Milin's inequality for every normalized univalent function.
-/

@[expose] public section

open Filter Topology Finset Asymptotics Metric

namespace MathlibExt.Analysis.Complex.MilinInequality

/-! ### One quadratic step -/

/-- The power series at `0` of the quadratic Blaschke product `z (a - z) / (1 - a z)`. -/
private noncomputable def blaschkeSeries (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 0 else if k = 1 then a else a ^ k - a ^ (k - 2)

/-- The power series at `0` of `(1 + z) / (1 - z)`. -/
private noncomputable def cayleySeries : PowerSeries ℝ :=
  PowerSeries.mk fun k => if k = 0 then 1 else 2

private theorem blaschkeSeries_one : blaschkeSeries 1 = PowerSeries.X := by
  ext k
  rw [blaschkeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · by_cases h1 : k = 1
    · simp [h1]
    · simp [h1, h.ne']

private theorem contDiff_coeff_blaschkeSeries (m k : ℕ) :
    ContDiff ℝ m (fun a => PowerSeries.coeff k (blaschkeSeries a)) := by
  simp only [blaschkeSeries, PowerSeries.coeff_mk]
  split_ifs <;> fun_prop

private theorem contDiff_coeff_blaschkeSeries_pow (m k j : ℕ) :
    ContDiff ℝ m (fun a => PowerSeries.coeff k (blaschkeSeries a ^ j)) := by
  induction j generalizing k with
  | zero => simp only [pow_zero]; exact contDiff_const
  | succ j ih =>
    simp only [pow_succ, PowerSeries.coeff_mul]
    exact ContDiff.sum fun p _ => (ih p.1).mul (contDiff_coeff_blaschkeSeries m p.2)

private theorem hasDerivAt_coeff_blaschkeSeries (k : ℕ) :
    HasDerivAt (fun a => PowerSeries.coeff k (blaschkeSeries a))
      (PowerSeries.coeff k (PowerSeries.X * cayleySeries)) 1 := by
  rcases k with _ | _ | k
  · simp only [blaschkeSeries, PowerSeries.coeff_mk]
    simpa using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  · simp only [blaschkeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, cayleySeries]
    simpa using hasDerivAt_id' (1 : ℝ)
  · simp only [blaschkeSeries, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul, cayleySeries]
    have h := (hasDerivAt_pow (k + 2) (1 : ℝ)).fun_sub (hasDerivAt_pow k (1 : ℝ))
    have e : ((k + 2 : ℕ) : ℝ) * 1 ^ (k + 2 - 1) - k * 1 ^ (k - 1) = 2 := by
      push_cast; simp
    rw [e] at h
    simpa using h

private theorem hasDerivAt_coeff_blaschkeSeries_pow (k j : ℕ) :
    HasDerivAt (fun a => PowerSeries.coeff k (blaschkeSeries a ^ j))
      (PowerSeries.coeff k ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries)) 1 := by
  induction j generalizing k with
  | zero => simpa using hasDerivAt_const (1 : ℝ) ((PowerSeries.coeff k) (1 : PowerSeries ℝ))
  | succ j ih =>
    have h : HasDerivAt (fun a => PowerSeries.coeff k (blaschkeSeries a ^ (j + 1)))
        (∑ p ∈ antidiagonal k,
          (PowerSeries.coeff p.1 ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries) *
            PowerSeries.coeff p.2 (blaschkeSeries 1) +
          PowerSeries.coeff p.1 (blaschkeSeries 1 ^ j) *
            PowerSeries.coeff p.2 (PowerSeries.X * cayleySeries))) 1 := by
      simp only [pow_succ, PowerSeries.coeff_mul]
      refine HasDerivAt.fun_sum fun p _ => ?_
      have h := (ih p.1).fun_mul (hasDerivAt_coeff_blaschkeSeries p.2)
      simpa only [PowerSeries.coeff_mul] using h
    refine h.congr_deriv ?_
    rw [Finset.sum_add_distrib, ← PowerSeries.coeff_mul, ← PowerSeries.coeff_mul, ← map_add,
      blaschkeSeries_one]
    congr 1
    push_cast; ring

/-- The effect of one quadratic step on a vector `x` of coefficients: the Taylor coefficients up to
order `N` of `∑ j, x j * s z ^ j + log (s z / (a z))`, where `s z = z (a - z) / (1 - a z)`; see
`step_jet_one`. -/
private noncomputable def coeffStep (N : ℕ) (a : ℝ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ range (N + 1), ((PowerSeries.coeff k (blaschkeSeries a ^ j) : ℝ) : ℂ) * x j +
    (((a ^ k - a⁻¹ ^ k) / k : ℝ) : ℂ)

/-- The weighted sum `∑_{k=1}^{N} τ k t * (k * ‖x k‖ ^ 2 - 4 / k)`. -/
private noncomputable def milinSum (N : ℕ) (τ : ℕ → ℝ → ℝ) (t : ℝ) (x : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Icc 1 N, τ k t * (k * ‖x k‖ ^ 2 - 4 / k)

/-- Summation by parts with the relations between the weights and their rates. -/
private theorem weights_abel {N : ℕ} {τ a : ℕ → ℝ}
    (h : ∀ k ∈ Icc 1 N, τ k - τ (k + 1) = a k + a (k + 1))
    (hτ : τ (N + 1) = 0) (ha : a (N + 1) = 0) (A : ℕ → ℝ) (hA : A 0 = 0) :
    ∑ k ∈ Icc 1 N, τ k * (A k - A (k - 1)) = ∑ k ∈ Icc 1 N, a k * (A k + A (k - 1)) := by
  have key : ∀ M ≤ N, ∑ k ∈ Icc 1 M, τ k * (A k - A (k - 1)) -
      ∑ k ∈ Icc 1 M, a k * (A k + A (k - 1)) = (τ (M + 1) + a (M + 1)) * A M := by
    intro M
    induction M with
    | zero => intro _; simp [hA]
    | succ M ih =>
      intro hM
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have h1 := ih (by omega)
      have h2 := h (M + 1) (Finset.mem_Icc.mpr ⟨by omega, hM⟩)
      simp only [Nat.add_sub_cancel]
      linear_combination h1 + A (M + 1) * h2
  have := key N le_rfl
  rw [hτ, ha] at this
  linarith

/-- If `F (e, δ)` is twice continuously differentiable, vanishes for `δ = 0` and has a nonpositive
derivative in `δ` there, then `F (e, δ) ≤ C * δ ^ 2` with one constant for all `e` in a compact
set. -/
private theorem le_sq_of_deriv_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E × ℝ → ℝ} {U : Set (E × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {K : Set E}
    (hK : IsCompact K) {d : ℝ} (hKU : K ×ˢ Set.Icc 0 d ⊆ U) (h0 : ∀ e ∈ K, F (e, 0) = 0)
    (h1 : ∀ e ∈ K, ∃ f', HasDerivAt (fun δ => F (e, δ)) f' 0 ∧ f' ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e ∈ K, ∀ δ ∈ Set.Icc 0 d, F (e, δ) ≤ C * δ ^ 2 := by
  set G : E × ℝ → ℝ := fun p => fderiv ℝ F p (0, 1) with hG
  have hG1 : ContDiffOn ℝ 1 G U :=
    (hF.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  set H : E × ℝ → ℝ := fun p => fderiv ℝ G p (0, 1) with hH
  have hH1 : ContinuousOn H U :=
    ((hG1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  obtain ⟨C, hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn (hH1.mono hKU)
  have hline : ∀ (e : E) (δ : ℝ), HasDerivAt (fun δ : ℝ => (e, δ)) ((0 : E), (1 : ℝ)) δ := by
    intro e δ
    exact (hasDerivAt_const δ e).prodMk (hasDerivAt_id δ)
  have hFd : ∀ e ∈ K, ∀ δ ∈ Set.Icc 0 d, HasDerivAt (fun δ => F (e, δ)) (G (e, δ)) δ := by
    intro e he δ hδ
    have hmem : (e, δ) ∈ U := hKU ⟨he, hδ⟩
    have h2 := (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hmem)
    exact h2.hasFDerivAt.comp_hasDerivAt δ (hline e δ)
  have hGd : ∀ e ∈ K, ∀ δ ∈ Set.Icc 0 d, HasDerivAt (fun δ => G (e, δ)) (H (e, δ)) δ := by
    intro e he δ hδ
    have hmem : (e, δ) ∈ U := hKU ⟨he, hδ⟩
    have h2 := (hG1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hmem)
    exact h2.hasFDerivAt.comp_hasDerivAt δ (hline e δ)
  refine ⟨max C 0, le_max_right _ _, fun e he δ hδ => ?_⟩
  have hd : 0 ≤ d := hδ.1.trans hδ.2
  have hG0 : G (e, 0) ≤ 0 := by
    obtain ⟨f', hf', hle⟩ := h1 e he
    have := (hFd e he 0 ⟨le_rfl, hd⟩).unique hf'
    rw [this]; exact hle
  have hGle : ∀ δ ∈ Set.Icc 0 d, G (e, δ) ≤ max C 0 * δ := by
    intro δ hδ
    have h2 := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := d)
      (f := fun δ => G (e, δ)) (f' := fun δ => H (e, δ)) (B := fun δ => max C 0 * δ)
      (B' := fun _ => max C 0) (fun δ hδ => (hGd e he δ hδ).continuousAt.continuousWithinAt)
      (fun δ hδ => (hGd e he δ ⟨hδ.1, hδ.2.le⟩).hasDerivWithinAt) (by simpa using hG0)
      (by fun_prop) (fun δ _ => by
        simpa using ((hasDerivAt_id' δ).const_mul (max C 0)).hasDerivWithinAt)
      (fun δ hδ => (le_abs_self _).trans ((hC (e, δ) ⟨he, hδ.1, hδ.2.le⟩).trans (le_max_left _ _)))
    exact h2 hδ
  have h3 := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := d)
      (f := fun δ => F (e, δ)) (f' := fun δ => G (e, δ)) (B := fun δ => max C 0 * δ ^ 2)
      (B' := fun δ => max C 0 * (2 * δ))
      (fun δ hδ => (hFd e he δ hδ).continuousAt.continuousWithinAt)
      (fun δ hδ => (hFd e he δ ⟨hδ.1, hδ.2.le⟩).hasDerivWithinAt) (by simp [h0 e he])
      (by fun_prop) (fun δ _ => by
        simpa using ((hasDerivAt_pow 2 δ).const_mul (max C 0)).hasDerivWithinAt)
      (fun δ hδ => (hGle δ ⟨hδ.1, hδ.2.le⟩).trans (by
        have : 0 ≤ max C 0 * δ := mul_nonneg (le_max_right _ _) hδ.1
        linarith))
  exact h3 hδ

private theorem coeff_natCast_mul_X_pow_mul_cayleySeries (k j : ℕ) :
    PowerSeries.coeff k ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries) =
      (j : ℝ) * ((if j < k + 1 then (1 : ℝ) else 0) + (if j < k then (1 : ℝ) else 0)) := by
  have h : (j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries =
      PowerSeries.C (j : ℝ) * (PowerSeries.X ^ j * cayleySeries) := by
    rw [mul_assoc, map_natCast]
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', cayleySeries]
  congr 1
  rcases lt_trichotomy j k with h1 | h1 | h1
  · rw [ite_eq_left h1.le, PowerSeries.coeff_mk, ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left h1]; norm_num
  · subst h1; simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- The partial sums `∑_{j ≤ k} j * x j`. -/
private noncomputable def bsum (x : ℕ → ℂ) (k : ℕ) : ℂ := ∑ j ∈ range (k + 1), (j : ℂ) * x j

private theorem bsum_sub (x : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    bsum x k - bsum x (k - 1) = k * x k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [bsum, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ _ (m + 1)]; ring

private theorem coeffStep_one {N : ℕ} (x : ℕ → ℂ) {k : ℕ} (hk : k ≤ N) :
    coeffStep N 1 x k = x k := by
  simp only [coeffStep, blaschkeSeries_one, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; rw [ite_eq_right (fun h => hj h.symm)]; simp
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem hasDerivAt_exp_neg_zero : HasDerivAt (fun δ : ℝ => Real.exp (-δ)) (-1) 0 := by
  simpa using (hasDerivAt_neg (0 : ℝ)).exp

/-- The derivative at `δ = 0` of the step with `a = exp (-δ)`. -/
private theorem hasDerivAt_coeffStep {N : ℕ} (x : ℕ → ℂ) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ N) :
    HasDerivAt (fun δ : ℝ => coeffStep N (Real.exp (-δ)) x k)
      (-(bsum x k + bsum x (k - 1) + 2)) 0 := by
  have he := hasDerivAt_exp_neg_zero
  have h1 : ∀ j : ℕ, HasDerivAt
      (fun δ : ℝ => PowerSeries.coeff k (blaschkeSeries (Real.exp (-δ)) ^ j))
      (PowerSeries.coeff (R := ℝ) k ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries) *
        (-1 : ℝ)) 0 := by
    intro j
    have h : HasDerivAt (fun a => PowerSeries.coeff k (blaschkeSeries a ^ j))
        (PowerSeries.coeff (R := ℝ) k ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries))
        ((fun δ : ℝ => Real.exp (-δ)) 0) := by
      have e1 : (fun δ : ℝ => Real.exp (-δ)) 0 = 1 := by simp
      rw [e1]; exact hasDerivAt_coeff_blaschkeSeries_pow k j
    exact HasDerivAt.comp (0 : ℝ) (h := fun δ : ℝ => Real.exp (-δ)) h he
  have h2 : HasDerivAt (fun δ : ℝ => (Real.exp (-δ) ^ k - (Real.exp (-δ))⁻¹ ^ k) / k) (-2) 0 := by
    have h3 := ((he.fun_pow k).fun_sub ((he.fun_inv (by simp)).fun_pow k)).div_const (k : ℝ)
    refine h3.congr_deriv ?_
    have : (k : ℝ) ≠ 0 := by positivity
    simp only [neg_zero, Real.exp_zero, one_pow, inv_one]
    field_simp; norm_num
  have h4 : HasDerivAt (fun δ : ℝ => coeffStep N (Real.exp (-δ)) x k)
      (∑ j ∈ range (N + 1),
        ((PowerSeries.coeff k ((j : PowerSeries ℝ) * PowerSeries.X ^ j * cayleySeries) *
          -1 : ℝ) : ℂ) * x j + ((-2 : ℝ) : ℂ)) 0 := by
    simp only [coeffStep]
    exact (HasDerivAt.fun_sum fun j _ => ((h1 j).ofReal_comp).mul_const (x j)).add h2.ofReal_comp
  refine h4.congr_deriv ?_
  have h5 : ∀ m, m ≤ N + 1 → ∑ j ∈ range m, (j : ℂ) * x j =
      ∑ j ∈ range (N + 1), if j < m then (j : ℂ) * x j else 0 := by
    intro m hm
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
  have h6 : bsum x (k - 1) = ∑ j ∈ range k, (j : ℂ) * x j := by
    rw [bsum, Nat.sub_add_cancel hk1]
  rw [h6, bsum, h5 (k + 1) (by omega), h5 k (by omega), ← Finset.sum_add_distrib]
  have h7 : ∑ j ∈ range (N + 1), ((PowerSeries.coeff k ((j : PowerSeries ℝ) * PowerSeries.X ^ j *
      cayleySeries) * -1 : ℝ) : ℂ) * x j = -∑ j ∈ range (N + 1),
      ((if j < k + 1 then (j : ℂ) * x j else 0) + if j < k then (j : ℂ) * x j else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_natCast_mul_X_pow_mul_cayleySeries]
    split_ifs <;> push_cast <;> ring
  rw [h7]; push_cast; ring

/-- The extension by zero of a finite vector. -/
private def extendZero {N : ℕ} (y : Fin (N + 1) → ℂ) (k : ℕ) : ℂ :=
  if h : k < N + 1 then y ⟨k, h⟩ else 0

private theorem contDiff_coeffStep (N k : ℕ) : ContDiff ℝ 2 (fun p : (Fin (N + 1) → ℂ) × ℝ =>
    coeffStep N (Real.exp (-p.2)) (extendZero p.1) k) := by
  have he : ContDiff ℝ 2 (fun p : (Fin (N + 1) → ℂ) × ℝ => Real.exp (-p.2)) := by fun_prop
  have hx : ∀ j, ContDiff ℝ 2 (fun p : (Fin (N + 1) → ℂ) × ℝ => extendZero p.1 j) := by
    intro j; unfold extendZero; split_ifs <;> fun_prop
  unfold coeffStep
  refine ContDiff.add (ContDiff.sum fun j _ => ContDiff.mul ?_ (hx j)) ?_
  · exact Complex.ofRealCLM.contDiff.comp ((contDiff_coeff_blaschkeSeries_pow 2 k j).comp he)
  · refine Complex.ofRealCLM.contDiff.comp ?_
    exact ((he.pow k).sub ((he.inv fun _ => (Real.exp_pos _).ne').pow k)).div_const _

private theorem milinSum_congr {N : ℕ} (τ : ℕ → ℝ → ℝ) (t : ℝ) {x y : ℕ → ℂ}
    (h : ∀ k ∈ Icc 1 N, x k = y k) : milinSum N τ t x = milinSum N τ t y :=
  Finset.sum_congr rfl fun k hk => by rw [h k hk]

private theorem coeffStep_congr {N : ℕ} (a : ℝ) {x y : ℕ → ℂ} (h : ∀ k ≤ N, x k = y k) (k : ℕ) :
    coeffStep N a x k = coeffStep N a y k := by
  unfold coeffStep
  rw [Finset.sum_congr rfl fun j hj => by rw [h j (by have := Finset.mem_range.mp hj; omega)]]

/-- The derivative of the weighted sum along a step is minus the sum of the squares
`a k s * ‖b k + b (k - 1) + 2‖ ^ 2`, where `b = bsum x`. -/
private theorem deriv_nonpos {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a) {s : ℝ}
    (hs : 0 < s) (x : ℕ → ℂ) :
    ∑ k ∈ Icc 1 N, (τ k s * (k * (2 * ((starRingEnd ℂ) (x k) *
      -(bsum x k + bsum x (k - 1) + 2)).re)) - -(k * a k s) * (k * ‖x k‖ ^ 2 - 4 / k)) ≤ 0 := by
  set A : ℕ → ℝ := fun k => 2 * ‖bsum x k‖ ^ 2 + 4 * (bsum x k).re with hA
  have hA0 : A 0 = 0 := by simp [hA, bsum]
  have habel := weights_abel (N := N) (τ := fun k => τ k s) (a := fun k => a k s)
    (fun k hk => h.sub_eq k hk s hs) (h.weight_top s) (h.rate_top s) A hA0
  have e : ∀ k ∈ Icc 1 N, τ k s * (k * (2 * ((starRingEnd ℂ) (x k) *
      -(bsum x k + bsum x (k - 1) + 2)).re)) - -(k * a k s) * (k * ‖x k‖ ^ 2 - 4 / k) =
      -(τ k s * (A k - A (k - 1))) + (a k s * (A k + A (k - 1)) -
        a k s * ‖bsum x k + bsum x (k - 1) + 2‖ ^ 2) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hb := bsum_sub x hk1
    have hre : (k : ℝ) * (x k).re = (bsum x k).re - (bsum x (k - 1)).re := by
      have := congrArg Complex.re hb; simpa using this.symm
    have him : (k : ℝ) * (x k).im = (bsum x k).im - (bsum x (k - 1)).im := by
      have := congrArg Complex.im hb; simpa using this.symm
    have e1 : (k : ℝ) * (2 * ((starRingEnd ℂ) (x k) * -(bsum x k + bsum x (k - 1) + 2)).re) =
        -(A k - A (k - 1)) := by
      simp only [hA, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
        Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
        Complex.re_ofNat, Complex.im_ofNat]
      linear_combination (-2 * ((bsum x k).re + (bsum x (k - 1)).re + 2)) * hre
        - 2 * ((bsum x k).im + (bsum x (k - 1)).im) * him
    have e2 : (k : ℝ) * (k * ‖x k‖ ^ 2 - 4 / k) = A k + A (k - 1) + -
        ‖bsum x k + bsum x (k - 1) + 2‖ ^ 2 := by
      have : (k : ℝ) * (k * ‖x k‖ ^ 2 - 4 / k) = (k * (x k).re) ^ 2 + (k * (x k).im) ^ 2 - 4 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; field_simp
      rw [this, hre, him]
      simp only [hA, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [e1]
    linear_combination (a k s) * e2
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_neg_distrib, habel,
    Finset.sum_sub_distrib]
  have : 0 ≤ ∑ k ∈ Icc 1 N, a k s * ‖bsum x k + bsum x (k - 1) + 2‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (h.rate_nonneg k s hs) (by positivity)
  linarith

/-- One quadratic step increases the weighted sum by at most `C * δ ^ 2`, with one constant for all
bounded vectors of coefficients. -/
private theorem one_step {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a) {t₀ T B : ℝ}
    (ht₀ : 0 < t₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc t₀ T, ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℕ → ℂ,
      (∀ k ≤ N, ‖x k‖ ≤ B) →
        milinSum N τ s (coeffStep N (Real.exp (-δ)) x) ≤ milinSum N τ (s + δ) x + C * δ ^ 2 := by
  set F : (ℝ × (Fin (N + 1) → ℂ)) × ℝ → ℝ := fun p =>
    milinSum N τ p.1.1 (coeffStep N (Real.exp (-p.2)) (extendZero p.1.2)) -
      milinSum N τ (p.1.1 + p.2) (extendZero p.1.2) with hFdef
  set U : Set ((ℝ × (Fin (N + 1) → ℂ)) × ℝ) := {p | 0 < p.1.1 ∧ 0 < p.1.1 + p.2} with hUdef
  have hU : IsOpen U := by
    have h1 : IsOpen {p : (ℝ × (Fin (N + 1) → ℂ)) × ℝ | 0 < p.1.1} :=
      isOpen_lt continuous_const (by fun_prop)
    have h2 : IsOpen {p : (ℝ × (Fin (N + 1) → ℂ)) × ℝ | 0 < p.1.1 + p.2} :=
      isOpen_lt continuous_const (by fun_prop)
    exact h1.inter h2
  have hF : ContDiffOn ℝ 2 F U := by
    unfold F milinSum
    have hx : ∀ j, ContDiff ℝ 2 (fun p : (ℝ × (Fin (N + 1) → ℂ)) × ℝ => extendZero p.1.2 j) := by
      intro j; unfold extendZero; split_ifs <;> fun_prop
    have hz : ∀ j, ContDiff ℝ 2 (fun p : (ℝ × (Fin (N + 1) → ℂ)) × ℝ =>
        coeffStep N (Real.exp (-p.2)) (extendZero p.1.2) j) := by
      intro j
      exact (contDiff_coeffStep N j).comp
        (g := fun p : (Fin (N + 1) → ℂ) × ℝ => coeffStep N (Real.exp (-p.2)) (extendZero p.1) j)
        (f := fun p : (ℝ × (Fin (N + 1) → ℂ)) × ℝ => (p.1.2, p.2)) (by fun_prop)
    refine ContDiffOn.sub (ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_)
      (ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_)
    · exact (h.contDiffOn k).comp (by fun_prop) fun p hp => hp.1
    · exact ((contDiff_const.mul ((hz k).norm_sq ℝ)).sub contDiff_const).contDiffOn
    · exact (h.contDiffOn k).comp (by fun_prop) fun p hp => hp.2
    · exact ((contDiff_const.mul ((hx k).norm_sq ℝ)).sub contDiff_const).contDiffOn
  have hK : IsCompact (Set.Icc t₀ T ×ˢ Metric.closedBall (0 : Fin (N + 1) → ℂ) (max B 0)) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC0, hC⟩ := le_sq_of_deriv_nonpos hU hF hK (d := 1)
    (by
      rintro ⟨⟨s, y⟩, δ⟩ ⟨⟨hs, _⟩, hδ⟩
      have h1 : t₀ ≤ s := hs.1
      have h2 : 0 ≤ δ := hδ.1
      exact ⟨by simp only; linarith, by simp only; linarith⟩)
    (by
      rintro ⟨s, y⟩ _
      simp only [hFdef, neg_zero, Real.exp_zero, add_zero]
      rw [milinSum_congr τ s fun k hk => coeffStep_one (extendZero y) (Finset.mem_Icc.mp hk).2,
        sub_self])
    (by
      rintro ⟨s, y⟩ ⟨hs, _⟩
      have hs0 : 0 < s := lt_of_lt_of_le ht₀ hs.1
      refine ⟨_, ?_, deriv_nonpos h hs0 (extendZero y)⟩
      simp only [hFdef, milinSum, ← Finset.sum_sub_distrib]
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hk' := Finset.mem_Icc.mp hk
      refine HasDerivAt.fun_sub ?_ ?_
      · have h1 := (hasDerivAt_coeffStep (extendZero y) hk'.1 hk'.2).norm_sq
        have h2 : coeffStep N (Real.exp (-0)) (extendZero y) k = extendZero y k := by
          simpa using coeffStep_one (extendZero y) hk'.2
        rw [h2] at h1
        have h3 := ((h1.const_mul (k : ℝ)).sub_const (4 / (k : ℝ))).const_mul (τ k s)
        refine h3.congr_deriv ?_
        rw [Complex.inner, mul_comm ((starRingEnd ℂ) _)]
      · have h1 : HasDerivAt (τ k) (-(k * a k s)) (s + 0) := by
          simpa using h.hasDerivAt k hk s hs0
        have h2 := h1.comp_const_add s 0
        exact h2.mul_const _)
  refine ⟨C, hC0, fun s hs δ hδ x hx => ?_⟩
  set y : Fin (N + 1) → ℂ := fun i => x i with hy
  have hext : ∀ k ≤ N, extendZero y k = x k := by
    intro k hk; simp [extendZero, hy, Nat.lt_succ_of_le hk]
  have hmem : (s, y) ∈ Set.Icc t₀ T ×ˢ Metric.closedBall (0 : Fin (N + 1) → ℂ) (max B 0) := by
    refine ⟨hs, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    exact (hx i (by omega)).trans (le_max_left _ _)
  have := hC (s, y) hmem δ hδ
  simp only [hFdef] at this
  rw [milinSum_congr τ s fun k _ => coeffStep_congr _ hext k,
    milinSum_congr τ (s + δ) fun k hk => hext k (Finset.mem_Icc.mp hk).2] at this
  linarith

private theorem exists_lipschitz_at_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1, |g δ - g 0| ≤ L * δ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun δ hδ => ?_⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := g) (C := C)
    (fun x _ => (hg.differentiable (by norm_num)) x) hC (x := 0) (y := δ) (by simp) hδ
  simpa [Real.norm_eq_abs, abs_of_nonneg hδ.1] using h

/-- One quadratic step enlarges the coefficients by a factor `1 + K * δ` at most. -/
private theorem growth (N : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℕ → ℂ, ∀ B : ℝ,
    0 ≤ B → (∀ k ≤ N, ‖x k‖ ≤ B) →
      ∀ k ≤ N, ‖coeffStep N (Real.exp (-δ)) x k‖ + 1 ≤ (1 + K * δ) * (B + 1) := by
  have he : ContDiff ℝ 1 (fun δ : ℝ => Real.exp (-δ)) := by fun_prop
  have h1 : ∀ k j : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      |PowerSeries.coeff k (blaschkeSeries (Real.exp (-δ)) ^ j) -
        PowerSeries.coeff k (blaschkeSeries (Real.exp (-0)) ^ j)| ≤ L * δ := fun k j =>
    exists_lipschitz_at_zero ((contDiff_coeff_blaschkeSeries_pow 1 k j).comp he)
  have h2 : ∀ k : ℕ, ∃ L : ℝ, 0 ≤ L ∧ ∀ δ ∈ Set.Icc (0 : ℝ) 1,
      |(Real.exp (-δ) ^ k - (Real.exp (-δ))⁻¹ ^ k) / k -
        (Real.exp (-0) ^ k - (Real.exp (-0))⁻¹ ^ k) / k| ≤ L * δ := fun k =>
    exists_lipschitz_at_zero (g := fun δ => (Real.exp (-δ) ^ k - (Real.exp (-δ))⁻¹ ^ k) / k)
      (((he.pow k).sub ((he.inv fun _ => (Real.exp_pos _).ne').pow k)).div_const _)
  choose L hL0 hL using h1
  choose M hM0 hM using h2
  have hKk : ∀ k, 0 ≤ ∑ j ∈ range (N + 1), L k j + M k := fun k =>
    add_nonneg (Finset.sum_nonneg fun j _ => hL0 k j) (hM0 k)
  refine ⟨∑ k ∈ range (N + 1), (∑ j ∈ range (N + 1), L k j + M k),
    Finset.sum_nonneg fun k _ => hKk k, fun δ hδ x B hB hx k hk => ?_⟩
  have hle : ∑ j ∈ range (N + 1), L k j + M k ≤
      ∑ k ∈ range (N + 1), (∑ j ∈ range (N + 1), L k j + M k) :=
    Finset.single_le_sum (f := fun k => ∑ j ∈ range (N + 1), L k j + M k) (fun k _ => hKk k)
      (Finset.mem_range.mpr (by omega))
  have hdiff : coeffStep N (Real.exp (-δ)) x k - x k = ∑ j ∈ range (N + 1),
      ((PowerSeries.coeff k (blaschkeSeries (Real.exp (-δ)) ^ j) -
        PowerSeries.coeff k (blaschkeSeries (Real.exp (-0)) ^ j) : ℝ) : ℂ) * x j +
      (((Real.exp (-δ) ^ k - (Real.exp (-δ))⁻¹ ^ k) / k -
        (Real.exp (-0) ^ k - (Real.exp (-0))⁻¹ ^ k) / k : ℝ) : ℂ) := by
    have h3 : coeffStep N (Real.exp (-0)) x k = x k := by simpa using coeffStep_one x hk
    rw [← h3]
    simp only [coeffStep]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    · push_cast; ring
  have hn : ‖coeffStep N (Real.exp (-δ)) x k - x k‖ ≤
      (∑ j ∈ range (N + 1), L k j + M k) * δ * (B + 1) := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    have e1 : ‖∑ j ∈ range (N + 1), ((PowerSeries.coeff k (blaschkeSeries (Real.exp (-δ)) ^ j) -
        PowerSeries.coeff k (blaschkeSeries (Real.exp (-0)) ^ j) : ℝ) : ℂ) * x j‖ ≤
        ∑ j ∈ range (N + 1), L k j * δ * B := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hL k j δ hδ) (hx j (by have := Finset.mem_range.mp hj; omega))
        (norm_nonneg _) (mul_nonneg (hL0 k j) hδ.1)
    have e2 := hM k δ hδ
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [← Finset.sum_mul, ← Finset.sum_mul] at e1
    have e3 : 0 ≤ (∑ j ∈ range (N + 1), L k j) * δ :=
      mul_nonneg (Finset.sum_nonneg fun j _ => hL0 k j) hδ.1
    have e4 : 0 ≤ M k * δ * B := mul_nonneg (mul_nonneg (hM0 k) hδ.1) hB
    refine (add_le_add e1 e2).trans ?_
    have e5 : (∑ j ∈ range (N + 1), L k j + M k) * δ * (B + 1) =
        (∑ j ∈ range (N + 1), L k j) * δ * B + M k * δ +
          ((∑ j ∈ range (N + 1), L k j) * δ + M k * δ * B) := by ring
    rw [e5]; linarith
  have hx' := hx k hk
  have h4 : ‖coeffStep N (Real.exp (-δ)) x k‖ ≤
      ‖x k‖ + ‖coeffStep N (Real.exp (-δ)) x k - x k‖ := by
    have := norm_add_le (x k) (coeffStep N (Real.exp (-δ)) x k - x k)
    simpa using this
  have h5 : (∑ j ∈ range (N + 1), L k j + M k) * δ * (B + 1) ≤
      (∑ k ∈ range (N + 1), (∑ j ∈ range (N + 1), L k j + M k)) * δ * (B + 1) := by
    have : 0 ≤ B + 1 := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hδ.1) this
  nlinarith


/-! ### Taylor expansions of the step -/

/-- The Taylor polynomial of degree `N` of `f` at `0` is the truncation of the power series `P`. -/
private def Jet (N : ℕ) (f : ℂ → ℂ) (P : PowerSeries ℂ) : Prop :=
  (fun z => f z - (PowerSeries.trunc (N + 1) P).eval z) =O[𝓝 0] fun z => z ^ (N + 1)

private theorem polyEval_isBigO_one (p : Polynomial ℂ) :
    (fun z => p.eval z) =O[𝓝 0] fun _ => (1 : ℂ) :=
  p.continuous.continuousAt.isBigO_one ℂ

private theorem Jet.isBigO_one {N : ℕ} {f : ℂ → ℂ} {P : PowerSeries ℂ} (h : Jet N f P) :
    f =O[𝓝 0] fun _ => (1 : ℂ) := by
  have h1 : (fun z : ℂ => z ^ (N + 1)) =O[𝓝 0] fun _ => (1 : ℂ) :=
    (continuous_pow (N + 1)).continuousAt.isBigO_one ℂ
  have h2 := (h.trans h1).add (polyEval_isBigO_one (PowerSeries.trunc (N + 1) P))
  simpa using h2

private theorem Jet.mul {N : ℕ} {f g : ℂ → ℂ} {P P' : PowerSeries ℂ} (hf : Jet N f P)
    (hg : Jet N g P') : Jet N (fun z => f z * g z) (P * P') := by
  have h1 := IsBigO.mul (show (fun z => f z - (PowerSeries.trunc (N + 1) P).eval z) =O[𝓝 0]
    fun z => z ^ (N + 1) from hf) hg.isBigO_one
  have h2 := (polyEval_isBigO_one (PowerSeries.trunc (N + 1) P)).mul
    (show (fun z => g z - (PowerSeries.trunc (N + 1) P').eval z) =O[𝓝 0]
      fun z => z ^ (N + 1) from hg)
  have h3 : (fun z => (PowerSeries.trunc (N + 1) P * PowerSeries.trunc (N + 1) P' -
      PowerSeries.trunc (N + 1) (P * P')).eval z) =O[𝓝 0] fun z => z ^ (N + 1) := by
    have hd : (Polynomial.X : Polynomial ℂ) ^ (N + 1) ∣ PowerSeries.trunc (N + 1) P *
        PowerSeries.trunc (N + 1) P' - PowerSeries.trunc (N + 1) (P * P') := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hd,
        PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hd]
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
    obtain ⟨S, hS⟩ := hd
    rw [hS]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    simpa using (isBigO_refl (fun z : ℂ => z ^ (N + 1)) (𝓝 0)).mul (polyEval_isBigO_one S)
  simp only [mul_one, one_mul] at h1 h2
  refine ((h1.add h2).add h3).congr_left fun z => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]; ring

private theorem jet_one (N : ℕ) : Jet N (fun _ => 1) 1 := by
  have : (fun z : ℂ => (1 : ℂ) - (PowerSeries.trunc (N + 1) (1 : PowerSeries ℂ)).eval z) =
      fun _ => 0 := by
    ext z; simp
  rw [Jet, this]; exact isBigO_zero _ _

private theorem Jet.pow {N : ℕ} {f : ℂ → ℂ} {P : PowerSeries ℂ} (hf : Jet N f P) (j : ℕ) :
    Jet N (fun z => f z ^ j) (P ^ j) := by
  induction j with
  | zero => simpa using jet_one N
  | succ j ih => simpa only [pow_succ] using ih.mul hf

private theorem trunc_eval (N : ℕ) (P : PowerSeries ℂ) (z : ℂ) :
    (PowerSeries.trunc (N + 1) P).eval z = ∑ k ∈ range (N + 1), PowerSeries.coeff k P * z ^ k := by
  rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt P N)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [PowerSeries.coeff_trunc, ite_eq_left (Finset.mem_range.mp hk)]

/-- The polynomial `x 0 + x 1 * z + ⋯ + x N * z ^ N`. -/
private noncomputable def taylorPoly (N : ℕ) (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ j ∈ range (N + 1), x j * z ^ j

/-- The quadratic Blaschke product with zeros `0` and `a / κ`, for `0 < a < 1` and `‖κ‖ = 1`. -/
private noncomputable def blaschke (a : ℝ) (κ z : ℂ) : ℂ := z * (a - κ * z) / (1 - a * κ * z)

/-- The logarithm of `blaschke a κ z / (a * z)` near `0`. -/
private noncomputable def blaschkeLog (a : ℝ) (κ z : ℂ) : ℂ :=
  Complex.log (1 - κ * z / a) - Complex.log (1 - a * κ * z)

/-- The coefficients after the substitution `z ↦ κ * z`. -/
private def rotate (κ : ℂ) (x : ℕ → ℂ) (k : ℕ) : ℂ := κ ^ k * x k

private theorem jet_blaschke (N : ℕ) (a : ℝ) :
    Jet N (blaschke a 1) ((blaschkeSeries a).map Complex.ofRealHom) := by
  have hne : ∀ᶠ z : ℂ in 𝓝 0, (1 : ℂ) - a * 1 * z ≠ 0 := by
    have : ContinuousAt (fun z : ℂ => (1 : ℂ) - a * 1 * z) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  have hinv : (fun z : ℂ => ((1 : ℂ) - a * 1 * z)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ) := by
    have : ContinuousAt (fun z : ℂ => ((1 : ℂ) - a * 1 * z)⁻¹) 0 :=
      ContinuousAt.inv₀ (by fun_prop) (by simp)
    exact this.isBigO_one ℂ
  have hc : ∀ k, PowerSeries.coeff (k + 2) ((blaschkeSeries a).map Complex.ofRealHom) =
      (a : ℂ) ^ (k + 2) - (a : ℂ) ^ k := by
    intro k; simp [blaschkeSeries]
  rcases N with _ | N
  · have h1 : (fun z : ℂ => z ^ (0 + 1) * ((a - 1 * z) * ((1 : ℂ) - a * 1 * z)⁻¹)) = fun z =>
        blaschke a 1 z -
          (PowerSeries.trunc (0 + 1) ((blaschkeSeries a).map Complex.ofRealHom)).eval z := by
      ext z
      rw [trunc_eval]; simp [blaschkeSeries, blaschke]; ring
    unfold Jet
    rw [← h1]
    have h2 : (fun z : ℂ => (a - 1 * z) * ((1 : ℂ) - a * 1 * z)⁻¹) =O[𝓝 0] fun _ => (1 : ℂ) := by
      have : ContinuousAt (fun z : ℂ => (a - 1 * z)) 0 := by fun_prop
      have h3 := (this.isBigO_one ℂ).mul hinv
      simp only [mul_one] at h3 ⊢
      exact h3
    have h3 := (isBigO_refl (fun z : ℂ => z ^ (0 + 1)) (𝓝 0)).mul h2
    simp only [mul_one] at h3 ⊢
    exact h3
  · have key : ∀ z : ℂ, (1 : ℂ) - a * 1 * z ≠ 0 → ∀ M : ℕ, blaschke a 1 z -
        ∑ k ∈ range (M + 2),
          PowerSeries.coeff k ((blaschkeSeries a).map Complex.ofRealHom) * z ^ k =
        z ^ (M + 2) * (((a : ℂ) ^ (M + 2) - a ^ M) * ((1 : ℂ) - a * 1 * z)⁻¹) := by
      intro z hz M
      have hu := mul_inv_cancel₀ hz
      induction M with
      | zero =>
        simp only [blaschke, Finset.sum_range_succ, Finset.sum_range_zero, div_eq_mul_inv]
        simp only [PowerSeries.coeff_map, blaschkeSeries, PowerSeries.coeff_mk]
        simp only [ite_true, one_ne_zero, ite_false, map_zero, Complex.ofRealHom_eq_coe]
        linear_combination (a * z) * hu
      | succ M ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih, hc]
        linear_combination (z ^ (M + 2) * ((a : ℂ) ^ (M + 2) - a ^ M)) * hu
    have h1 : (fun z : ℂ => z ^ (N + 2) * (((a : ℂ) ^ (N + 2) - a ^ N) *
        ((1 : ℂ) - a * 1 * z)⁻¹)) =ᶠ[𝓝 0] fun z => blaschke a 1 z -
          (PowerSeries.trunc (N + 1 + 1) ((blaschkeSeries a).map Complex.ofRealHom)).eval z := by
      filter_upwards [hne] with z hz
      rw [trunc_eval, ← key z hz]
    have h2 : (fun z : ℂ => z ^ (N + 2) * (((a : ℂ) ^ (N + 2) - a ^ N) *
        ((1 : ℂ) - a * 1 * z)⁻¹)) =O[𝓝 0] fun z => z ^ (N + 2) := by
      simpa using (isBigO_refl (fun z : ℂ => z ^ (N + 2)) (𝓝 0)).mul
        (hinv.const_mul_left ((a : ℂ) ^ (N + 2) - a ^ N))
    exact h2.congr' h1 (EventuallyEq.refl _ _)

/-- The Taylor expansion of `log (1 - c z)`. -/
private theorem log_one_sub_isBigO (N : ℕ) (c : ℂ) :
    (fun z : ℂ => Complex.log (1 - c * z) + ∑ k ∈ range (N + 1), c ^ k / k * z ^ k)
      =O[𝓝 0] fun z => z ^ (N + 1) := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖c * z‖ < 1 / 2 := by
    have : ContinuousAt (fun z : ℂ => ‖c * z‖) 0 := by fun_prop
    exact this.eventually_lt continuousAt_const (by simp)
  refine IsBigO.of_bound (2 * ‖c‖ ^ (N + 1)) ?_
  filter_upwards [h1] with z hz
  have h2 := Complex.norm_log_sub_logTaylor_le N (z := -(c * z)) (by rw [norm_neg]; linarith)
  have h3 : Complex.logTaylor (N + 1) (-(c * z)) = -∑ k ∈ range (N + 1), c ^ k / k * z ^ k := by
    rw [Complex.logTaylor, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (-(c * z)) ^ k = (-1) ^ k * (c ^ k * z ^ k) := by rw [neg_eq_neg_one_mul]; ring
    rw [this]
    have h4 : ((-1 : ℂ)) ^ (k + 1) * (-1) ^ k = -1 := by
      rw [← pow_add, show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; simp
    linear_combination (c ^ k * z ^ k / k) * h4
  rw [h3, sub_neg_eq_add, ← sub_eq_add_neg, norm_neg] at h2
  refine h2.trans ?_
  rw [norm_mul, norm_pow, mul_pow]
  rw [norm_mul] at hz
  have h5 : (1 - ‖c‖ * ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h6 : (0 : ℝ) ≤ ‖c‖ ^ (N + 1) * ‖z‖ ^ (N + 1) := by positivity
  have h7 : (0 : ℝ) < (1 - ‖c‖ * ‖z‖)⁻¹ := by rw [inv_pos]; linarith
  have h8 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  calc ‖c‖ ^ (N + 1) * ‖z‖ ^ (N + 1) * (1 - ‖c‖ * ‖z‖)⁻¹ / ((N : ℝ) + 1)
      ≤ ‖c‖ ^ (N + 1) * ‖z‖ ^ (N + 1) * (1 - ‖c‖ * ‖z‖)⁻¹ := div_le_self (by positivity) h8
    _ ≤ ‖c‖ ^ (N + 1) * ‖z‖ ^ (N + 1) * 2 := mul_le_mul_of_nonneg_left h5 h6
    _ = 2 * ‖c‖ ^ (N + 1) * ‖z‖ ^ (N + 1) := by ring

/-- The Taylor expansion of one quadratic step, for the Blaschke product with parameter `1`. -/
private theorem step_jet_one (N : ℕ) (a : ℝ) (x : ℕ → ℂ) :
    (fun z => taylorPoly N x (blaschke a 1 z) + blaschkeLog a 1 z -
        taylorPoly N (coeffStep N a x) z)
      =O[𝓝 0] fun z => z ^ (N + 1) := by
  have h1 : (fun z => ∑ j ∈ range (N + 1), x j * (blaschke a 1 z ^ j - (PowerSeries.trunc (N + 1)
      (((blaschkeSeries a).map Complex.ofRealHom) ^ j)).eval z)) =O[𝓝 0] fun z => z ^ (N + 1) :=
    IsBigO.fun_sum fun j _ => IsBigO.const_mul_left ((jet_blaschke N a).pow j) (x j)
  have h2 := (log_one_sub_isBigO N ((a : ℂ)⁻¹)).sub (log_one_sub_isBigO N (a : ℂ))
  refine (h1.add h2).congr_left fun z => ?_
  have e1 : ∀ j, (PowerSeries.trunc (N + 1)
        (((blaschkeSeries a).map Complex.ofRealHom) ^ j)).eval z =
      ∑ k ∈ range (N + 1), ((PowerSeries.coeff k (blaschkeSeries a ^ j) : ℝ) : ℂ) * z ^ k := by
    intro j
    rw [trunc_eval]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← map_pow, PowerSeries.coeff_map]; rfl
  simp only [taylorPoly, coeffStep, blaschkeLog, e1, mul_sub, Finset.sum_sub_distrib, add_mul,
    Finset.sum_add_distrib]
  have e2 : ∑ j ∈ range (N + 1), x j * ∑ k ∈ range (N + 1),
      ((PowerSeries.coeff k (blaschkeSeries a ^ j) : ℝ) : ℂ) * z ^ k = ∑ k ∈ range (N + 1),
      (∑ j ∈ range (N + 1),
        ((PowerSeries.coeff k (blaschkeSeries a ^ j) : ℝ) : ℂ) * x j) * z ^ k := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : ∑ k ∈ range (N + 1), (((a ^ k - a⁻¹ ^ k) / k : ℝ) : ℂ) * z ^ k =
      ∑ k ∈ range (N + 1), (a : ℂ) ^ k / k * z ^ k -
        ∑ k ∈ range (N + 1), (a : ℂ)⁻¹ ^ k / k * z ^ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  rw [e2, e3]
  have e4 : (1 : ℂ) - 1 * z / a = 1 - (a : ℂ)⁻¹ * z := by ring
  have e5 : (1 : ℂ) - a * 1 * z = 1 - a * z := by ring
  rw [e4, e5]; ring

/-- The Taylor expansion of one quadratic step, for the Blaschke product with parameter `κ`. -/
private theorem step_jet (N : ℕ) (a : ℝ) {κ : ℂ} (hκ : ‖κ‖ = 1) (x : ℕ → ℂ) :
    (fun z => taylorPoly N x (blaschke a κ z) + blaschkeLog a κ z -
        taylorPoly N (rotate κ (coeffStep N a (rotate κ⁻¹ x))) z)
      =O[𝓝 0] fun z => z ^ (N + 1) := by
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have h1 := step_jet_one N a (rotate κ⁻¹ x)
  have h2 : Tendsto (fun z : ℂ => κ * z) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun z : ℂ => κ * z) 0 := by fun_prop
    simpa using this.tendsto
  have h3 := h1.comp_tendsto h2
  have h4 : ((fun z : ℂ => z ^ (N + 1)) ∘ fun z => κ * z) =O[𝓝 0] fun z => z ^ (N + 1) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    simp [mul_pow, hκ]
  refine (h3.trans h4).congr_left fun z => ?_
  have e1 : blaschke a 1 (κ * z) = κ * blaschke a κ z := by simp only [blaschke]; ring
  have e2 : blaschkeLog a 1 (κ * z) = blaschkeLog a κ z := by
    simp only [blaschkeLog]; congr 2 <;> ring
  have e3 : taylorPoly N (rotate κ⁻¹ x) (κ * blaschke a κ z) = taylorPoly N x (blaschke a κ z) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rotate, mul_pow, inv_pow]
    field_simp
  have e4 : ∀ y : ℕ → ℂ, taylorPoly N y (κ * z) = taylorPoly N (rotate κ y) z := by
    intro y
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [rotate, mul_pow]; ring
  simp only [Function.comp, e1, e2, e3, e4]


/-! ### The chain of quadratic steps -/

/-- The vector `x` holds the Taylor coefficients up to order `N` of `taylorPoly N x₀ (ω z) + ℓ z`,
where `ω z = α * z * exp (ℓ z)` near `0`. For `x₀ = 0` these are the coefficients of `ℓ`. -/
private def HasLogCoeffs (N : ℕ) (x₀ : ℕ → ℂ) (ω : ℂ → ℂ) (α : ℝ) (x : ℕ → ℂ) : Prop :=
  ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ 0 ∧ ℓ 0 = 0 ∧ (∀ᶠ z in 𝓝 0, ω z = α * z * Complex.exp (ℓ z)) ∧
    (fun z => taylorPoly N x₀ (ω z) + ℓ z - taylorPoly N x z) =O[𝓝 0] fun z => z ^ (N + 1)

private theorem blaschke_eq_exp {a : ℝ} (ha0 : a ≠ 0) (κ : ℂ) :
    ∀ᶠ z : ℂ in 𝓝 0, blaschke a κ z = a * z * Complex.exp (blaschkeLog a κ z) := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, 1 - κ * z / a ≠ 0 := by
    have : ContinuousAt (fun z : ℂ => 1 - κ * z / a) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  have h2 : ∀ᶠ z : ℂ in 𝓝 0, 1 - a * κ * z ≠ 0 := by
    have : ContinuousAt (fun z : ℂ => 1 - a * κ * z) 0 := by fun_prop
    exact this.eventually_ne (by simp)
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  filter_upwards [h1, h2] with z hz1 hz2
  rw [blaschkeLog, Complex.exp_sub, Complex.exp_log hz1, Complex.exp_log hz2, blaschke]
  field_simp

private theorem analyticAt_blaschkeLog (a : ℝ) (κ : ℂ) : AnalyticAt ℂ (blaschkeLog a κ) 0 := by
  have h1 : AnalyticAt ℂ (fun z : ℂ => 1 - κ * z / a) 0 := by fun_prop
  have h2 : AnalyticAt ℂ (fun z : ℂ => 1 - a * κ * z) 0 := by fun_prop
  exact (h1.clog (by simp)).sub (h2.clog (by simp))

private theorem IsUnivalentSelfMap.analyticAt {ω : ℂ → ℂ} {α : ℝ} (h : IsUnivalentSelfMap ω α) :
    AnalyticAt ℂ ω 0 :=
  h.differentiableOn.analyticAt (ball_mem_nhds 0 one_pos)

/-- The coefficients for `ω = s ∘ ω₁`, with a quadratic Blaschke product `s`, are those for `ω₁`
that start from the result of the step `s`. -/
private theorem HasLogCoeffs.step {N : ℕ} {x₀ x : ℕ → ℂ} {ω ω₁ : ℂ → ℂ} {α a : ℝ} (ha0 : a ≠ 0)
    {κ : ℂ} (hκ : ‖κ‖ = 1) (h₁ : IsUnivalentSelfMap ω₁ (α / a))
    (h : ∀ z ∈ ball (0 : ℂ) 1, ω z = blaschke a κ (ω₁ z))
    (hp : HasLogCoeffs N (rotate κ (coeffStep N a (rotate κ⁻¹ x₀))) ω₁ (α / a) x) :
    HasLogCoeffs N x₀ ω α x := by
  obtain ⟨ℓ₁, hℓa, hℓ0, hℓe, hℓj⟩ := hp
  have hω₁t : Tendsto ω₁ (𝓝 0) (𝓝 0) := by
    have := h₁.analyticAt.continuousAt.tendsto
    rwa [h₁.map_zero] at this
  have hball : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := ball_mem_nhds 0 one_pos
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  refine ⟨fun z => ℓ₁ z + blaschkeLog a κ (ω₁ z), ?_, ?_, ?_, ?_⟩
  · exact hℓa.add ((analyticAt_blaschkeLog a κ).fun_comp_of_eq h₁.analyticAt h₁.map_zero)
  · simp [hℓ0, h₁.map_zero, blaschkeLog]
  · filter_upwards [hball, hℓe, hω₁t.eventually (blaschke_eq_exp ha0 κ)] with z hz h2 h3
    rw [h z hz, h3, Complex.exp_add]
    nth_rw 1 [h2]
    push_cast; field_simp
  · have h2 : ω₁ =O[𝓝 0] fun z => z := by
      have := h₁.hasDerivAt.isBigO_sub
      simpa [h₁.map_zero] using this
    have h3 := ((step_jet N a hκ x₀).comp_tendsto hω₁t).trans (h2.pow (N + 1))
    refine (h3.add hℓj).congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [hball] with z hz
    rw [h z hz]
    simp only [Function.comp]; ring

/-- An analytic function differs from its Taylor polynomial of degree `N` by `O (z ^ (N + 1))`. -/
private theorem taylor_jet {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (N : ℕ) :
    (fun z => G z - taylorPoly N (fun k => iteratedDeriv k G 0 / (k.factorial : ℂ)) z)
      =O[𝓝 0] fun z => z ^ (N + 1) := by
  have h := hG.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (N + 1)
  have h2 : (fun y : ℂ => ‖y‖ ^ (N + 1)) =O[𝓝 0] fun z => z ^ (N + 1) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    simp
  refine (h.trans h2).congr_left fun z => ?_
  simp [taylorPoly, FormalMultilinearSeries.partialSum, mul_comm]

/-- Uniform continuity of the weighted sum on bounded sets of vectors. -/
private theorem milinSum_uniform {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a)
    {t₀ B ε : ℝ} (ht₀ : 0 < t₀) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℕ → ℂ, ∀ t : ℝ, 0 ≤ t → t < η →
      (∀ k ≤ N, ‖x k‖ ≤ B) → (∀ k ≤ N, ‖y k - x k‖ < η) →
        milinSum N τ t₀ y ≤ milinSum N τ (t₀ + t) x + ε := by
  set f : ℝ × (Fin (N + 1) → ℂ) → ℝ := fun p => milinSum N τ p.1 (extendZero p.2) with hf
  set K : Set (ℝ × (Fin (N + 1) → ℂ)) := Set.Icc t₀ (t₀ + 1) ×ˢ closedBall 0 (|B| + 1) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hfc : ContinuousOn f K := by
    have h1 : ∀ k, ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℂ) => τ k p.1) K := fun k =>
      (h.contDiffOn k).continuousOn.comp continuousOn_fst fun p hp => lt_of_lt_of_le ht₀ hp.1.1
    have h2 : ∀ k, Continuous (fun p : ℝ × (Fin (N + 1) → ℂ) => extendZero p.2 k) := by
      intro k; unfold extendZero; split_ifs <;> fun_prop
    have h3 : ∀ k : ℕ, ContinuousOn (fun p : ℝ × (Fin (N + 1) → ℂ) =>
        (k : ℝ) * ‖extendZero p.2 k‖ ^ 2 - 4 / k) K := fun k =>
      ((continuous_const.mul ((h2 k).norm.pow 2)).sub continuous_const).continuousOn
    exact continuousOn_finsetSum _ fun k _ => (h1 k).mul (h3 k)
  have hu := hKc.uniformContinuousOn_of_continuous hfc
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hu⟩ := hu ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun x y t ht0 ht hx hy => ?_⟩
  have hext : ∀ (x : ℕ → ℂ), ∀ k ≤ N, extendZero (fun i : Fin (N + 1) => x i) k = x k := by
    intro x k hk; simp [extendZero, Nat.lt_succ_of_le hk]
  have hB : B ≤ |B| := le_abs_self B
  have hB0 : 0 ≤ |B| + 1 := by positivity
  have h1 : ((t₀, fun i : Fin (N + 1) => y i) : ℝ × (Fin (N + 1) → ℂ)) ∈ K := by
    refine ⟨⟨le_rfl, by simp⟩, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB0]
    intro i
    have e1 := hy i (by omega)
    have e2 := hx i (by omega)
    have e3 := norm_add_le (x i) (y i - x i)
    have e4 : min δ 1 ≤ 1 := min_le_right _ _
    simp only [add_sub_cancel] at e3
    linarith
  have h2 : ((t₀ + t, fun i : Fin (N + 1) => x i) : ℝ × (Fin (N + 1) → ℂ)) ∈ K := by
    have e4 : min δ 1 ≤ 1 := min_le_right _ _
    refine ⟨⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hB0]
    intro i
    have e2 := hx i (by omega)
    linarith
  have h3 := hu _ h1 _ h2 (by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [Real.dist_eq]
      simp only [sub_add_cancel_left, abs_neg, abs_of_nonneg ht0]
      exact ht.trans_le (min_le_left _ _)
    · rw [dist_pi_lt_iff hδ]
      intro i
      rw [dist_eq_norm]
      exact (hy i (by omega)).trans_le (min_le_left _ _))
  simp only [hf] at h3
  rw [milinSum_congr τ t₀ fun k hk => hext y k (Finset.mem_Icc.mp hk).2,
    milinSum_congr τ (t₀ + t) fun k hk => hext x k (Finset.mem_Icc.mp hk).2, Real.dist_eq] at h3
  linarith [le_abs_self (milinSum N τ t₀ y - milinSum N τ (t₀ + t) x)]

private theorem norm_pow_sub_pow_le {u v : ℂ} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (j : ℕ) :
    ‖u ^ j - v ^ j‖ ≤ j * ‖u - v‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : u ^ (j + 1) - v ^ (j + 1) = u ^ j * (u - v) + (u ^ j - v ^ j) * v := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖u‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    have h2 : ‖u‖ ^ j * ‖u - v‖ ≤ 1 * ‖u - v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have h3 : ‖u ^ j - v ^ j‖ * ‖v‖ ≤ ‖u ^ j - v ^ j‖ * 1 :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    push_cast; linarith

/-- A univalent self-map with `-log α ≤ T` moves the vector of coefficients by at most `C * T`. -/
private theorem last_step_aux (N : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ω : ℂ → ℂ) (α : ℝ), IsUnivalentSelfMap ω α → ∀ T : ℝ, 0 < T → T ≤ 1 / 2 → -Real.log α ≤ T →
      ∀ x₀ : ℕ → ℂ, (∀ k ≤ N, ‖x₀ k‖ ≤ B) →
        ∃ x, HasLogCoeffs N x₀ ω α x ∧ ∀ k ≤ N, ‖x k - x₀ k‖ ≤ C * T := by
  refine ⟨2 ^ N * (∑ j ∈ range (N + 1), B * (j * 5) + 2), by positivity, ?_⟩
  intro ω α h T hT0 hT1 hT x₀ hx₀
  obtain ⟨ℓ, hℓd, hℓ0, hℓe, hℓb⟩ := h.exists_log
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  set g : ℂ → ℂ := fun z => taylorPoly N x₀ (ω z) + ℓ z - taylorPoly N x₀ z with hg
  have hQd : DifferentiableOn ℂ (fun z => taylorPoly N x₀ (ω z)) (ball 0 1) := by
    unfold taylorPoly
    exact DifferentiableOn.fun_sum fun j _ => (h.differentiableOn.fun_pow j).const_mul _
  have hQd' : DifferentiableOn ℂ (fun z => taylorPoly N x₀ z) (ball 0 1) := by
    unfold taylorPoly; fun_prop
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (hQd.fun_add hℓd).fun_sub hQd'
  set M : ℝ := (∑ j ∈ range (N + 1), B * (j * 5) + 2) * T with hM
  have hgb : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ M := by
    intro z hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (by linarith)
    have h1 := hℓb T hT0 hT z hz
    have h2 : ‖Complex.exp (ℓ z) - 1‖ ≤ 2 * ‖ℓ z‖ :=
      Complex.norm_exp_sub_one_le (by linarith)
    have hα1 := h.le_one
    have h3 : 1 - α ≤ T := by linarith [Real.log_le_sub_one_of_pos h.deriv_pos]
    have h4 : ‖ω z - z‖ ≤ 5 * T := by
      have e : ω z - z = z * (α * (Complex.exp (ℓ z) - 1) + ((α - 1 : ℝ) : ℂ)) := by
        rw [hℓe z hz1]; push_cast; ring
      rw [e, norm_mul]
      have e2 : ‖(α : ℂ) * (Complex.exp (ℓ z) - 1) + ((α - 1 : ℝ) : ℂ)‖ ≤ 5 * T := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos h.deriv_pos, abs_of_nonpos (by linarith)]
        have : α * ‖Complex.exp (ℓ z) - 1‖ ≤ 1 * ‖Complex.exp (ℓ z) - 1‖ :=
          mul_le_mul_of_nonneg_right hα1 (norm_nonneg _)
        linarith
      calc ‖z‖ * _ ≤ 1 * (5 * T) := mul_le_mul (by linarith) e2 (norm_nonneg _) zero_le_one
        _ = 5 * T := one_mul _
    have h5 : ‖ω z‖ ≤ 1 := (mem_ball_zero_iff.mp (h.mapsTo hz1)).le
    have e : g z = ∑ j ∈ range (N + 1), x₀ j * (ω z ^ j - z ^ j) + ℓ z := by
      simp only [hg, taylorPoly, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h6 : ‖∑ j ∈ range (N + 1), x₀ j * (ω z ^ j - z ^ j)‖ ≤
        ∑ j ∈ range (N + 1), B * (j * 5) * T := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul]
      have h7 := norm_pow_sub_pow_le h5 (by linarith : ‖z‖ ≤ 1) j
      have h8 : (j : ℝ) * ‖ω z - z‖ ≤ j * (5 * T) := mul_le_mul_of_nonneg_left h4 (by positivity)
      calc ‖x₀ j‖ * ‖ω z ^ j - z ^ j‖ ≤ B * (j * (5 * T)) :=
            mul_le_mul (hx₀ j (by have := Finset.mem_range.mp hj; omega)) (h7.trans h8)
              (norm_nonneg _) hB
        _ = B * (j * 5) * T := by ring
    rw [hM, add_mul, Finset.sum_mul]
    linarith
  have hga : AnalyticAt ℂ g 0 := hgd.analyticAt hball
  have hj := taylor_jet hga N
  set y : ℕ → ℂ := fun k => iteratedDeriv k g 0 / (k.factorial : ℂ) with hy
  refine ⟨fun k => x₀ k + y k, ⟨ℓ, hℓd.analyticAt hball, hℓ0,
    eventually_of_mem hball hℓe, ?_⟩, ?_⟩
  · refine hj.congr_left fun z => ?_
    simp only [hg, taylorPoly, add_mul, Finset.sum_add_distrib]; ring
  · intro k hk
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2)
      (C := M) (f := g) k (by norm_num) (DifferentiableOn.diffContOnCl (by
        rw [closure_ball _ (by norm_num)]
        exact hgd.mono (closedBall_subset_ball (by norm_num))))
      (fun z hz => hgb z (mem_sphere_zero_iff_norm.mp hz).le)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgb 0 (by simp))
    have hfac : (0 : ℝ) < k.factorial := by positivity
    simp only [add_sub_cancel_left, hy, norm_div, Complex.norm_natCast]
    rw [div_le_iff₀ hfac]
    refine h1.trans ?_
    have h2 : (2 : ℝ) ^ k ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) hk
    have h3 : (k.factorial : ℝ) * M / (1 / 2) ^ k = 2 ^ k * M * k.factorial := by
      rw [one_div, inv_pow, div_inv_eq_mul]; ring
    rw [h3, show (2 : ℝ) ^ N * (∑ j ∈ range (N + 1), B * (j * 5) + 2) * T = 2 ^ N * M by
      rw [hM]; ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hM0) hfac.le

/-- A univalent self-map with `α` close to `1` increases the weighted sum by at most `ε`. -/
private theorem last_step {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a) {t₀ B ε : ℝ}
    (ht₀ : 0 < t₀) (hB : 0 ≤ B) (hε : 0 < ε) : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (ω : ℂ → ℂ) (α : ℝ), IsUnivalentSelfMap ω α → r₀ ≤ α → ∀ x₀ : ℕ → ℂ, (∀ k ≤ N, ‖x₀ k‖ ≤ B) →
        ∃ x, HasLogCoeffs N x₀ ω α x ∧
          milinSum N τ t₀ x ≤ milinSum N τ (t₀ - Real.log α) x₀ + ε := by
  obtain ⟨η, hη, hphi⟩ := milinSum_uniform h (B := B) ht₀ hε
  obtain ⟨C, hC, hlast⟩ := last_step_aux N hB
  set T : ℝ := min (1 / 2) (η / (2 * (C + 1))) with hT
  have hT0 : 0 < T := lt_min (by norm_num) (by positivity)
  have hT1 : T ≤ 1 / 2 := min_le_left _ _
  have hTη : T * (2 * (C + 1)) ≤ η := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hTlt : T < η := by nlinarith
  have hCT : C * T < η := by nlinarith
  refine ⟨Real.exp (-T), Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith, ?_⟩
  intro ω α hω hα x₀ hx₀
  have hlog : -Real.log α ≤ T := by
    have := (Real.le_log_iff_exp_le hω.deriv_pos).mpr hα
    linarith
  obtain ⟨x, hx, hxd⟩ := hlast ω α hω T hT0 hT1 hlog x₀ hx₀
  refine ⟨x, hx, ?_⟩
  have h1 : 0 ≤ -Real.log α := by linarith [Real.log_nonpos hω.deriv_pos.le hω.le_one]
  have := hphi x₀ x (-Real.log α) h1 (by linarith) hx₀ fun k hk => (hxd k hk).trans_lt hCT
  rwa [← sub_eq_add_neg] at this

private theorem norm_rotate {κ : ℂ} (hκ : ‖κ‖ = 1) (x : ℕ → ℂ) (k : ℕ) :
    ‖rotate κ x k‖ = ‖x k‖ := by
  simp [rotate, hκ]

private theorem milinSum_rotate {N : ℕ} (τ : ℕ → ℝ → ℝ) (t : ℝ) {κ : ℂ} (hκ : ‖κ‖ = 1) (x : ℕ → ℂ) :
    milinSum N τ t (rotate κ x) = milinSum N τ t x := by
  simp only [milinSum, norm_rotate hκ]

/-- The derivative `2 √r / (1 + r)` of the quadratic Blaschke product tends to `1` as `r → 1`. -/
private theorem exists_radius {r₀ ε : ℝ} (hr₀ : r₀ < 1) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r₀ ≤ r ∧ r < 1 ∧ -Real.log (2 * √r / (1 + r)) ≤ ε := by
  have hc : ContinuousAt (fun r : ℝ => -Real.log (2 * √r / (1 + r))) 1 := by
    have h1 : ContinuousAt (fun r : ℝ => 2 * √r / (1 + r)) 1 := by
      fun_prop (disch := norm_num)
    exact (h1.log (by norm_num)).neg
  have h0 : (fun r : ℝ => -Real.log (2 * √r / (1 + r))) 1 < ε := by
    have : (2 * √(1 : ℝ) / (1 + 1)) = 1 := by rw [Real.sqrt_one]; norm_num
    simp only [this, Real.log_one, neg_zero]; exact hε
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), -Real.log (2 * √r / (1 + r)) < ε :=
    (hc.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), max r₀ 0 < r ∧ r < 1 :=
    eventually_of_mem (Ioo_mem_nhdsLT (max_lt hr₀ one_pos)) fun r hr => hr
  obtain ⟨r, h3, h4, h5⟩ := (h1.and h2).exists
  exact ⟨r, (le_max_right _ _).trans_lt h4, ((le_max_left _ _).trans_lt h4).le, h5, h3.le⟩

/-- The estimate for `ω` by induction on a bound `M` for the number of quadratic steps, with `T₀` a
bound for `-log α` and a bound for the coefficients that grows from step to step. -/
private theorem chain_aux {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a) {t₀ ε : ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε) (T₀ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℝ, 0 < d → ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧
      ∀ M : ℕ, ∀ (ω : ℂ → ℂ) (α : ℝ), IsUnivalentSelfMap ω α →
        -Real.log α ≤ M * δ → -Real.log α ≤ T₀ → ∀ x₀ : ℕ → ℂ,
          (∀ k ≤ N, ‖x₀ k‖ + 1 ≤ Real.exp (K * (T₀ + Real.log α))) →
          ∃ x, HasLogCoeffs N x₀ ω α x ∧
            milinSum N τ t₀ x ≤ milinSum N τ (t₀ - Real.log α) x₀ + C * δ * (-Real.log α) + ε := by
  obtain ⟨K, hK, hgrow⟩ := growth N
  set B : ℝ := Real.exp (K * T₀) with hB
  have hB0 : 0 ≤ B := (Real.exp_pos _).le
  obtain ⟨C, hC, hone⟩ := one_step h (T := t₀ + T₀) (B := B) ht₀
  obtain ⟨r₀, hr₀0, hr₀1, hlast⟩ := last_step h (B := B) ht₀ hB0 hε
  refine ⟨K, hK, C, hC, fun d hd => ?_⟩
  obtain ⟨r, hr0, hr₀r, hr1, hrd⟩ := exists_radius hr₀1 (lt_min hd one_pos)
  set A : ℝ := 2 * √r / (1 + r) with hA
  have hA0 : 0 < A := by have := Real.sqrt_pos.mpr hr0; positivity
  have hA1 : A < 1 := by
    rw [hA, div_lt_one (by linarith)]
    have h1 : √r < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
    have h2 : √r ^ 2 = r := Real.sq_sqrt hr0.le
    nlinarith [sq_nonneg (1 - √r), mul_pos (sub_pos.mpr h1) (sub_pos.mpr h1)]
  set δ : ℝ := -Real.log A with hδ
  have hδ0 : 0 < δ := by have := Real.log_neg hA0 hA1; linarith
  have hδ1 : δ ≤ 1 := hrd.trans (min_le_right _ _)
  have hAδ : Real.exp (-δ) = A := by rw [hδ, neg_neg, Real.exp_log hA0]
  have hbd : ∀ (α : ℝ), 0 < α → α ≤ 1 → ∀ x₀ : ℕ → ℂ,
      (∀ k ≤ N, ‖x₀ k‖ + 1 ≤ Real.exp (K * (T₀ + Real.log α))) → ∀ k ≤ N, ‖x₀ k‖ ≤ B := by
    intro α hα0 hα1 x₀ hx₀ k hk
    have h1 := hx₀ k hk
    have h2 : Real.exp (K * (T₀ + Real.log α)) ≤ B := by
      rw [hB, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_nonpos hα0.le hα1]) hK
    linarith
  have hfin : ∀ (ω : ℂ → ℂ) (α : ℝ), IsUnivalentSelfMap ω α → r₀ ≤ α → ∀ x₀ : ℕ → ℂ,
      (∀ k ≤ N, ‖x₀ k‖ + 1 ≤ Real.exp (K * (T₀ + Real.log α))) →
          ∃ x, HasLogCoeffs N x₀ ω α x ∧
            milinSum N τ t₀ x ≤ milinSum N τ (t₀ - Real.log α) x₀ + C * δ * (-Real.log α) + ε := by
    intro ω α hω hα x₀ hx₀
    obtain ⟨x, hx, hxε⟩ := hlast ω α hω hα x₀ (hbd α hω.deriv_pos hω.le_one x₀ hx₀)
    refine ⟨x, hx, hxε.trans ?_⟩
    have h1 : 0 ≤ C * δ * (-Real.log α) :=
      mul_nonneg (mul_nonneg hC hδ0.le) (by linarith [Real.log_nonpos hω.deriv_pos.le hω.le_one])
    linarith
  refine ⟨δ, hδ0, hrd.trans (min_le_left _ _), fun M => ?_⟩
  induction M with
  | zero =>
    intro ω α hω hM hT x₀ hx₀
    refine hfin ω α hω ?_ x₀ hx₀
    have h1 : 0 ≤ Real.log α := by simpa using hM
    have h2 : 1 ≤ α := (Real.log_nonneg_iff hω.deriv_pos).mp h1
    linarith
  | succ M ih =>
    intro ω α hω hM hT x₀ hx₀
    by_cases hsub : ball 0 r ⊆ ω '' ball 0 1
    · exact hfin ω α hω (hr₀r.trans (hω.le_deriv_of_ball_subset_image hsub)) x₀ hx₀
    obtain ⟨w, hw, hw'⟩ := hω.exists_norm_eq_notMem_image hr0 hsub
    obtain ⟨κ, hκ, ω₁, hω₁, heq⟩ := hω.exists_eq_quadratic hr0 hr1 hA hw hw'
    have hκ' : ‖κ⁻¹‖ = 1 := by rw [norm_inv, hκ, inv_one]
    have hlog : Real.log (α / A) = Real.log α + δ := by
      rw [Real.log_div hω.deriv_pos.ne' hA0.ne', hδ]; ring
    have hlog0 : 0 ≤ -Real.log (α / A) := by
      linarith [Real.log_nonpos hω₁.deriv_pos.le hω₁.le_one]
    set x₁ : ℕ → ℂ := rotate κ (coeffStep N A (rotate κ⁻¹ x₀)) with hx₁
    have hB' : 0 ≤ Real.exp (K * (T₀ + Real.log α)) - 1 := by
      have := hx₀ 0 (Nat.zero_le _)
      linarith [norm_nonneg (x₀ 0)]
    have hx₁b : ∀ k ≤ N, ‖x₁ k‖ + 1 ≤ Real.exp (K * (T₀ + Real.log (α / A))) := by
      intro k hk
      rw [hx₁, norm_rotate hκ, ← hAδ]
      have h1 := hgrow δ ⟨hδ0.le, hδ1⟩ (rotate κ⁻¹ x₀) _ hB' (fun k hk => by
        rw [norm_rotate hκ']; linarith [hx₀ k hk]) k hk
      refine h1.trans ?_
      rw [sub_add_cancel, hAδ, hlog]
      have h2 : 1 + K * δ ≤ Real.exp (K * δ) := by linarith [Real.add_one_le_exp (K * δ)]
      calc (1 + K * δ) * Real.exp (K * (T₀ + Real.log α))
          ≤ Real.exp (K * δ) * Real.exp (K * (T₀ + Real.log α)) :=
            mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ = Real.exp (K * (T₀ + (Real.log α + δ))) := by rw [← Real.exp_add]; ring_nf
    obtain ⟨x, hx, hxε⟩ := ih ω₁ (α / A) hω₁ (by push_cast at hM; rw [hlog]; linarith)
      (by rw [hlog]; linarith) x₁ hx₁b
    refine ⟨x, HasLogCoeffs.step hA0.ne' hκ hω₁ heq hx, hxε.trans ?_⟩
    have h1 := hone (t₀ - Real.log (α / A)) ⟨by linarith, by rw [hlog]; linarith⟩ δ
      ⟨hδ0.le, hδ1⟩ (rotate κ⁻¹ x₀) (fun k hk => by
        rw [norm_rotate hκ']; exact hbd α hω.deriv_pos hω.le_one x₀ hx₀ k hk)
    rw [hAδ, milinSum_rotate τ _ hκ', hlog] at h1
    have e1 : t₀ - (Real.log α + δ) + δ = t₀ - Real.log α := by ring
    rw [e1] at h1
    rw [hx₁, milinSum_rotate τ _ hκ, hlog]
    have e2 : C * δ * (-(Real.log α + δ)) = C * δ * (-Real.log α) - C * δ ^ 2 := by ring
    linarith

/-- The weighted sum of the logarithmic coefficients of a univalent self-map is at most `ε`. -/
private theorem chain {N : ℕ} {τ a : ℕ → ℝ → ℝ} (h : IsMilinWeights N τ a) {t₀ ε : ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε) {ω : ℂ → ℂ} {α : ℝ} (hω : IsUnivalentSelfMap ω α) :
    ∃ x, HasLogCoeffs N 0 ω α x ∧ milinSum N τ t₀ x ≤ ε := by
  have hT₀ : 0 ≤ -Real.log α := by linarith [Real.log_nonpos hω.deriv_pos.le hω.le_one]
  obtain ⟨K, hK, C, hC, hch⟩ := chain_aux h ht₀ (half_pos hε) (-Real.log α)
  obtain ⟨δ, hδ0, hδd, hM⟩ := hch (ε / (2 * (C * (-Real.log α) + 1))) (by positivity)
  obtain ⟨M, hMle⟩ := exists_nat_ge (-Real.log α / δ)
  obtain ⟨x, hx, hxε⟩ := hM M ω α hω (by rwa [div_le_iff₀ hδ0] at hMle) le_rfl 0
    (fun k _ => by simp)
  refine ⟨x, hx, hxε.trans ?_⟩
  have h1 : milinSum N τ (t₀ - Real.log α) 0 ≤ 0 := by
    refine Finset.sum_nonpos fun k hk => ?_
    have h2 := h.weight_nonneg k (t₀ - Real.log α) (by linarith)
    refine mul_nonpos_of_nonneg_of_nonpos h2 ?_
    simp only [Pi.zero_apply, norm_zero]
    have : (0 : ℝ) ≤ 4 / k := by positivity
    linarith
  have h2 : C * δ * (-Real.log α) ≤ ε / 2 := by
    have h3 : 0 ≤ C * (-Real.log α) := mul_nonneg hC hT₀
    rw [le_div_iff₀ (by positivity)] at hδd
    nlinarith
  linarith


/-! ### Uniqueness of the coefficients and the inequality -/

private theorem continuous_taylorPoly (N : ℕ) (c : ℕ → ℂ) : Continuous (taylorPoly N c) := by
  unfold taylorPoly; fun_prop

private theorem taylorPoly_zero (N : ℕ) (c : ℕ → ℂ) : taylorPoly N c 0 = c 0 := by
  rw [taylorPoly, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro j _; simp

private theorem taylorPoly_succ (N : ℕ) (c : ℕ → ℂ) (z : ℂ) :
    taylorPoly (N + 1) c z = z * taylorPoly N (fun j => c (j + 1)) z + c 0 := by
  rw [taylorPoly, Finset.sum_range_succ', taylorPoly, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · simp

/-- A polynomial of degree at most `N` that is `O (z ^ (N + 1))` at `0` is zero. -/
private theorem coeff_eq_zero_of_isBigO (N : ℕ) (c : ℕ → ℂ)
    (h : taylorPoly N c =O[𝓝[≠] 0] fun z => z ^ (N + 1)) : ∀ k ≤ N, c k = 0 := by
  have h0 : ∀ (N : ℕ) (c : ℕ → ℂ), taylorPoly N c =O[𝓝[≠] 0] (fun z => z ^ (N + 1)) → c 0 = 0 := by
    intro N c h
    have h1 : Tendsto (taylorPoly N c) (𝓝[≠] 0) (𝓝 (c 0)) := by
      rw [← taylorPoly_zero N c]
      exact ((continuous_taylorPoly N c).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z : ℂ => z ^ (N + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have := ((continuous_pow (N + 1)).tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    exact tendsto_nhds_unique h1 (h.trans_tendsto h2)
  induction N generalizing c with
  | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact h0 0 c h
  | succ N ih =>
    have hc0 := h0 (N + 1) c h
    have h3 : taylorPoly N (fun j => c (j + 1)) =O[𝓝[≠] 0] fun z => z ^ (N + 1) := by
      obtain ⟨C, hC⟩ := h.bound
      refine IsBigO.of_bound C ?_
      filter_upwards [hC, self_mem_nhdsWithin] with z hz hz0
      have hz1 : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      rw [taylorPoly_succ, hc0, add_zero, norm_mul, norm_pow, pow_succ] at hz
      rw [norm_pow]
      have : ‖z‖ * ‖taylorPoly N (fun j => c (j + 1)) z‖ ≤ ‖z‖ * (C * ‖z‖ ^ (N + 1)) := by
        linarith
      exact le_of_mul_le_mul_left this hz1
    intro k hk
    rcases k with _ | k
    · exact hc0
    · exact ih _ h3 k (by omega)

private theorem taylorPoly_sub (N : ℕ) (c d : ℕ → ℂ) (z : ℂ) :
    taylorPoly N c z - taylorPoly N d z = taylorPoly N (fun k => c k - d k) z := by
  simp only [taylorPoly, ← Finset.sum_sub_distrib, sub_mul]

private theorem coeff_unique {N : ℕ} {G : ℂ → ℂ} {c d : ℕ → ℂ}
    (hc : (fun z => G z - taylorPoly N c z) =O[𝓝 0] fun z => z ^ (N + 1))
    (hd : (fun z => G z - taylorPoly N d z) =O[𝓝 0] fun z => z ^ (N + 1)) : ∀ k ≤ N, c k = d k := by
  have h1 := ((hd.sub hc).congr_left fun z => by
    change G z - taylorPoly N d z - (G z - taylorPoly N c z) = taylorPoly N (fun k => c k - d k) z
    rw [← taylorPoly_sub]; ring).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  intro k hk
  exact sub_eq_zero.mp (coeff_eq_zero_of_isBigO N _ h1 k hk)

private theorem HasLogCoeffs.unique {N : ℕ} {x₀ x y : ℕ → ℂ} {ω : ℂ → ℂ} {α : ℝ} (hα : α ≠ 0)
    (hx : HasLogCoeffs N x₀ ω α x) (hy : HasLogCoeffs N x₀ ω α y) : ∀ k ≤ N, x k = y k := by
  obtain ⟨ℓ, hℓa, hℓ0, hℓe, hℓj⟩ := hx
  obtain ⟨m, hma, hm0, hme, hmj⟩ := hy
  have hsmall : ∀ {g : ℂ → ℂ}, AnalyticAt ℂ g 0 → g 0 = 0 →
      ∀ᶠ z in 𝓝 0, Complex.log (Complex.exp (g z)) = g z := by
    intro g hg hg0
    have h1 : ContinuousAt (fun z => |(g z).im|) 0 :=
      (Complex.continuous_im.continuousAt.comp hg.continuousAt).abs
    have h2 : ∀ᶠ z in 𝓝 0, |(g z).im| < Real.pi :=
      h1.eventually_lt continuousAt_const (by simp [hg0, Real.pi_pos])
    filter_upwards [h2] with z hz
    rw [abs_lt] at hz
    exact Complex.log_exp hz.1 hz.2.le
  have heq : ℓ =ᶠ[𝓝 0] m := by
    filter_upwards [hℓe, hme, hsmall hℓa hℓ0, hsmall hma hm0] with z h1 h2 h3 h4
    by_cases hz : z = 0
    · rw [hz, hℓ0, hm0]
    · have h5 : (α : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hα) hz
      have h6 := mul_left_cancel₀ h5 (h1.symm.trans h2)
      rw [← h3, h6, h4]
  refine coeff_unique (G := fun z => taylorPoly N x₀ (ω z) + ℓ z) hℓj
    (hmj.congr' ?_ (EventuallyEq.refl _ _))
  filter_upwards [heq] with z hz
  rw [hz]

/-- The inequality for a vector that holds the coefficients of `ℓ`. -/
private theorem milin_selfMap {N : ℕ} {ω : ℂ → ℂ} {α : ℝ} (hω : IsUnivalentSelfMap ω α) {x : ℕ → ℂ}
    (hx : HasLogCoeffs N 0 ω α x) :
    ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) * (k * ‖x k‖ ^ 2 - 4 / k) ≤ 0 := by
  obtain ⟨τ, a, h⟩ := exists_isMilinWeights N
  have h1 : ∀ t : ℝ, 0 < t → milinSum N τ t x ≤ 0 := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨y, hy, hyε⟩ := chain h ht hε hω
    rw [zero_add, milinSum_congr τ t fun k hk =>
      HasLogCoeffs.unique hω.deriv_pos.ne' hx hy k (Finset.mem_Icc.mp hk).2]
    exact hyε
  have h2 : Tendsto (fun t => milinSum N τ t x) (𝓝[>] 0)
      (𝓝 (∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) * (k * ‖x k‖ ^ 2 - 4 / k))) :=
    tendsto_finsetSum _ fun k hk => (h.tendsto k hk).mul_const _
  exact le_of_tendsto h2 (eventually_of_mem self_mem_nhdsWithin fun t ht => h1 t ht)

/-- **Milin's inequality for bounded univalent functions.** Let $\mathbb{D}$ be the open unit disc
in $\mathbb{C}$, and let $\omega$ be holomorphic and injective on $\mathbb{D}$, with values in
$\mathbb{D}$, $\omega(0) = 0$ and $\omega'(0) = \alpha > 0$. Let $\ell$ be analytic at $0$ with
$\ell(0) = 0$ and $\omega(z) = \alpha z e^{\ell(z)}$ for all $z$ near $0$, and let
$c_k = \ell^{(k)}(0)/k!$ be its Taylor coefficients at $0$. Then for every natural number $N$,
$$\sum_{k=1}^{N} (N + 1 - k)\Bigl(k\,|c_k|^2 - \frac{4}{k}\Bigr) \le 0.$$

Source: the inequality for every normalized univalent function is credited to L. de Branges, *A
proof of the Bieberbach conjecture*, Acta Math. 154 (1985), 137–152 (not read; unverified); the
proof for bounded functions is derived here. -/
theorem IsUnivalentSelfMap.sum_logCoeff_nonpos {ω ℓ : ℂ → ℂ} {α : ℝ} (hω : IsUnivalentSelfMap ω α)
    (hℓ : AnalyticAt ℂ ℓ 0) (hℓ0 : ℓ 0 = 0)
    (hωℓ : ∀ᶠ z in 𝓝 0, ω z = α * z * Complex.exp (ℓ z)) (N : ℕ) :
    ∑ k ∈ Icc 1 N, ((N : ℝ) + 1 - k) *
      (k * ‖iteratedDeriv k ℓ 0 / (k.factorial : ℂ)‖ ^ 2 - 4 / k) ≤ 0 := by
  refine milin_selfMap hω (x := fun k => iteratedDeriv k ℓ 0 / (k.factorial : ℂ))
    ⟨ℓ, hℓ, hℓ0, hωℓ, ?_⟩
  refine (taylor_jet hℓ N).congr_left fun z => ?_
  have : taylorPoly N (0 : ℕ → ℂ) (ω z) = 0 := by simp [taylorPoly]
  rw [this, zero_add]

end MathlibExt.Analysis.Complex.MilinInequality
