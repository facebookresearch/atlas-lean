/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.TaylorSeries
import MathlibExt.Analysis.Complex.EntireSublinearGrowthConstant
import MathlibExt.Analysis.Complex.LogNormCircleAverage

/-!
# Borel's theorem on zero-free entire functions

Complex differentiable functions on a complex normed space that have no zeros, and no two of which
are proportional, are linearly independent over `ℂ`.

## Main results

* `Complex.linearIndependent_of_differentiable_of_ne_zero`
-/

open Filter Metric Real Set Topology

public section

namespace Complex

/-! ### Entire functions and the circle mean of the positive part of the real part -/

/-- A zero-free entire function is the exponential of an entire function. -/
private theorem exists_eq_cexp {u : ℂ → ℂ} (hu : Differentiable ℂ u) (h0 : ∀ z, u z ≠ 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ z, u z = cexp (f z) := by
  obtain ⟨G, hG⟩ := (hu.deriv.div hu h0).isExactOn_univ
  have hG' : ∀ z, HasDerivAt G (deriv u z / u z) z := fun z => hG z (mem_univ z)
  obtain ⟨c, hc, h⟩ := (logDeriv_eqOn_iff (g := fun z => cexp (G z)) hu.differentiableOn
    (fun z _ => (hG' z).cexp.differentiableAt.differentiableWithinAt) isOpen_univ
    isPreconnected_univ (fun z _ => exp_ne_zero _) fun z _ => h0 z).1 fun z _ => by
      simp [logDeriv_apply, (hG' z).cexp.deriv]
  refine ⟨fun z => log c + G z, fun z => ((hG' z).const_add _).differentiableAt, fun z => ?_⟩
  rw [exp_add, exp_log hc]
  exact h (mem_univ z)

/-- For an entire function `f` and `‖w‖ < R`, the real part of `f w` is at most
`(R + ‖w‖) / (R - ‖w‖)` times the mean of the positive part of `Re f` over the circle of radius `R`
around `0`. -/
private theorem re_le_mul_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} {w : ℂ}
    (hw : ‖w‖ < R) :
    (f w).re ≤ (R + ‖w‖) / (R - ‖w‖) * circleAverage (fun z => max (f z).re 0) 0 R := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  have hw' : w ∈ ball (0 : ℂ) R := by simpa using hw
  have hfc : Continuous f := hf.continuous
  have hker : ContinuousOn (re ∘ herglotzRieszKernel 0 w) (sphere 0 |R|) :=
    continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (by simp [abs_of_pos hR, hw.ne]))
  have h1 : (f w).re = circleAverage (fun z => (herglotzRieszKernel 0 w z).re * (f z).re) 0 R := by
    rw [← hf.diffContOnCl.circleAverage_re_herglotzRieszKernel_smul (c := 0) hw', ← reCLM_apply,
      ← reCLM.circleAverage_comp_comm (hker.smul hfc.continuousOn).circleIntegrable']
    simp [Function.comp_def]
  rw [h1, ← smul_eq_mul, ← circleAverage_fun_smul]
  refine circleAverage_mono (hker.mul (by fun_prop)).circleIntegrable'
    (ContinuousOn.circleIntegrable' (by fun_prop)) fun z hz => ?_
  rw [abs_of_pos hR] at hz
  have hle : (herglotzRieszKernel 0 w z).re ≤ (R + ‖w‖) / (R - ‖w‖) := by
    simpa [herglotzRieszKernel_def] using re_herglotzRieszKernel_le hz hw'
  have hge : 0 ≤ (herglotzRieszKernel 0 w z).re := by
    have h2 : 0 ≤ (R - ‖w‖) / (R + ‖w‖) := div_nonneg (sub_nonneg.2 hw.le) (by positivity)
    exact h2.trans (by simpa [herglotzRieszKernel_def] using le_re_herglotzRieszKernel hz hw')
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hge).trans
    (mul_le_mul_of_nonneg_right hle (le_max_right _ _))

/-- **Borel–Carathéodory for circle means.** For an entire function `f` and `‖z‖ ≤ r < R`, `‖f z‖`
is bounded in terms of `r`, `R`, `‖f 0‖` and the mean of the positive part of `Re f` over the circle
of radius `R` around `0`. -/
private theorem norm_le_mul_circleAverage {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r R : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ r) (hr : r < R) :
    ‖f z‖ ≤ 4 * R / (R - r) *
      (4 * R / (R - r) * circleAverage (fun z => max (f z).re 0) 0 R + 1 + ‖f 0‖) := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hR : 0 < R := hr0.trans_lt hr
  have hd : 0 < R - r := sub_pos.2 hr
  set T := circleAverage (fun z => max (f z).re 0) 0 R
  have hT0 : 0 ≤ T := circleAverage_nonneg_of_nonneg fun z _ => le_max_right _ _
  set M := 4 * R / (R - r) * T + 1 with hM
  have hM0 : 0 < M := by positivity
  have hmap : MapsTo f (ball 0 ((r + R) / 2)) {z | z.re ≤ M} := by
    intro w hw
    have hw' : ‖w‖ < (r + R) / 2 := by simpa using hw
    have h1 := re_le_mul_circleAverage hf (R := R) (w := w) (by linarith)
    have h2 : (R + ‖w‖) / (R - ‖w‖) ≤ 4 * R / (R - r) := by
      rw [div_le_div_iff₀ (by linarith) hd]
      nlinarith [norm_nonneg w]
    change (f w).re ≤ M
    linarith [mul_le_mul_of_nonneg_right h2 hT0]
  have hden : 0 < (r + R) / 2 - ‖z‖ := by linarith
  have h1 : 2 * M * ‖z‖ / ((r + R) / 2 - ‖z‖) ≤ 4 * R / (R - r) * M := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden hd]
    nlinarith [norm_nonneg z, mul_nonneg hM0.le (norm_nonneg z), mul_nonneg hM0.le hden.le]
  have h2 : ‖f 0‖ * ((r + R) / 2 + ‖z‖) / ((r + R) / 2 - ‖z‖) ≤ 4 * R / (R - r) * ‖f 0‖ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hden hd]
    have h3 : ((r + R) / 2 + ‖z‖) * (R - r) ≤ 4 * R * ((r + R) / 2 - ‖z‖) := by
      nlinarith [norm_nonneg z]
    nlinarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (f 0))]
  calc ‖f z‖ ≤ _ := borelCaratheodory hM0 hf.differentiableOn hmap (by linarith)
        (by simpa using by linarith)
    _ ≤ _ := add_le_add h1 h2
    _ = _ := by ring

/-! ### Entire functions of polynomially bounded growth in a scale -/

/-- The growth scale `1 + |T R| + |R| + |(R - r)⁻¹|` of `T` at the radii `r` and `R`. -/
private noncomputable def growthScale (T : ℝ → ℝ) (r R : ℝ) : ℝ :=
  1 + |T R| + |R| + |(R - r)⁻¹|

/-- The growth scale is at least `1`. -/
private theorem one_le_growthScale (T : ℝ → ℝ) (r R : ℝ) : 1 ≤ growthScale T r R := by
  unfold growthScale
  linarith [abs_nonneg (T R), abs_nonneg R, abs_nonneg (R - r)⁻¹]

/-- The growth scale bounds each of `T R`, `R` and `(R - r)⁻¹`. -/
private theorem le_growthScale (T : ℝ → ℝ) (r R : ℝ) :
    T R ≤ growthScale T r R ∧ R ≤ growthScale T r R ∧ (R - r)⁻¹ ≤ growthScale T r R := by
  unfold growthScale
  have h1 := abs_nonneg (T R)
  have h2 := abs_nonneg R
  have h3 := abs_nonneg (R - r)⁻¹
  exact ⟨by linarith [le_abs_self (T R)], by linarith [le_abs_self R],
    by linarith [le_abs_self (R - r)⁻¹]⟩

/-- The algebra of the entire functions `a` with constants `C` and `N` such that
`‖a z‖ ≤ C * growthScale T r R ^ N` whenever `‖z‖ ≤ r < R`. -/
private def growthAlgebra (T : ℝ → ℝ) : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {a | Differentiable ℂ a ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ r R, r < R → ∀ z, ‖z‖ ≤ r → ‖a z‖ ≤ C * growthScale T r R ^ N}
  mul_mem' := by
    rintro a b ⟨ha, C, N, hC, h⟩ ⟨hb, C', N', hC', h'⟩
    refine ⟨ha.mul hb, C * C', N + N', by positivity, fun r R hr z hz => ?_⟩
    calc ‖(a * b) z‖ = ‖a z‖ * ‖b z‖ := norm_mul _ _
      _ ≤ (C * growthScale T r R ^ N) * (C' * growthScale T r R ^ N') :=
        mul_le_mul (h r R hr z hz) (h' r R hr z hz) (norm_nonneg _)
          ((norm_nonneg _).trans (h r R hr z hz))
      _ = _ := by ring
  add_mem' := by
    rintro a b ⟨ha, C, N, hC, h⟩ ⟨hb, C', N', hC', h'⟩
    refine ⟨ha.add hb, C + C', N + N', by positivity, fun r R hr z hz => ?_⟩
    have h1 := one_le_growthScale T r R
    calc ‖(a + b) z‖ ≤ C * growthScale T r R ^ N + C' * growthScale T r R ^ N' :=
          (norm_add_le _ _).trans (add_le_add (h r R hr z hz) (h' r R hr z hz))
      _ ≤ C * growthScale T r R ^ (N + N') + C' * growthScale T r R ^ (N + N') := by
        gcongr <;> omega
      _ = _ := by ring
  algebraMap_mem' c :=
    ⟨differentiable_const c, ‖c‖, 0, norm_nonneg c, fun r R _ z _ => by simp⟩

/-- The derivative of a function in `growthAlgebra T` lies in `growthAlgebra T`. -/
private theorem deriv_mem_growthAlgebra {T : ℝ → ℝ} {a : ℂ → ℂ} (ha : a ∈ growthAlgebra T) :
    deriv a ∈ growthAlgebra T := by
  obtain ⟨had, C, N, hC, h⟩ := ha
  refine ⟨had.deriv, C * 2 ^ (N + 1), N + 1, by positivity, fun r R hr z hz => ?_⟩
  -- Cauchy's estimate on the circle of radius `(R - r) / 2` around `z`.
  have hd : 0 < (R - r) / 2 := by linarith
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le hd had.diffContOnCl
    fun w hw => h (r + (R - r) / 2) R (by linarith) w (by
      calc ‖w‖ ≤ ‖z‖ + ‖w - z‖ := norm_le_norm_add_norm_sub' w z
        _ ≤ _ := by rw [mem_sphere_iff_norm.1 hw]; linarith)
  have hinv : (R - (r + (R - r) / 2))⁻¹ = 2 * (R - r)⁻¹ := by
    rw [show R - (r + (R - r) / 2) = (R - r) / 2 by ring, inv_div, div_eq_mul_inv]
  have hg : growthScale T (r + (R - r) / 2) R ≤ 2 * growthScale T r R := by
    unfold growthScale
    rw [hinv, abs_mul, abs_two]
    linarith [abs_nonneg (T R), abs_nonneg R]
  have h0 : 0 ≤ growthScale T (r + (R - r) / 2) R := zero_le_one.trans (one_le_growthScale ..)
  have h0' : 0 ≤ growthScale T r R := zero_le_one.trans (one_le_growthScale ..)
  have hdinv : ((R - r) / 2)⁻¹ ≤ 2 * growthScale T r R := by
    rw [inv_div, div_eq_mul_inv]
    linarith [(le_growthScale T r R).2.2]
  calc ‖deriv a z‖ ≤ C * growthScale T (r + (R - r) / 2) R ^ N * ((R - r) / 2)⁻¹ := by
        rwa [← div_eq_mul_inv]
    _ ≤ C * (2 * growthScale T r R) ^ N * (2 * growthScale T r R) := by gcongr
    _ = _ := by ring

/-- A matrix with entries in a subalgebra has its determinant in the subalgebra. -/
private theorem det_mem {κ : Type*} [Fintype κ] [DecidableEq κ] {S : Subalgebra ℂ (ℂ → ℂ)}
    {A : Matrix κ κ (ℂ → ℂ)} (hA : ∀ i j, A i j ∈ S) : A.det ∈ S := by
  rw [show A = S.val.mapMatrix (Matrix.of fun i j => ⟨A i j, hA i j⟩) from rfl,
    ← AlgHom.map_det]
  exact Subtype.property _

/-! ### Derivatives of exponentials of entire functions -/

/-- If `f` lies in an algebra of entire functions closed under differentiation, every iterated
derivative of `exp ∘ f` is the product of `exp ∘ f` and an element of the algebra. -/
private theorem exists_iteratedDeriv_cexp_eq {S : Subalgebra ℂ (ℂ → ℂ)}
    (hS : ∀ a ∈ S, Differentiable ℂ a ∧ deriv a ∈ S) {f : ℂ → ℂ} (hf : f ∈ S) (l : ℕ) :
    ∃ P ∈ S, iteratedDeriv l (fun z => cexp (f z)) = P * fun z => cexp (f z) := by
  induction l with
  | zero => exact ⟨1, S.one_mem, by simp⟩
  | succ l ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨deriv P + P * deriv f, S.add_mem (hS P hP).2 (S.mul_mem hP (hS f hf).2), ?_⟩
    ext z
    rw [iteratedDeriv_succ, h,
      (((hS P hP).1 z).hasDerivAt.mul ((hS f hf).1 z).hasDerivAt.cexp).deriv]
    simp only [Pi.mul_apply, Pi.add_apply]
    ring

/-- For linearly independent entire functions `u i` and any point `c`, there are orders `l j` such
that the matrix of the derivatives of order `l j` of `u i` at `c` has nonzero determinant. -/
private theorem exists_det_iteratedDeriv_ne_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {u : κ → ℂ → ℂ} (hu : ∀ i, Differentiable ℂ (u i)) (hli : LinearIndependent ℂ u) (c : ℂ) :
    ∃ l : κ → ℕ, (Matrix.of fun j i => iteratedDeriv (l j) (u i) c).det ≠ 0 := by
  set v : ℕ → κ → ℂ := fun l i => iteratedDeriv l (u i) c with hv
  -- A linear form `x` that vanishes on every `v l` gives a combination of the `u i` whose Taylor
  -- series at `c` is zero.
  have hspan : Submodule.span ℂ (range v) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    obtain ⟨x, rfl⟩ := (dotProductEquiv ℂ κ).surjective φ
    refine hφ ?_
    have hz : ∑ i, x i • u i = 0 := by
      ext z
      rw [← taylorSeries_eq_of_entire' (c := c) z
        (Differentiable.sum fun i _ => (hu i).const_smul (x i))]
      refine (tsum_congr fun l => ?_).trans tsum_zero
      have h1 : iteratedDeriv l (∑ i, x i • u i) c = dotProductEquiv ℂ κ x (v l) := by
        rw [iteratedDeriv_sum fun i _ => ((hu i).const_smul _).contDiff.contDiffAt]
        simp [dotProduct, hv, iteratedDeriv_const_smul_field]
      rw [h1, LinearMap.mem_ker.1 (hle (Submodule.subset_span ⟨l, rfl⟩)), mul_zero, zero_mul]
    rw [show x = 0 from funext (Fintype.linearIndependent_iff.1 hli x hz), map_zero]
  obtain ⟨κ', a, -, hsp, hli'⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli' (by rw [hsp, hspan])
  have : Fintype κ' := FiniteDimensional.fintypeBasisIndex b
  let e : κ ≃ κ' := Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fintype_fun_eq_card]
  refine ⟨a ∘ e, ((Matrix.isUnit_iff_isUnit_det _).1 ?_).ne_zero⟩
  exact Matrix.linearIndependent_row_iff_isUnit.1 (hli'.comp e e.injective)

/-! ### Bounds from a relation, and sublinear growth -/

/-- If `D` and `f` are entire, `D z * exp (f z) = a z` for all `z`, `D 0 ≠ 0`, and `‖D‖` and `‖a‖`
are at most `M` on the circle of radius `r > 0` around `0`, then the mean of the positive part of
`Re f` over that circle is at most `log M - log ‖D 0‖`. -/
private theorem circleAverage_max_re_le {f D a : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hD : Differentiable ℂ D) (hD0 : D 0 ≠ 0) (h : ∀ z, D z * cexp (f z) = a z) {r M : ℝ}
    (hr : 0 < r) (hDM : ∀ z, ‖z‖ = r → ‖D z‖ ≤ M) (haM : ∀ z, ‖z‖ = r → ‖a z‖ ≤ M) :
    circleAverage (fun z => max (f z).re 0) 0 r ≤ Real.log M - Real.log ‖D 0‖ := by
  have hfc : Continuous f := hf.continuous
  have hDa : AnalyticOnNhd ℂ D univ := analyticOnNhd_univ_iff_differentiable.2 hD
  have hint1 : CircleIntegrable (fun z => max (f z).re 0) 0 r :=
    ContinuousOn.circleIntegrable' (by fun_prop)
  have hint2 : CircleIntegrable (fun z => Real.log ‖D z‖) 0 r :=
    (hDa.mono (subset_univ _)).meromorphicOn.circleIntegrable_log_norm
  have hJ : Real.log ‖D 0‖ ≤ circleAverage (fun z => Real.log ‖D z‖) 0 r :=
    AnalyticOnNhd.log_norm_le_circleAverage_log_norm (hDa.mono (subset_univ _)) hD0
  set F : ℂ → ℝ := fun z => max (f z).re 0 + Real.log ‖D z‖ with hF
  have hFint : CircleIntegrable F 0 r := hint1.add hint2
  -- `F` is at most `log M` off the zeros of `D`, which form a discrete set.
  have hev : F =ᶠ[codiscreteWithin (sphere 0 |r|)] fun z => min (F z) (Real.log M) := by
    have hcod : D ⁻¹' {0}ᶜ ∈ codiscreteWithin (sphere (0 : ℂ) |r|) :=
      codiscreteWithin_mono (subset_univ _) (hDa.preimage_zero_mem_codiscrete hD0)
    filter_upwards [hcod, self_mem_codiscreteWithin (sphere (0 : ℂ) |r|)] with z hz hzr
    have hzr' : ‖z‖ = r := by simpa [abs_of_pos hr] using hzr
    have hDz : 0 < ‖D z‖ := norm_pos_iff.2 hz
    have h1 : Real.log ‖D z‖ ≤ Real.log M := Real.log_le_log hDz (hDM z hzr')
    have h2 : (f z).re + Real.log ‖D z‖ ≤ Real.log M := by
      have h3 : ‖a z‖ = Real.exp (f z).re * ‖D z‖ := by
        rw [← h z, norm_mul, norm_exp, mul_comm]
      rw [← Real.log_exp (f z).re, ← Real.log_mul (Real.exp_ne_zero _) hDz.ne', ← h3]
      exact Real.log_le_log (h3 ▸ mul_pos (Real.exp_pos _) hDz) (haM z hzr')
    refine (min_eq_left ?_).symm
    rw [hF]
    rcases max_cases (f z).re 0 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> simp only [h3] <;> linarith
  have hle : circleAverage F 0 r ≤ Real.log M := by
    rw [circleAverage_congr_codiscreteWithin hev hr.ne']
    exact circleAverage_mono_on_of_le_circle (hFint.congr_codiscreteWithin hev)
      fun z _ => min_le_right _ _
  linarith [circleAverage_fun_add hint1 hint2]

/-- A nonnegative function `T`, continuous on `[0, ∞)`, with
`T r ≤ A + B * log (growthScale T r R)` for all `0 < r < R` grows sublinearly: for every `ε > 0`,
`T r ≤ ε * r` for all large `r`. -/
private theorem eventually_le_mul_of_le_log_growthScale {T : ℝ → ℝ} (hc : ContinuousOn T (Ici 0))
    (h0 : ∀ r, 0 ≤ T r) {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ r R, 0 < r → r < R → T r ≤ A + B * Real.log (growthScale T r R)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, T r ≤ ε * r := by
  set c := min 1 ε / (8 * (B + 1)) with hcdef
  have hc0 : 0 < c := by positivity
  have hBc : B * c ≤ min 1 ε / 8 := by
    rw [hcdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show 0 < min 1 ε by positivity]
  have hBc1 : B * c ≤ 1 / 8 := hBc.trans (by gcongr; exact min_le_left _ _)
  have hBcε : B * c ≤ ε / 8 := hBc.trans (by gcongr; exact min_le_right _ _)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.1 (isLittleO_log_id_atTop.bound hc0)
  filter_upwards [eventually_ge_atTop y₀, eventually_ge_atTop 1, eventually_ge_atTop (1 / ε),
    eventually_ge_atTop (4 * |A| / ε + 1)] with r hr₀ hr1 hrε hrA
  rcases lt_or_ge (T r) 1 with hT1 | hT1
  · rw [div_le_iff₀ hε] at hrε
    linarith
  -- At a maximum point `s` of `(r + 1 - s) * T s` on `[r, r + 1]`, the value of `T` at the
  -- midpoint `R` of `s` and `r + 1` is at most `2 * T s`.
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith : r ≤ r + 1))
    ((continuousOn_const.sub continuousOn_id).mul (hc.mono fun s hs => by
      simp only [mem_Ici]
      linarith [hs.1]) : ContinuousOn (fun s => (r + 1 - s) * T s) (Icc r (r + 1)))
  have hmax' : ∀ x ∈ Icc r (r + 1), (r + 1 - x) * T x ≤ (r + 1 - s) * T s := fun x hx => hmax hx
  have h1 : T r ≤ (r + 1 - s) * T s := by simpa using hmax' r ⟨le_rfl, by linarith⟩
  have hd : 0 < r + 1 - s := by
    rcases hs.2.lt_or_eq with h2 | h2
    · linarith
    · rw [h2, sub_self, zero_mul] at h1
      linarith
  have hTs : T r ≤ T s := h1.trans (mul_le_of_le_one_left (h0 s) (by linarith [hs.1]))
  have hinv : (r + 1 - s)⁻¹ ≤ T s := by
    rw [inv_le_iff_one_le_mul₀ hd]
    linarith
  set R := s + (r + 1 - s) / 2 with hR
  have hTR : T R ≤ 2 * T s := by
    have h2 := hmax' R ⟨by linarith [hs.1], by linarith⟩
    rw [show r + 1 - R = (r + 1 - s) / 2 by rw [hR]; ring] at h2
    nlinarith
  have hg : growthScale T s R ≤ 2 + r + 4 * T s := by
    have h2 : (R - s)⁻¹ = 2 * (r + 1 - s)⁻¹ := by
      rw [hR, add_sub_cancel_left, inv_div, div_eq_mul_inv]
    unfold growthScale
    rw [h2, abs_of_nonneg (h0 R), abs_of_nonneg (by linarith [hs.1] : 0 ≤ R),
      abs_of_nonneg (by positivity)]
    linarith
  have hlog : Real.log (growthScale T s R) ≤ c * (2 + r + 4 * T s) := by
    have h2 := hy₀ (2 + r + 4 * T s) (by linarith [h0 s])
    rw [Real.norm_eq_abs, Real.norm_eq_abs, id,
      abs_of_nonneg (by linarith [h0 s] : 0 ≤ 2 + r + 4 * T s)] at h2
    exact (Real.log_le_log (zero_lt_one.trans_le (one_le_growthScale ..)) hg).trans
      ((le_abs_self _).trans h2)
  have h2 : B * Real.log (growthScale T s R) ≤ B * c * (2 + r) + B * c * (4 * T s) := by
    calc _ ≤ B * (c * (2 + r + 4 * T s)) := by gcongr
      _ = _ := by ring
  have h3 : B * c * (4 * T s) ≤ 1 / 8 * (4 * T s) := by
    gcongr
    linarith [h0 s]
  have h4 : B * c * (2 + r) ≤ ε / 8 * (2 + r) := by gcongr
  have h5 : 4 * |A| + ε ≤ ε * r := by
    have := mul_le_mul_of_nonneg_left hrA hε.le
    rwa [mul_add, mul_div_cancel₀ _ hε.ne', mul_one] at this
  linarith [le_abs_self A, abs_nonneg A, h s R (by linarith [hs.1]) (by linarith)]

/-! ### Borel's theorem in one variable -/

/-- If the functions `exp ∘ f i` are linearly independent with sum `1` and every `f i` lies in
`growthAlgebra T`, there are constants `A` and `B ≥ 0` such that the mean of the positive part of
`Re (f i)` over the circle of radius `r` around `0` is at most `A + B * log (growthScale T r R)` for
all `0 < r < R`. -/
private theorem exists_le_log_growthScale {κ : Type*} [Fintype κ] {f : κ → ℂ → ℂ}
    (hli : LinearIndependent ℂ fun i z => cexp (f i z)) (hsum : ∀ z, ∑ i, cexp (f i z) = 1)
    {T : ℝ → ℝ} (hT : ∀ i, f i ∈ growthAlgebra T) (i : κ) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ r R, 0 < r → r < R →
      circleAverage (fun z => max (f i z).re 0) 0 r ≤ A + B * Real.log (growthScale T r R) := by
  classical
  set u : κ → ℂ → ℂ := fun i z => cexp (f i z) with hu
  have hud : ∀ i, Differentiable ℂ (u i) := fun i => (hT i).1.cexp
  choose P hPS hP using fun i => exists_iteratedDeriv_cexp_eq (S := growthAlgebra T)
    (fun a ha => ⟨ha.1, deriv_mem_growthAlgebra ha⟩) (hT i)
  obtain ⟨l, hl⟩ := exists_det_iteratedDeriv_ne_zero hud hli 0
  -- The derivatives of order `l j` of `∑ i, u i = 1` form a linear system `A * u = b`.
  set A : Matrix κ κ (ℂ → ℂ) := Matrix.of fun j i => P i (l j) with hA
  set b : κ → ℂ → ℂ := fun j => iteratedDeriv (l j) fun _ => 1 with hb
  have hAu : A.mulVec u = b := by
    ext j z
    have h1 : (fun _ : ℂ => (1 : ℂ)) = ∑ i, u i := by
      ext z
      simp [hu, hsum z]
    simp only [hb, h1, iteratedDeriv_sum fun i _ => (hud i).contDiff.contDiffAt,
      Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => (congrFun (hP i (l j)) z).symm
  have hcr : A.det • u = A.cramer b := by
    rw [Matrix.cramer_eq_adjugate_mulVec, ← hAu, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hbS : ∀ j, b j ∈ growthAlgebra T := fun j => by
    have h1 : b j = algebraMap ℂ (ℂ → ℂ) (if l j = 0 then 1 else 0) := by
      ext z
      simp [hb, iteratedDeriv_const]
    exact h1 ▸ Subalgebra.algebraMap_mem _ _
  have hD : A.det ∈ growthAlgebra T := det_mem fun j i => hPS i (l j)
  have ha : A.cramer b i ∈ growthAlgebra T := by
    rw [Matrix.cramer_apply]
    refine det_mem fun j k => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    exacts [hbS j, hPS k (l j)]
  have hD0 : A.det 0 ≠ 0 := by
    refine fun h0 => hl ?_
    have h1 : (Matrix.of fun j i => iteratedDeriv (l j) (u i) 0) =
        Matrix.of fun j i => u i 0 * (Pi.evalRingHom (fun _ => ℂ) 0).mapMatrix A j i := by
      ext j i
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Pi.evalRingHom_apply,
        hA]
      rw [hP i (l j), Pi.mul_apply, mul_comm]
    rw [h1, Matrix.det_mul_row, ← RingHom.map_det, Pi.evalRingHom_apply, h0, mul_zero]
  obtain ⟨hDd, C₁, N₁, hC₁, h₁⟩ := hD
  obtain ⟨-, C₂, N₂, hC₂, h₂⟩ := ha
  refine ⟨Real.log (C₁ + C₂ + 1) - Real.log ‖A.det 0‖, (N₁ + N₂ : ℕ), by positivity,
    fun r R hr hrR => ?_⟩
  have hg := one_le_growthScale T r R
  have hle : ∀ (C : ℝ) (N : ℕ), C ≤ C₁ + C₂ + 1 → N ≤ N₁ + N₂ →
      C * growthScale T r R ^ N ≤ (C₁ + C₂ + 1) * growthScale T r R ^ (N₁ + N₂) := by
    intro C N hC hN
    gcongr
  refine (circleAverage_max_re_le (hT i).1 hDd hD0 (fun z => congrFun (congrFun hcr i) z) hr
    (fun z hz => (h₁ r R hrR z hz.le).trans (hle C₁ N₁ (by linarith) (by omega)))
    fun z hz => (h₂ r R hrR z hz.le).trans (hle C₂ N₂ (by linarith) (by omega))).trans
      (le_of_eq ?_)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  ring

/-- If the functions `exp ∘ f i` with `f i` entire are linearly independent with sum `1`, every
`f i` is constant. -/
private theorem exists_const_of_sum_cexp_eq_one {κ : Type*} [Fintype κ] {f : κ → ℂ → ℂ}
    (hf : ∀ i, Differentiable ℂ (f i)) (hli : LinearIndependent ℂ fun i z => cexp (f i z))
    (hsum : ∀ z, ∑ i, cexp (f i z) = 1) (i : κ) : ∃ c, ∀ z, f i z = c := by
  set t : κ → ℝ → ℝ := fun i R => circleAverage (fun z => max (f i z).re 0) 0 R with ht
  set T : ℝ → ℝ := fun R => ∑ i, t i R with hT
  have ht0 : ∀ i R, 0 ≤ t i R := fun i R =>
    circleAverage_nonneg_of_nonneg fun z _ => le_max_right _ _
  have htT : ∀ i R, t i R ≤ T R := fun i R =>
    Finset.single_le_sum (f := fun i => t i R) (fun j _ => ht0 j R) (Finset.mem_univ i)
  have hfS : ∀ i, f i ∈ growthAlgebra T := by
    refine fun i => ⟨hf i, 16 + 4 * (1 + ‖f i 0‖), 5, by positivity, fun r R hrR z hz => ?_⟩
    have hR : 0 < R := ((norm_nonneg z).trans hz).trans_lt hrR
    have hd : 0 ≤ (R - r)⁻¹ := inv_nonneg.2 (by linarith)
    have hg := one_le_growthScale T r R
    obtain ⟨h1, h2, h3⟩ := le_growthScale T r R
    have h4 : 4 * R / (R - r) ≤ 4 * growthScale T r R ^ 2 := by
      calc 4 * R / (R - r) = 4 * (R * (R - r)⁻¹) := by rw [div_eq_mul_inv, mul_assoc]
        _ ≤ 4 * (growthScale T r R * growthScale T r R) := by gcongr
        _ = _ := by ring
    calc ‖f i z‖ ≤ 4 * R / (R - r) * (4 * R / (R - r) * t i R + 1 + ‖f i 0‖) :=
          norm_le_mul_circleAverage (hf i) hz hrR
      _ ≤ 4 * growthScale T r R ^ 2 *
          (4 * growthScale T r R ^ 2 * growthScale T r R + 1 + ‖f i 0‖) := by
        have := ht0 i R
        gcongr
        exact (htT i R).trans h1
      _ = 16 * growthScale T r R ^ 5 + 4 * (1 + ‖f i 0‖) * growthScale T r R ^ 2 := by ring
      _ ≤ 16 * growthScale T r R ^ 5 + 4 * (1 + ‖f i 0‖) * growthScale T r R ^ 5 := by
        gcongr
        norm_num
      _ = _ := by ring
  choose A B hB hAB using exists_le_log_growthScale hli hsum hfS
  have hcont : ContinuousOn T (Ici 0) := by
    refine continuousOn_finsetSum _ fun i _ => ContinuousOn.circleAverage ?_ fun r hr => hr
    have := (hf i).continuous
    fun_prop
  have hgrow : ∀ ε, 0 < ε → ∀ᶠ r in atTop, T r ≤ ε * r := fun ε hε =>
    eventually_le_mul_of_le_log_growthScale (A := ∑ i, A i) (B := ∑ i, B i) hcont
      (fun R => Finset.sum_nonneg fun i _ => ht0 i R) (Finset.sum_nonneg fun i _ => hB i)
      (fun r R hr hrR => by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => hAB i r R hr hrR) hε
  open MathlibExt.Analysis.Complex.EntireSublinearGrowthConstantWanted in
  refine exists_const_of_differentiable_of_tendsto_div_self_zero (hf i) ?_
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => eventually_comap.2 ?_
  have h2 : Tendsto (fun r : ℝ => 2 * r) atTop atTop := tendsto_id.const_mul_atTop two_pos
  filter_upwards [h2.eventually (hgrow (ε / 256) (by positivity)), eventually_gt_atTop 0,
    eventually_gt_atTop (16 * (1 + ‖f i 0‖) / ε)] with r hr hr0 hrε z hz
  have h3 := norm_le_mul_circleAverage (hf i) hz.le (by linarith : r < 2 * r)
  rw [show 4 * (2 * r) / (2 * r - r) = 8 by field_simp; ring] at h3
  have h4 := (htT i (2 * r)).trans hr
  rw [div_lt_iff₀ hε] at hrε
  rw [norm_div, hz, div_lt_iff₀ hr0]
  linarith

/-- Zero-free entire functions of one variable, no two of which are proportional, are linearly
independent. -/
private theorem linearIndependent_of_differentiable_of_ne_zero_aux {ι : Type*} {g : ι → ℂ → ℂ}
    (hg : ∀ i, Differentiable ℂ (g i)) (h0 : ∀ i z, g i z ≠ 0)
    (hne : Pairwise fun i j => ∀ c : ℂ, g i ≠ c • g j) : LinearIndependent ℂ g := by
  by_contra hdep
  -- Write some `g i₀` as a combination of a linearly independent subfamily without it.
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ g
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ range a := by
    by_contra! h
    exact hdep ((linearIndependent_equiv (Equiv.ofBijective a ⟨ha, h⟩)).1 hli)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (hsp ▸ Submodule.subset_span ⟨i₀, rfl⟩ : g i₀ ∈ Submodule.span ℂ (range (g ∘ a)))
  have hc0 : ∀ k : c.support, c k ≠ 0 := fun k => Finsupp.mem_support_iff.1 k.2
  choose f hf hfu using fun k : c.support => exists_eq_cexp
    (u := fun z => c k * g (a k) z / g i₀ z) (((hg _).const_mul _).div (hg _) (h0 _))
    fun z => div_ne_zero (mul_ne_zero (hc0 k) (h0 _ z)) (h0 _ z)
  have hsum : ∀ z, ∑ k, cexp (f k z) = 1 := by
    intro z
    have h1 : ∑ k ∈ c.support, c k * g (a k) z = g i₀ z := by
      simpa [Finsupp.sum, Finset.sum_apply] using congrFun hc z
    simp_rw [← hfu]
    rw [← Finset.sum_div, Finset.sum_coe_sort c.support (fun k => c k * g (a k) z), h1,
      div_self (h0 _ z)]
  have hli' : LinearIndependent ℂ fun k z => cexp (f k z) := by
    rw [Fintype.linearIndependent_iff]
    intro x hx k
    have h1 : ∑ k : c.support, (x k * c k) • (g ∘ a) k = 0 := by
      ext z
      have h2 := congrArg (· * g i₀ z) (congrFun hx z)
      simp only [Finset.sum_apply, Pi.smul_apply, ← hfu, smul_eq_mul, Pi.zero_apply, zero_mul,
        Finset.sum_mul] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply]
      rw [← h2]
      refine Finset.sum_congr rfl fun k _ => ?_
      field [h0 i₀ z]
    exact (mul_eq_zero.1 (Fintype.linearIndependent_iff.1
      (hli.comp (fun k : c.support => (k : κ)) Subtype.val_injective) _ h1 k)).resolve_right (hc0 k)
  obtain ⟨k⟩ : Nonempty c.support := by
    by_contra h
    rw [not_nonempty_iff] at h
    simpa using hsum 0
  obtain ⟨d, hd⟩ := exists_const_of_sum_cexp_eq_one hf hli' hsum k
  refine hne (i := a k) (j := i₀) (fun h => hi₀ ⟨k, h⟩) (cexp d / c k) (funext fun z => ?_)
  have h1 := hfu k z
  rw [hd, div_eq_iff (h0 _ z)] at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h1, mul_div_cancel_left₀ _ (hc0 k)]

/-! ### Borel's theorem on a complex normed space -/

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finitely many complex differentiable functions on `E`, none of them identically zero, are all
nonzero at some common point. -/
private theorem exists_forall_ne_zero {φ : ι → E → ℂ} (s : Finset ι)
    (hφ : ∀ i ∈ s, Differentiable ℂ (φ i)) (h : ∀ i ∈ s, ∃ v, φ i v ≠ 0) :
    ∃ v, ∀ i ∈ s, φ i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨v, hv⟩ := ih (fun j hj => hφ j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨w, hw⟩ := h i (Finset.mem_insert_self _ _)
    -- On the complex line through `v` and `w` no `φ j` vanishes identically.
    have key : ∀ j ∈ insert i s, ∀ᶠ t in 𝓝[≠] (0 : ℂ), φ j (v + t • (w - v)) ≠ 0 := by
      intro j hj
      have hd : Differentiable ℂ fun t : ℂ => φ j (v + t • (w - v)) :=
        (hφ j hj).comp (by fun_prop)
      obtain ⟨t, ht⟩ : ∃ t : ℂ, φ j (v + t • (w - v)) ≠ 0 := by
        rcases Finset.mem_insert.1 hj with rfl | hj
        exacts [⟨1, by simpa using hw⟩, ⟨0, by simpa using hv j hj⟩]
      have h1 := mem_codiscreteWithin_iff_forall_mem_nhdsNE.1
        ((analyticOnNhd_univ_iff_differentiable.2 hd).preimage_zero_mem_codiscrete ht) 0
        (mem_univ _)
      rw [compl_univ, union_empty] at h1
      exact h1
    obtain ⟨t, ht⟩ := ((eventually_all_finset _).2 key).exists
    exact ⟨_, ht⟩

/-- **Borel's theorem on zero-free entire functions.** Let $E$ be a complex normed space and let
$(g_i)_{i \in I}$ be a family of complex differentiable functions $g_i : E \to \mathbb{C}$, none of
which has a zero. If $g_i \ne c\, g_j$ for all distinct $i, j \in I$ and all $c \in \mathbb{C}$,
then the functions $g_i$ are linearly independent over $\mathbb{C}$. -/
theorem linearIndependent_of_differentiable_of_ne_zero {g : ι → E → ℂ}
    (hg : ∀ i, Differentiable ℂ (g i)) (h0 : ∀ i z, g i z ≠ 0)
    (hne : Pairwise fun i j => ∀ c : ℂ, g i ≠ c • g j) : LinearIndependent ℂ g := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  -- Restrict to a complex line `ℂ • v` on which no two of the `g i` with `i ∈ s` are proportional.
  obtain ⟨v, hv⟩ := exists_forall_ne_zero (φ := fun p v => g p.1 v * g p.2 0 - g p.1 0 * g p.2 v)
    s.offDiag (fun p _ => ((hg p.1).mul_const _).sub ((hg p.2).const_mul _)) fun p hp => by
      by_contra! h
      refine hne (Finset.mem_offDiag.1 hp).2.2 (g p.1 0 / g p.2 0) (funext fun v => ?_)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (h0 _ _)]
      exact sub_eq_zero.1 (h v)
  have hline : LinearIndependent ℂ fun (i : s) (t : ℂ) => g i (t • v) := by
    refine linearIndependent_of_differentiable_of_ne_zero_aux
      (fun i => (hg i).comp (by fun_prop)) (fun i t => h0 i _) fun i j hij c hc => ?_
    refine hv (i, j) (Finset.mem_offDiag.2 ⟨i.2, j.2, fun h => hij (Subtype.ext h)⟩) ?_
    have h1 := congrFun hc 0
    have h2 := congrFun hc 1
    simp only [zero_smul, one_smul, Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [h1, h2]
    ring
  rw [Fintype.linearIndependent_iff] at hline ⊢
  refine fun x hx => hline x (funext fun t => ?_)
  simpa using congrFun hx (t • v)

end Complex
