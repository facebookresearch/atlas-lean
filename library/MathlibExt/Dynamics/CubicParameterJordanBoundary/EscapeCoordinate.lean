/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.CriticalCoordinate
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Degree
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.ExternalCoordinate
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.LocalNormalForm

/-!
# The external coordinate of the critical value
-/

@[expose] public section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- A cubic polynomial with three distinct roots has no other root. -/
theorem eq_of_three_roots {lam y w₁ w₂ w₃ z : ℂ} (h₁ : cub lam w₁ = y) (h₂ : cub lam w₂ = y)
    (h₃ : cub lam w₃ = y) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃) (hz : cub lam z = y) :
    z = w₁ ∨ z = w₂ ∨ z = w₃ := by
  unfold cub at h₁ h₂ h₃ hz
  have e1 : w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 + lam * (w₁ + w₂) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h12) (by linear_combination h₁ - h₂)
  have e2 : w₁ ^ 2 + w₁ * w₃ + w₃ ^ 2 + lam * (w₁ + w₃) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h13) (by linear_combination h₁ - h₃)
  have e3 : w₁ + w₂ + w₃ + lam = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h23) (by linear_combination e1 - e2)
  have e4 : (z - w₁) * ((z - w₂) * (z - w₃)) = 0 := by
    have hl : lam = -(w₁ + w₂ + w₃) := by linear_combination e3
    have e5 : w₁ * w₂ + w₁ * w₃ + w₂ * w₃ = 0 := by rw [hl] at e1; linear_combination -e1
    rw [hl] at hz h₁
    linear_combination hz - h₁ + (z - w₁) * e5
  rcases mul_eq_zero.1 e4 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))

/- A preimage of a point of the external coordinate chart is in the chart, as long as the cube
root stays in the disc. -/
theorem IsInfCoord.exists_of_cub {lam : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {X : ℂ → ℂ}
    (h : IsInfCoord lam r X) {z u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < r ^ 3)
    (hz : cub lam z = (X u)⁻¹) : ∃ u', u' ≠ 0 ∧ ‖u'‖ < r ∧ u' ^ 3 = u ∧ z = (X u')⁻¹ := by
  obtain ⟨u₀, hu₀⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 3)
  have hu₀0 : u₀ ≠ 0 := by rintro rfl; simp at hu₀; exact hu0 hu₀.symm
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hω
  have hprim : IsPrimitiveRoot ω 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hprim.pow_eq_one (by norm_num)
  have hω0 : ω ≠ 0 := hprim.ne_zero (by norm_num)
  have hn : ‖u₀‖ < r := by
    rw [← hu₀, norm_pow] at hu
    exact lt_of_pow_lt_pow_left₀ 3 hr0.le hu
  have hpt : ∀ k : ℕ, ω ^ k * u₀ ≠ 0 ∧ ω ^ k * u₀ ∈ ball (0 : ℂ) r ∧ (ω ^ k * u₀) ^ 3 = u ∧
      cub lam (X (ω ^ k * u₀))⁻¹ = (X u)⁻¹ := fun k => by
    have h1 : ω ^ k * u₀ ≠ 0 := mul_ne_zero (pow_ne_zero k hω0) hu₀0
    have h2 : ω ^ k * u₀ ∈ ball (0 : ℂ) r := by
      rwa [mem_ball_zero_iff, norm_mul, norm_pow, hωn, one_pow, one_mul]
    have h3 : (ω ^ k * u₀) ^ 3 = u := by
      rw [mul_pow, ← pow_mul, mul_comm k 3, pow_mul, hprim.pow_eq_one, one_pow, one_mul, hu₀]
    exact ⟨h1, h2, h3, by rw [h.conj _ h2 h1, h3]⟩
  have hne : ∀ i < 3, ∀ j < 3, i ≠ j → (X (ω ^ i * u₀))⁻¹ ≠ (X (ω ^ j * u₀))⁻¹ := by
    intro i hi j hj hij he
    have h1 := h.injOn hr0 hr (hpt i).2.1 (hpt j).2.1 (inv_injective he)
    exact hij (hprim.pow_inj hi hj (mul_right_cancel₀ hu₀0 h1))
  have hres : ∀ k, z = (X (ω ^ k * u₀))⁻¹ → ∃ u', u' ≠ 0 ∧ ‖u'‖ < r ∧ u' ^ 3 = u ∧ z = (X u')⁻¹ :=
    fun k hk => ⟨_, (hpt k).1, by simpa using (hpt k).2.1, (hpt k).2.2.1, hk⟩
  rcases eq_of_three_roots (hpt 0).2.2.2 (hpt 1).2.2.2 (hpt 2).2.2.2
    (hne 0 (by norm_num) 1 (by norm_num) (by norm_num))
    (hne 0 (by norm_num) 2 (by norm_num) (by norm_num))
    (hne 1 (by norm_num) 2 (by norm_num) (by norm_num)) hz with h1 | h1 | h1
  · exact hres 0 h1
  · exact hres 1 h1
  · exact hres 2 h1

/- The same for an iterate. -/
theorem IsInfCoord.exists_of_iterate {lam : ℂ} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {X : ℂ → ℂ}
    (h : IsInfCoord lam r X) (n : ℕ) : ∀ {z u : ℂ}, u ≠ 0 → ‖u‖ < r ^ 3 ^ n →
    (cub lam)^[n] z = (X u)⁻¹ → ∃ u', u' ≠ 0 ∧ ‖u'‖ < r ∧ u' ^ 3 ^ n = u ∧ z = (X u')⁻¹ := by
  induction n with
  | zero => intro z u h0 h1 h2; exact ⟨u, h0, by simpa using h1, by simp, h2⟩
  | succ n ih =>
    intro z u h0 h1 h2
    rw [Function.iterate_succ_apply'] at h2
    have h3 : r ^ 3 ^ (n + 1) = (r ^ 3 ^ n) ^ 3 := by rw [← pow_mul, ← pow_succ]
    have h4 : r ^ 3 ^ (n + 1) ≤ r ^ 3 := by
      refine pow_le_pow_of_le_one hr0.le hr ?_
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨u₁, a1, a2, a3, a4⟩ := h.exists_of_cub hr0 hr h0 (h1.trans_le h4) h2
    have h5 : ‖u₁‖ < r ^ 3 ^ n := by
      rw [← a3, norm_pow, h3] at h1
      exact lt_of_pow_lt_pow_left₀ 3 (by positivity) h1
    obtain ⟨u', b1, b2, b3, b4⟩ := ih a1 h5 a4
    exact ⟨u', b1, b2, by rw [pow_succ, pow_mul, b3, a3], b4⟩

/- Every escaping point enters the external chart. -/
theorem exists_iterate_eq_chi {lam z : ℂ} (hz : z ∈ escSet lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ u, u ≠ 0 ∧ ‖u‖ < ε ∧ ‖u‖ < radInf lam ∧
      (cub lam)^[n] z = (chi lam u)⁻¹ := by
  have hX := isInfCoord_chi lam
  have hr0 := radInf_pos lam
  have hr := radInf_le_one lam
  set ε' := min ε (radInf lam) with hε'
  have hε'0 : 0 < ε' := lt_min hε hr0
  have hsub : ball (0 : ℂ) ε' ⊆ ball 0 (radInf lam) := ball_subset_ball (min_le_right _ _)
  have hop : IsOpen (chi lam '' ball 0 ε') := Complex.isOpen_image_of_injOn isOpen_ball
    (hX.diff.mono hsub) ((hX.injOn hr0 hr).mono hsub)
  obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hop 0 ⟨0, mem_ball_self hε'0, hX.zero⟩
  obtain ⟨m, hm⟩ := hz
  -- the iterates tend to infinity
  have hgrow : ∀ k : ℕ, 2 ^ k * (‖lam‖ + 2) ≤ ‖(cub lam)^[m + k] z‖ := by
    intro k
    induction k with
    | zero => simpa using hm.le
    | succ k ih =>
      have h2 : ‖lam‖ + 2 ≤ ‖(cub lam)^[m + k] z‖ :=
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)).trans ih
      have h3 := two_mul_norm_le_norm_cub h2
      rw [← add_assoc, Function.iterate_succ_apply', pow_succ]; linarith
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (δ⁻¹) (one_lt_two : (1 : ℝ) < 2)
  refine ⟨m + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : δ⁻¹ < ‖(cub lam)^[m + K + k] z‖ := by
    have h2 := hgrow (K + k)
    rw [← add_assoc] at h2
    have h3 : (2 : ℝ) ^ K ≤ 2 ^ (K + k) * (‖lam‖ + 2) := by
      have h4 : (2 : ℝ) ^ K ≤ 2 ^ (K + k) := pow_le_pow_right₀ one_le_two (by omega)
      have h5 := norm_nonneg lam
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) (K + k)]
    linarith
  set w := (cub lam)^[m + K + k] z with hw
  have hw0 : 0 < ‖w‖ := (inv_pos.2 hδ).trans h1
  have h2 : w⁻¹ ∈ ball (0 : ℂ) δ := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_of_inv_lt₀ hδ h1
  obtain ⟨u, hu, hue⟩ := hδs h2
  have hu' : ‖u‖ < ε' := by simpa using hu
  refine ⟨u, ?_, hu'.trans_le (min_le_left _ _), hu'.trans_le (min_le_right _ _), ?_⟩
  · rintro rfl
    rw [hX.zero] at hue
    exact (inv_ne_zero (norm_pos_iff.1 hw0)) hue.symm
  · rw [hue, inv_inv]

/- The parameters whose free critical point escapes. -/
def escParam : Set ℂ := {lam | crit lam ∈ escSet lam}

theorem isOpen_escParam : IsOpen escParam :=
  isOpen_escPairs.preimage (continuous_id.prodMk continuous_crit)

theorem cub_mem_escSet_iff {lam z : ℂ} : cub lam z ∈ escSet lam ↔ z ∈ escSet lam := by
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 := two_mul_norm_le_norm_cub hn.le
    rw [← Function.iterate_succ_apply' (cub lam), Function.iterate_succ_apply] at h1
    linarith [norm_nonneg lam]

theorem critVal_mem_escSet_iff {lam : ℂ} : critVal lam ∈ escSet lam ↔ lam ∈ escParam :=
  cub_mem_escSet_iff

theorem crit_ne_zero_of_esc {lam : ℂ} (h : lam ∈ escParam) : lam ≠ 0 := by
  rintro rfl
  obtain ⟨n, hn⟩ := h
  have h1 : crit 0 = 0 := by simp [crit]
  rw [h1, Function.iterate_fixed (cub_zero 0)] at hn
  simp at hn; linarith

/- The largest disc at infinity is smaller than the unit disc exactly for escaping parameters. -/
theorem radInf_lt_one_iff {lam : ℂ} : radInf lam < 1 ↔ lam ∈ escParam := by
  have hX := isInfCoord_chi lam
  have hr0 := radInf_pos lam
  have hr := radInf_le_one lam
  constructor
  · intro h
    obtain ⟨u₀, hu₀, he⟩ := exists_critCoordInf h
    have hn : ‖u₀‖ = radInf lam := by simpa using hu₀
    have hu3 : u₀ ^ 3 ∈ ball (0 : ℂ) (radInf lam) := by
      rw [mem_ball_zero_iff, norm_pow, hn]
      calc radInf lam ^ 3 < radInf lam ^ 1 := pow_lt_pow_right_of_lt_one₀ hr0 h (by norm_num)
        _ = _ := pow_one _
    have h0 : u₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn; linarith
    rw [← critVal_mem_escSet_iff, critVal, ← he]
    exact hX.mem_escSet hr0 hr hu3 (pow_ne_zero 3 h0)
  · intro h
    by_contra hcon
    have h1 : radInf lam = 1 := le_antisymm hr (not_lt.1 hcon)
    obtain ⟨N, hN⟩ := exists_iterate_eq_chi h one_pos
    obtain ⟨u, hu0, hu1, -, hue⟩ := hN N le_rfl
    obtain ⟨u', a1, a2, -, a4⟩ := hX.exists_of_iterate hr0 hr N hu0 (by rwa [h1, one_pow]) hue
    exact (hX.deriv_ne_zero hr0 hr (by simpa using a2)).2 a1 a4.symm

/- The external coordinate of the critical value of an escaping parameter. -/
noncomputable def critU (lam : ℂ) : ℂ :=
  Function.invFunOn (chi lam) (ball 0 (radInf lam)) (critVal lam)⁻¹

theorem critU_eq {lam u : ℂ} (hu : u ∈ ball (0 : ℂ) (radInf lam))
    (h : chi lam u = (critVal lam)⁻¹) : critU lam = u := by
  rw [critU, ← h]
  exact ((isInfCoord_chi lam).injOn (radInf_pos lam) (radInf_le_one lam)).leftInvOn_invFunOn hu

theorem critU_spec {lam : ℂ} (h : lam ∈ escParam) :
    ‖critU lam‖ = radInf lam ^ 3 ∧ critU lam ∈ ball (0 : ℂ) (radInf lam) ∧ critU lam ≠ 0 ∧
      (chi lam (critU lam))⁻¹ = critVal lam := by
  have hr := radInf_lt_one_iff.2 h
  have hr0 := radInf_pos lam
  obtain ⟨u₀, hu₀, he⟩ := exists_critCoordInf hr
  have hn : ‖u₀‖ = radInf lam := by simpa using hu₀
  have hu3 : u₀ ^ 3 ∈ ball (0 : ℂ) (radInf lam) := by
    rw [mem_ball_zero_iff, norm_pow, hn]
    calc radInf lam ^ 3 < radInf lam ^ 1 := pow_lt_pow_right_of_lt_one₀ hr0 hr (by norm_num)
      _ = _ := pow_one _
  have h0 : u₀ ≠ 0 := by rintro rfl; rw [norm_zero] at hn; linarith
  have h1 := critU_eq hu3 (by rw [critVal, ← he, inv_inv])
  rw [h1]
  exact ⟨by rw [norm_pow, hn], hu3, pow_ne_zero 3 h0, he⟩

theorem differentiable_critVal : Differentiable ℂ critVal := by
  have : critVal = fun lam => 4 * lam ^ 3 / 27 := funext critVal_eq
  rw [this]; fun_prop

theorem critVal_ne_zero {lam : ℂ} (h : lam ≠ 0) : critVal lam ≠ 0 := by
  rw [critVal_eq]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 h)) (by norm_num)

/- The external coordinate of the critical value is holomorphic. -/
theorem differentiableAt_critU {lam : ℂ} (h : lam ∈ escParam) : DifferentiableAt ℂ critU lam := by
  obtain ⟨-, hq, -, he⟩ := critU_spec h
  have hl0 := crit_ne_zero_of_esc h
  have hX := isInfCoord_chi lam
  have hqD : (lam, critU lam) ∈ chiDom := by
    change ‖_‖ < _; rwa [mem_ball_zero_iff] at hq
  have hψs := hasStrictFDerivAt_uncurry_chi hqD
  have hvi : AnalyticAt ℂ (fun μ => (critVal μ)⁻¹) lam :=
    (differentiable_critVal.analyticAt lam).inv (critVal_ne_zero hl0)
  have hvs := hvi.hasStrictDerivAt.hasStrictFDerivAt.comp (lam, critU lam)
    (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hFs := hψs.sub hvs
  set F' : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ (Function.uncurry chi) (lam, critU lam) -
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv (fun μ => (critVal μ)⁻¹) lam)).comp
      (ContinuousLinearMap.fst ℂ ℂ ℂ) with hF'
  have hb : F' (0, 1) = deriv (chi lam) (critU lam) := by
    have h1 : HasDerivAt (fun x : ℂ => (lam, x)) ((0 : ℂ), (1 : ℂ)) (critU lam) :=
      (hasDerivAt_const (critU lam) lam).prodMk (hasDerivAt_id' (critU lam))
    have h2 := hψs.hasFDerivAt.comp_hasDerivAt (critU lam) h1
    have h3 := h2.unique (hX.hasDerivAt hq)
    simp [hF', h3]
  have hb0 : deriv (chi lam) (critU lam) ≠ 0 :=
    (hX.deriv_ne_zero (radInf_pos lam) (radInf_le_one lam) hq).1
  have hinv : (F' ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb0), ?_⟩
    ext
    simp [hb]
  set w := hFs.implicitFunctionOfProdDomain hinv with hw
  have hw1 : Tendsto w (𝓝 lam) (𝓝 (critU lam)) := hFs.tendsto_implicitFunctionOfProdDomain hinv
  have hw2 := hFs.eventually_apply_implicitFunctionOfProdDomain hinv
  have hwd : DifferentiableAt ℂ w lam :=
    (hFs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  refine hwd.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ μ in 𝓝 lam, (μ, w μ) ∈ chiDom :=
    (tendsto_id.prodMk_nhds hw1).eventually (isOpen_chiDom.mem_nhds hqD)
  filter_upwards [hw2, h3] with μ h4 h5
  refine critU_eq (by rw [mem_ball_zero_iff]; exact h5) ?_
  have h6 : chi μ (w μ) - (critVal μ)⁻¹ = chi lam (critU lam) - (critVal lam)⁻¹ := h4
  rw [← he, inv_inv, sub_self] at h6
  exact sub_eq_zero.1 h6

/- At the boundary of the set of escaping parameters the coordinate tends to the unit circle. -/
theorem tendsto_norm_critU {lam : ℂ} (h : lam ∉ escParam) :
    Tendsto (fun μ => ‖critU μ‖) (𝓝[escParam] lam) (𝓝 1) := by
  have hr : radInf lam = 1 := le_antisymm (radInf_le_one lam)
    (not_lt.1 fun h1 => h (radInf_lt_one_iff.1 h1))
  have h1 : Tendsto radInf (𝓝[escParam] lam) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact nhdsWithin_le_nhds (eventually_lt_radInf (by rwa [hr]))
    · exact Eventually.of_forall fun μ => (radInf_le_one μ).trans_lt ha
  have h2 := h1.pow 3
  rw [one_pow] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with μ a using (critU_spec a).1.symm

theorem mem_escParam_of_le {lam : ℂ} (h : 7 / 2 ≤ ‖lam‖) : lam ∈ escParam := by
  refine ⟨2, ?_⟩
  have h1 : ‖cub lam (crit lam)‖ = 4 * ‖lam‖ ^ 3 / 27 := by rw [cub_crit]; simp
  have h2 : ‖lam‖ + 2 ≤ ‖cub lam (crit lam)‖ := by
    rw [h1]
    nlinarith [mul_self_nonneg (‖lam‖ - 7 / 2), norm_nonneg lam, mul_nonneg (norm_nonneg lam)
      (mul_self_nonneg (‖lam‖ - 7 / 2))]
  have h3 := two_mul_norm_le_norm_cub h2
  have h4 : (cub lam)^[2] (crit lam) = cub lam (cub lam (crit lam)) := rfl
  rw [h4]; linarith

/- Size of the external coordinate of the critical value for large parameters. -/
theorem norm_critU_bounds {lam : ℂ} (h : 4 ≤ ‖lam‖) :
    27 / 4 * Real.exp (-1) * ‖lam‖⁻¹ ^ 3 ≤ ‖critU lam‖ ∧
      ‖critU lam‖ ≤ 27 / 4 * Real.exp 1 * ‖lam‖⁻¹ ^ 3 := by
  have hesc := mem_escParam_of_le (by linarith : 7 / 2 ≤ ‖lam‖)
  have hl0 := crit_ne_zero_of_esc hesc
  have hlp : 0 < ‖lam‖ := by linarith
  obtain ⟨-, hq, hq0, he⟩ := critU_spec hesc
  have hX := isInfCoord_chi lam
  have hr0 := radInf_pos lam
  have hr := radInf_le_one lam
  have hYn : ‖(critVal lam)⁻¹‖ = 27 / 4 * ‖lam‖⁻¹ ^ 3 := by
    rw [critVal_eq]; simp; field_simp
  have hmem : (lam, (critVal lam)⁻¹) ∈ domInf := by
    have h1 : ‖lam‖⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) h
    have h2 : 0 < ‖lam‖⁻¹ := inv_pos.2 hlp
    constructor
    · simp only [hYn]
      have : ‖lam‖⁻¹ ^ 3 ≤ (1 / 4) ^ 3 := pow_le_pow_left₀ h2.le h1 3
      linarith
    · simp only [norm_mul, hYn]
      have h3 : ‖lam‖ * (27 / 4 * ‖lam‖⁻¹ ^ 3) = 27 / 4 * ‖lam‖⁻¹ ^ 2 := by field_simp
      rw [h3]
      have : ‖lam‖⁻¹ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h2.le h1 2
      linarith
  -- compare the two coordinates after many iterations
  have hq1 : ‖critU lam‖ < 1 := by rw [mem_ball_zero_iff] at hq; linarith
  obtain ⟨n, hn⟩ := ((tendsto_pow_three_pow hq1).eventually (hX.EInf_comp hr0)).exists
  have hit : ∀ m : ℕ, (bMap 3 hInf lam)^[m] (critVal lam)⁻¹ = chi lam (critU lam ^ 3 ^ m) := by
    intro m
    induction m with
    | zero => simp [← he]
    | succ m ih =>
      have h1 := (isBDomain_inf.inv _).iterate m hmem
      have h2 := pow_pow_mem_ball three_ne_zero hr hq m
      have h3 := pow_ne_zero (3 ^ m) hq0
      have h4 := hX.ne_zero _ h2 h3
      rw [Function.iterate_succ_apply', ih]
      rw [ih] at h1
      have h5 := bMap_hInf (z := (chi lam (critU lam ^ 3 ^ m))⁻¹) (inv_ne_zero h4)
        (by rw [inv_inv]; exact h1)
      rw [inv_inv] at h5
      rw [h5, hX.conj _ h2 h3, inv_inv, ← pow_mul, ← pow_succ]
  rw [← hit n, EInf, isBDomain_inf.bCoord_iterate hmem] at hn
  have hnorm : ‖bCoord 3 hInf lam (critVal lam)⁻¹‖ = ‖critU lam‖ := by
    have h2 := congrArg norm hn
    rw [norm_pow, norm_pow] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_pos three_pos n).ne').1 h2
  have h5 := isBDomain_inf.norm_bCoord_le hmem
  have h6 := isBDomain_inf.le_norm_bCoord hmem
  rw [hnorm, hYn] at h5 h6
  exact ⟨by linarith, by linarith⟩

theorem notMem_escParam_of_mem_paramSet {lam : ℂ} (h : lam ∈ paramSet) : lam ∉ escParam := by
  rintro ⟨n, hn⟩
  have h1 := basin_subset_ball lam ((iterate_mem_basin_iff n).2 (immBasin_subset lam h))
  rw [mem_ball_zero_iff] at h1
  linarith

/- An escaping parameter is determined up to three choices by the external coordinate of its
critical value. -/
theorem encard_critU_le {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    {lam | lam ∈ escParam ∧ critU lam = a}.encard ≤ 3 := by
  -- pass to the coordinate `s = 1 / lam`
  set V : Set ℂ := {s | s ≠ 0 → s⁻¹ ∈ escParam} with hV
  have h0V : (0 : ℂ) ∈ V := fun h => absurd rfl h
  have hVn : V ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs hs0
    refine mem_escParam_of_le ?_
    rw [mem_ball_zero_iff] at hs
    rw [norm_inv]
    have h1 : 0 < ‖s‖ := norm_pos_iff.2 hs0
    rw [le_inv_comm₀ (by norm_num) h1]
    refine hs.le.trans ?_
    norm_num
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hVn
    · filter_upwards [(continuousAt_inv₀ hs0).eventually (isOpen_escParam.mem_nhds (hs hs0))]
        with x hx _ using hx
  have hVb : Bornology.IsBounded V := by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_paramSet 0 zero_mem_paramSet
    refine isBounded_iff_forall_norm_le.2 ⟨ε⁻¹, fun s hs => ?_⟩
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [norm_zero]; positivity
    by_contra h1
    push Not at h1
    have h2 : ‖s⁻¹‖ < ε := by rw [norm_inv]; exact inv_lt_of_inv_lt₀ hε h1
    exact notMem_escParam_of_mem_paramSet (hb (by rwa [mem_ball_zero_iff])) (hs hs0)
  -- the cubic zero at the origin
  set g : ℂ → ℂ := fun s => critU s⁻¹ / s ^ 3 with hg
  have hgd : DifferentiableOn ℂ g (V \ {0}) := fun s hs => by
    have hs0 : s ≠ 0 := hs.2
    have h1 : DifferentiableAt ℂ (fun s => critU s⁻¹) s :=
      DifferentiableAt.comp (g := critU) (f := fun s : ℂ => s⁻¹) s
        (differentiableAt_critU (hs.1 hs0)) (differentiableAt_inv hs0)
    exact (h1.div (by fun_prop : DifferentiableAt ℂ (fun s : ℂ => s ^ 3) s)
      (pow_ne_zero 3 hs0)).differentiableWithinAt
  have hsize : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 / 4 →
      27 / 4 * Real.exp (-1) ≤ ‖g s‖ ∧ ‖g s‖ ≤ 27 / 4 * Real.exp 1 := fun s hs0 hs => by
    have h1 : 0 < ‖s‖ := norm_pos_iff.2 hs0
    have h2 : 4 ≤ ‖s⁻¹‖ := by
      rw [norm_inv, le_inv_comm₀ (by norm_num) h1]
      refine hs.le.trans ?_
      norm_num
    obtain ⟨h3, h4⟩ := norm_critU_bounds h2
    rw [norm_inv, inv_inv] at h3 h4
    simp only [hg, norm_div, norm_pow]
    constructor
    · rwa [le_div_iff₀ (by positivity)]
    · rwa [div_le_iff₀ (by positivity)]
  have hbd : BddAbove (norm ∘ g '' (V \ {0})) := by
    refine ⟨64 + 27 / 4 * Real.exp 1, ?_⟩
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    have hs0' : s ≠ 0 := hs0
    have he := Real.exp_pos 1
    rcases lt_or_ge ‖s‖ (1 / 4) with h1 | h1
    · exact (hsize s hs0' h1).2.trans (by linarith)
    · have h2 := (critU_spec (hs hs0')).2.1
      rw [mem_ball_zero_iff] at h2
      have h3 : ‖critU s⁻¹‖ ≤ 1 := h2.le.trans (radInf_le_one _)
      have h4 : (1 / 4 : ℝ) ^ 3 ≤ ‖s‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
      simp only [Function.comp, hg, norm_div, norm_pow]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [pow_pos (norm_pos_iff.2 hs0') 3]
  have hkd := Complex.differentiableOn_update_limUnder_of_bddAbove hVn hgd hbd
  set k := Function.update g 0 (limUnder (𝓝[≠] 0) g) with hk
  have hkne : ∀ s : ℂ, s ≠ 0 → k s = g s := fun s hs => Function.update_of_ne hs _ _
  have hk0 : k 0 ≠ 0 := by
    have hc : ContinuousAt k 0 := (hkd.differentiableAt hVn).continuousAt
    have hnb : (𝓝[≠] (0 : ℂ)).NeBot := inferInstance
    have hct : Tendsto (fun x => ‖k x‖) (𝓝[≠] 0) (𝓝 ‖k 0‖) :=
      hc.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : 27 / 4 * Real.exp (-1) ≤ ‖k 0‖ := by
      refine ge_of_tendsto hct ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4))] with y hy hy1
      have hy0 : y ≠ 0 := hy
      rw [hkne y hy0]
      exact (hsize y hy0 (by simpa using hy1)).1
    intro h2
    rw [h2, norm_zero] at h1
    have := Real.exp_pos (-1)
    linarith
  set h : ℂ → ℂ := fun s => s ^ 3 * k s with hh
  have hhne : ∀ s : ℂ, s ≠ 0 → h s = critU s⁻¹ := fun s hs => by
    simp only [hh, hkne s hs, hg]; field_simp
  have hh0 : h 0 = 0 := by simp [hh]
  have hpr : IsProperMap' V h := by
    refine ⟨hVo, hVb, (by fun_prop : DifferentiableOn ℂ (fun s : ℂ => s ^ 3) V).mul hkd,
      fun s hs => ?_, fun x hx => ?_⟩
    · rcases eq_or_ne s 0 with rfl | hs0
      · rw [hh0]; exact mem_ball_self one_pos
      · rw [hhne s hs0]
        exact ball_subset_ball (radInf_le_one _) (critU_spec (hs hs0)).2.1
    · rw [hVo.frontier_eq] at hx
      have hx0 : x ≠ 0 := by rintro rfl; exact hx.2 h0V
      have hxe : x⁻¹ ∉ escParam := fun h1 => hx.2 fun _ => h1
      have h1 : Tendsto (fun s : ℂ => s⁻¹) (𝓝[V] x) (𝓝[escParam] x⁻¹) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(tendsto_inv₀ hx0).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)]
          with s a b using a b
      refine ((tendsto_norm_critU hxe).comp h1).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx0)] with s hs
      simp only [Function.comp, hhne s hs]
  have huniq : ∀ s ∈ V, h s = 0 → s = 0 := fun s hs hs' => by
    by_contra hs0
    rw [hhne s hs0] at hs'
    exact (critU_spec (hs hs0)).2.2.1 hs'
  have hmult : HasMult h 0 3 := by
    have hha := hpr.analyticAt h0V
    have hord : analyticOrderAt (fun z => h z - h 0) 0 = (3 : ℕ) := by
      have hsub : (fun z => h z - h 0) = h := by funext z; rw [hh0, sub_zero]
      rw [hsub, hha.analyticOrderAt_eq_natCast]
      exact ⟨k, hkd.analyticAt hVn, hk0, Eventually.of_forall fun z => by
        simp only [hh, sub_zero, smul_eq_mul]⟩
    obtain ⟨u, s, hso, hzs, hu0, -, hua, hui, hue⟩ :=
      hha.exists_eq_add_pow_of_analyticOrderAt_eq hord
    exact hasMult_of_eq_pow (by norm_num) hso hzs hu0 hua hui hue
  have hcount := hpr.encard_fiber_le_of_unique h0V hh0 huniq hmult ha
  -- transfer to the parameter
  have hinj : InjOn (fun lam : ℂ => lam⁻¹) {lam | lam ∈ escParam ∧ critU lam = a} :=
    inv_injective.injOn
  rw [← hinj.encard_image]
  refine (encard_le_encard ?_).trans hcount
  rintro _ ⟨lam, ⟨h1, h2⟩, rfl⟩
  have hl0 := crit_ne_zero_of_esc h1
  exact ⟨fun _ => by rwa [inv_inv], by rw [hhne _ (inv_ne_zero hl0), inv_inv, h2]⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary
