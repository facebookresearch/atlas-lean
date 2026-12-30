/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.Gluing

/-!
# Lines, the maximum principle and the three-circle estimate

We compute second derivatives along real lines. For a `C²` function with nonnegative Levi form on
the closed outer ball and upper bounds `a ≤ b` on concentric closed balls of radii `0 < r < R`, the
logarithmic interpolation of `a, b` bounds the function on the annulus (`three_circle`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter
open scoped ContDiff Topology

variable {n : ℕ}

theorem hasDerivAt_line {G : En n → ℝ} {z u : En n} (hG : ContDiffAt ℝ 2 G z) :
    (∀ᶠ t : ℝ in 𝓝 0, HasDerivAt (fun s : ℝ ↦ G (z + s • u)) (fderiv ℝ G (z + t • u) u) t) ∧
      HasDerivAt (fun t : ℝ ↦ fderiv ℝ G (z + t • u) u) (secondDeriv G z u) 0 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ z + s • u) u t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const u).const_add z
  have hcont : ContinuousAt (fun s : ℝ ↦ z + s • u) 0 := (hline 0).continuousAt
  have h0 : (fun s : ℝ ↦ z + s • u) 0 = z := by simp
  constructor
  · have h1 : ∀ᶠ y in 𝓝 ((fun s : ℝ ↦ z + s • u) 0), ContDiffAt ℝ 2 G y := by
      rw [h0]; exact hG.eventually (by simp)
    filter_upwards [hcont.eventually h1] with t ht
    exact (ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  · have h2 : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) z) (z + (0 : ℝ) • u) := by
      have := ((hG.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
      simpa using this
    have h3 := h2.comp_hasDerivAt (0 : ℝ) (hline 0)
    have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [secondDeriv_eq] using h4

private theorem secondDeriv_nonpos_of_max {G : En n → ℝ} {z u : En n} (hG : ContDiffAt ℝ 2 G z)
    (hmax : IsLocalMax (fun t : ℝ ↦ G (z + t • u)) 0) : secondDeriv G z u ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨h1, h2⟩ := hasDerivAt_line (u := u) hG
  set g : ℝ → ℝ := fun t ↦ G (z + t • u) with hg
  have hd : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ G (z + t • u) u := by
    filter_upwards [h1] with t ht using ht.deriv
  have hdd : deriv (deriv g) 0 = secondDeriv G z u := by rw [hd.deriv_eq]; exact h2.deriv
  have hd0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin g 0 := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hd0
    (h1.self_of_nhds.continuousAt)
  have hconst : g =ᶠ[𝓝 0] fun _ ↦ g 0 := by
    filter_upwards [hmax, hmin] with t h3 h4 using le_antisymm h3 h4
  have h5 : deriv g =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hconst.eventually_nhds] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht]; simp
  rw [← hdd, h5.deriv_eq] at hpos
  simp at hpos

private theorem secondDeriv_affine (L : En n →L[ℝ] ℝ) (c : ℝ) (z u : En n) :
    secondDeriv (fun y ↦ L y + c) z u = 0 := by
  have : fderiv ℝ (fun y ↦ L y + c) = fun _ ↦ L := by funext y; simp
  rw [secondDeriv_eq, this]; simp

private theorem exists_log_line (x e : En n) (he : ‖e‖ = 1) :
    ∃ q : En n → ℝ, ContDiff ℝ ∞ q ∧ (∀ ζ : ℂ, q (x + ζ • e) = ‖ζ‖ ^ 2) ∧
      (∀ z, secondDeriv q z e + secondDeriv q z (I • e) = 4) ∧
      (∀ z, 0 < q z → secondDeriv (fun y ↦ Real.log (q y)) z e + secondDeriv
        (fun y ↦ Real.log (q y)) z (I • e) = 0) := by
  let L : En n →L[ℝ] ℂ := (innerSL ℂ e).restrictScalars ℝ
  let L1 : En n →L[ℝ] ℝ := Complex.reCLM.comp L
  let L2 : En n →L[ℝ] ℝ := Complex.imCLM.comp L
  let l1 : En n → ℝ := fun y ↦ L1 y + -(L1 x)
  let l2 : En n → ℝ := fun y ↦ L2 y + -(L2 x)
  have hee : L e = 1 := by
    change inner ℂ e e = 1
    rw [inner_self_eq_norm_sq_to_K, he]; simp
  have hIe : L (I • e) = I := by
    change inner ℂ e (I • e) = I
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]; simp
  have c1 : ContDiff ℝ ∞ l1 := L1.contDiff.add contDiff_const
  have c2 : ContDiff ℝ ∞ l2 := L2.contDiff.add contDiff_const
  have f1 : ∀ z u, fderiv ℝ l1 z u = L1 u := fun z u ↦ by
    have : fderiv ℝ l1 z = L1 := by simp [l1]
    rw [this]
  have f2 : ∀ z u, fderiv ℝ l2 z u = L2 u := fun z u ↦ by
    have : fderiv ℝ l2 z = L2 := by simp [l2]
    rw [this]
  have c1' : ∀ z, ContDiffAt ℝ 2 l1 z := fun z ↦ (c1.of_le (by simp)).contDiffAt
  have c2' : ∀ z, ContDiffAt ℝ 2 l2 z := fun z ↦ (c2.of_le (by simp)).contDiffAt
  let q : En n → ℝ := fun y ↦ l1 y * l1 y + l2 y * l2 y
  have hq2 : ∀ z u, secondDeriv q z u = 2 * (L1 u ^ 2 + L2 u ^ 2) := fun z u ↦ by
    have h1 := secondDeriv_add ((c1' z).mul (c1' z)) ((c2' z).mul (c2' z)) u
    have h2 : secondDeriv q z u = _ := h1
    rw [h2, secondDeriv_mul (c1' z) (c1' z), secondDeriv_mul (c2' z) (c2' z),
      secondDeriv_affine L1 (-(L1 x)) z u,
      secondDeriv_affine L2 (-(L2 x)) z u, f1, f2]
    ring
  have hq1 : ∀ z u, fderiv ℝ q z u = 2 * (l1 z * L1 u + l2 z * L2 u) := fun z u ↦ by
    have d1 := (c1' z).differentiableAt (by norm_num)
    have secondDeriv := (c2' z).differentiableAt (by norm_num)
    have h1 : fderiv ℝ q z = _ :=
      ((d1.hasFDerivAt.mul d1.hasFDerivAt).add
        (secondDeriv.hasFDerivAt.mul secondDeriv.hasFDerivAt)).fderiv
    rw [h1]
    simp only [add_apply, smul_apply, smul_eq_mul, f1, f2]
    ring
  have e1 : L1 e = 1 := by simp [L1, hee]
  have e2 : L2 e = 0 := by simp [L2, hee]
  have e3 : L1 (I • e) = 0 := by simp only [L1, ContinuousLinearMap.comp_apply, hIe]; simp
  have e4 : L2 (I • e) = 1 := by simp only [L2, ContinuousLinearMap.comp_apply, hIe]; simp
  have cq : ContDiff ℝ ∞ q := (c1.mul c1).add (c2.mul c2)
  refine ⟨q, cq, fun ζ ↦ ?_, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · have h1 : L (x + ζ • e) = L x + ζ := by
      change inner ℂ e (x + ζ • e) = inner ℂ e x + ζ
      rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]; simp
    have h2 : l1 (x + ζ • e) = ζ.re := by
      simp only [l1, L1, ContinuousLinearMap.comp_apply, h1]; simp
    have h3 : l2 (x + ζ • e) = ζ.im := by
      simp only [l2, L2, ContinuousLinearMap.comp_apply, h1]; simp
    simp only [q, h2, h3]
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  · rw [hq2, hq2, e1, e2, e3, e4]; norm_num
  · have cq' : ContDiffAt ℝ 2 q z := (cq.of_le (by simp)).contDiffAt
    rw [secondDeriv_log cq' hz.ne', secondDeriv_log cq' hz.ne', hq2, hq2, hq1, hq1, e1, e2, e3, e4]
    have h1 : q z ≠ 0 := hz.ne'
    have h2 : q z = l1 z * l1 z + l2 z * l2 z := rfl
    field_simp
    rw [h2]; ring

theorem three_circle {U : En n → ℝ} {x : En n} {r R a b : ℝ} (hr : 0 < r) (hrR : r < R)
    (hU : ∀ z ∈ Metric.closedBall x R, ContDiffAt ℝ 2 U z)
    (hL : ∀ z ∈ Metric.closedBall x R, ∀ u, 0 ≤ secondDeriv U z u + secondDeriv U z (I • u))
    (ha : ∀ z ∈ Metric.closedBall x r, U z ≤ a) (hb : ∀ z ∈ Metric.closedBall x R, U z ≤ b)
    (hab : a ≤ b) {z : En n} (hz : z ∈ Metric.closedBall x R) (hzr : r ≤ ‖z - x‖) :
    U z ≤ a + (b - a) * (Real.log (‖z - x‖ / r) / Real.log (R / r)) := by
  have hzx : 0 < ‖z - x‖ := hr.trans_le hzr
  set e : En n := ((‖z - x‖⁻¹ : ℝ) : ℂ) • (z - x) with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hzx.ne'
  have hze : z = x + ((‖z - x‖ : ℝ) : ℂ) • e := by
    rw [hedef, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hzx.ne']; simp
  obtain ⟨q, hq, hqζ, hq4, hqlog⟩ := exists_log_line x e he
  have hlog : 0 < Real.log (R / r) := Real.log_pos (by rwa [lt_div_iff₀ hr, one_mul])
  set c : ℝ := (b - a) / Real.log (R / r) with hc
  have hc0 : 0 ≤ c := div_nonneg (by linarith) hlog.le
  have hball : ∀ ζ : ℂ, ‖ζ‖ ≤ R → x + ζ • e ∈ Metric.closedBall x R := fun ζ hζ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one]
    exact hζ
  suffices H : ∀ ε > 0, U z - a - c * (1 / 2 * Real.log (q z) - Real.log r) +
      ε * (q z - R ^ 2) ≤ 0 by
    have hqz : q z = ‖z - x‖ ^ 2 := by
      conv_lhs => rw [hze]
      rw [hqζ, Complex.norm_real, Real.norm_of_nonneg hzx.le]
    have h1 : U z - a - c * (1 / 2 * Real.log (q z) - Real.log r) ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have hR0 : 0 < R := hr.trans hrR
      have hR2 : 0 < R ^ 2 := by positivity
      have := H (δ / R ^ 2) (by positivity)
      have h2 : δ / R ^ 2 * (q z - R ^ 2) = δ / R ^ 2 * q z - δ := by field_simp
      have h3 : 0 ≤ δ / R ^ 2 * q z := by rw [hqz]; positivity
      linarith
    have h4 : 1 / 2 * Real.log (q z) - Real.log r = Real.log (‖z - x‖ / r) := by
      rw [hqz, Real.log_pow, Real.log_div hzx.ne' hr.ne']; push_cast; ring
    rw [h4] at h1
    have h5 : c * Real.log (‖z - x‖ / r) =
        (b - a) * (Real.log (‖z - x‖ / r) / Real.log (R / r)) := by rw [hc]; ring
    linarith
  intro ε hε
  let K : Set ℂ := {ζ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun ζ hζ ↦ by
        simpa using hζ.2
  let G : En n → ℝ := fun y ↦ U y + (-(c / 2)) * Real.log (q y) + ε * q y
  have hqpos : ∀ ζ ∈ K, 0 < q (x + ζ • e) := fun ζ hζ ↦ by
    rw [hqζ]; have := hr.trans_le hζ.1; positivity
  have hline : Continuous fun ζ : ℂ ↦ x + ζ • e := by fun_prop
  have hcont : ContinuousOn (fun ζ : ℂ ↦ G (x + ζ • e)) K := by
    have h1 : ContinuousOn (fun ζ : ℂ ↦ U (x + ζ • e)) K := fun ζ hζ ↦
      (ContinuousAt.comp (f := fun ζ : ℂ ↦ x + ζ • e) (g := U)
        (hU _ (hball ζ hζ.2)).continuousAt hline.continuousAt).continuousWithinAt
    have h2 : Continuous fun ζ : ℂ ↦ q (x + ζ • e) := hq.continuous.comp hline
    exact (h1.add (continuousOn_const.mul
      (h2.continuousOn.log fun ζ hζ ↦ (hqpos ζ hζ).ne'))).add
        (continuousOn_const.mul h2.continuousOn)
  have hzK : ((‖z - x‖ : ℝ) : ℂ) ∈ K := by
    refine ⟨?_, ?_⟩ <;> rw [Complex.norm_real, Real.norm_of_nonneg hzx.le]
    · exact hzr
    · simpa [dist_eq_norm] using hz
  obtain ⟨ζ₀, hζ₀, hmax⟩ := hK.exists_isMaxOn ⟨_, hzK⟩ hcont
  have hGz : G z ≤ G (x + ζ₀ • e) := by
    have := hmax hzK
    simp only [mem_ofPred_eq] at this
    rwa [← hze] at this
  have hbound : G (x + ζ₀ • e) ≤ a - c * Real.log r + ε * R ^ 2 := by
    have hz0 : 0 < ‖ζ₀‖ := hr.trans_le hζ₀.1
    have hG0 : G (x + ζ₀ • e) = U (x + ζ₀ • e) - c * Real.log ‖ζ₀‖ + ε * ‖ζ₀‖ ^ 2 := by
      simp only [G, hqζ]; rw [Real.log_pow]; push_cast; ring
    by_cases h1 : ‖ζ₀‖ = r
    · have h2 : U (x + ζ₀ • e) ≤ a := ha _ (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one, h1])
      rw [hG0, h1]
      have : r ^ 2 ≤ R ^ 2 := by nlinarith
      nlinarith
    by_cases h2 : ‖ζ₀‖ = R
    · have h3 : U (x + ζ₀ • e) ≤ b := hb _ (hball _ hζ₀.2)
      rw [hG0, h2]
      have h4 : c * Real.log R = c * Real.log r + (b - a) := by
        have h5 : Real.log (R / r) = Real.log R - Real.log r :=
          Real.log_div (hr.trans hrR).ne' hr.ne'
        have h6 : c * Real.log (R / r) = b - a := by rw [hc]; field_simp
        rw [h5] at h6; linarith
      linarith
    exfalso
    have hint1 : r < ‖ζ₀‖ := lt_of_le_of_ne hζ₀.1 (Ne.symm h1)
    have hint2 : ‖ζ₀‖ < R := lt_of_le_of_ne hζ₀.2 h2
    set z₀ : En n := x + ζ₀ • e with hz₀
    have hz₀b : z₀ ∈ Metric.closedBall x R := hball _ hζ₀.2
    have hq0 : 0 < q z₀ := hqpos ζ₀ hζ₀
    have cU := hU z₀ hz₀b
    have cq : ContDiffAt ℝ 2 q z₀ := (hq.of_le (by simp)).contDiffAt
    have clog : ContDiffAt ℝ 2 (fun y ↦ Real.log (q y)) z₀ := cq.log hq0.ne'
    have cG1 : ContDiffAt ℝ 2 (fun y ↦ (-(c / 2)) * Real.log (q y)) z₀ := contDiffAt_const.mul clog
    have cG2 : ContDiffAt ℝ 2 (fun y ↦ ε * q y) z₀ := contDiffAt_const.mul cq
    have cG : ContDiffAt ℝ 2 G z₀ := (cU.add cG1).add cG2
    have hd2 : ∀ u, secondDeriv G z₀ u =
      secondDeriv U z₀ u + (-(c / 2)) * secondDeriv (fun y ↦ Real.log (q y)) z₀ u +
        ε * secondDeriv q z₀ u := fun u ↦ by
      have h3 : secondDeriv G z₀ u = _ := secondDeriv_add (cU.add cG1) cG2 u
      rw [h3, secondDeriv_add cU cG1, secondDeriv_const_mul clog, secondDeriv_const_mul cq]
    have hloc : ∀ η : ℂ, IsLocalMax (fun t : ℝ ↦ G (z₀ + t • (η • e))) 0 := by
      intro η
      have hcl : ContinuousAt (fun t : ℝ ↦ ‖ζ₀ + (t : ℂ) * η‖) 0 := by fun_prop
      have e1 : ∀ᶠ t : ℝ in 𝓝 0, r < ‖ζ₀ + (t : ℂ) * η‖ :=
        hcl.eventually (lt_mem_nhds (by simpa using hint1))
      have e2 : ∀ᶠ t : ℝ in 𝓝 0, ‖ζ₀ + (t : ℂ) * η‖ < R :=
        hcl.eventually (gt_mem_nhds (by simpa using hint2))
      filter_upwards [e1, e2] with t h3 h4
      have h5 : z₀ + t • (η • e) = x + (ζ₀ + (t : ℂ) * η) • e := by
        rw [hz₀, add_smul, ← smul_smul, add_assoc]; rfl
      have h6 := hmax (show ζ₀ + (t : ℂ) * η ∈ K from ⟨h3.le, h4.le⟩)
      simp only [mem_ofPred_eq] at h6
      rw [h5]; simpa using h6
    have m1 := secondDeriv_nonpos_of_max (u := (1 : ℂ) • e) cG (hloc 1)
    have m2 := secondDeriv_nonpos_of_max (u := I • e) cG (hloc I)
    rw [one_smul, hd2] at m1
    rw [hd2] at m2
    have h7 := hL z₀ hz₀b e
    have h8 := hq4 z₀
    have h9 := hqlog z₀ hq0
    have h10 : -(c / 2) * secondDeriv (fun y ↦ Real.log (q y)) z₀ e +
        -(c / 2) * secondDeriv (fun y ↦ Real.log (q y)) z₀ (I • e) = 0 :=
          by rw [← mul_add, h9, mul_zero]
    have h11 : ε * secondDeriv q z₀ e + ε * secondDeriv q z₀ (I • e) = ε * 4 :=
      by rw [← mul_add, h8]
    linarith
  have hGz' : G z = U z - c / 2 * Real.log (q z) + ε * q z := by simp only [G]; ring
  linarith

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
