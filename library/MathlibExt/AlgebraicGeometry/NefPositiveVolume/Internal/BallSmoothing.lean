/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal.BallEnvelope

/-!
# Mollifications of the envelope on the unit ball

The envelope is Lipschitz on smaller balls (`BallProblem.envelope_lip`) and is approximated
uniformly from below by members of the family (`BallProblem.envelope_approx_fam`). For a smooth
compactly supported kernel `p` and a continuous compactly supported `f`, the second directional
derivative of `mollify p f` is the convolution of `f` with the corresponding second derivative of
`p` (`secondDeriv_mollify_left`).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal

local notation "En" => KahlerClassGeometry.Coordinates

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ}

private theorem second_deriv_nonpos {f f' : ℝ → ℝ} {c : ℝ}
    (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (f' t) t) (h2 : HasDerivAt f' c 0)
    (hmax : IsLocalMax f 0) : c ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd : deriv f =ᶠ[𝓝 0] f' := by
    filter_upwards [h1] with t ht using ht.deriv
  have hdd : deriv (deriv f) 0 = c := by rw [hd.deriv_eq]; exact h2.deriv
  have hd0 : deriv f 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos (by rw [hdd]; exact hpos) hd0
    (h1.self_of_nhds.continuousAt)
  have hconst : f =ᶠ[𝓝 0] fun _ ↦ f 0 := by
    filter_upwards [hmax, hmin] with t h3 h4 using le_antisymm h3 h4
  have h5 : deriv f =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hconst.eventually_nhds] with t ht
    rw [Filter.EventuallyEq.deriv_eq ht]; simp
  rw [← hdd, h5.deriv_eq] at hpos
  simp at hpos

theorem secondDeriv_le_of_diff {g : En n → ℝ} {x u : En n} {C : ℝ} (hg : ContDiffAt ℝ 2 g x)
    (h : ∀ᶠ s : ℝ in 𝓝 0, g (x + s • u) + g (x - s • u) - 2 * g x ≤ C * s ^ 2) :
    secondDeriv g x u ≤ C := by
  obtain ⟨a1, a2⟩ := hasDerivAt_line (u := u) hg
  obtain ⟨b1, b2⟩ := hasDerivAt_line (u := -u) hg
  have hneg : secondDeriv g x (-u) = secondDeriv g x u := by simp [secondDeriv_eq]
  rw [hneg] at b2
  have hC : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ C * s ^ 2) (2 * C * t) t := fun t ↦ by
    have := (hasDerivAt_pow 2 t).const_mul C
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at this
    exact this.congr_deriv (by ring)
  have hC' : HasDerivAt (fun t : ℝ ↦ 2 * C * t) (2 * C) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * C)
  have key := second_deriv_nonpos
    (f := fun s ↦ g (x + s • u) + g (x + s • (-u)) - C * s ^ 2)
    (f' := fun t ↦ fderiv ℝ g (x + t • u) u + fderiv ℝ g (x + t • (-u)) (-u) - 2 * C * t)
    (c := secondDeriv g x u + secondDeriv g x u - 2 * C) (by
      filter_upwards [a1, b1] with t h1 h2 using (h1.add h2).sub (hC t))
    ((a2.add b2).sub hC') (by
      filter_upwards [h] with s hs
      simp only [zero_smul, add_zero, smul_neg, neg_zero]
      rw [← sub_eq_add_neg]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
      linarith)
  linarith

private theorem mollify_comm (p f : En n → ℝ) (x : En n) : mollify p f x = mollify f p x := by
  rw [mollify, mollify, ← integral_sub_left_eq_self (fun q ↦ p q * f (x - q)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only [sub_sub_cancel]; ring

theorem secondDeriv_mollify_left {p f : En n → ℝ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hf : Continuous f) (hfc : HasCompactSupport f) (x u : En n) :
    secondDeriv (mollify p f) x u = mollify f (fun y ↦ secondDeriv p y u) x := by
  have hp2 : ContDiff ℝ 2 p := hp.of_le (by simp)
  have hm : ContDiff ℝ 2 (mollify f p) := by
    have h1 : mollify f p = mollify p f := by funext x; exact (mollify_comm p f x).symm
    rw [h1]; exact (mollify_contDiff hp hpc hf).of_le (by simp)
  have h1 : mollify p f = mollify f p := by funext x; exact mollify_comm p f x
  rw [h1]
  obtain ⟨h1, h2⟩ := hasDerivAt_line (u := u) (hm.contDiffAt (x := x))
  have hg1 : ContDiff ℝ 1 fun y ↦ fderiv ℝ p y u :=
    (hp2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have h3 : ∀ t : ℝ, fderiv ℝ (mollify f p) (x + t • u) u =
    mollify f (fun y ↦ fderiv ℝ p y u) (x + t • u) :=
    fun t ↦ by
      have h4 := mollify_deriv hf hfc (hp2.of_le (by norm_num)) x u t
      have h5 : HasDerivAt (fun s : ℝ ↦ mollify f p (x + s • u))
        (fderiv ℝ (mollify f p) (x + t • u) u) t := by
        have h6 : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
          simpa using ((hasDerivAt_id t).smul_const u).const_add x
        exact ((hm.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt t h6
      exact h5.unique h4
  have h7 := mollify_deriv hf hfc hg1 x u 0
  simp only [h3] at h2
  have h8 := h2.unique h7
  rw [h8]
  simp only [zero_smul, add_zero, mollify]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  simp only
  congr 1
  have h9 := ((hp2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    (x - q)).hasFDerivAt.clm_apply (hasFDerivAt_const u (x - q))
  have h10 : fderiv ℝ (fun y ↦ fderiv ℝ p y u) (x - q) = _ := h9.fderiv
  rw [h10]; simp [secondDeriv_eq]

namespace BallProblem

variable (P : BallProblem n)

private theorem fam_smoothMax {h₁ h₂ : En n → ℝ} (h1 : h₁ ∈ LocalFamily P.X P.G P.φ)
    (h2 : h₂ ∈ LocalFamily P.X P.G P.φ)
    {ε : ℝ} (hε : 0 < ε) : (fun z ↦ smoothMax ε (h₁ z) (h₂ z) - ε) ∈ LocalFamily P.X P.G P.φ := by
  refine ⟨?_, fun z hz ↦ ⟨?_, ?_⟩, fun z hz ↦ ?_⟩
  · have hc : ContinuousOn (fun z ↦ (h₁ z - h₂ z) / ε) (Metric.closedBall 0 1) :=
      (h1.1.sub h2.1).div_const ε
    exact (h2.1.add (continuousOn_const.mul
      (smoothPosPart_contDiff.continuous.comp_continuousOn hc))).sub
      continuousOn_const
  · exact (smoothMax_contDiffAt (m := ⊤) (h1.2.1 z hz).1 (h2.2.1 z hz).1 ε).sub contDiffAt_const
  · have c1 : ContDiffAt ℝ 2 h₁ z := (h1.2.1 z hz).1.of_le (by simp)
    have c2 : ContDiffAt ℝ 2 h₂ z := (h2.2.1 z hz).1.of_le (by simp)
    rw [ddcEuclid_sub_const (smoothMax_contDiffAt (m := 2) c1 c2 ε)]
    have := mongeAmpereSet_smoothMax c1 c2 hε (h1.2.1 z hz).2 (h2.2.1 z hz).2
    convert this using 2; ring
  · have b1 := h1.2.2 z hz
    have b2 := h2.2.2 z hz
    have b3 := smoothMax_le (a := h₁ z) (b := h₂ z) hε
    have b4 : max (h₁ z) (h₂ z) ≤ P.φ z := max_le b1 b2
    simp only; linarith

theorem envelope_lip {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) : ∃ L : NNReal,
    LipschitzOnWith L P.envelope (Metric.closedBall 0 r₀) := by
  obtain ⟨C, t₁, hC, ht₁, -, h⟩ := P.envelope_regular hr₀ hr₁
  have hB := P.B_nonneg
  refine ⟨⟨C + 2 * P.B / t₁, by positivity⟩, LipschitzOnWith.of_le_add_mul _ fun x hx y hy ↦ ?_⟩
  have hx1 : ‖x‖ ≤ r₀ := by simpa using hx
  have hy1 : ‖y‖ ≤ r₀ := by simpa using hy
  change P.envelope x ≤ P.envelope y + (C + 2 * P.B / t₁) * dist x y
  rw [dist_eq_norm, add_mul]
  by_cases hd : ‖x - y‖ ≤ t₁
  · have := (h y (x - y) hy1 hd).1
    rw [add_sub_cancel] at this
    have h0 : 0 ≤ 2 * P.B / t₁ * ‖x - y‖ := by positivity
    linarith
  · push Not at hd
    have h1 := (abs_le.mp (P.abs_envelope_le (z := x) (by simpa using hx1.trans hr₁.le))).2
    have h2 := (abs_le.mp (P.abs_envelope_le (z := y) (by simpa using hy1.trans hr₁.le))).1
    have h3 : 2 * P.B ≤ 2 * P.B / t₁ * ‖x - y‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ht₁]
      exact mul_le_mul_of_nonneg_left hd.le (by positivity)
    have h4 : 0 ≤ C * ‖x - y‖ := by positivity
    linarith

theorem envelope_approx_fam {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : r₀ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ LocalFamily P.X P.G P.φ, ∀ z ∈ Metric.closedBall (0 : En n) r₀,
      P.envelope z ≤ h z + ε := by
  classical
  obtain ⟨L, hL⟩ := P.envelope_lip (r₀ := (1 + r₀) / 2) (by linarith) (by linarith)
  have hK : IsCompact (Metric.closedBall (0 : En n) r₀) := isCompact_closedBall _ _
  have hsub : Metric.closedBall (0 : En n) r₀ ⊆ Metric.ball (0 : En n) ((1 + r₀) / 2) :=
    Metric.closedBall_subset_ball (by linarith)
  have hloc : ∀ x ∈ Metric.closedBall (0 : En n) r₀, ∃ h ∈ LocalFamily P.X P.G P.φ,
      ∀ᶠ z in 𝓝 x, P.envelope z < h z + ε / 2 := by
    intro x hx
    have hx1 : x ∈ Metric.closedBall (0 : En n) 1 :=
      Metric.closedBall_subset_closedBall hr₁.le hx
    obtain ⟨t, ⟨h, hh, rfl⟩, ht⟩ := exists_lt_of_lt_csSup
      (s := (fun h : En n → ℝ ↦ h x) '' LocalFamily P.X P.G P.φ) ⟨_, _, P.h₀_mem, rfl⟩
      (sub_lt_self (P.envelope x) (show 0 < ε / 4 by positivity))
    refine ⟨h, hh, ?_⟩
    have c1 : ContinuousAt P.envelope x := by
      have hm : Metric.ball (0 : En n) ((1 + r₀) / 2) ∈ 𝓝 x :=
        Metric.isOpen_ball.mem_nhds (hsub hx)
      exact hL.continuousOn.continuousAt (mem_of_superset hm Metric.ball_subset_closedBall)
    have c2 : ContinuousAt h x := (hh.2.1 x (Metric.closedBall_subset_ball hr₁ hx)).1.continuousAt
    have h3 : (fun z ↦ P.envelope z - h z) x < ε / 2 := by
      simp only at ht ⊢; linarith
    filter_upwards [(c1.sub c2).eventually (gt_mem_nhds h3)] with z hz
    have hz' : P.envelope z - h z < ε / 2 := hz
    linarith
  choose! H hH1 hH2 using hloc
  obtain ⟨T, hT1, hT2⟩ := hK.elim_nhds_subcover (fun x ↦ {z | P.envelope z < H x z + ε / 2}) hH2
  have key : ∀ T : Finset (En n), (∀ x ∈ T, x ∈ Metric.closedBall (0 : En n) r₀) → ∀ ε' > 0,
      ∃ h ∈ LocalFamily P.X P.G P.φ, ∀ x ∈ T, ∀ z, H x z ≤ h z + ε' := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ ε' _; exact ⟨_, P.h₀_mem, by simp⟩
    | insert a T ha ih =>
      intro hT ε' hε'
      obtain ⟨h, hh, hhT⟩ := ih (fun x hx ↦ hT x (by simp [hx])) (ε' / 2) (by positivity)
      refine ⟨_, P.fam_smoothMax (hH1 a (hT a (by simp))) hh (show 0 < ε' / 4 by positivity),
        fun x hx z ↦ ?_⟩
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · have := le_smoothMax_left (a := H x z) (b := h z) (show 0 < ε' / 4 by positivity)
        linarith
      · have := le_smoothMax_right (a := H a z) (b := h z) (show 0 < ε' / 4 by positivity)
        have := hhT x hx z
        linarith
  obtain ⟨h, hh, hhT⟩ := key T hT1 (ε / 2) (by positivity)
  refine ⟨h, hh, fun z hz ↦ ?_⟩
  have := hT2 hz
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at this
  obtain ⟨x, hx, hxz⟩ := this
  have := hhT x hx z
  linarith

end BallProblem

end MathlibExt.AlgebraicGeometry.NefPositiveVolume.Internal
