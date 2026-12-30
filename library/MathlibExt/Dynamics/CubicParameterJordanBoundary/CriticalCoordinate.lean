/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Continuation
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic

/-!
# The free critical point in the internal coordinate
-/

@[expose] public section

/-!
## The Boettcher coordinate of the critical value
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The critical value of `cub lam` at the free critical point. -/
noncomputable def critVal (lam : ℂ) : ℂ := cub lam (crit lam)

theorem critVal_eq (lam : ℂ) : critVal lam = 4 * lam ^ 3 / 27 := cub_crit lam

/- The Boettcher coordinate of the critical value, when it lies in the largest disc. -/
noncomputable def critQ (lam : ℂ) : ℂ :=
  Function.invFunOn (psi lam) (ball 0 (rad lam)) (critVal lam)

theorem critQ_eq {lam ζ : ℂ} (hlam : lam ≠ 0) (hζ : ζ ∈ ball (0 : ℂ) (rad lam))
    (h : psi lam ζ = critVal lam) : critQ lam = ζ := by
  have hinj := (isInvCoord_psi hlam).injOn hlam (rad_le_one hlam) (rad_pos hlam)
  rw [critQ, ← h]
  exact hinj.leftInvOn_invFunOn hζ

theorem critQ_spec {lam : ℂ} (hlam : lam ≠ 0) (hr : rad lam < 1) :
    ‖critQ lam‖ = rad lam ^ 2 ∧ critQ lam ∈ ball (0 : ℂ) (rad lam) ∧
      psi lam (critQ lam) = critVal lam ∧
      ∃ ζ₀ ∈ sphere (0 : ℂ) (rad lam), ζ₀ ^ 2 = critQ lam ∧
        Tendsto (psi lam) (𝓝[ball 0 (rad lam)] ζ₀) (𝓝 (crit lam)) := by
  obtain ⟨ζ₀, hζ₀, hlim, he⟩ := exists_critCoord hlam hr
  have h0 := rad_pos hlam
  have hn : ‖ζ₀‖ = rad lam := by simpa using hζ₀
  have hsq : ζ₀ ^ 2 ∈ ball (0 : ℂ) (rad lam) := by
    rw [mem_ball_zero_iff, norm_pow, hn]; nlinarith
  rw [critQ_eq hlam hsq he]
  exact ⟨by rw [norm_pow, hn], hsq, he, ζ₀, hζ₀, rfl, hlim⟩

theorem crit_ne_zero {lam : ℂ} (hlam : lam ≠ 0) : crit lam ≠ 0 := by
  unfold crit
  exact div_ne_zero (mul_ne_zero (by norm_num) hlam) (by norm_num)

/- For `lam ≠ 0`, the largest disc is smaller than the unit disc exactly when the free critical
point lies in the immediate basin. -/
theorem rad_lt_one_iff {lam : ℂ} (hlam : lam ≠ 0) : rad lam < 1 ↔ lam ∈ paramSet := by
  have h0 := rad_pos hlam
  have h1 := rad_le_one hlam
  have hψ := isInvCoord_psi hlam
  have hconn : IsPreconnected (psi lam '' ball 0 (rad lam)) :=
    (convex_ball _ _).isPreconnected.image _ hψ.diff.continuousOn
  have hsub : psi lam '' ball 0 (rad lam) ⊆ basin lam := by
    rintro _ ⟨ζ, hζ, rfl⟩; exact hψ.mem_basin h1 h0 hζ
  have h00 : (0 : ℂ) ∈ psi lam '' ball 0 (rad lam) := ⟨0, mem_ball_self h0, hψ.zero⟩
  constructor
  · intro hr
    obtain ⟨-, hq, he, ζ₀, hζ₀, -, hlim⟩ := critQ_spec hlam hr
    have hcl : ζ₀ ∈ closure (ball (0 : ℂ) (rad lam)) := by
      rw [closure_ball _ h0.ne']; exact sphere_subset_closedBall hζ₀
    have hne : (𝓝[ball (0 : ℂ) (rad lam)] ζ₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hc : crit lam ∈ closure (psi lam '' ball 0 (rad lam)) :=
      mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun x hx => ⟨x, hx, rfl⟩)
    have hcb : crit lam ∈ basin lam := cub_mem_basin_iff.1 (by
      change critVal lam ∈ _
      rw [← he]; exact hψ.mem_basin h1 h0 hq)
    refine subset_immBasin (W := insert (crit lam) (psi lam '' ball 0 (rad lam)))
      (hconn.subset_closure (subset_insert _ _) (insert_subset hc subset_closure))
      (Or.inr h00) (insert_subset hcb hsub) (Or.inl rfl)
  · intro hp
    by_contra hcon
    have hr : rad lam = 1 := le_antisymm h1 (not_lt.1 hcon)
    rw [hr] at hψ hconn hsub h00
    have hinj := hψ.injOn hlam le_rfl one_pos
    have hop : IsOpen (psi lam '' ball 0 1) :=
      Complex.isOpen_image_of_injOn isOpen_ball hψ.diff hinj
    have hopen2 : IsOpen (psi lam '' ball 0 (1 / 2)) :=
      Complex.isOpen_image_of_injOn isOpen_ball (hψ.diff.mono (ball_subset_ball (by norm_num)))
        (hinj.mono (ball_subset_ball (by norm_num)))
    -- the image of the unit disc is closed in the basin
    have hcl : ∀ z ∈ basin lam, z ∈ closure (psi lam '' ball 0 1) → z ∈ psi lam '' ball 0 1 := by
      intro z hz hzc
      obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.1 hzc
      choose x hx hxu using hu
      obtain ⟨ξ, hξ, φ, hφ, hφt⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
        fun n => ball_subset_closedBall (hx n)
      have hut' : Tendsto (fun k => psi lam (x (φ k))) atTop (𝓝 z) :=
        (hut.comp hφ.tendsto_atTop).congr fun k => (hxu _).symm
      by_cases hξ1 : ξ ∈ ball (0 : ℂ) 1
      · have := (hψ.hasDerivAt hξ1).continuousAt.tendsto.comp hφt
        exact ⟨ξ, hξ1, tendsto_nhds_unique this hut'⟩
      exfalso
      have hξn : ‖ξ‖ = 1 := by
        rw [mem_ball_zero_iff, not_lt] at hξ1
        rw [mem_closedBall_zero_iff] at hξ
        exact le_antisymm hξ hξ1
      obtain ⟨n, hn⟩ := (hz.eventually (hopen2.mem_nhds
        ⟨0, mem_ball_self (by norm_num), hψ.zero⟩)).exists
      have h3 : Tendsto (fun k => (cub lam)^[n] (psi lam (x (φ k)))) atTop
          (𝓝 ((cub lam)^[n] z)) :=
        (((continuous_cub lam).iterate n).tendsto z).comp hut'
      have h4 : ∀ᶠ k in atTop, x (φ k) ^ 2 ^ n ∈ ball (0 : ℂ) (1 / 2) := by
        filter_upwards [h3.eventually (hopen2.mem_nhds hn)] with k hk
        rw [hψ.iterate le_rfl (hx _) n] at hk
        obtain ⟨y, hy, hye⟩ := hk
        rwa [← hinj (ball_subset_ball (by norm_num) hy)
          (pow_pow_mem_ball two_ne_zero le_rfl (hx _) n) hye]
      have h5 : ‖ξ ^ 2 ^ n‖ ≤ 1 / 2 :=
        le_of_tendsto (hφt.pow (2 ^ n)).norm (h4.mono fun k hk => by
          rw [mem_ball_zero_iff] at hk; exact hk.le)
      rw [norm_pow, hξn, one_pow] at h5
      norm_num at h5
    have hsub2 : immBasin lam ⊆ psi lam '' ball 0 1 := by
      refine (isConnected_immBasin lam).isPreconnected.subset_of_closure_inter_subset hop
        ⟨0, zero_mem_immBasin lam, h00⟩ ?_
      rintro z ⟨hz1, hz2⟩
      exact hcl z (immBasin_subset lam hz2) hz1
    obtain ⟨ζ, hζ, he⟩ := hsub2 hp
    rcases eq_or_ne ζ 0 with rfl | hζ0
    · rw [hψ.zero] at he; exact crit_ne_zero hlam he.symm
    · exact (hψ.ne_crit hlam le_rfl one_pos hζ hζ0).2 he

/- The coordinate of the critical value is holomorphic. -/
theorem differentiableAt_critQ {lam : ℂ} (hlam : lam ≠ 0) (hp : lam ∈ paramSet) :
    DifferentiableAt ℂ critQ lam := by
  have hr := (rad_lt_one_iff hlam).2 hp
  obtain ⟨-, hq, he, -⟩ := critQ_spec hlam hr
  have hqD : (lam, critQ lam) ∈ psiDom := ⟨hlam, by rwa [mem_ball_zero_iff] at hq⟩
  have hvd : Differentiable ℂ critVal := by
    have : critVal = fun lam => 4 * lam ^ 3 / 27 := funext critVal_eq
    rw [this]; fun_prop
  have hψs := hasStrictFDerivAt_uncurry_psi hqD
  have hvs := (hvd.analyticAt lam).hasStrictDerivAt.hasStrictFDerivAt.comp (lam, critQ lam)
    (hasStrictFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ))
  have hFs := hψs.sub hvs
  set F' : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ (Function.uncurry psi) (lam, critQ lam) -
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv critVal lam)).comp
      (ContinuousLinearMap.fst ℂ ℂ ℂ) with hF'
  have hb : F' (0, 1) = deriv (psi lam) (critQ lam) := by
    have h1 : HasDerivAt (fun x : ℂ => (lam, x)) ((0 : ℂ), (1 : ℂ)) (critQ lam) :=
      (hasDerivAt_const (critQ lam) lam).prodMk (hasDerivAt_id' (critQ lam))
    have h2 := hψs.hasFDerivAt.comp_hasDerivAt (critQ lam) h1
    have h3 := h2.unique ((isInvCoord_psi hlam).hasDerivAt hq)
    simp [hF', h3]
  have hb0 : deriv (psi lam) (critQ lam) ≠ 0 :=
    (isInvCoord_psi hlam).deriv_ne_zero hlam (rad_le_one hlam) (rad_pos hlam) hq
  have hinv : (F' ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb0), ?_⟩
    ext
    simp [hb]
  -- the implicit function is the coordinate of the critical value
  set w := hFs.implicitFunctionOfProdDomain hinv with hw
  have hw1 : Tendsto w (𝓝 lam) (𝓝 (critQ lam)) := hFs.tendsto_implicitFunctionOfProdDomain hinv
  have hw2 := hFs.eventually_apply_implicitFunctionOfProdDomain hinv
  have hwd : DifferentiableAt ℂ w lam :=
    (hFs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.differentiableAt
  refine hwd.congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ μ in 𝓝 lam, (μ, w μ) ∈ psiDom :=
    (tendsto_id.prodMk_nhds hw1).eventually (isOpen_psiDom.mem_nhds hqD)
  filter_upwards [hw2, h3] with μ h4 h5
  refine critQ_eq h5.1 (by rw [mem_ball_zero_iff]; exact h5.2) ?_
  have h6 : psi μ (w μ) - critVal μ = psi lam (critQ lam) - critVal lam := h4
  rw [he, sub_self] at h6
  exact sub_eq_zero.1 h6

/- The coordinate of the critical value tends to the unit circle at the boundary of the
parameter set. -/
theorem tendsto_norm_critQ {lam : ℂ} (hlam : lam ≠ 0) (hp : lam ∉ paramSet) :
    Tendsto (fun μ => ‖critQ μ‖) (𝓝[paramSet] lam) (𝓝 1) := by
  have hr : rad lam = 1 := le_antisymm (rad_le_one hlam)
    (not_lt.1 fun h => hp ((rad_lt_one_iff hlam).1 h))
  have h1 : Tendsto rad (𝓝[paramSet] lam) (𝓝 1) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · exact nhdsWithin_le_nhds (eventually_lt_rad hlam (by rwa [hr]))
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlam)] with μ hμ
      exact (rad_le_one hμ).trans_lt ha
  have h2 := h1.pow 2
  rw [one_pow] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hlam)] with μ a b
  exact (critQ_spec b ((rad_lt_one_iff b).2 a)).1.symm

theorem zero_mem_paramSet : (0 : ℂ) ∈ paramSet := by
  have : crit 0 = 0 := by simp [crit]
  change crit 0 ∈ immBasin 0
  rw [this]; exact zero_mem_immBasin 0

/- Size of the coordinate of the critical value near `0`. -/
theorem norm_critQ_bounds {lam : ℂ} (hlam : lam ≠ 0) (hl : ‖lam‖ < 1) (hp : lam ∈ paramSet) :
    4 / 27 * Real.exp (-1) * ‖lam‖ ^ 4 ≤ ‖critQ lam‖ ∧
      ‖critQ lam‖ ≤ 4 / 27 * Real.exp 1 * ‖lam‖ ^ 4 := by
  have hr := (rad_lt_one_iff hlam).2 hp
  have h0 := rad_pos hlam
  obtain ⟨-, hq, he, -⟩ := critQ_spec hlam hr
  have hψ := isInvCoord_psi hlam
  have hw : lam * critVal lam = 4 / 27 * lam ^ 4 := by rw [critVal_eq]; ring
  have hwn : ‖lam * critVal lam‖ = 4 / 27 * ‖lam‖ ^ 4 := by rw [hw]; simp
  have hl0 : 0 < ‖lam‖ := norm_pos_iff.2 hlam
  have hmem : (lam, lam * critVal lam) ∈ domZero := by
    refine ⟨hlam, ?_, ?_⟩
    · simp only [hwn]
      have : ‖lam‖ ^ 4 ≤ 1 := pow_le_one₀ hl0.le hl.le
      linarith
    · simp only [norm_div, hwn, norm_pow]
      have : ‖lam‖ ^ 2 ≤ 1 := pow_le_one₀ hl0.le hl.le
      have h2 : 4 / 27 * ‖lam‖ ^ 4 / ‖lam‖ ^ 2 = 4 / 27 * ‖lam‖ ^ 2 := by field_simp
      rw [h2]; linarith
  -- compare the two coordinates after many iterations
  have hq1 : ‖critQ lam‖ < 1 := by
    rw [mem_ball_zero_iff] at hq; exact hq.trans hr
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually (hψ.phiZero_comp hlam h0)
  obtain ⟨n, hn⟩ := hlim.exists
  simp only [Function.comp] at hn
  rw [← hψ.iterate hr.le hq n, he] at hn
  have hit : ∀ m : ℕ, lam * (cub lam)^[m] (critVal lam) =
      (bMap 2 hZero lam)^[m] (lam * critVal lam) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, bMap_hZero]
      rw [ih]; exact (isBDomain_zero.inv _).iterate m hmem
  rw [phiZero, hit, isBDomain_zero.bCoord_iterate hmem] at hn
  have hnorm : ‖bCoord 2 hZero lam (lam * critVal lam)‖ = ‖critQ lam‖ := by
    have h2 := congrArg norm hn
    rw [norm_pow, norm_pow] at h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (pow_pos two_pos n).ne').1 h2
  have h5 := isBDomain_zero.norm_bCoord_le hmem
  have h6 := isBDomain_zero.le_norm_bCoord hmem
  rw [hnorm, hwn] at h5 h6
  exact ⟨by linarith, by linarith⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Continuity of the boundary point that corresponds to the free critical point
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem cub_sub_critVal (lam w : ℂ) :
    cub lam w - critVal lam = (w - crit lam) ^ 2 * (w - lam / 3) := by
  unfold critVal cub crit; ring

/- The boundary point `ξ` of the largest disc corresponds to the free critical point. -/
def IsCritPt (lam ξ : ℂ) : Prop := Tendsto (psi lam) (𝓝[ball 0 (rad lam)] ξ) (𝓝 (crit lam))

theorem crit_sub_third (lam : ℂ) : crit lam - lam / 3 = -lam := by unfold crit; ring

/- Near the boundary point the inverse coordinate stays close to one of the two preimages of the
critical value, and which one is decided at an interior point. -/
theorem isCritPt_iff_of_near {lam ξ : ℂ} (hlam : lam ≠ 0) (hp : lam ∈ paramSet)
    (hξ : ξ ^ 2 = critQ lam) {ρ s₀ : ℝ} (hρ : 0 < ρ) (hρl : 2 * ρ < ‖lam‖) (hs0 : 0 < s₀)
    (hs1 : s₀ < 1)
    (hy : ∀ s ∈ Ico s₀ 1, ‖psi lam ((s : ℂ) ^ 2 * critQ lam) - critVal lam‖ < ρ ^ 3) :
    IsCritPt lam ξ ↔ ‖psi lam (s₀ * ξ) - crit lam‖ < ρ := by
  have hr := (rad_lt_one_iff hlam).2 hp
  have h0 := rad_pos hlam
  obtain ⟨hqn, -, -, -⟩ := critQ_spec hlam hr
  have hψ := isInvCoord_psi hlam
  have hξn : ‖ξ‖ = rad lam := by
    have : ‖ξ‖ ^ 2 = rad lam ^ 2 := by rw [← norm_pow, hξ, hqn]
    exact (pow_left_inj₀ (norm_nonneg _) h0.le two_ne_zero).1 this
  have hmem : ∀ s ∈ Ico s₀ 1, (s : ℂ) * ξ ∈ ball (0 : ℂ) (rad lam) := fun s hs => by
    rw [mem_ball_zero_iff, norm_mul, hξn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hs0.trans_le hs.1)]
    nlinarith [hs.2]
  -- the dichotomy
  have hdich : ∀ s ∈ Ico s₀ 1, ‖psi lam (s * ξ) - crit lam‖ < ρ ∨
      ‖psi lam (s * ξ) - lam / 3‖ < ρ := fun s hs => by
    by_contra hcon
    push Not at hcon
    have h1 := hψ.conj _ (hmem s hs)
    have h2 : ((s : ℂ) * ξ) ^ 2 = (s : ℂ) ^ 2 * critQ lam := by rw [mul_pow, hξ]
    rw [h2] at h1
    have h3 := hy s hs
    rw [← h1, cub_sub_critVal, norm_mul, norm_pow] at h3
    have h4 : ρ ^ 2 * ρ ≤ ‖psi lam (s * ξ) - crit lam‖ ^ 2 * ‖psi lam (s * ξ) - lam / 3‖ :=
      mul_le_mul (pow_le_pow_left₀ hρ.le hcon.1 2) hcon.2 hρ.le (by positivity)
    have h5 : ρ ^ 3 = ρ ^ 2 * ρ := by ring
    linarith
  have hexcl : ∀ w : ℂ, ‖w - crit lam‖ < ρ → ‖w - lam / 3‖ < ρ → False := fun w h1 h2 => by
    have h3 : ‖lam‖ ≤ ‖w - lam / 3‖ + ‖w - crit lam‖ := by
      have h5 : -lam = (w - lam / 3) - (w - crit lam) := by rw [← crit_sub_third]; ring
      rw [← norm_neg lam, h5]; exact norm_sub_le _ _
    linarith
  have hcont : ContinuousOn (fun s : ℝ => psi lam (s * ξ)) (Ico s₀ 1) :=
    hψ.diff.continuousOn.comp (by fun_prop) hmem
  -- radial approach to the boundary point
  have hrad : Tendsto (fun s : ℝ => (s : ℂ) * ξ) (𝓝[Ico s₀ 1] 1) (𝓝[ball 0 (rad lam)] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hmem⟩
    have h1 : Continuous fun s : ℝ => (s : ℂ) * ξ := by fun_prop
    have h2 := h1.tendsto 1
    simp only [Complex.ofReal_one, one_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Ico s₀ 1] (1 : ℝ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ico hs1.ne]; exact right_mem_Icc.2 hs1.le
  have hs₀ : s₀ ∈ Ico s₀ 1 := left_mem_Ico.2 hs1
  have hIco : IsPreconnected (Ico s₀ 1) := isPreconnected_Ico
  -- the part of the segment near one of the two preimages is everything or nothing
  have hstay : ∀ a b : ℂ, (∀ s ∈ Ico s₀ 1, ‖psi lam (s * ξ) - a‖ < ρ ∨ ‖psi lam (s * ξ) - b‖ < ρ) →
      (∀ w : ℂ, ‖w - a‖ < ρ → ‖w - b‖ < ρ → False) → ‖psi lam (s₀ * ξ) - a‖ < ρ →
      ∀ s ∈ Ico s₀ 1, ‖psi lam (s * ξ) - a‖ < ρ := by
    intro a b hab hdis ha s hs
    have himg : IsPreconnected ((fun s : ℝ => psi lam (s * ξ)) '' Ico s₀ 1) := hIco.image _ hcont
    have hdisj : Disjoint (ball a ρ) (ball b ρ) := Set.disjoint_left.2 fun w hw hw' =>
      hdis w (by simpa [dist_eq_norm] using hw) (by simpa [dist_eq_norm] using hw')
    have hcov : (fun s : ℝ => psi lam (s * ξ)) '' Ico s₀ 1 ⊆ ball a ρ ∪ ball b ρ := by
      rintro _ ⟨s, hs, rfl⟩
      rcases hab s hs with h | h
      · exact Or.inl (by simpa [dist_eq_norm] using h)
      · exact Or.inr (by simpa [dist_eq_norm] using h)
    have hnon : ((fun s : ℝ => psi lam (s * ξ)) '' Ico s₀ 1 ∩ ball a ρ).Nonempty :=
      ⟨psi lam (s₀ * ξ), ⟨s₀, hs₀, rfl⟩, by simpa [dist_eq_norm] using ha⟩
    have h1 := himg.subset_left_of_subset_union isOpen_ball isOpen_ball hdisj hcov hnon
    simpa [dist_eq_norm] using h1 ⟨s, hs, rfl⟩
  constructor
  · intro h
    by_contra hcon
    have h1 := (hdich s₀ hs₀).resolve_left hcon
    have h2 := hstay (lam / 3) (crit lam) (fun s hs => (hdich s hs).symm)
      (fun w a b => hexcl w b a) h1
    have h3 : ‖crit lam - lam / 3‖ ≤ ρ :=
      le_of_tendsto ((h.comp hrad).sub_const _).norm
        (eventually_nhdsWithin_of_forall fun s hs => (h2 s hs).le)
    rw [crit_sub_third, norm_neg] at h3
    linarith
  · intro h
    have hξs : ξ ∈ sphere (0 : ℂ) (rad lam) := by simpa using hξn
    obtain ⟨w, hw, hwe⟩ := hψ.exists_limit h0 hr hξs
    rw [hξ, (critQ_spec hlam hr).2.2.1] at hwe
    have h1 := hstay (crit lam) (lam / 3) hdich hexcl h
    have h2 : ‖w - crit lam‖ ≤ ρ :=
      le_of_tendsto ((hw.comp hrad).sub_const _).norm
        (eventually_nhdsWithin_of_forall fun s hs => (h1 s hs).le)
    have h3 := cub_sub_critVal lam w
    rw [hwe, sub_self] at h3
    rcases mul_eq_zero.1 h3.symm with h4 | h4
    · rw [sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)] at hw
      exact hw
    · exfalso
      rw [sub_eq_zero.1 h4, ← norm_neg, neg_sub, crit_sub_third, norm_neg] at h2
      linarith

/- Whether a continuous choice of a square root of `critQ` corresponds to the free critical point
is a locally constant property. -/
theorem eventually_isCritPt_iff {lam₀ : ℂ} (hlam : lam₀ ≠ 0) (hp : lam₀ ∈ paramSet) {ξ : ℂ → ℂ}
    (hξc : ContinuousAt ξ lam₀) (hξ : ∀ᶠ μ in 𝓝 lam₀, ξ μ ^ 2 = critQ μ) :
    ∀ᶠ μ in 𝓝 lam₀, (IsCritPt μ (ξ μ) ↔ IsCritPt lam₀ (ξ lam₀)) := by
  have hr := (rad_lt_one_iff hlam).2 hp
  have h0 := rad_pos hlam
  obtain ⟨hqn, hq, hqe, -⟩ := critQ_spec hlam hr
  have hψ := isInvCoord_psi hlam
  have hξ0 := hξ.self_of_nhds
  have hl : 0 < ‖lam₀‖ := norm_pos_iff.2 hlam
  set ρ : ℝ := ‖lam₀‖ / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hqc := (differentiableAt_critQ hlam hp).continuousAt
  have hvc : Continuous critVal := by
    have : critVal = fun lam => 4 * lam ^ 3 / 27 := funext critVal_eq
    rw [this]; fun_prop
  -- closeness to the critical value, uniformly near the boundary point
  have h1 : ContinuousAt (fun q : ℂ × ℝ => psi q.1 ((q.2 : ℂ) ^ 2 * critQ q.1) - critVal q.1)
      (lam₀, 1) := by
    have h2 : ContinuousAt (fun q : ℂ × ℝ => (q.1, (q.2 : ℂ) ^ 2 * critQ q.1)) (lam₀, 1) :=
      continuousAt_fst.prodMk ((by fun_prop : ContinuousAt (fun q : ℂ × ℝ => (q.2 : ℂ) ^ 2) _).mul
        (ContinuousAt.comp (g := critQ) (f := Prod.fst) hqc continuousAt_fst))
    have h3 : ContinuousAt (Function.uncurry psi) (lam₀, ((1 : ℝ) : ℂ) ^ 2 * critQ lam₀) :=
      continuousAt_uncurry_psi hlam (by
        rw [mem_ball_zero_iff] at hq; simpa using hq)
    exact (ContinuousAt.comp (g := Function.uncurry psi)
      (f := fun q : ℂ × ℝ => (q.1, (q.2 : ℂ) ^ 2 * critQ q.1)) h3 h2).sub
        (hvc.continuousAt.comp continuousAt_fst)
  have h2 : ∀ᶠ q : ℂ × ℝ in 𝓝 (lam₀, 1),
      ‖psi q.1 ((q.2 : ℂ) ^ 2 * critQ q.1) - critVal q.1‖ < ρ ^ 3 := by
    refine h1.norm.eventually (gt_mem_nhds ?_)
    simp only [Complex.ofReal_one, one_pow, one_mul, hqe, sub_self, norm_zero]
    positivity
  rw [nhds_prod_eq, eventually_prod_iff] at h2
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := h2
  obtain ⟨ε, hε, hεQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  set s₀ : ℝ := max (1 / 2) (1 - ε / 2) with hs₀
  have hs0 : 0 < s₀ := lt_max_of_lt_left (by norm_num)
  have hs1 : s₀ < 1 := max_lt (by norm_num) (by linarith)
  have hsQ : ∀ s ∈ Ico s₀ 1, Q s := fun s hs => hεQ s (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    have := (le_max_right (1 / 2) (1 - ε / 2)).trans hs.1
    constructor <;> linarith [hs.2])
  have hiff₀ := isCritPt_iff_of_near hlam hp hξ0 hρ0 (by rw [hρ]; linarith) hs0 hs1
    fun s hs => hPQ hP.self_of_nhds (hsQ s hs)
  have hξn : ‖ξ lam₀‖ = rad lam₀ := by
    have : ‖ξ lam₀‖ ^ 2 = rad lam₀ ^ 2 := by rw [← norm_pow, hξ0, hqn]
    exact (pow_left_inj₀ (norm_nonneg _) h0.le two_ne_zero).1 this
  have hint : ‖(s₀ : ℂ) * ξ lam₀‖ < rad lam₀ := by
    rw [norm_mul, hξn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    nlinarith
  -- the values at the interior point are jointly continuous
  have hc1 : ContinuousAt (fun μ => psi μ (s₀ * ξ μ)) lam₀ :=
    ContinuousAt.comp (g := Function.uncurry psi) (f := fun μ => (μ, (s₀ : ℂ) * ξ μ))
      (continuousAt_uncurry_psi hlam hint) (continuousAt_id.prodMk (continuousAt_const.mul hξc))
  have hev : ∀ᶠ μ in 𝓝 lam₀, (‖psi μ (s₀ * ξ μ) - crit μ‖ < ρ ↔
      ‖psi lam₀ (s₀ * ξ lam₀) - crit lam₀‖ < ρ) := by
    by_cases hlt : ‖psi lam₀ (s₀ * ξ lam₀) - crit lam₀‖ < ρ
    · filter_upwards [(hc1.sub continuous_crit.continuousAt).norm.eventually (gt_mem_nhds hlt)]
        with μ hμ using ⟨fun _ => hlt, fun _ => hμ⟩
    · -- then the value is close to the other preimage
      have hd : ‖psi lam₀ (s₀ * ξ lam₀) - lam₀ / 3‖ < ρ := by
        by_contra hcon
        have hmem : (s₀ : ℂ) * ξ lam₀ ∈ ball (0 : ℂ) (rad lam₀) := by rwa [mem_ball_zero_iff]
        have h3 := hPQ hP.self_of_nhds (hsQ s₀ (left_mem_Ico.2 hs1))
        simp only at h3
        rw [← hξ0, ← mul_pow, ← hψ.conj _ hmem, cub_sub_critVal, norm_mul, norm_pow] at h3
        have h4 : ρ ^ 2 * ρ ≤ ‖psi lam₀ (s₀ * ξ lam₀) - crit lam₀‖ ^ 2 *
            ‖psi lam₀ (s₀ * ξ lam₀) - lam₀ / 3‖ :=
          mul_le_mul (pow_le_pow_left₀ hρ0.le (not_lt.1 hlt) 2) (not_lt.1 hcon) hρ0.le
            (by positivity)
        have h5 : ρ ^ 3 = ρ ^ 2 * ρ := by ring
        linarith
      have hc2 : ContinuousAt (fun μ => ‖psi μ (s₀ * ξ μ) - μ / 3‖) lam₀ :=
        (hc1.sub (by fun_prop)).norm
      have hc3 : ContinuousAt (fun μ : ℂ => ‖μ‖) lam₀ := continuous_norm.continuousAt
      filter_upwards [hc2.eventually (gt_mem_nhds hd),
        hc3.eventually (lt_mem_nhds (show 2 * ρ < ‖lam₀‖ by rw [hρ]; linarith))] with μ a b
      refine ⟨fun h => ?_, fun h => absurd h hlt⟩
      exfalso
      have h5 : -μ = (psi μ (s₀ * ξ μ) - μ / 3) - (psi μ (s₀ * ξ μ) - crit μ) := by
        rw [← crit_sub_third]; ring
      have h6 : ‖μ‖ ≤ ‖psi μ (s₀ * ξ μ) - μ / 3‖ + ‖psi μ (s₀ * ξ μ) - crit μ‖ := by
        rw [← norm_neg μ, h5]; exact norm_sub_le _ _
      linarith
  have hnl : ∀ᶠ μ : ℂ in 𝓝 lam₀, 2 * ρ < ‖μ‖ :=
    continuous_norm.continuousAt.eventually (lt_mem_nhds (by rw [hρ]; linarith))
  filter_upwards [hev, hξ, hP, isOpen_paramSet.mem_nhds hp, isOpen_ne.mem_nhds hlam, hnl]
    with μ a b c d e f
  rw [hiff₀, ← a]
  exact isCritPt_iff_of_near e d b hρ0 f hs0 hs1 fun s hs => hPQ c (hsQ s hs)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
