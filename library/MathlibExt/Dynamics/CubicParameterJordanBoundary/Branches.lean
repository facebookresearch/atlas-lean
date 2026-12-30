/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Landing
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.NormalFamilies

/-!
# Uniform control of unbranched pullbacks
-/

@[expose] public section

/-!
## Separation of different angular limits
-/

section

open Set Metric Filter Topology Real ComplexConjugate

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam x y z : ℂ} {θ : ℝ} {k : ℕ}

private theorem polar_relative (u : ℂ) (θ : ℝ) :
    (‖u‖ : ℂ) * cis (θ + (u / cis θ).arg) = u := by
  have h := Complex.norm_mul_exp_arg_mul_I (u / cis θ)
  rw [norm_div, norm_cis, div_one] at h
  change (‖u‖ : ℂ) * cis (u / cis θ).arg = u / cis θ at h
  rw [cis_add, mul_left_comm, h, mul_div_cancel₀ _ (cis_ne_zero _)]

theorem side_sep (hl : 0 < lam.re) (hx : x ∈ ball (0 : ℂ) (rad lam))
    (hy : y ∈ ball (0 : ℂ) (rad lam)) (ht : cis θ ^ 2 ^ (k + 1) = -1)
    (h1 : (x / cis θ).im < 0) (h2 : 0 < (y / cis θ).im)
    (hj : JoinedIn (passage lam k) (psi lam x) (psi lam y)) : False := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  have hy0 : y ≠ 0 := by rintro rfl; simp at h2
  have h3 := Complex.arg_neg_iff.2 h1
  have h4 := (Complex.arg_nonneg_iff.2 h2.le).lt_of_ne
    (fun h => h2.ne' (Complex.arg_eq_zero_iff.1 h.symm).2)
  refine no_diameter_join (a := θ + (x / cis θ).arg) (b := θ + (y / cis θ).arg) hl
    (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx) (norm_pos_iff.2 hy0) (mem_ball_zero_iff.1 hy)
    (by linarith) (by linarith) (by linarith [Complex.neg_pi_lt_arg (x / cis θ)])
    (by linarith [Complex.arg_lt_pi_iff.2 (Or.inr h2.ne')]) ht ?_
  rwa [polar_relative, polar_relative]

private theorem approx_angle (s : ℝ) (k : ℕ) : ∃ θ : ℝ, cis θ ^ 2 ^ (k + 1) = -1 ∧
    dist θ s ≤ π / 2 ^ (k + 1) := by
  let q := (2 : ℝ) ^ (k + 1)
  have hq : 0 < q := by unfold q; positivity
  let n := ⌊q * s / (2 * π)⌋
  let θ := (n * (2 * π) + π) / q
  have he : q * θ = n * (2 * π) + π := mul_div_cancel₀ _ hq.ne'
  refine ⟨θ, ?_, ?_⟩
  · rw [← cis_two_pow_mul, he, cis_add, show cis π = -1 from Complex.exp_pi_mul_I]
    have h1 : cis (n * (2 * π)) = 1 := by
      rw [cis, ← Complex.exp_int_mul_two_pi_mul_I n]
      congr 1; push_cast; ring
    rw [h1, one_mul]
  · have hn1 := (le_div_iff₀ two_pi_pos).1 (Int.floor_le (q * s / (2 * π)))
    have hn2 := (div_lt_iff₀ two_pi_pos).1 (Int.lt_floor_add_one (q * s / (2 * π)))
    change (n : ℝ) * (2 * π) ≤ q * s at hn1
    change q * s < ((n : ℝ) + 1) * (2 * π) at hn2
    rw [Real.dist_eq, le_div_iff₀ hq, ← abs_of_pos hq, ← abs_mul, abs_le]
    constructor <;> linarith

theorem exists_side_angle (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : x ≠ y) :
    ∀ᶠ k : ℕ in atTop, ∃ θ : ℝ, cis θ ^ 2 ^ (k + 1) = -1 ∧
      (x / cis θ).im < 0 ∧ 0 < (y / cis θ).im := by
  let a := (x - y) * Complex.I
  have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.2 hne) Complex.I_ne_zero
  have hp := Complex.normSq_pos.2 ha
  have hpx : Complex.normSq x = 1 := by rw [← Complex.sq_norm, hx, one_pow]
  have hpy : Complex.normSq y = 1 := by rw [← Complex.sq_norm, hy, one_pow]
  have hd := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  rw [Complex.normSq_sub, hpx, hpy, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hd
  rw [Complex.normSq_apply] at hpx hpy
  have h1 : (x / a).im < 0 := by
    rw [Complex.div_im, ← sub_div, div_neg_iff]
    right; refine ⟨?_, hp⟩
    simp only [a, Complex.mul_I_re, Complex.mul_I_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have h2 : 0 < (y / a).im := by
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hp
    simp only [a, Complex.mul_I_re, Complex.mul_I_im, Complex.sub_re, Complex.sub_im]
    nlinarith
  have he : ∀ u : ℂ, (u / cis a.arg).im = ‖a‖ * (u / a).im := by
    intro u
    rw [← Complex.im_ofReal_mul, show u / cis a.arg = (‖a‖ : ℂ) * (u / a) by
      have hh : (‖a‖ : ℂ) * cis a.arg = a := Complex.norm_mul_exp_arg_mul_I a
      apply (div_eq_iff (cis_ne_zero _)).2
      rw [mul_right_comm, hh, mul_div_cancel₀ _ ha]]
  have hc : ∀ u : ℂ, Continuous fun θ => (u / cis θ).im := fun u =>
    Complex.continuous_im.comp (continuous_const.div continuous_cis (fun θ => cis_ne_zero _))
  have hφ : ∀ᶠ θ in 𝓝 a.arg, (x / cis θ).im < 0 ∧ 0 < (y / cis θ).im :=
    Eventually.and ((isOpen_lt (hc x) continuous_const).mem_nhds (by
      rw [mem_ofPred_eq, he]; exact mul_neg_of_pos_of_neg (norm_pos_iff.2 ha) h1))
      ((isOpen_lt continuous_const (hc y)).mem_nhds (by
        rw [mem_ofPred_eq, he]; exact mul_pos (norm_pos_iff.2 ha) h2))
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.1 hφ
  have hlim := ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)).const_div_atTop π
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk
  obtain ⟨θ, hθ, hθ'⟩ := approx_angle a.arg k
  exact ⟨θ, hθ, heps (hθ'.trans_lt hk)⟩

theorem eventually_passage (hl : 0 < lam.re) (hz : z ∈ passage lam k) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (lam, z), p.2 ∈ passage p.1 k := by
  rw [passage_iff] at hz
  simp only [passage_iff]
  rcases hz with h | h
  · have hc := (differentiable_uncurry_iterate (k + 1)).continuous
    filter_upwards [(isOpen_rhp.preimage hc).mem_nhds
      (x := (lam, z)) h] with p hp using Or.inl hp
  · have hc := (differentiable_uncurry_iterate (k + 2)).continuous
    have h1 := (continuous_fst.prodMk hc).tendsto (lam, z)
    filter_upwards [h1.eventually (eventually_notMem_cut hl h)] with p hp using Or.inr hp

theorem same_side_of_limits {μ u v : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 lam))
    (hl : 0 < lam.re) (hu : ∀ᶠ i in atTop, u i ∈ ball (0 : ℂ) (rad (μ i)))
    (hv : ∀ᶠ i in atTop, v i ∈ ball (0 : ℂ) (rad (μ i)))
    (hu' : Tendsto u atTop (𝓝 x)) (hv' : Tendsto v atTop (𝓝 y))
    (h1 : Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 z))
    (h2 : Tendsto (fun i => psi (μ i) (v i)) atTop (𝓝 z))
    (he : cis θ ^ 2 ^ (k + 1) = -1) (ha : (x / cis θ).im < 0) (hb : 0 < (y / cis θ).im) :
    z ∉ passage lam k := by
  intro hz
  obtain ⟨U, hU, V, hV, hs⟩ := mem_nhds_prod_iff.1 (eventually_passage hl hz)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 hV
  have hc : Continuous fun w : ℂ => (w / cis θ).im := by fun_prop
  obtain ⟨i, hμi, hui, hvi, h1i, h2i, hpi, hai, hbi⟩ := ((hμ.eventually hU).and
    (hu.and (hv.and ((h1.eventually (ball_mem_nhds z hr)).and
    ((h2.eventually (ball_mem_nhds z hr)).and ((hμ.eventually (isOpen_rhp.mem_nhds hl)).and
    (((hc.tendsto _).comp hu').eventually (gt_mem_nhds ha) |>.and
      (((hc.tendsto _).comp hv').eventually (lt_mem_nhds hb))))))))).exists
  apply side_sep hpi hui hvi he hai hbi
  exact (((convex_ball _ _).isPathConnected ⟨_, h1i⟩).joinedIn _ h1i _ h2i).mono
    (fun w hw => hs (show (μ i, w) ∈ U ×ˢ V from ⟨hμi, hB hw⟩))

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Uniform separation in the disc coordinate for varying polynomials
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam x y z : ℂ} {μ u v : ℕ → ℂ}

theorem psi_limit_interior (hμ : Tendsto μ atTop (𝓝 lam)) (hl : lam ≠ 0) (hr : rad lam = 1)
    (hu : Tendsto u atTop (𝓝 x)) (hx : ‖x‖ < 1) :
    Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 (psi lam x)) :=
  (continuousAt_uncurry_psi hl (hx.trans_eq hr.symm)).tendsto.comp (hμ.prodMk_nhds hu)

theorem notMem_basin_psi_limit (hμ : Tendsto μ atTop (𝓝 lam)) (hl : lam ≠ 0)
    (hu : ∀ᶠ i in atTop, u i ∈ ball (0 : ℂ) (rad (μ i)))
    (hu' : Tendsto u atTop (𝓝 x)) (hx : ‖x‖ = 1)
    (h1 : Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 z)) : z ∉ basin lam := by
  intro hz
  have h0 := (isInvCoord_psi hl).zero
  have hs : 0 < ‖lam⁻¹‖ := norm_pos_iff.2 (inv_ne_zero hl)
  obtain ⟨n, hn⟩ := ((show Tendsto (fun n => (cub lam)^[n] z) atTop (𝓝 0) from hz).norm.eventually
    (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 / 2 * ‖lam⁻¹‖ / 4 by rw [norm_zero]; positivity))).exists
  have ht := (differentiable_uncurry_iterate n (lam, z)).continuousAt.tendsto.comp
    (hμ.prodMk_nhds h1)
  have hle : ∀ᶠ i in atTop, ‖(cub (μ i))^[n] (psi (μ i) (u i))‖ < 1 / 2 * ‖(μ i)⁻¹‖ / 4 :=
    ht.norm.eventually_lt (((hμ.inv₀ hl).norm.const_mul (1 / 2)).div_const 4) hn
  have hlarge := (hu'.norm.pow (2 ^ n)).eventually
    (lt_mem_nhds (show (1 / 2 : ℝ) < ‖x‖ ^ 2 ^ n by rw [hx, one_pow]; norm_num))
  obtain ⟨i, hi, hi', hbig, hp⟩ := (hu.and (hle.and (hlarge.and
    (hμ.eventually (isOpen_ne.mem_nhds hl))))).exists
  have hψ := isInvCoord_psi hp
  have hr := rad_le_one hp
  have hu'' := pow_pow_mem_ball two_ne_zero hr hi n
  have hr' : 1 / 2 < rad (μ i) := by
    rw [mem_ball_zero_iff, norm_pow] at hu''; exact hbig.trans hu''
  have hb := ball_subset_ball (x := (0 : ℂ)) hr'.le
  have hinj := hψ.injOn hp hr (rad_pos hp)
  have hsub := ball_subset_holo_image
    (by norm_num : (0 : ℝ) < 1 / 2) (hψ.diff.mono hb) (hinj.mono hb)
  rw [hψ.zero, hψ.deriv_zero] at hsub
  rw [hψ.iterate hr hi n] at hi'
  obtain ⟨w, hw, he⟩ := hsub (mem_ball_zero_iff.2 hi')
  have hww := hinj (hb hw) hu'' he
  rw [hww, mem_ball_zero_iff, norm_pow] at hw
  exact hw.not_ge hbig.le

theorem notMem_outer_psi_limit (hμ : Tendsto μ atTop (𝓝 lam)) (hl : lam ≠ 0)
    (hu : ∀ᶠ i in atTop, u i ∈ ball (0 : ℂ) (rad (μ i)))
    (h1 : Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 z)) (n : ℕ) :
    (cub lam)^[n] z ∉ outer lam := by
  have ht := (differentiable_uncurry_iterate n (lam, z)).continuousAt.tendsto.comp
    (hμ.prodMk_nhds h1)
  have hle : ‖(cub lam)^[n] z‖ ≤ ‖lam‖ + 2 := by
    refine le_of_tendsto_of_tendsto ht.norm (hμ.norm.add_const 2) ?_
    filter_upwards [hu, hμ.eventually (isOpen_ne.mem_nhds hl)] with i hi hi'
    exact (mem_ball_zero_iff.1 (basin_subset_ball _ ((iterate_mem_basin_iff n).2
      ((isInvCoord_psi hi').mem_basin (rad_le_one hi') (rad_pos hi') hi)))).le
  exact not_le.2 (hle.trans_lt (by unfold outR; linarith))

theorem coordinate_limit_unique (hμ : Tendsto μ atTop (𝓝 lam)) (hl : 0 < lam.re)
    (hr : rad lam = 1) (hu : ∀ᶠ i in atTop, u i ∈ ball (0 : ℂ) (rad (μ i)))
    (hv : ∀ᶠ i in atTop, v i ∈ ball (0 : ℂ) (rad (μ i)))
    (hu' : Tendsto u atTop (𝓝 x)) (hv' : Tendsto v atTop (𝓝 y))
    (h1 : Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 z))
    (h2 : Tendsto (fun i => psi (μ i) (v i)) atTop (𝓝 z)) : x = y := by
  have hn := ne_zero_of_re_pos hl
  have hx : ‖x‖ ≤ 1 := le_of_tendsto hu'.norm (by
    filter_upwards [hu, hμ.eventually (isOpen_ne.mem_nhds hn)] with i hi hi'
    exact (mem_ball_zero_iff.1 hi).le.trans (rad_le_one hi'))
  have hy : ‖y‖ ≤ 1 := le_of_tendsto hv'.norm (by
    filter_upwards [hv, hμ.eventually (isOpen_ne.mem_nhds hn)] with i hi hi'
    exact (mem_ball_zero_iff.1 hi).le.trans (rad_le_one hi'))
  have hψ := isInvCoord_psi hn
  rw [hr] at hψ
  by_cases hb : z ∈ basin lam
  · have hx' := hx.lt_of_ne fun he => notMem_basin_psi_limit hμ hn hu hu' he h1 hb
    have hy' := hy.lt_of_ne fun he => notMem_basin_psi_limit hμ hn hv hv' he h2 hb
    have hxx := tendsto_nhds_unique (psi_limit_interior hμ hn hr hu' hx') h1
    have hyy := tendsto_nhds_unique (psi_limit_interior hμ hn hr hv' hy') h2
    exact hψ.injOn hn le_rfl one_pos (mem_ball_zero_iff.2 hx') (mem_ball_zero_iff.2 hy')
      (hxx.trans hyy.symm)
  have hx' := hx.eq_or_lt.resolve_right fun h => hb (by
    rw [← tendsto_nhds_unique (psi_limit_interior hμ hn hr hu' h) h1]
    exact hψ.mem_basin le_rfl one_pos (mem_ball_zero_iff.2 h))
  have hy' := hy.eq_or_lt.resolve_right fun h => hb (by
    rw [← tendsto_nhds_unique (psi_limit_interior hμ hn hr hv' h) h2]
    exact hψ.mem_basin le_rfl one_pos (mem_ball_zero_iff.2 h))
  by_contra hne
  have hpass : ∀ᶠ k in atTop, z ∉ passage lam k := by
    filter_upwards [exists_side_angle hx' hy' hne] with k hk
    obtain ⟨θ, hθ, ha, hb⟩ := hk
    exact same_side_of_limits hμ hl hu hv hu' hv' h1 h2 hθ ha hb
  obtain ⟨k, hk⟩ := eventually_atTop.1 hpass
  have h3 : (cub lam)^[k + 2] z ∈ cut lam := by_contra fun he =>
    hk k le_rfl (passage_iff.2 (Or.inr he))
  rcases h3 with hz | hz | hz
  · exact hb ((iterate_mem_basin_iff (k + 2)).1 (by rw [hz]; exact zero_mem_basin lam))
  · exact hk (k + 1) (by omega) (passage_iff.2 (Or.inl (arc_subset_rhp hl hz)))
  · exact notMem_outer_psi_limit hμ hn hu h1 _ hz

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Normal families over a moving compact set
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {T V : ℕ → Set ℂ} {H : ℕ → ℂ → ℂ} {a b : ℕ → ℂ} {P : ℂ}

private theorem fixed_domain {r : ℝ} (hr : 0 < r) (ht : ∀ n, IsPreconnected (T n))
    (hne : ∀ n, (T n).Nonempty) (hB : ∀ n, T n ⊆ closedBall (0 : ℂ) 10)
    (hV : ∀ n, ∀ z ∈ T n, ball z r ⊆ V n) :
    ∃ D K : Set ℂ, IsOpen D ∧ IsPreconnected D ∧ IsCompact K ∧ K ⊆ D ∧
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ n, T (p n) ⊆ K ∧ D ⊆ V (p n) := by
  classical
  obtain ⟨X, -, hX, hXc⟩ := (isCompact_closedBall (0 : ℂ) 10).finite_cover_balls
    (show 0 < r / 4 by positivity)
  let S := fun n => {x ∈ X | (T n ∩ ball x (r / 4)).Nonempty}
  have hex : ∃ᶠ n in atTop, ∃ A ∈ 𝒫 X, S n = A :=
    (Eventually.of_forall fun n => ⟨S n, fun _ hx => hx.1, rfl⟩).frequently
  obtain ⟨A, hA, hfreq⟩ := (frequently_exists_finite hX.powerset).1 hex
  obtain ⟨p, hp, he⟩ := extraction_of_frequently_atTop hfreq
  let D := ⋃ x ∈ A, ball x (r / 2)
  let K := ⋃ x ∈ A, closedBall x (r / 4)
  have hKD : K ⊆ D := iUnion₂_mono fun _ _ => closedBall_subset_ball (by linarith)
  have hsub : ∀ n, T (p n) ⊆ K := by
    intro n z hz
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hXc (hB _ hz))
    exact mem_iUnion₂.2 ⟨x, (he n) ▸ (show x ∈ S (p n) from ⟨hx, z, hz, hzx⟩),
      ball_subset_closedBall hzx⟩
  obtain ⟨z, hz⟩ := hne (p 0)
  have hzD := hKD (hsub _ hz)
  have hc : IsPreconnected D := by
    have h1 : T (p 0) ⊆ connectedComponentIn D z :=
      (ht _).subset_connectedComponentIn hz ((hsub 0).trans hKD)
    have heq : D = connectedComponentIn D z := by
      refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
      intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
      have hxa : x ∈ S (p 0) := (he 0).symm ▸ hx
      obtain ⟨w, hw, hwx⟩ := hxa.2
      rw [connectedComponentIn_eq (h1 hw)]
      exact (convex_ball x (r / 2)).isPreconnected.subset_connectedComponentIn
        (ball_subset_ball (by linarith : r / 4 ≤ r / 2) hwx)
        (fun _ hu => mem_iUnion₂.2 ⟨x, hx, hu⟩) hyx
    rw [heq]; exact isPreconnected_connectedComponentIn
  refine ⟨D, K, isOpen_biUnion fun _ _ => isOpen_ball, hc,
    (hX.subset hA).isCompact_biUnion fun _ _ => isCompact_closedBall _ _, hKD, p, hp,
    fun n => ⟨hsub n, ?_⟩⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 hy
  have hx' : x ∈ S (p n) := (he n).symm ▸ hx
  obtain ⟨w, hw, hwx⟩ := hx'.2
  exact hV _ w hw (ball_subset_ball' (by
    rw [dist_comm]; rw [mem_ball] at hwx; linarith : r / 2 + dist x w ≤ r) hyx)

theorem collapse_on_moving_domains {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (ht : ∀ n, IsPreconnected (T n)) (hB : ∀ n, T n ⊆ closedBall (0 : ℂ) 10)
    (hV : ∀ n, ∀ z ∈ T n, ball z r ⊆ V n) (ha : ∀ n, a n ∈ T n) (hb : ∀ n, b n ∈ T n)
    (hd : ∀ n, DifferentiableOn ℂ (H n) (V n)) (hbd : ∀ n, ∀ z ∈ V n, ‖H n z‖ ≤ M)
    (havoid : ∀ W ∈ 𝓝 P, ∃ O : Set ℂ, IsOpen O ∧ (W ∩ O).Nonempty ∧
      ∀ᶠ n in atTop, ∀ z ∈ V n, H n z ∉ O)
    (hlim : Tendsto (fun n => H n (a n)) atTop (𝓝 P)) :
    Tendsto (fun n => H n (b n)) atTop (𝓝 P) := by
  by_contra hno
  rw [Metric.tendsto_nhds] at hno
  push Not at hno
  obtain ⟨ε, hε, he⟩ := hno
  obtain ⟨u, hu, hu'⟩ := extraction_of_frequently_atTop he
  obtain ⟨D, K, hDo, hDc, hK, hKD, p, hp, hsub⟩ := fixed_domain (T := T ∘ u) (V := V ∘ u)
    hr (fun n => ht _) (fun n => ⟨_, ha _⟩) (fun n => hB _) (fun n => hV _)
  let q := u ∘ p
  have hq : StrictMono q := hu.comp hp
  have hs : ∀ n, T (q n) ⊆ K ∧ D ⊆ V (q n) := hsub
  have hF : ∀ n, DifferentiableOn ℂ (H (q n)) D := fun n => (hd _).mono (hs n).2
  obtain ⟨φ, hφ, g, hg, hgt⟩ := MathlibExt.Analysis.Complex.NormalFamilies.montel hDo
    (fun n => H (q n)) hF
    (MathlibExt.Analysis.Complex.NormalFamilies.isLocallyUniformlyBoundedOn_of_forall_norm_le
      hDo hM (fun n z hz => hbd _ _ ((hs n).2 hz)))
  obtain ⟨x, hx, ψ, hψ, hxt⟩ := hK.tendsto_subseq (x := fun n => a (q (φ n)))
    (fun n => (hs _).1 (ha _))
  have ht' : ∀ t : ℕ → ℕ, StrictMono t →
      TendstoLocallyUniformlyOn (fun n => H (q (φ (t n)))) g atTop D := by
    intro t ht A hA z hz
    obtain ⟨s, hs, he⟩ := hgt A hA z hz
    exact ⟨s, hs, ht.tendsto_atTop.eventually he⟩
  have h1 := (ht' ψ hψ).tendsto_comp (hg.continuousOn x (hKD hx)) (hKD hx)
    (tendsto_nhdsWithin_iff.2 ⟨hxt, Eventually.of_forall fun n => hKD ((hs _).1 (ha _))⟩)
  have hxp : g x = P := tendsto_nhds_unique h1
    (hlim.comp ((hq.comp (hφ.comp hψ)).tendsto_atTop))
  have hloc : ∀ᶠ w in 𝓝 x, g w = g x := by
    refine
      (hg.analyticAt (hDo.mem_nhds (hKD hx))).eventually_constant_or_nhds_le_map_nhds.resolve_right
      fun hopen => ?_
    rw [hxp] at hopen
    obtain ⟨O, hO, ⟨_, ⟨w, hw, rfl⟩, hwO⟩, hO'⟩ := havoid _
      (hopen (image_mem_map (hDo.mem_nhds (hKD hx))))
    obtain ⟨n, hn, hn'⟩ := (((hq.comp hφ).tendsto_atTop.eventually hO').and
      ((hgt.tendsto_at hw).eventually (hO.mem_nhds hwO))).exists
    exact hn _ ((hs _).2 hw) hn'
  have hconst := (hg.analyticOnNhd hDo).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := g x)) hDc (hKD hx) hloc
  obtain ⟨y, hy, τ, hτ, hyt⟩ := hK.tendsto_subseq (x := fun n => b (q (φ n)))
    (fun n => (hs _).1 (hb _))
  have h2 := (ht' τ hτ).tendsto_comp (hg.continuousOn y (hKD hy)) (hKD hy)
    (tendsto_nhdsWithin_iff.2 ⟨hyt, Eventually.of_forall fun n => hKD ((hs _).1 (hb _))⟩)
  rw [hconst (hKD hy), hxp] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (ball_mem_nhds P hε)).exists
  exact (hu' (p (φ (τ n)))).not_gt hn

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Inverse branches over domains avoiding a finite postcritical set
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam P x : ℂ} {p n : ℕ} {V T : Set ℂ}

theorem NoIslands.erase (hV : NoIslands V) (ho : IsOpen V) (hc : IsPreconnected T)
    (ht : 0 ∈ T) (h0 : 0 ∉ V) : NoIslands (V \ T) := by
  intro K hK hn hs hk
  have he : K ∩ T = ∅ := by
    by_contra hno
    obtain ⟨z, hz, hz'⟩ := nonempty_iff_ne_empty.2 hno
    have h1 := isPreconnected_iff_subset_of_disjoint.1 hc (V \ T ∪ K) Kᶜ hk hK.isClosed.isOpen_compl
      (fun y _ => (em (y ∈ K)).imp_left Or.inr) (by
        rw [eq_empty_iff_forall_notMem]
        rintro w ⟨hw, h | h, hw'⟩
        · exact h.2 hw
        · exact hw' h)
    have h2 : 0 ∈ K := (h1.resolve_right (fun h => h hz' hz) ht).resolve_left (fun h => h.2 ht)
    have h3 : IsOpen (V ∪ K) := by
      rw [show V ∪ K = V ∪ (V \ T ∪ K) by ext; simp only [mem_union, Set.mem_sdiff]; tauto]
      exact ho.union hk
    refine hV _ (hK.diff ho) ⟨0, h2, h0⟩ (fun _ hy => hy.2) ?_
    rwa [show V ∪ K \ V = V ∪ K by ext; simp only [mem_union, Set.mem_sdiff]; tauto]
  refine hV K hK hn (fun w hw hv => hs hw ⟨hv, fun ht => ?_⟩) ?_
  · exact (disjoint_iff_inter_eq_empty.2 he : Disjoint K T).le_bot ⟨hw, ht⟩
  · rw [show V ∪ K = V ∪ (V \ T ∪ K) by ext; simp only [mem_union, Set.mem_sdiff]; tauto]
    exact ho.union hk

theorem iterate_injOn_avoids (hl : lam ≠ 0) (ho : IsOpen V) (hV : NoIslands V) (h0 : 0 ∉ V)
    (hn : ∀ i < n, critIter (i + 1) lam ∉ V) (hx : (cub lam)^[n] x ∈ V) :
    InjOn ((cub lam)^[n]) (connectedComponentIn ((cub lam)^[n] ⁻¹' V) x) := by
  induction n generalizing x with
  | zero => exact injOn_id _
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    let B := (cub lam)^[n] ⁻¹' V
    let W := connectedComponentIn B (cub lam x)
    have hb : NoIslands B := by
      suffices ∀ j : ℕ, NoIslands ((cub lam)^[j] ⁻¹' V) from this n
      intro j
      induction j with
      | zero => exact hV
      | succ j ih =>
        have he : (cub lam)^[j + 1] ⁻¹' V = cub lam ⁻¹' ((cub lam)^[j] ⁻¹' V) := by
          ext; simp only [mem_preimage, Function.iterate_succ_apply]
        rw [he]; exact ih.preimage_cub (ho.preimage ((continuous_cub lam).iterate _)) lam
    have hBo : IsOpen B := ho.preimage ((continuous_cub lam).iterate n)
    have hW0 : (0 : ℂ) ∉ W := by
      intro h
      have h1 : (cub lam)^[n] 0 ∈ V := connectedComponentIn_subset B (cub lam x) h
      rw [Function.iterate_fixed (cub_zero lam)] at h1; exact h0 h1
    have hWc : critVal lam ∉ W := by
      intro h
      have h1 : (cub lam)^[n] (critVal lam) ∈ V := connectedComponentIn_subset B (cub lam x) h
      apply hn n (by omega)
      rwa [critIter, Function.iterate_succ_apply]
    have hI := cub_injOn_component (hb.component hBo _) hBo.connectedComponentIn
      isPreconnected_connectedComponentIn hl hW0 hWc (mem_connectedComponentIn
        (show cub lam x ∈ B from hx))
    let A := connectedComponentIn ((cub lam)^[n + 1] ⁻¹' V) x
    have hxc : x ∈ A := mem_connectedComponentIn (show (cub lam)^[n + 1] x ∈ V by
      rwa [Function.iterate_succ_apply])
    have hmap : MapsTo (cub lam) A W := by
      have hpc : IsPreconnected (cub lam '' A) :=
        isPreconnected_connectedComponentIn.image _ (continuous_cub lam).continuousOn
      refine image_subset_iff.1 (hpc.subset_connectedComponentIn (mem_image_of_mem _ hxc) ?_)
      rintro _ ⟨z, hz, rfl⟩
      have h1 : (cub lam)^[n + 1] z ∈ V := connectedComponentIn_subset
        ((cub lam)^[n + 1] ⁻¹' V) x hz
      rwa [Function.iterate_succ_apply] at h1
    have hsub : A ⊆ connectedComponentIn (cub lam ⁻¹' W) x :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hxc hmap
    intro a ha b hb' he
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at he
    exact hI (hsub ha) (hsub hb') (ih (fun i hi => hn i (by omega)) hx (hmap ha) (hmap hb') he)

theorem iterate_image_component (lam : ℂ) (ho : IsOpen V) (hc : IsPreconnected V)
    (hx : (cub lam)^[n] x ∈ V) :
    (cub lam)^[n] '' connectedComponentIn ((cub lam)^[n] ⁻¹' V) x = V := by
  have hf := (continuous_cub lam).iterate n
  have hop : IsOpenMap ((cub lam)^[n]) := by
    clear hx hf
    induction n with
    | zero => exact fun U hU => by simpa using hU
    | succ n ih => exact ih.comp (isOpenMap_cub lam)
  have hp : IsProperMap ((cub lam)^[n]) := by
    clear hx hop hf
    induction n with
    | zero => exact isProperMap_id
    | succ n ih => exact ih.comp (isProperMap_cub lam)
  have hv := ho.preimage hf
  have hm : x ∈ (cub lam)^[n] ⁻¹' V := hx
  refine Subset.antisymm (image_subset_iff.2 (connectedComponentIn_subset _ _))
    (hc.subset_of_closure_inter_subset (hop _ hv.connectedComponentIn)
      ⟨_, hx, x, mem_connectedComponentIn hm, rfl⟩ ?_)
  rintro w ⟨hw, hw'⟩
  obtain ⟨y, hy, rfl⟩ := hp.isClosedMap.closure_image_subset _ hw
  exact ⟨y, component_closure_inter hv ⟨hy, hw'⟩, rfl⟩

theorem inverse_over (hl : lam ≠ 0) (ho : IsOpen V) (hV : NoIslands V) (h0 : 0 ∉ V)
    (hn : ∀ i < n, critIter (i + 1) lam ∉ V) (ht : IsPreconnected T) (hx : x ∈ T)
    (hsub : MapsTo ((cub lam)^[n]) T V) :
    ∃ D : Set ℂ, IsOpen D ∧ D ⊆ V ∧ (cub lam)^[n] '' T ⊆ D ∧
      (∀ W : Set ℂ, IsPreconnected W → W ⊆ V → (W ∩ (cub lam)^[n] '' T).Nonempty → W ⊆ D) ∧
      ∃ H : ℂ → ℂ, DifferentiableOn ℂ H D ∧ (∀ z ∈ D, (cub lam)^[n] (H z) = z) ∧
        ∀ z ∈ T, H ((cub lam)^[n] z) = z := by
  let F := (cub lam)^[n]
  let D := connectedComponentIn V (F x)
  let A := connectedComponentIn (F ⁻¹' D) x
  have hD : NoIslands D := hV.component ho _
  have hDo : IsOpen D := ho.connectedComponentIn
  have hd : D ⊆ V := connectedComponentIn_subset _ _
  have hm : F '' T ⊆ D :=
    (ht.image _ ((continuous_cub lam).iterate n).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem F hx) hsub.image_subset
  have hxt : T ⊆ A := ht.subset_connectedComponentIn hx (image_subset_iff.1 hm)
  have hxD : F x ∈ D := hm (mem_image_of_mem _ hx)
  have hi : InjOn F A := iterate_injOn_avoids hl hDo hD (fun h => h0 (hd h))
    (fun i hi h => hn i hi (hd h)) hxD
  have he : F '' A = D := iterate_image_component lam hDo isPreconnected_connectedComponentIn hxD
  refine ⟨D, hDo, hd, hm, ?_, Function.invFunOn F A, ?_,
    fun z hz => Function.invFunOn_eq (he.ge hz),
    fun z hz => hi.leftInvOn_invFunOn (hxt hz)⟩
  · rintro W hc hs ⟨w, hw, hw'⟩
    unfold D; rw [connectedComponentIn_eq (hm hw')]
    exact hc.subset_connectedComponentIn hw hs
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := he.ge hz
    exact (Complex.hasDerivAt_invFunOn
      (hDo.preimage ((continuous_cub lam).iterate n)).connectedComponentIn
      ((differentiable_cub lam).iterate n).differentiableOn
        hi hv).differentiableAt.differentiableWithinAt

theorem escape_near_repelling (hfix : (cub lam)^[p] P = P)
    (hrep : 1 < ‖deriv ((cub lam)^[p]) P‖) {W : Set ℂ} (hW : W ∈ 𝓝 P) :
    ∃ O : Set ℂ, IsOpen O ∧ (W ∩ O).Nonempty ∧ ∃ m : ℕ, ∀ᶠ μ in 𝓝 lam,
      ∀ z ∈ O, 2000000 < ‖(cub μ)^[m] z‖ := by
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2000000 / r) hrep
  have hD := ((differentiable_cub lam).iterate p).iterate k
  have hex : ∃ z ∈ sphere P r, 2000000 < ‖(cub lam)^[p * k] z‖ := by
    by_contra! hno
    rw [Function.iterate_mul] at hno
    have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hD.diffContOnCl hno
    rw [((((differentiable_cub lam).iterate p) P).hasDerivAt.iterate P hfix k).deriv,
      norm_pow] at he
    exact hk.not_ge he
  obtain ⟨w, hw, hw'⟩ := hex
  obtain ⟨A, O, ha, hla, ho, hwo, hs⟩ := mem_nhds_prod_iff'.1
    ((isOpen_lt continuous_const (differentiable_uncurry_iterate (p * k)).continuous.norm).mem_nhds
      (x := (lam, w)) hw')
  refine ⟨O, ho, ⟨w, hrW (sphere_subset_closedBall hw), hwo⟩, p * k, ?_⟩
  filter_upwards [ha.mem_nhds hla] with μ hμ z hz using hs (show (μ, z) ∈ A ×ˢ O from ⟨hμ, hz⟩)

theorem inverse_iter_bound (hl : ‖lam‖ < 4) (hx : ‖(cub lam)^[n] x‖ ≤ 2000000) :
    ‖x‖ ≤ 2000000 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hx
    by_contra! hno
    linarith [ih hx, two_mul_norm_le_norm_cub (by linarith : ‖lam‖ + 2 ≤ ‖x‖)]

theorem shrink_preimage {μ a b : ℕ → ℂ} {N : ℕ → ℕ} {D A : ℕ → Set ℂ} {r : ℝ}
    (hfix : (cub lam)^[p] P = P) (hrep : 1 < ‖deriv ((cub lam)^[p]) P‖)
    (hμ : Tendsto μ atTop (𝓝 lam)) (hl : ∀ n, μ n ≠ 0) (hb : ∀ n, ‖μ n‖ < 4)
    (ht : Tendsto N atTop atTop) (hr : 0 < r) (ho : ∀ n, IsOpen (D n))
    (hi : ∀ n, NoIslands (D n)) (hz : ∀ n, 0 ∉ D n)
    (hbound : ∀ n, ∀ z ∈ D n, ‖z‖ ≤ 2000000)
    (hcrit : ∀ n, ∀ j < N n, critIter (j + 1) (μ n) ∉ D n)
    (hc : ∀ n, IsPreconnected (A n)) (ha : ∀ n, a n ∈ A n) (hb' : ∀ n, b n ∈ A n)
    (hmap : ∀ n, ∀ z ∈ A n, ‖(cub (μ n))^[N n] z‖ ≤ 10 ∧ ball ((cub (μ n))^[N n] z) r ⊆ D n)
    (ha' : Tendsto a atTop (𝓝 P)) : Tendsto b atTop (𝓝 P) := by
  let F := fun n => (cub (μ n))^[N n]
  let B := fun n => F n '' A n
  have hsub : ∀ n, MapsTo (F n) (A n) (D n) := fun n z hz => (hmap n z hz).2 (mem_ball_self hr)
  choose V hVo hVD hB hW H hH hHf hfH using fun n => inverse_over (hl n) (ho n) (hi n) (hz n)
    (hcrit n) (hc n) (ha n) (hsub n)
  have hBH : ∀ n, ∀ z ∈ B n, ball z r ⊆ V n := by
    rintro n _ ⟨w, hw, rfl⟩
    exact hW n _ (convex_ball _ _).isPreconnected (hmap n w hw).2
      ⟨_, mem_ball_self hr, w, hw, rfl⟩
  have hBc : ∀ n, IsPreconnected (B n) := fun n => (hc n).image _
    ((continuous_cub (μ n)).iterate (N n)).continuousOn
  have hBs : ∀ n, B n ⊆ closedBall (0 : ℂ) 10 := by
    rintro n _ ⟨z, hz', rfl⟩; exact mem_closedBall_zero_iff.2 (hmap n z hz').1
  have hHbd : ∀ n, ∀ z ∈ V n, ‖H n z‖ ≤ 2000000 := by
    intro n z hz'
    apply inverse_iter_bound (n := N n) (hb n)
    rw [hHf n _ hz']; exact hbound n _ (hVD n hz')
  have hav : ∀ W ∈ 𝓝 P, ∃ O : Set ℂ, IsOpen O ∧ (W ∩ O).Nonempty ∧
      ∀ᶠ n in atTop, ∀ z ∈ V n, H n z ∉ O := by
    intro W hW
    obtain ⟨O, ho, hw, m, hm⟩ := escape_near_repelling hfix hrep hW
    refine ⟨O, ho, hw, ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop m), hμ.eventually hm] with n hn hμn z hz' hin
    apply (hμn _ hin).not_ge
    refine inverse_iter_bound (n := N n - m) (hb n) ?_
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hn, hHf n _ hz']
    exact hbound n _ (hVD n hz')
  have hh := collapse_on_moving_domains (a := fun n => F n (a n)) (b := fun n => F n (b n))
    hr (by norm_num : (0 : ℝ) ≤ 2000000) hBc hBs hBH
    (fun n => mem_image_of_mem _ (ha n)) (fun n => mem_image_of_mem _ (hb' n)) hH hHbd hav
    (ha'.congr fun n => (hfH n _ (ha n)).symm)
  exact hh.congr fun n => hfH n _ (hb' n)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Dynamical domains with the postcritical radii removed
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

noncomputable section

variable {lam x z : ℂ} {L : Set ℂ}

def spokes (L : Set ℂ) := (fun q : ℝ × ℂ => (q.1 : ℂ) * q.2) '' (Icc 0 1 ×ˢ L)

theorem compact_spokes (hL : IsCompact L) : IsCompact (spokes L) :=
  (isCompact_Icc.prod hL).image (by fun_prop)

theorem zero_mem_spokes (hL : L.Nonempty) : (0 : ℂ) ∈ spokes L := by
  obtain ⟨z, hz⟩ := hL
  exact ⟨(0,z), ⟨left_mem_Icc.2 zero_le_one, hz⟩, by simp⟩

theorem self_subset_spokes (L : Set ℂ) : L ⊆ spokes L := fun z hz =>
  ⟨(1,z), ⟨right_mem_Icc.2 zero_le_one, hz⟩, by simp⟩

theorem preconnected_spokes (L : Set ℂ) : IsPreconnected (spokes L) := by
  let S := fun z : ℂ => (fun r : ℝ => (r : ℂ) * z) '' Icc 0 1
  have h1 : ∀ z, 0 ∈ S z := fun z => ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
  have h2 : ∀ z, IsPreconnected (S z) := fun z => isPreconnected_Icc.image _ (by fun_prop)
  have h3 : ∀ z ∈ L, S z ⊆ spokes L := by
    rintro z hz _ ⟨r, hr, rfl⟩; exact ⟨(r,z), ⟨hr, hz⟩, rfl⟩
  apply isPreconnected_of_forall_pair
  rintro _ ⟨⟨r,x⟩, ⟨hr,hx⟩, rfl⟩ _ ⟨⟨s,y⟩, ⟨hs,hy⟩, rfl⟩
  exact ⟨S x ∪ S y, union_subset (h3 _ hx) (h3 _ hy), Or.inl ⟨r, hr, rfl⟩,
    Or.inr ⟨s, hs, rfl⟩, (h2 _).union 0 (h1 _) (h1 _) (h2 _)⟩

theorem spokes_subset_ball {r : ℝ} (hL : L ⊆ ball (0 : ℂ) r) : spokes L ⊆ ball (0 : ℂ) r := by
  rintro _ ⟨⟨t,z⟩, ⟨ht,hz⟩, rfl⟩
  change (t : ℂ) * z ∈ ball (0 : ℂ) r
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) (mem_ball_zero_iff.1 (hL hz))

def unmarked (lam : ℂ) (L : Set ℂ) : Set ℂ := slit lam \ psi lam '' spokes L

theorem isOpen_unmarked (hl : lam ≠ 0) (hc : IsCompact L) (hs : L ⊆ ball (0 : ℂ) (rad lam)) :
    IsOpen (unmarked lam L) := (isOpen_slit lam).sdiff
  ((compact_spokes hc).image_of_continuousOn
    ((isInvCoord_psi hl).diff.continuousOn.mono (spokes_subset_ball hs))).isClosed

theorem noIslands_unmarked (hl : 0 < lam.re) (hb : ‖lam‖ ≤ 4) (hn : L.Nonempty)
    (hs : L ⊆ ball (0 : ℂ) (rad lam)) : NoIslands (unmarked lam L) := by
  have hψ := isInvCoord_psi (ne_zero_of_re_pos hl)
  refine (noIslands_slit hl hb).erase (isOpen_slit lam) ((preconnected_spokes L).image _
    (hψ.diff.continuousOn.mono (spokes_subset_ball hs))) ⟨0, zero_mem_spokes hn, hψ.zero⟩ ?_
  exact fun h => slit_subset hl h (Or.inl rfl)

theorem mem_slit_of_psi_limit {μ u : ℕ → ℂ} (hμ : Tendsto μ atTop (𝓝 lam))
    (hl : 0 < lam.re) (hr : rad lam = 1) (hu : ∀ᶠ i in atTop, u i ∈ ball (0 : ℂ) (rad (μ i)))
    (hu' : Tendsto u atTop (𝓝 x)) (h1 : Tendsto (fun i => psi (μ i) (u i)) atTop (𝓝 z))
    (hx : x ≠ (‖x‖ : ℂ)) : z ∈ slit lam := by
  have hn := ne_zero_of_re_pos hl
  have hle : ‖x‖ ≤ 1 := le_of_tendsto hu'.norm (by
    filter_upwards [hu, hμ.eventually (isOpen_ne.mem_nhds hn)] with i hi hi'
    exact (mem_ball_zero_iff.1 hi).le.trans (rad_le_one hi'))
  by_contra hno
  rcases hle.eq_or_lt with he | he
  swap
  · rw [← tendsto_nhds_unique (psi_limit_interior hμ hn hr hu' he) h1] at hno
    exact hx (norm_eq_of_notMem_slit hl (mem_ball_zero_iff.2 (he.trans_eq hr.symm)) hno)
  have hnb := notMem_basin_psi_limit hμ hn hu hu' he h1
  have hbd : ∀ n, ‖(cub lam)^[n] z‖ < outR lam := fun n =>
    lt_of_not_ge (notMem_outer_psi_limit hμ hn hu h1 n)
  have hpos : ∀ n, (cub lam)^[n] z ∈ rhp := by
    intro n
    refine mem_rhp_of_notMem_slit hl (fun hz => hnb ((iterate_mem_basin_iff n).1 (by
      rw [hz]; exact zero_mem_basin lam))) (fun h => hno (room_subset_slit lam n h)) (hbd n) ?_
    rw [← Function.iterate_succ_apply' (cub lam) n z]; exact hbd _
  apply hx
  rw [he, Complex.ofReal_one]
  refine eq_one_of_re_doubling_nonneg he (fun n => ?_)
  have h2 : ∀ n, ∀ᶠ i in atTop, (cub (μ i))^[n] (psi (μ i) (u i)) ∈ rhp := fun n =>
    ((differentiable_uncurry_iterate n (lam, z)).continuousAt.tendsto.comp
      (hμ.prodMk_nhds h1)).eventually (isOpen_rhp.mem_nhds (hpos n))
  refine ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (hu'.pow (2 ^ n))) ?_
  filter_upwards [h2 n, h2 (n + 1), hμ.eventually (isOpen_rhp.mem_nhds hl), hu] with i hi hi' hp hv
  have hn' := ne_zero_of_re_pos hp
  rw [Function.iterate_succ_apply'] at hi'
  rw [(isInvCoord_psi hn').iterate (rad_le_one hn') hv n] at hi hi'
  have hm := pow_pow_mem_ball two_ne_zero (rad_le_one hn') hv n
  exact (re_pos_of_psi_cub_mem_rhp hp hm hi hi').le

theorem uniform_unmarked {A : Set ℂ} (hl : 0 < lam.re) (hr : rad lam = 1)
    (hA : IsCompact A) (hL : IsCompact L) (h0 : ∀ w ∈ A, w ≠ (‖w‖ : ℂ))
    (hsep : Disjoint A (spokes L)) :
    ∃ r > 0, ∀ μ ∈ ball lam r, ∀ w ∈ ball (0 : ℂ) (rad μ), w ∈ A →
      ∀ B ⊆ ball (0 : ℂ) (rad μ), (∀ b ∈ B, ∃ v ∈ L, dist b v < r) →
        ball (psi μ w) r ⊆ unmarked μ B := by
  by_contra! hno
  have hall := fun i : ℕ => hno (1 / ((i : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose μ hμ w hw hwA B hB hc he using hall
  have hex : ∀ i, ∃ v ∈ ball (psi (μ i) (w i)) (1 / ((i : ℝ) + 1)), v ∉ unmarked (μ i) (B i) :=
    fun i => not_subset.1 (he i)
  choose v hv hv' using hex
  have hε : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto μ atTop (𝓝 lam) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hε.eventually (gt_mem_nhds he)] with i hi using (mem_ball.1 (hμ i)).trans hi
  obtain ⟨x, hx, q, hq, hqx⟩ := hA.tendsto_subseq hwA
  have hbound : ∀ᶠ i in atTop, psi (μ (q i)) (w (q i)) ∈ closedBall (0 : ℂ) (‖lam‖ + 3) := by
    filter_upwards [(ht.comp hq.tendsto_atTop).eventually (isOpen_rhp.mem_nhds hl),
      (ht.comp hq.tendsto_atTop).norm.eventually (gt_mem_nhds (by linarith : ‖lam‖ < ‖lam‖ + 1))]
      with i hi hj
    have hn := ne_zero_of_re_pos hi
    have hpsi := (isInvCoord_psi hn).mem_basin (rad_le_one hn) (rad_pos hn) (hw (q i))
    rw [mem_closedBall_zero_iff]
    exact (mem_ball_zero_iff.1 (basin_subset_ball _ hpsi)).le.trans (by linarith)
  obtain ⟨z, _, p, hp, hpz⟩ := (isCompact_closedBall _ _).isSeqCompact.subseq_of_frequently_in
    hbound.frequently
  let f := q ∘ p
  have hf : Tendsto f atTop atTop := (hq.comp hp).tendsto_atTop
  have hz : Tendsto (fun i => psi (μ (f i)) (w (f i))) atTop (𝓝 z) := hpz
  have hfv : Tendsto (v ∘ f) atTop (𝓝 z) := by
    refine tendsto_of_tendsto_of_dist hz ?_
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (hε.comp hf)
    intro i; rw [dist_comm]; exact (mem_ball.1 (hv (f i))).le
  have hsl := mem_slit_of_psi_limit (ht.comp hf) hl hr (Eventually.of_forall fun i => hw (f i))
    (hqx.comp hp.tendsto_atTop) hz (h0 x hx)
  have hm : ∀ᶠ i in atTop, v (f i) ∈ psi (μ (f i)) '' spokes (B (f i)) := by
    filter_upwards [((ht.comp hf).prodMk_nhds hfv).eventually
      (isOpen_slit_pairs.mem_nhds (x := (lam, z)) hsl)] with i hi
    exact by_contra fun h => hv' _ ⟨hi, h⟩
  obtain ⟨g, hg, hgm⟩ := extraction_of_frequently_atTop hm.frequently
  choose u hu hue using hgm
  let j := f ∘ g
  have hj : Tendsto j atTop atTop := hf.comp hg.tendsto_atTop
  have hav : ∀ i, ∃ y ∈ spokes L, dist (u i) y ≤ 1 / ((j i : ℝ) + 1) := by
    intro i
    obtain ⟨⟨t,b⟩, ⟨ht,hb⟩, hbe⟩ := hu i
    obtain ⟨b', hb', hdist⟩ := hc _ _ hb
    refine ⟨t * b', ⟨(t,b'), ⟨ht, hb'⟩, rfl⟩, ?_⟩
    rw [← hbe, dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_of_nonneg ht.1, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hdist.le
  choose y hy hy' using hav
  obtain ⟨b, hb, l, hl', hlb⟩ := (compact_spokes hL).tendsto_subseq hy
  have hul : Tendsto (u ∘ l) atTop (𝓝 b) := by
    refine tendsto_of_tendsto_of_dist hlb ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => by rw [dist_comm]; exact hy' (l i))
      (hε.comp (hj.comp hl'.tendsto_atTop))
  have huv : Tendsto (fun i => psi (μ (j (l i))) (u (l i))) atTop (𝓝 z) :=
    ((hfv.comp hg.tendsto_atTop).comp hl'.tendsto_atTop).congr fun i => (hue _).symm
  have hgl := hg.tendsto_atTop.comp hl'.tendsto_atTop
  have heq := coordinate_limit_unique (ht.comp (hj.comp hl'.tendsto_atTop)) hl hr
    (Eventually.of_forall fun i => hw (j (l i)))
    (Eventually.of_forall fun i => spokes_subset_ball (hB (j (l i))) (hu (l i)))
    ((hqx.comp hp.tendsto_atTop).comp hgl) hul (hz.comp hgl) huv
  exact disjoint_left.1 hsep hx (heq.symm ▸ hb)

end

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
