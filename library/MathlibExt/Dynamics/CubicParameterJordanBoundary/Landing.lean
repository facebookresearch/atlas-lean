/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Dyadic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic
import MathlibExt.Analysis.Complex.KoebeQuarter

/-!
# Periodic dynamical rays and their multipliers
-/

@[expose] public section

/-!
## Derivative control of bounded injective disc maps on radii
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {f : ℂ → ℂ} {a z e : ℂ} {r : ℝ}

theorem ball_subset_holo_image (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball a r))
    (hi : InjOn f (ball a r)) : ball (f a) (r * ‖deriv f a‖ / 4) ⊆ f '' ball a r := by
  by_cases hn : deriv f a = 0
  · simp [hn]
  let g := fun w : ℂ => a + r * w
  have hg : MapsTo g (ball 0 1) (ball a r) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, show g w - a = r * w by unfold g; ring,
      norm_mul, Complex.norm_of_nonneg hr.le]
    exact mul_lt_of_lt_one_right hr hw
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hnr := mul_ne_zero hn hr'
  let h := fun w => (f (g w) - f a) / (deriv f a * r)
  have hd' : DifferentiableOn ℂ h (ball 0 1) :=
    ((hd.comp (by unfold g; fun_prop) hg).sub_const _).div_const _
  have hi' : InjOn h (ball 0 1) := fun u hu v hv he => by
    have h1 := hi (hg hu) (hg hv) (sub_left_inj.1 ((div_left_inj₀ hnr).1 he))
    exact mul_left_cancel₀ hr' (add_left_cancel h1)
  have h0 : h 0 = 0 := by simp [h, g]
  have h1 : deriv h 0 = 1 := by
    have h2 : HasDerivAt g (r : ℂ) 0 := by
      simpa only [mul_one] using ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).const_add a
    have h3 := ((hd.differentiableAt (ball_mem_nhds a hr)).hasDerivAt.comp_of_eq 0 h2
      (by simp [g])).sub_const (f a)
    exact (h3.div_const _).deriv.trans (div_self hnr)
  intro w hw
  have hsmall : (w - f a) / (deriv f a * r) ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball, dist_eq_norm] at hw
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ (norm_pos_iff.2 hnr), norm_mul,
      Complex.norm_of_nonneg hr.le]
    linarith
  obtain ⟨u, hu, he⟩ := MathlibExt.Analysis.Complex.KoebeQuarterWanted.koebe_quarter
    h hd' hi' h0 h1 hsmall
  exact ⟨_, hg hu, sub_left_inj.1 ((div_left_inj₀ hnr).1 he)⟩

noncomputable def radial (f : ℂ → ℂ) (e : ℂ) (t : ℝ) : ℂ := f (t * e)

theorem ray_mem (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t : ℂ) * e ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, he, mul_one, Complex.norm_of_nonneg ht.1.le]; exact ht.2

theorem ray_deriv (hd : DifferentiableOn ℂ f (ball 0 1)) (he : ‖e‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (radial f e) (deriv f (t * e) * e) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) * e) e t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.mul_const e
  exact (hd.differentiableAt (isOpen_ball.mem_nhds (ray_mem he ht))).hasDerivAt.comp t h

theorem ray_ball (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (he : ‖e‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ball (radial f e t) ((1 - t) * ‖deriv (radial f e) t‖ / 8) ⊆
      f '' ball (t * e) ((1 - t) / 2) := by
  have hsub : ball ((t : ℂ) * e) ((1 - t) / 2) ⊆ ball (0 : ℂ) 1 := by
    apply ball_subset_ball'
    rw [dist_zero_right, norm_mul, he, mul_one, Complex.norm_of_nonneg ht.1.le]
    linarith [ht.2]
  rw [(ray_deriv hd he ht).deriv, norm_mul, he, mul_one,
    show (1 - t) * ‖deriv f (t * e)‖ / 8 = (1 - t) / 2 * ‖deriv f (t * e)‖ / 4 by ring]
  exact ball_subset_holo_image (by linarith [ht.2]) (hd.mono hsub) (hi.mono hsub)

theorem scaled_deriv_small (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hb : Bornology.IsBounded (f '' ball 0 1)) (he : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[<] 1, (1 - t) * ‖deriv (radial f e) t‖ < ε := by
  by_contra hno
  have hf : ∃ᶠ t : ℝ in 𝓝[<] 1, ε ≤ (1 - t) * ‖deriv (radial f e) t‖ := by
    simpa only [not_lt] using (not_eventually.1 hno)
  have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  let K := closure (f '' ball 0 1)
  have hK : IsCompact K := hb.isCompact_closure
  obtain ⟨T, _, ht, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 16 by positivity)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ a ∈ T,
      (ε ≤ (1 - t) * ‖deriv (radial f e) t‖ → radial f e t ∉ ball a (ε / 16)) := by
    refine (eventually_all_finite ht).2 fun a _ => ?_
    by_cases hex : ∃ u ∈ Ioo (0 : ℝ) 1, ε ≤ (1 - u) * ‖deriv (radial f e) u‖ ∧
        radial f e u ∈ ball a (ε / 16)
    swap
    · filter_upwards [h1] with t ht h h' using hex ⟨t, ht, h, h'⟩
    obtain ⟨u, hu, _, hum⟩ := hex
    filter_upwards [h1, Ioo_mem_nhdsLT (show (1 + 2 * u) / 3 < 1 by linarith [hu.2])]
      with t ht h ht'
    intro hm
    have hmem : radial f e u ∈ ball (radial f e t) ((1 - t) * ‖deriv (radial f e) t‖ / 8) := by
      rw [mem_ball] at hum hm ⊢; linarith [dist_triangle_right (radial f e u) (radial f e t) a]
    obtain ⟨v, hv, hv'⟩ := ray_ball hd hi he ht hmem
    have hvb : v ∈ ball (0 : ℂ) 1 := by
      refine ball_subset_ball' ?_ hv
      rw [dist_zero_right, norm_mul, he, mul_one, Complex.norm_of_nonneg ht.1.le]
      linarith [ht.2]
    have heq := hi hvb (ray_mem he hu) hv'
    rw [heq, mem_ball, dist_eq_norm, ← sub_mul, norm_mul, he, mul_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at hv
    linarith [h.1, neg_le_abs (u - t), hu.2]
  obtain ⟨t, h, ht', he'⟩ := (hf.and_eventually (h1.and hev)).exists
  obtain ⟨a, ha, hat⟩ := mem_iUnion₂.1 (hcover (subset_closure
    (mem_image_of_mem f (ray_mem he ht'))))
  exact he' a ha h hat

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Landing of periodic rays in the dynamical plane
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {f : ℂ → ℂ} {e lam : ℂ} {d : ℕ} {t s : ℝ}

theorem ray_pow_interval (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (t ^ d) t) :
    s ∈ Ioo (0 : ℝ) 1 := ⟨(pow_pos ht.1 d).trans_le hs.1, hs.2.trans_lt ht.2⟩

theorem ray_width (ht : t ∈ Ioo (0 : ℝ) 1) (d : ℕ) : 1 - t ^ d ≤ d * (1 - t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [pow_le_one₀ ht.1.le ht.2.le (n := d), ht.2]

theorem ray_variation (hd : DifferentiableOn ℂ f (ball 0 1)) (he : ‖e‖ = 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hd' : 0 < d) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ s ∈ Icc (t ^ d) t, (1 - s) * ‖deriv (radial f e) s‖ ≤ B)
    (hs : s ∈ Icc (t ^ d) t) : ‖radial f e s - radial f e t‖ ≤ d * B := by
  have htp := sub_pos.2 ht.2
  have hu : t ^ d ≤ t := pow_le_of_le_one ht.1.le ht.2.le hd'.ne'
  have hc : ∀ y ∈ Icc (t ^ d) t, ‖deriv (radial f e) y‖ ≤ B / (1 - t) := by
    intro y hy
    rw [le_div_iff₀ htp]
    nlinarith [h y hy, mul_le_mul_of_nonneg_right hy.2 (norm_nonneg (deriv (radial f e) y))]
  refine ((convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (ray_deriv hd he (ray_pow_interval ht hy)).differentiableAt)
    hc (right_mem_Icc.2 hu) hs).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hs.2), neg_sub]
  have hst : t - s ≤ d * (1 - t) := by linarith [hs.1, ht.2, ray_width ht d]
  refine (mul_le_mul_of_nonneg_left hst (by positivity : 0 ≤ B / (1 - t))).trans ?_
  exact le_of_eq (by field_simp)

theorem tendsto_ray_diff (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hb : Bornology.IsBounded (f '' ball 0 1)) (he : ‖e‖ = 1) (hD : 0 < d) :
    Tendsto (fun t : ℝ => radial f e (t ^ d) - radial f e t) (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hD
  obtain ⟨a, ha, h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (scaled_deriv_small hd hi hb he (show 0 < ε / (2 * d) by positivity))
  have ht : Tendsto (fun t : ℝ => t ^ d) (𝓝[<] 1) (𝓝 1) := by
    simpa only [one_pow] using ((by fun_prop : Continuous (fun t : ℝ => t ^ d)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1), ht.eventually
    (lt_mem_nhds (show a < 1 from ha))] with t ht hat
  rw [dist_zero_right]
  refine (ray_variation hd he ht hD (by positivity : 0 ≤ ε / (2 * d)) ?_
    (left_mem_Icc.2 (pow_le_of_le_one ht.1.le ht.2.le hD.ne'))).trans_lt ?_
  · exact fun s hs => le_of_lt (h ⟨hat.trans_le hs.1, hs.2.trans_lt ht.2⟩)
  · field_simp; linarith

theorem unique_landing {g : ℝ → ℂ} (hc : ContinuousOn g (Ioo 0 1))
    {K : Set ℂ} (hK : IsCompact K) (hmem : ∀ᶠ t in 𝓝[<] (1 : ℝ), g t ∈ K)
    {S : Set ℂ} (hs : S.Finite) (h : ∀ z, MapClusterPt z (𝓝[<] 1) g → z ∈ S) :
    ∃ z ∈ S, Tendsto g (𝓝[<] 1) (𝓝 z) := by
  obtain ⟨z, hz, hzc⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  refine ⟨z, h z hzc, hK.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro y _ hy
  by_contra hne
  have hdist := dist_pos.2 hne
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo 0 (dist y z), r ∉ (fun w => dist w z) '' S := by
    by_contra! hno
    exact (Set.Ioo_infinite hdist) ((hs.image _).subset hno)
  have hr0 := hr.1
  have hfreq : ∃ᶠ t in 𝓝[<] (1 : ℝ), g t ∈ K ∩ sphere z r := by
    refine Frequently.and_eventually ?_ hmem |>.mono fun _ h => ⟨h.2, h.1⟩
    by_contra hno
    rw [not_frequently] at hno
    obtain ⟨a, ha, hB⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (hno.and (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsLT one_pos))
    have hA : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo a 1 := Ioo_mem_nhdsLT ha
    obtain ⟨u, hu, hua⟩ := ((hzc.frequently (ball_mem_nhds z hr0)).and_eventually hA).exists
    obtain ⟨v, hv, hva⟩ :=
      ((hy.frequently ((continuous_id.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hr.2))).and_eventually hA).exists
    have hd : ContinuousOn (fun t => dist (g t) z) (Ioo a 1) := by
      simp only [dist_eq_norm]
      exact ((hc.mono (fun _ ht => (hB ht).2)).sub continuousOn_const).norm
    obtain ⟨w, hw, hwe⟩ := isPreconnected_Ioo.intermediate_value hua hva hd
      (show r ∈ Icc _ _ from ⟨le_of_lt hu, le_of_lt hv⟩)
    exact (hB hw).1 hwe
  obtain ⟨w, ⟨_, hw⟩, hwc⟩ :=
    (hK.inter_right isClosed_sphere).exists_mapClusterPt_of_frequently hfreq
  exact hr' ⟨w, h w hwc, hw⟩

theorem finite_fixed_iterate (lam : ℂ) {p : ℕ} (hp : 0 < p) :
    {x : ℂ | (cub lam)^[p] x = x}.Finite := by
  have hl : ∀ z, ‖lam‖ + 2 ≤ ‖z‖ → ∀ n : ℕ, 0 < n → ‖z‖ < ‖(cub lam)^[n] z‖ := by
    intro z hz n hn
    induction n, hn using Nat.le_induction with
    | base =>
      change ‖z‖ < ‖cub lam z‖
      linarith [two_mul_norm_le_norm_cub hz, norm_nonneg lam]
    | succ n _ ih =>
      rw [Function.iterate_succ_apply']
      linarith [two_mul_norm_le_norm_cub (hz.trans ih.le), norm_nonneg z]
  have hex : ∀ n : ℕ, ∃ P : Polynomial ℂ, ∀ x, P.eval x = (cub lam)^[n] x := by
    intro n
    induction n with
    | zero => exact ⟨Polynomial.X, by simp⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨Polynomial.C lam * P ^ 2 + P ^ 3, fun x => ?_⟩
      rw [Function.iterate_succ_apply']; simp [hP, cub]
  obtain ⟨P, hP⟩ := hex p
  have hne : P - Polynomial.X ≠ 0 := by
    intro he
    let w := ((‖lam‖ + 2 : ℝ) : ℂ)
    have hw : ‖lam‖ + 2 ≤ ‖w‖ := by unfold w; rw [Complex.norm_of_nonneg (by positivity)]
    have h := congrArg (Polynomial.eval w) he
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero, hP, sub_eq_zero] at h
    exact (hl w hw p hp).ne (congrArg norm h.symm)
  refine (Polynomial.finite_setOfPred_isRoot hne).subset fun z hz => ?_
  rw [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, hP]
  exact sub_eq_zero.2 hz

theorem periodic_ray_lands (hl : lam ≠ 0) (hr : rad lam = 1) (he : ‖e‖ = 1)
    {p : ℕ} (hp : 0 < p) (hper : e ^ 2 ^ p = e) :
    ∃ z, (cub lam)^[p] z = z ∧ Tendsto (radial (psi lam) e) (𝓝[<] 1) (𝓝 z) := by
  have hψ := isInvCoord_psi hl
  rw [hr] at hψ
  have hD : 0 < (2 : ℕ) ^ p := by positivity
  have hi := hψ.injOn hl le_rfl one_pos
  have hB : psi lam '' ball 0 1 ⊆ ball 0 (‖lam‖ + 2) := by
    rintro _ ⟨u, hu, rfl⟩
    exact basin_subset_ball lam (hψ.mem_basin le_rfl one_pos hu)
  have h1 := tendsto_ray_diff hψ.diff hi (isBounded_ball.subset hB) he hD
  have hc : ContinuousOn (radial (psi lam) e) (Ioo 0 1) :=
    hψ.diff.continuousOn.comp (by fun_prop) (fun _ ht => ray_mem he ht)
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 := Ioo_mem_nhdsLT one_pos
  refine unique_landing hc (isCompact_closedBall _ _) (hev.mono fun t ht =>
    ball_subset_closedBall (hB (mem_image_of_mem _ (ray_mem he ht))))
      (finite_fixed_iterate lam hp) ?_
  intro z hz
  obtain ⟨u, hu, hut⟩ := hz.exists_seq_tendsto
  have ht := ((continuous_cub lam).iterate p).continuousAt.tendsto.comp hu
  have h2 := (h1.comp hut).add hu
  rw [zero_add] at h2
  refine tendsto_nhds_unique ht (h2.congr' ?_)
  filter_upwards [hut.eventually hev] with n hn
  change radial (psi lam) e (u n ^ 2 ^ p) - radial (psi lam) e (u n) +
    radial (psi lam) e (u n) = (cub lam)^[p] (psi lam (u n * e))
  rw [sub_add_cancel, hψ.iterate le_rfl (ray_mem he hn) p, mul_pow, hper, ← Complex.ofReal_pow]; rfl

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The multiplier at a periodic internal landing point
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {f F : ℂ → ℂ} {e z a : ℂ} {d : ℕ}

private theorem return_power (ha : ‖a‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ‖a ^ m - 1‖ < ε := by
  have hs : ∀ n : ℕ, a ^ n ∈ sphere (0 : ℂ) 1 := by simp [norm_pow, ha]
  obtain ⟨y, _, p, hp, ht⟩ := (isCompact_sphere _ _).tendsto_subseq hs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (ball_mem_nhds y
    (show 0 < ε / 2 by positivity)))
  have hn : p N < p (N + 1) := hp (Nat.lt_succ_self _)
  refine ⟨p (N + 1) - p N, by omega, ?_⟩
  have hi : dist (a ^ p (N + 1)) (a ^ p N) < ε := by
    have h1 : dist (a ^ p (N + 1)) y < ε / 2 := hN (N + 1) (by omega)
    have h2 : dist (a ^ p N) y < ε / 2 := hN N le_rfl
    linarith [dist_triangle_right (a ^ p (N + 1)) (a ^ p N) y]
  have he : a ^ p (N + 1) - a ^ p N = (a ^ (p (N + 1) - p N) - 1) * a ^ p N := by
    rw [sub_mul, one_mul, ← pow_add, Nat.sub_add_cancel hn.le]
  rwa [dist_eq_norm, he, norm_mul, norm_pow, ha, one_pow, mul_one] at hi

structure RayLanding (f F : ℂ → ℂ) (e z : ℂ) (d : ℕ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 1)
  inj : InjOn f (ball 0 1)
  unit : ‖e‖ = 1
  deg : 1 < d
  fix : F z = z
  conj : ∀ t ∈ Ioo (0 : ℝ) 1, F (radial f e t) = radial f e (t ^ d)
  lands : Tendsto (radial f e) (𝓝[<] 1) (𝓝 z)

namespace RayLanding

theorem ne (h : RayLanding f F e z d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : radial f e t ≠ z := by
  intro he
  have hf := h.conj t ht
  rw [he, h.fix, ← he] at hf
  have hd : 0 < d := by have := h.deg; omega
  have ht' : t ^ d ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos ht.1 _, pow_lt_one₀ ht.1.le ht.2 hd.ne'⟩
  have h1 := congrArg norm (h.inj (ray_mem h.unit ht) (ray_mem h.unit ht') hf)
  rw [norm_mul, norm_mul, h.unit, mul_one, mul_one, Complex.norm_of_nonneg ht.1.le,
    Complex.norm_of_nonneg ht'.1.le] at h1
  have h2 := pow_lt_pow_right_of_lt_one₀ ht.1 ht.2 h.deg
  rw [pow_one] at h2
  exact h2.ne h1.symm

theorem iterate (h : RayLanding f F e z d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    F^[m] (radial f e t) = radial f e (t ^ d ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hd := h.deg
    rw [Function.iterate_succ_apply', ih, h.conj _
      ⟨pow_pos ht.1 _, pow_lt_one₀ ht.1.le ht.2 (by positivity)⟩, ← pow_mul, ← pow_succ]

theorem slope_limit (h : RayLanding f F e z d) (ha : HasDerivAt F a z) (m : ℕ) :
    Tendsto (fun t => (F^[m] (radial f e t) - radial f e t) / (radial f e t - z))
      (𝓝[<] 1) (𝓝 (a ^ m - 1)) := by
  have ht : Tendsto (radial f e) (𝓝[<] 1) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2
    ⟨h.lands, by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using h.ne ht⟩
  refine (((ha.iterate z h.fix m).tendsto_slope.comp ht).sub_const 1).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
  have hn := sub_ne_zero.2 (h.ne ht)
  rw [Function.comp_apply, slope_def_field, Function.iterate_fixed h.fix]
  field_simp; ring

theorem one_le (h : RayLanding f F e z d) (ha : HasDerivAt F a z) : 1 ≤ ‖a‖ := by
  by_contra! hlt
  have ht : Tendsto (radial f e) (𝓝[<] 1) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2
    ⟨h.lands, by filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using h.ne ht⟩
  have h1 := (ha.tendsto_slope.comp ht).norm.eventually (gt_mem_nhds hlt)
  obtain ⟨b, hb, h2⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
    (h1.and (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsLT one_pos))
  obtain ⟨c, hc, hc'⟩ := exists_between (show b < 1 from hb)
  have hct := (h2 ⟨hc, hc'⟩).2
  have h3 := (h.lands.sub_const z).norm
  rw [sub_self, norm_zero] at h3
  have hc0 := hct.1
  have hstep : ∀ t ∈ Ioo c (1 : ℝ), ‖radial f e (t ^ d) - z‖ < ‖radial f e t - z‖ := by
    intro t htt
    obtain ⟨h4, h5⟩ := h2 (show t ∈ Ioo b 1 from ⟨hc.trans htt.1, htt.2⟩)
    change ‖slope F z (radial f e t)‖ < 1 at h4
    rwa [slope_def_field, h.fix, h.conj _ h5, norm_div,
      div_lt_one (norm_pos_iff.2 (sub_ne_zero.2 (h.ne h5)))] at h4
  let S := Icc (c ^ d) c
  have hd : 0 < d := by have := h.deg; omega
  have hS : IsCompact S := isCompact_Icc
  have hSne : S.Nonempty := ⟨c, pow_le_of_le_one hc0.le hc'.le hd.ne', le_rfl⟩
  have hcont : ContinuousOn (fun s => ‖radial f e s - z‖) S := by
    refine (ContinuousOn.sub ?_ continuousOn_const).norm
    exact h.diff.continuousOn.comp (by fun_prop) fun s hs =>
      ray_mem h.unit (ray_pow_interval hct hs)
  obtain ⟨w, hw, hwmin⟩ := hS.exists_isMinOn hSne hcont
  have hwp := norm_pos_iff.2 (sub_ne_zero.2 (h.ne (ray_pow_interval hct hw)))
  obtain ⟨u, hu, hu'⟩ := ((h3.eventually (gt_mem_nhds hwp)).and
    (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo c 1 from Ioo_mem_nhdsLT hc')).exists
  have hu0 := hc0.trans hu'.1
  have uu : ∀ n : ℕ, c < u ^ d ^ n ∧ ‖radial f e (u ^ d ^ n) - z‖ < ‖radial f e w - z‖ := by
    intro n
    induction n with
    | zero => simpa using And.intro hu'.1 hu
    | succ n ih =>
      have hD : 0 < d ^ n := by positivity
      have h4 := (hstep _ ⟨ih.1, pow_lt_one₀ hu0.le hu'.2 hD.ne'⟩).trans ih.2
      rw [pow_succ, pow_mul]
      exact ⟨lt_of_not_ge fun h5 => h4.not_ge (hwmin
        (show (u ^ d ^ n) ^ d ∈ S from ⟨pow_le_pow_left₀ hc0.le ih.1.le _, h5⟩)), h4⟩
  have hlim' : Tendsto (fun n : ℕ => u ^ d ^ n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hu0.le hu'.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt h.deg)
  obtain ⟨j, hj⟩ := (hlim'.eventually (gt_mem_nhds hc0)).exists
  exact hj.not_ge (uu j).1.le

theorem small_rotation (h : RayLanding f F e z d) (ha : HasDerivAt F a z) (hna : ‖a‖ = 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ t in 𝓝[<] (1 : ℝ),
    (1 - t) * ‖deriv (radial f e) t‖ ≤ ε * ‖radial f e t - z‖ := by
  obtain ⟨m, hm, hm'⟩ := return_power hna (by positivity : 0 < ε / 8)
  have ht := (h.slope_limit ha m).norm.eventually (gt_mem_nhds hm')
  filter_upwards [ht, Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) / 2 < 1)] with t ht ht'
  have hti : t ∈ Ioo 0 1 := ⟨by linarith [ht'.1], ht'.2⟩
  have hn := norm_pos_iff.2 (sub_ne_zero.2 (h.ne hti))
  rw [norm_div, div_lt_iff₀ hn, h.iterate hti m] at ht
  by_contra! hno
  have hx : radial f e (t ^ d ^ m) ∈ ball (radial f e t)
      ((1 - t) * ‖deriv (radial f e) t‖ / 8) := by rw [mem_ball, dist_eq_norm]; linarith
  obtain ⟨u, hu, he⟩ := ray_ball h.diff h.inj h.unit hti hx
  have hub : u ∈ ball (0 : ℂ) 1 := by
    refine ball_subset_ball' ?_ hu
    rw [dist_zero_right, norm_mul, h.unit, mul_one, Complex.norm_of_nonneg hti.1.le]
    linarith [hti.2]
  have hdm := Nat.one_lt_pow hm.ne' h.deg
  have htm : t ^ d ^ m ∈ Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hti.1 _, pow_lt_one₀ hti.1.le hti.2 (by omega)⟩
  have heq := h.inj hub (ray_mem h.unit htm) he
  rw [heq, mem_ball, dist_eq_norm, ← sub_mul, norm_mul, h.unit, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] at hu
  have hle := pow_le_pow_of_le_one hti.1.le hti.2.le (show 2 ≤ d ^ m from hdm)
  nlinarith [neg_le_abs (t ^ d ^ m - t), ht'.1, ht'.2]

theorem multiplier (h : RayLanding f F e z d) (ha : HasDerivAt F a z) : a = 1 ∨ 1 < ‖a‖ := by
  rcases (h.one_le ha).eq_or_lt with hna | hna
  swap
  · exact Or.inr hna
  left
  by_contra hne
  let c := ‖a - 1‖ / 2
  have hc : 0 < c := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
  have hd := h.deg
  have hd' : 0 < d := by omega
  have hd0 : 0 < (d : ℝ) := by positivity
  let ε := min (1 / 4) (c / 4) / d
  have hε : 0 < ε := by unfold ε; positivity
  have he : (d : ℝ) * ε = min (1 / 4) (c / 4) := mul_div_cancel₀ _ hd0.ne'
  obtain ⟨b, hb, hB⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.small_rotation ha hna.symm hε)
  have ht : Tendsto (fun t : ℝ => t ^ d) (𝓝[<] 1) (𝓝 1) := by
    simpa only [one_pow] using ((by fun_prop : Continuous (fun t : ℝ => t ^ d)).tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
  have hsl := (h.slope_limit ha 1).norm.eventually
    (lt_mem_nhds (show c < ‖a ^ 1 - 1‖ by rw [pow_one]; unfold c at *; linarith))
  obtain ⟨t, ht1, ht2, ht3⟩ := (hsl.and ((ht.eventually (lt_mem_nhds (show b < 1 from hb))).and
    (show ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo 0 1 from Ioo_mem_nhdsLT one_pos))).exists
  have htp := norm_pos_iff.2 (sub_ne_zero.2 (h.ne ht3))
  rw [norm_div, lt_div_iff₀ htp, h.iterate ht3 1, pow_one] at ht1
  have hu : t ^ d ≤ t := pow_le_of_le_one ht3.1.le ht3.2.le hd'.ne'
  have hcont : ContinuousOn (fun s => ‖radial f e s - z‖) (Icc (t ^ d) t) := by
    refine (ContinuousOn.sub ?_ continuousOn_const).norm
    exact h.diff.continuousOn.comp (by fun_prop) fun s hs =>
      ray_mem h.unit (ray_pow_interval ht3 hs)
  obtain ⟨w, hw, hwmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hu) hcont
  let M := ‖radial f e w - z‖
  have hm : 0 < M := htp.trans_le (hwmax (right_mem_Icc.2 hu))
  have hvar : ∀ s ∈ Icc (t ^ d) t, ‖radial f e s - radial f e t‖ ≤ min (1 / 4) (c / 4) * M := by
    intro s hs
    rw [← he, mul_assoc]
    refine ray_variation h.diff h.unit ht3 hd' (mul_pos hε hm).le (fun y hy => ?_) hs
    refine le_trans (hB (show y ∈ Ioo b 1 from ⟨ht2.trans_le hy.1, hy.2.trans_lt ht3.2⟩)) ?_
    exact mul_le_mul_of_nonneg_left (hwmax hy) hε.le
  have hm' : M ≤ 2 * ‖radial f e t - z‖ := by
    have hi := norm_sub_le_norm_sub_add_norm_sub (radial f e w) (radial f e t) z
    change M ≤ _ at hi
    linarith [hvar w hw, mul_le_mul_of_nonneg_right (min_le_left (1 / 4) (c / 4)) hm.le]
  linarith [hvar _ (left_mem_Icc.2 hu), mul_le_mul_of_nonneg_right
    (min_le_right (1 / 4) (c / 4)) hm.le, mul_le_mul_of_nonneg_left hm' hc.le, mul_pos hc htp]

end RayLanding

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## The exceptional parameters for each period
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

variable {lam ζ : ℂ} {p : ℕ} {U : Set ℂ} {Ψ Θ : ℂ → ℂ}

def parabolic (p : ℕ) : Set ℂ :=
  {μ | ∃ z, (cub μ)^[p] z = z ∧ deriv ((cub μ)^[p]) z = 1}

section
open Polynomial

private theorem polynomial_iterate (p : ℕ) :
    ∃ P : Polynomial (Polynomial ℂ), P.Monic ∧ P.natDegree = 3 ^ p ∧
      P.map (evalRingHom 0) = X ^ 3 ^ p ∧
      ∀ μ z : ℂ, (P.map (evalRingHom μ)).eval z = (cub μ)^[p] z := by
  induction p with
  | zero => exact ⟨X, monic_X, by simp, by simp, by simp⟩
  | succ p ih =>
    obtain ⟨P, hP, hd, h0, he⟩ := ih
    have hlt : (C X * P ^ 2).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_C_mul_le _ _).trans_lt ?_
      rw [natDegree_pow, natDegree_pow, hd]; have := Nat.pow_pos (n := p) (by decide : 0 < 3); omega
    refine ⟨P ^ 3 + C X * P ^ 2, (hP.pow 3).add_of_left
      (degree_lt_degree hlt), ?_, ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, hd, pow_succ']
    · simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, h0]
      change (X ^ 3 ^ p) ^ 3 + C (eval 0 X) * (X ^ 3 ^ p) ^ 2 = (X : Polynomial ℂ) ^ 3 ^ (p + 1)
      rw [eval_X, map_zero, zero_mul, add_zero, ← pow_mul, ← pow_succ]
    · intro μ z
      rw [Function.iterate_succ_apply']
      simp only [Polynomial.map_add, Polynomial.map_pow, map_C, Polynomial.map_mul,
        eval_add, eval_pow, eval_mul, eval_C, he]
      change _ + eval μ X * _ = _
      rw [eval_X, add_comm]; rfl

private theorem resultant_specialize (P : Polynomial (Polynomial ℂ)) (hP : P.Monic) (μ : ℂ) :
    eval μ (P.resultant (derivative P)) = 0 ↔
      ∃ z, (P.map (evalRingHom μ)).eval z = 0 ∧
        (derivative (P.map (evalRingHom μ))).eval z = 0 := by
  let Q := P.map (evalRingHom μ)
  have hQ : Q.Monic := hP.map _
  have he := resultant_map_map P (derivative P) P.natDegree (derivative P).natDegree (evalRingHom μ)
  rw [← derivative_map] at he
  change (evalRingHom μ) _ = 0 ↔ _
  rw [← he, ← hP.natDegree_map (evalRingHom μ),
    resultant_eq_prod_eval _ _ _ (by rw [derivative_map]; exact natDegree_map_le)
      (IsAlgClosed.splits _), hQ.leadingCoeff, one_pow, one_mul, Multiset.prod_eq_zero_iff,
      Multiset.mem_map]
  exact exists_congr fun z => and_congr_left' (mem_roots hQ.ne_zero)

theorem finite_parabolic (hp : 0 < p) : (parabolic p).Finite := by
  obtain ⟨P, hP, hd, h0, he⟩ := polynomial_iterate p
  have hD : 1 < (3 : ℕ) ^ p := Nat.one_lt_pow hp.ne' (by decide)
  have hQ : (P - X).Monic := hP.sub_of_left (degree_lt_degree (by
    rw [natDegree_X, hd]; exact hD))
  have hne : (P - X).resultant (derivative (P - X)) ≠ 0 := by
    intro hh
    obtain ⟨z, hz, hz'⟩ := (resultant_specialize _ hQ 0).1 (by rw [hh, eval_zero])
    simp only [Polynomial.map_sub, h0, map_X, derivative_sub, derivative_X_pow, derivative_X,
      eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one, sub_eq_zero] at hz hz'
    by_cases hn : z = 0
    · rw [hn, zero_pow (by omega : 3 ^ p - 1 ≠ 0), mul_zero] at hz'; exact zero_ne_one hz'
    have hpow : z ^ (3 ^ p - 1) = 1 := by
      apply mul_right_cancel₀ hn
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ p), hz, one_mul]
    rw [hpow, mul_one] at hz'
    exact hD.ne' (by exact_mod_cast hz')
  refine (finite_setOfPred_isRoot hne).subset ?_
  rintro μ ⟨z, hfix, hder⟩
  rw [mem_ofPred_eq, IsRoot.def, resultant_specialize _ hQ μ, Polynomial.map_sub, map_X]
  refine ⟨z, by rw [eval_sub, he, hfix, eval_X, sub_self], ?_⟩
  rw [derivative_sub, derivative_X, eval_sub, eval_one, ← Polynomial.deriv, funext (he μ),
    hder, sub_self]

end

theorem IsParamComp.rad_frontier (h : IsParamComp U) (hf : lam ∈ frontier U) : rad lam = 1 := by
  have hn : lam ≠ 0 := by rintro rfl; exact h.frontier_notMem hf zero_mem_paramSet
  exact (rad_le_one hn).antisymm (le_of_not_gt fun hr => h.frontier_notMem hf
    ((rad_lt_one_iff hn).1 hr))

theorem IsParamComp.repelling_of_not_parabolic (h : IsParamComp U) (hf : lam ∈ frontier U)
    (hp : 0 < p) (hnp : lam ∉ parabolic p) {e : ℂ} (he : ‖e‖ = 1) (hper : e ^ 2 ^ p = e) :
    ∃ z, RayLanding (psi lam) ((cub lam)^[p]) e z (2 ^ p) ∧
      1 < ‖deriv ((cub lam)^[p]) z‖ := by
  have hn : lam ≠ 0 := by rintro rfl; exact h.frontier_notMem hf zero_mem_paramSet
  have hr := h.rad_frontier hf
  have hψ := isInvCoord_psi hn
  rw [hr] at hψ
  obtain ⟨z, hz, ht⟩ := periodic_ray_lands hn hr he hp hper
  have hh : RayLanding (psi lam) ((cub lam)^[p]) e z (2 ^ p) := by
    refine ⟨hψ.diff, hψ.injOn hn le_rfl one_pos, he, Nat.one_lt_pow hp.ne' one_lt_two,
      hz, fun t ht' => ?_, ht⟩
    unfold radial
    rw [hψ.iterate le_rfl (ray_mem he ht') p, mul_pow, hper, ← Complex.ofReal_pow]
  exact ⟨z, hh, (hh.multiplier (((differentiable_cub lam).iterate p) z).hasDerivAt).resolve_left
    (fun h' => hnp ⟨z, hz, h'⟩)⟩

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
