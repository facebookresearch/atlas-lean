/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Removing paired zeros on a disk

Let `f` be even and entire with `f 0 ≠ 0` and let `R,M > 0`. Suppose every zero on the closed
disk of radius `R` is `±t i` for some `t` in a finite subset of `(0,R)` and
`‖f z‖ ≤ exp M * ‖f 0‖` on the boundary. There exist a zero-free analytic quotient by the
paired factors and a normalized logarithm of that quotient relative to its central value on
the open disk.
-/

namespace MetaMathlibExt.Robin

variable {R t : ℝ} {z : ℂ}

private theorem flat {f : ℂ → ℂ} {M : ℝ} (hr : 0 < R) (hm : 0 < M)
    (hd : DifferentiableOn ℂ f (Metric.ball 0 R)) (hb : ∀ z ∈ Metric.ball (0 : ℂ) R, (f z).re ≤ M)
    (hf : f 0 = 0) (hdf : deriv f 0 = 0) (z : ℂ) (hz : ‖z‖ < R / 4) :
    ‖deriv f z‖ ≤ 32 * M * ‖z‖ / R ^ 2 := by
  have g (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) (R / 4)) : ‖deriv f x‖ ≤ 2 * M / (R / 4) := by
    have hsv : Metric.closedBall x (R / 4) ⊆ Metric.ball (0 : ℂ) (R / 2) := by
      intro u hu
      rw [Metric.mem_closedBall] at hu
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle u x 0]
    have hs := hsv.trans (Metric.ball_subset_ball (by linarith : R / 2 ≤ R))
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < R / 4) ?_ ?_
    · constructor
      · exact hd.mono (Metric.ball_subset_closedBall.trans hs)
      · apply hd.continuousOn.mono
        rw [closure_ball x (by positivity : R / 4 ≠ 0)]
        exact hs
    · intro u hu
      have hu' := Metric.sphere_subset_closedBall hu
      have hn : ‖u‖ < R / 2 := mem_ball_zero_iff.mp (hsv hu')
      apply (Complex.borelCaratheodory_zero hm hd (fun x h => hb x h) hr (hs hu') hf).trans
      rw [div_le_iff₀ (by linarith : 0 < R - ‖u‖)]
      nlinarith
  have hl : Set.MapsTo (deriv f) (Metric.ball (0 : ℂ) (R / 4))
      (Metric.closedBall (deriv f 0) (2 * M / (R / 4))) := by
    intro x hx
    rw [Metric.mem_closedBall, hdf, dist_zero_right]
    exact g x hx
  have hh := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((hd.deriv Metric.isOpen_ball).mono (Metric.ball_subset_ball (by linarith : R / 4 ≤ R)))
    hl (mem_ball_zero_iff.mpr hz)
  rw [hdf, dist_zero_right, dist_zero_right] at hh
  refine hh.trans_eq ?_
  field_simp
  ring

/-- The rational factor for the pair of points `±t i` in a disk of radius `R`. Its
formula is defined for all real parameters and all complex arguments. -/
@[expose] public noncomputable def pairFactor (R t : ℝ) (z : ℂ) : ℂ :=
  R ^ 2 * (z ^ 2 + t ^ 2) / (R ^ 4 + t ^ 2 * z ^ 2)

private theorem denom_ne_zero (ht : 0 < t) (hr : t < R) (hz : ‖z‖ ≤ R) :
    (R : ℂ) ^ 4 + (t : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
  have hR := ht.trans hr
  have h : ‖(t : ℂ) ^ 2 * z ^ 2‖ < ‖(R : ℂ) ^ 4‖ := by
    rw [norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_of_nonneg ht.le,
      Complex.norm_of_nonneg hR.le]
    calc
      _ ≤ t ^ 2 * R ^ 2 := by gcongr
      _ < R ^ 2 * R ^ 2 := by gcongr
      _ = _ := by ring
  intro he
  rw [eq_neg_of_add_eq_zero_left he, norm_neg] at h
  exact lt_irrefl _ h

private theorem factor_analytic (ht : 0 < t) (hr : t < R) (hz : ‖z‖ ≤ R) :
    AnalyticAt ℂ (pairFactor R t) z := by
  unfold pairFactor
  fun_prop (disch := exact denom_ne_zero ht hr hz)

private theorem sphere_identity (a b R t : ℝ) (h : a * a + b * b = R ^ 2) :
    R ^ 4 * ((a ^ 2 - b ^ 2 + t ^ 2) ^ 2 + (2 * a * b) ^ 2) =
    (R ^ 4 + t ^ 2 * (a ^ 2 - b ^ 2)) ^ 2 + (t ^ 2 * (2 * a * b)) ^ 2 := by
  rw [show R ^ 4 = (a * a + b * b) ^ 2 by rw [h]; ring]
  ring

private theorem factor_sphere (ht : 0 < t) (hr : t < R) (hz : ‖z‖ = R) :
    ‖pairFactor R t z‖ = 1 := by
  rw [pairFactor, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (denom_ne_zero ht hr hz.le)),
    one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_mul]
  have h := sphere_identity z.re z.im R t (by
    rw [← hz, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply])
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, show (R : ℂ) ^ 4 = (R * R * R * R : ℂ)
      by ring]
  linarith only [h]

private theorem factor_ne_zero (ht : 0 < t) (hr : t < R) (hz : ‖z‖ ≤ R)
    (hne : z ^ 2 + (t : ℂ) ^ 2 ≠ 0) : pairFactor R t z ≠ 0 := by
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast (ht.trans hr).ne'
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hR) hne) (denom_ne_zero ht hr hz)

private theorem factor_order (ht : 0 < t) (hr : t < R) (hz : ‖z‖ ≤ R)
    (h : z ^ 2 + (t : ℂ) ^ 2 = 0) : analyticOrderAt (pairFactor R t) z = 1 := by
  let w := fun y : ℂ => (R : ℂ) ^ 2 / ((R : ℂ) ^ 4 + (t : ℂ) ^ 2 * y ^ 2)
  let p := fun y : ℂ => y ^ 2 + (t : ℂ) ^ 2
  have hR : (R : ℂ) ≠ 0 := by exact_mod_cast (ht.trans hr).ne'
  have h0 : z ≠ 0 := by
    rintro rfl
    simp [ht.ne'] at h
  have hw : AnalyticAt ℂ w z := by
    unfold w
    fun_prop (disch := exact denom_ne_zero ht hr hz)
  have hw0 : w z ≠ 0 := div_ne_zero (pow_ne_zero _ hR) (denom_ne_zero ht hr hz)
  have hp : AnalyticAt ℂ p z := by unfold p; fun_prop
  have hp' : deriv p z ≠ 0 := by
    have hd : HasDerivAt p (2 * z) z := by
      simpa [p] using ((hasDerivAt_id' z).pow 2).add_const ((t : ℂ) ^ 2)
    rw [hd.deriv]
    exact mul_ne_zero two_ne_zero h0
  have he : pairFactor R t = w * p := by
    funext y
    simp [pairFactor, w, p, div_mul_eq_mul_div]
  rw [he, analyticOrderAt_mul hw hp, hw.analyticOrderAt_eq_zero.mpr hw0, zero_add]
  exact hp.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h hp'

private theorem even_order {f : ℂ → ℂ} (he : ∀ x, f (-x) = f x) (x : ℂ) :
    analyticOrderAt f (-x) = analyticOrderAt f x := by
  have hg : AnalyticAt ℂ (fun y : ℂ => -y) x := by fun_prop
  have h' : deriv (fun y : ℂ => -y) x ≠ 0 := by simp
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (f := f) hg h']
  exact congrArg (fun g => analyticOrderAt g x) (funext he)

variable {f : ℂ → ℂ} {s : Finset ℝ}

/-- Product of the factors for the ordinates in `s`, each raised to the natural order
of `f` at `t i`. An infinite order contributes exponent zero. -/
@[expose] public noncomputable def diskProduct (f : ℂ → ℂ) (R : ℝ) (s : Finset ℝ) : ℂ → ℂ :=
  ∏ t ∈ s, pairFactor R t ^ analyticOrderNatAt f (t * Complex.I)

private theorem product_analytic (f : ℂ → ℂ) (hs : ∀ t ∈ s, 0 < t ∧ t < R)
    (hz : ‖z‖ ≤ R) : AnalyticAt ℂ (diskProduct f R s) z :=
  Finset.analyticAt_prod s fun t ht =>
    (factor_analytic (hs t ht).1 (hs t ht).2 hz).pow _

private theorem product_sphere (f : ℂ → ℂ) (hs : ∀ t ∈ s, 0 < t ∧ t < R)
    (hz : ‖z‖ = R) : ‖diskProduct f R s z‖ = 1 := by
  rw [diskProduct, Finset.prod_apply, norm_prod]
  apply Finset.prod_eq_one
  intro t ht
  rw [Pi.pow_apply, norm_pow, factor_sphere (hs t ht).1 (hs t ht).2 hz, one_pow]

private theorem product_ne_zero (f : ℂ → ℂ) (hs : ∀ t ∈ s, 0 < t ∧ t < R)
    (hz : ‖z‖ ≤ R) (hn : ∀ t ∈ s, z ^ 2 + (t : ℂ) ^ 2 ≠ 0) :
    diskProduct f R s z ≠ 0 := by
  rw [diskProduct, Finset.prod_apply]
  refine Finset.prod_ne_zero_iff.mpr fun t ht => ?_
  rw [Pi.pow_apply]
  exact pow_ne_zero _ (factor_ne_zero (hs t ht).1 (hs t ht).2 hz (hn t ht))

private theorem product_order (hf : Differentiable ℂ f) (he : ∀ x, f (-x) = f x)
    (h0 : f 0 ≠ 0) (hs : ∀ t ∈ s, 0 < t ∧ t < R) (hz : ‖z‖ ≤ R)
    (hZ : f z = 0 → ∃ t ∈ s, z ^ 2 + (t : ℂ) ^ 2 = 0) :
    analyticOrderAt (diskProduct f R s) z = analyticOrderAt f z := by
  classical
  by_cases hn : ∀ t ∈ s, z ^ 2 + (t : ℂ) ^ 2 ≠ 0
  · rw [(product_analytic f hs hz).analyticOrderAt_eq_zero.mpr (product_ne_zero f hs hz hn),
      (hf.analyticAt z).analyticOrderAt_eq_zero.mpr]
    rintro h
    obtain ⟨t, ht, hzt⟩ := hZ h
    exact hn t ht hzt
  push Not at hn
  obtain ⟨t, ht, hzt⟩ := hn
  obtain ⟨ht0, htR⟩ := hs t ht
  have hs' (u) (hu : u ∈ s.erase t) := hs u (Finset.mem_of_mem_erase hu)
  have hrest : diskProduct f R (s.erase t) z ≠ 0 := by
    apply product_ne_zero f hs' hz
    intro u hu hu'
    have hu0 := (hs' u hu).1
    have heq : (u : ℂ) ^ 2 = (t : ℂ) ^ 2 := add_left_cancel (hu'.trans hzt.symm)
    have heq' : u ^ 2 = t ^ 2 := by exact_mod_cast heq
    exact (Finset.mem_erase.mp hu).1 ((sq_eq_sq₀ hu0.le ht0.le).mp heq')
  have hprod : diskProduct f R s = diskProduct f R (s.erase t) *
      pairFactor R t ^ analyticOrderNatAt f (t * Complex.I) :=
    (Finset.prod_erase_mul s
      (fun a => pairFactor R a ^ analyticOrderNatAt f (a * Complex.I)) ht).symm
  have ha := product_analytic f hs' hz
  have hb := factor_analytic ht0 htR hz
  rw [hprod, analyticOrderAt_mul ha (hb.pow _), ha.analyticOrderAt_eq_zero.mpr hrest,
    zero_add, analyticOrderAt_pow hb, factor_order ht0 htR hz hzt, nsmul_eq_mul, mul_one]
  have htop : analyticOrderAt f (t * Complex.I) ≠ ⊤ := by
    have hA : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
    apply (hA.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp _ ⟨_, Set.mem_univ _⟩
    exact ⟨⟨0, Set.mem_univ _⟩, by simp [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]⟩
  rw [Nat.cast_analyticOrderNatAt htop]
  have heq : z ^ 2 = ((t : ℂ) * Complex.I) ^ 2 := by
    rw [mul_pow, Complex.I_sq, mul_neg_one]
    exact eq_neg_of_add_eq_zero_left hzt
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with h | h
  · rw [h]
  · rw [h, even_order he]

private theorem remove_zeros {g : ℂ → ℂ} (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hg : AnalyticOnNhd ℂ g (Metric.closedBall 0 R))
    (ho : ∀ x ∈ Metric.closedBall (0 : ℂ) R, analyticOrderAt g x = analyticOrderAt f x) :
    ∃ q : ℂ → ℂ, AnalyticOnNhd ℂ q (Metric.closedBall 0 R) ∧
      ∀ x ∈ Metric.closedBall (0 : ℂ) R, q x ≠ 0 ∧ f x = q x * g x := by
  have hd : MeromorphicOn (f / g) (Metric.closedBall 0 R) :=
    fun x hx => (hf.analyticAt x).meromorphicAt.div (hg x hx).meromorphicAt
  let q := toMeromorphicNFOn (f / g) (Metric.closedBall 0 R)
  have hn : MeromorphicNFOn q (Metric.closedBall 0 R) := meromorphicNFOn_toMeromorphicNFOn _ _
  have hz (x) (hx : x ∈ Metric.closedBall (0 : ℂ) R) : meromorphicOrderAt q x = 0 := by
    have ha : AnalyticOnNhd ℂ f Set.univ := fun y _ => hf.analyticAt y
    have ht : analyticOrderAt f x ≠ ⊤ := by
      apply (ha.exists_analyticOrderAt_ne_top_iff_forall isConnected_univ).mp _ ⟨x, Set.mem_univ _⟩
      exact ⟨⟨0, Set.mem_univ _⟩, by simp [(hf.analyticAt 0).analyticOrderAt_eq_zero.mpr h0]⟩
    rw [meromorphicOrderAt_toMeromorphicNFOn hd hx, meromorphicOrderAt_div
      (hf.analyticAt x).meromorphicAt (hg x hx).meromorphicAt,
      (hf.analyticAt x).meromorphicOrderAt_eq, (hg x hx).meromorphicOrderAt_eq, ho x hx,
      ← Nat.cast_analyticOrderNatAt ht]
    simp
  refine ⟨q, fun x hx => (hn hx).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    (hz x hx).symm.le, fun x hx => ⟨(hn hx).meromorphicOrderAt_eq_zero_iff.mp (hz x hx), ?_⟩⟩
  by_cases hxg : g x = 0
  · have hxf : f x = 0 := by
      by_contra h
      exact (hg x hx).analyticOrderAt_eq_zero.mp
        ((ho x hx).trans ((hf.analyticAt x).analyticOrderAt_eq_zero.mpr h)) hxg
    rw [hxf, hxg, mul_zero]
  · have ht := ((hf.analyticAt x).div (hg x hx) hxg).meromorphicNFAt
    unfold q
    rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hd hx, toMeromorphicNFAt_eq_self.mpr ht,
      Pi.div_apply, div_mul_cancel₀ _ hxg]

/-- Normalize the logarithm from `MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball`
at zero and compute its derivative for a nonvanishing analytic function on the closed disk. -/
private theorem normalized_log {q : ℂ → ℂ} (hR : 0 < R)
    (hq : AnalyticOnNhd ℂ q (Metric.closedBall 0 R))
    (hn : ∀ x ∈ Metric.closedBall (0 : ℂ) R, q x ≠ 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ ∀ x ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt L (logDeriv q x) x ∧ q x = q 0 * Complex.exp (L x) := by
  have hd : DifferentiableOn ℂ q (Metric.ball 0 R) :=
    hq.differentiableOn.mono Metric.ball_subset_closedBall
  have hne (x : ℂ) (hx : x ∈ Metric.ball (0 : ℂ) R) :=
    hn x (Metric.ball_subset_closedBall hx)
  have h0 := Metric.mem_ball_self (x := (0 : ℂ)) hR
  obtain ⟨L, hL, _, he⟩ := MathlibExt.Analysis.Complex.exists_log_of_ne_zero_on_ball
    0 R q hd hne (Complex.log (q 0)) (Complex.exp_log (hne 0 h0)) h0
  refine ⟨fun z => L z - L 0, sub_self _, fun z hz => ⟨?_, ?_⟩⟩
  · have ha := hL.hasDerivAt (Metric.isOpen_ball.mem_nhds hz)
    have heq : (fun w => Complex.exp (L w)) =ᶠ[nhds z] q := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using he w hw
    rw [logDeriv_apply, ← heq.deriv_eq, ha.cexp.deriv, he z hz,
      mul_div_cancel_left₀ _ (hne z hz)]
    exact ha.sub_const _
  · rw [Complex.exp_sub, he z hz, he 0 h0, mul_div_cancel₀ _ (hne 0 h0)]

private theorem even_logDeriv (he : ∀ x, f (-x) = f x) : logDeriv f 0 = 0 := by
  have h := logDeriv_comp_neg f 0
  rw [show (fun x => f (-x)) = f from funext he, neg_zero] at h
  exact CharZero.eq_neg_self_iff.mp h

/-- Let `f` be even and entire, with `f 0 ≠ 0`. Suppose a finite set `s` of ordinates
in `(0,R)` accounts for every zero of `f` in the closed disk of positive radius `R` via
the pairs `±t i`. If `M > 0` and `‖f‖ ≤ exp M * ‖f 0‖` on the boundary, removing the
pairs with their multiplicities leaves an analytic function `q` without zeros on the
closed disk with `‖f 0‖ ≤ ‖q 0‖`. A logarithm `L` of `q / q 0` on the open disk has
`L 0 = L′ 0 = 0` and derivative `q′/q` bounded by `32 * M * ‖z‖ / R^2` for `‖z‖ < R / 4`. -/
public theorem exists_disk_envelope {M : ℝ} (hf : Differentiable ℂ f)
    (he : ∀ x, f (-x) = f x) (h0 : f 0 ≠ 0) (hR : 0 < R) (hM : 0 < M)
    (hs : ∀ t ∈ s, 0 < t ∧ t < R)
    (hZ : ∀ z : ℂ, ‖z‖ ≤ R → f z = 0 → ∃ t ∈ s, z ^ 2 + (t : ℂ) ^ 2 = 0)
    (hb : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ Real.exp M * ‖f 0‖) :
    ∃ q L : ℂ → ℂ, AnalyticOnNhd ℂ q (Metric.closedBall 0 R) ∧
      (∀ z : ℂ, ‖z‖ ≤ R → q z ≠ 0 ∧ f z = q z * diskProduct f R s z) ∧
      ‖f 0‖ ≤ ‖q 0‖ ∧ L 0 = 0 ∧ deriv L 0 = 0 ∧
      (∀ z : ℂ, ‖z‖ < R → HasDerivAt L (logDeriv q z) z ∧ q z = q 0 * Complex.exp (L z)) ∧
      ∀ z : ℂ, ‖z‖ < R / 4 → ‖deriv L z‖ ≤ 32 * M * ‖z‖ / R ^ 2 := by
  let B := diskProduct f R s
  have hB : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) :=
    fun _ hz => product_analytic f hs (mem_closedBall_zero_iff.mp hz)
  obtain ⟨q, hq, h⟩ := remove_zeros hf h0 hB (fun z hz =>
    product_order hf he h0 hs (mem_closedBall_zero_iff.mp hz)
      (hZ _ (mem_closedBall_zero_iff.mp hz)))
  have hmem : (0 : ℂ) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR.le
  have hB0 : B 0 ≠ 0 := right_ne_zero_of_mul (by rw [← (h 0 hmem).2]; exact h0 :
    q 0 * B 0 ≠ 0)
  have hle : ‖f 0‖ ≤ ‖q 0‖ := by
    rw [(h 0 hmem).2, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
      (Metric.isClosed_closedBall.diffContOnCl_iff.mpr hB.differentiableOn) ?_
      (subset_closure hmem)
    exact fun _ hx => (product_sphere f hs
      (mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hx))).le
  obtain ⟨L, hL0, hL⟩ := normalized_log hR hq fun x hx => (h x hx).1
  have hL' : deriv L 0 = 0 := by
    have hEq : f =ᶠ[nhds (0 : ℂ)] q * B := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hR] with z hz using (h z hz).2
    have hBe : ∀ z, B (-z) = B z := by
      intro z
      simp [B, diskProduct, Finset.prod_apply, pairFactor]
    have ha := (logDeriv_congr_nhds hEq).eq_of_nhds
    rw [logDeriv_mul _ (h 0 hmem).1 hB0 (hq _ hmem).differentiableAt
      (hB _ hmem).differentiableAt, even_logDeriv he, even_logDeriv hBe, add_zero] at ha
    exact (hL 0 (Metric.mem_ball_self hR)).1.deriv.trans ha.symm
  refine ⟨q, L, hq, fun _ hz => h _ (mem_closedBall_zero_iff.mpr hz), hle, hL0, hL',
    fun _ hz => hL _ (mem_ball_zero_iff.mpr hz), flat hR hM ?_ ?_ hL0 hL'⟩
  · exact fun x hx => (hL x hx).1.differentiableAt.differentiableWithinAt
  · intro x hx
    have hbound (y : ℂ) (hy : ‖y‖ = R) : ‖q y‖ ≤ Real.exp M * ‖f 0‖ := by
      have hby := hb y hy
      rw [(h y (mem_closedBall_zero_iff.mpr hy.le)).2, norm_mul,
        product_sphere f hs hy, mul_one] at hby
      exact hby
    have hqx := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
      (Metric.isClosed_closedBall.diffContOnCl_iff.mpr hq.differentiableOn)
      (fun y hy => hbound y
        (mem_sphere_zero_iff_norm.mp (Metric.frontier_closedBall_subset_sphere hy)))
      (subset_closure (Metric.ball_subset_closedBall hx))
    replace hqx := hqx.trans (mul_le_mul_of_nonneg_left hle (Real.exp_pos M).le)
    rw [(hL x hx).2, norm_mul, Complex.norm_exp, mul_comm (Real.exp M)] at hqx
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr (h 0 hmem).1)).mp hqx)

end MetaMathlibExt.Robin
