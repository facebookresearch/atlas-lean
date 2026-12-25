/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import MathlibExt.Dynamics.CubicParameterJordanBoundary.Basin
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Regular

/-!
# Crossings in a conformal disc and lifts of continua
-/

@[expose] public section

/-!
## Separation of sectors by two arcs to infinity
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- `z - p` has a continuous logarithm on `T`. -/
def HasLogOn (T : Set ℂ) (p : ℂ) : Prop :=
  ∃ L : ℂ → ℂ, ContinuousOn L T ∧ ∀ z ∈ T, Complex.exp (L z) = z - p

/- If `z - p` has a continuous logarithm on the compact set `T`, so has `z - q` for `q` near `p`,
and the two logarithms can be chosen close to each other. -/
theorem HasLogOn.of_near {T : Set ℂ} {p q : ℂ} (h : HasLogOn T p) {d : ℝ} (hd : 0 < d)
    (hT : ∀ z ∈ T, d ≤ ‖z - p‖) (hq : ‖q - p‖ < d) : HasLogOn T q := by
  obtain ⟨L, hL, hLe⟩ := h
  have hu : ∀ z ∈ T, ‖(p - q) / (z - p)‖ < 1 := fun z hz => by
    have h1 := hT z hz
    rw [norm_div, div_lt_one (by linarith), norm_sub_rev]; linarith
  have hne : ∀ z ∈ T, z - p ≠ 0 := fun z hz h0 => by
    have := hT z hz; rw [h0, norm_zero] at this; linarith
  refine ⟨fun z => L z + Complex.log (1 + (p - q) / (z - p)), hL.add ?_, fun z hz => ?_⟩
  · refine ContinuousOn.clog ?_ fun z hz => Complex.mem_slitPlane_of_norm_lt_one (hu z hz)
    exact continuousOn_const.add (continuousOn_const.div (by fun_prop) hne)
  · rw [Complex.exp_add, hLe z hz, Complex.exp_log
      (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hu z hz)))]
    have := hne z hz
    field_simp; ring

/- If `p` is joined to infinity by a connected unbounded set that avoids the compact set `T`, then
`z - p` has a continuous logarithm on `T`. -/
theorem hasLogOn_of_joined {T Γ : Set ℂ} (hT : IsCompact T) (hΓ : IsPreconnected Γ)
    (hΓu : ¬ Bornology.IsBounded Γ) (hd : Disjoint Γ T) {p : ℂ} (hp : p ∈ Γ) : HasLogOn T p := by
  have hTc : IsOpen Tᶜ := hT.isClosed.isOpen_compl
  have hdist : ∀ q ∉ T, ∃ d > 0, ∀ z ∈ T, d ≤ ‖z - q‖ := fun q hq => by
    obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.1 hTc q hq
    refine ⟨d, hd, fun z hz => ?_⟩
    by_contra h
    exact hb (by rw [mem_ball, dist_eq_norm]; exact not_le.1 h) hz
  -- the set of good points is open and closed off `T`
  set A : Set ℂ := {q | q ∉ T ∧ HasLogOn T q} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro q ⟨hq, hL⟩
    obtain ⟨d, hd, hb⟩ := hdist q hq
    filter_upwards [hTc.mem_nhds hq, ball_mem_nhds q hd] with x hx hx'
    exact ⟨hx, hL.of_near hd hb (by rwa [mem_ball, dist_eq_norm] at hx')⟩
  have hsub : Γ ⊆ A := by
    refine hΓ.subset_of_closure_inter_subset hAo ?_ ?_
    · -- far points are good
      obtain ⟨R, hR⟩ := hT.isBounded.exists_norm_le
      obtain ⟨q, hq, hqR⟩ : ∃ q ∈ Γ, |R| + 1 < ‖q‖ := by
        by_contra hcon
        push Not at hcon
        exact hΓu (isBounded_iff_forall_norm_le.2 ⟨_, hcon⟩)
      have hqT : q ∉ T := fun h => by
        have := (hR q h).trans (le_abs_self R); linarith
      refine ⟨q, hq, hqT, fun z => Complex.log (1 + z / (-q)) + Complex.log (-q), ?_, ?_⟩
      · refine (ContinuousOn.clog (by fun_prop) fun z hz =>
          Complex.mem_slitPlane_of_norm_lt_one ?_).add continuousOn_const
        rw [norm_div, norm_neg, div_lt_one (by linarith [abs_nonneg R])]
        linarith [(hR z hz).trans (le_abs_self R)]
      · intro z hz
        have hq0 : q ≠ 0 := by rintro rfl; rw [norm_zero] at hqR; linarith [abs_nonneg R]
        have h1 : ‖z / (-q)‖ < 1 := by
          rw [norm_div, norm_neg, div_lt_one (by linarith [abs_nonneg R])]
          linarith [(hR z hz).trans (le_abs_self R)]
        rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hq0), Complex.exp_log
          (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one h1))]
        field_simp; ring
    · rintro q ⟨hqc, hq⟩
      have hqT : q ∉ T := Set.disjoint_left.1 hd hq
      obtain ⟨d, hd, hb⟩ := hdist q hqT
      obtain ⟨x, hx, hxA⟩ := mem_closure_iff.1 hqc (ball q (d / 2)) isOpen_ball
        (mem_ball_self (by linarith))
      refine ⟨hqT, hxA.2.of_near (d := d / 2) (by linarith) (fun z hz => ?_) ?_⟩
      · have h1 := hb z hz
        have h2 : ‖z - q‖ ≤ ‖z - x‖ + ‖x - q‖ := by
          have := norm_add_le (z - x) (x - q); rwa [sub_add_sub_cancel] at this
        rw [mem_ball, dist_eq_norm] at hx; linarith
      · rw [mem_ball, dist_eq_norm] at hx; rwa [norm_sub_rev]
  exact (hsub hp).2

/- A continuous function on `[a, b]` with values close to multiples of `2πi` at the ends of an
interval, whose exponential is given, has the increment of any other continuous logarithm. -/
theorem log_increment_eq {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {L M : ℝ → ℂ}
    (hL : ContinuousOn L (Icc a b)) (hM : ContinuousOn M (Icc a b))
    (hLe : ∀ s ∈ Icc a b, Complex.exp (L s) = γ s) (hMe : ∀ s ∈ Icc a b, Complex.exp (M s) = γ s) :
    L b - L a = M b - M a := by
  have h1 : ∀ s ∈ Icc a b, ∃ n : ℤ, L s - M s = n * (2 * Real.pi * Complex.I) := fun s hs => by
    have h2 : Complex.exp (L s) = Complex.exp (M s) := by rw [hLe s hs, hMe s hs]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    exact ⟨n, by rw [hn]; ring⟩
  -- the difference is locally constant
  have hcont : ContinuousOn (fun s => ((L s - M s) / (2 * Real.pi * Complex.I)).re) (Icc a b) :=
    Complex.continuous_re.comp_continuousOn ((hL.sub hM).div_const _)
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hint : ∀ s ∈ Icc a b, ∃ n : ℤ, ((L s - M s) / (2 * Real.pi * Complex.I)).re = n :=
    fun s hs => by
      obtain ⟨n, hn⟩ := h1 s hs
      exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ h2pi]; simp⟩
  have hconst : ((L b - M b) / (2 * Real.pi * Complex.I)).re =
      ((L a - M a) / (2 * Real.pi * Complex.I)).re := by
    by_contra hne
    obtain ⟨na, hna⟩ := hint a (left_mem_Icc.2 hab)
    obtain ⟨nb, hnb⟩ := hint b (right_mem_Icc.2 hab)
    have hivt := isPreconnected_Icc.image _ hcont
    have hord := hivt.ordConnected
    -- a value strictly between two integers would be taken
    rw [hna, hnb] at hne
    have hne' : nb ≠ na := fun h => hne (by rw [h])
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℤ, min (na : ℝ) nb ≤ m + 1 / 2 ∧
        (m : ℝ) + 1 / 2 ≤ max (na : ℝ) nb := by
      rcases lt_or_gt_of_ne hne' with h | h
      · refine ⟨nb, (min_le_right _ _).trans (by norm_num), le_max_of_le_left ?_⟩
        have : (nb : ℝ) + 1 ≤ na := by exact_mod_cast h
        linarith
      · refine ⟨na, (min_le_left _ _).trans (by norm_num), le_max_of_le_right ?_⟩
        have : (na : ℝ) + 1 ≤ nb := by exact_mod_cast h
        linarith
    have hmem : (m : ℝ) + 1 / 2 ∈
        (fun s => ((L s - M s) / (2 * Real.pi * Complex.I)).re) '' Icc a b := by
      have h3 := hord.uIcc_subset ⟨a, left_mem_Icc.2 hab, hna⟩ ⟨b, right_mem_Icc.2 hab, hnb⟩
      exact h3 ⟨hm1, hm2⟩
    obtain ⟨s, hs, hse⟩ := hmem
    obtain ⟨n, hn⟩ := hint s hs
    simp only at hse
    rw [hn] at hse
    have h4 : (2 * n : ℤ) = 2 * m + 1 := by
      have : (2 * n : ℝ) = 2 * m + 1 := by linarith
      exact_mod_cast this
    omega
  obtain ⟨na, hna⟩ := h1 a (left_mem_Icc.2 hab)
  obtain ⟨nb, hnb⟩ := h1 b (right_mem_Icc.2 hab)
  rw [hna, hnb, mul_div_cancel_right₀ _ h2pi, mul_div_cancel_right₀ _ h2pi] at hconst
  have h5 : (na : ℂ) = nb := by
    have : (nb : ℝ) = na := by simpa using hconst
    exact_mod_cast this.symm
  rw [h5] at hna
  linear_combination hnb - hna

/- The point of the unit circle at angle `s`. -/
noncomputable def cis (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

theorem norm_cis (s : ℝ) : ‖cis s‖ = 1 := Complex.norm_exp_ofReal_mul_I s

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_neg (s : ℝ) : cis (-s) = (cis s)⁻¹ := by
  unfold cis; rw [← Complex.exp_neg]; congr 1; push_cast; ring

theorem cis_ne_zero (s : ℝ) : cis s ≠ 0 := Complex.exp_ne_zero _

/- The logarithm of `1 - exp (iφ)` minus that of its conjugate, for `0 < φ < 2π`. -/
theorem log_one_sub_cis_sub {φ : ℝ} (h0 : 0 < φ) (h1 : φ < 2 * Real.pi) :
    Complex.log (1 - cis (-φ)) - Complex.log (1 - cis φ) =
      -((φ - Real.pi : ℝ) : ℂ) * Complex.I := by
  have hs : 0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hfac : ∀ ψ : ℝ, 1 - cis ψ = -(2 * Complex.I * Real.sin (ψ / 2)) * cis (ψ / 2) := fun ψ => by
    have h2 : cis ψ = cis (ψ / 2) * cis (ψ / 2) := by rw [← cis_add]; congr 1; ring
    have h3 : (Real.sin (ψ / 2) : ℂ) = (cis (-(ψ / 2)) - cis (ψ / 2)) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]; unfold cis; push_cast; ring_nf
    rw [h2, h3, cis_neg]
    have h4 := cis_ne_zero (ψ / 2)
    field_simp
    linear_combination (1 - cis (ψ / 2) ^ 2) * Complex.I_sq
  have hval : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → Complex.log (1 - cis (ε * φ)) =
      Real.log (2 * Real.sin (φ / 2)) + ((ε * (φ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I := by
    intro ε hε
    have h2 : 1 - cis (ε * φ) = Complex.exp (Real.log (2 * Real.sin (φ / 2)) +
        ((ε * (φ - Real.pi) / 2 : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), hfac]
      have h5 : ε * (φ - Real.pi) / 2 = ε * φ / 2 + -(ε * (Real.pi / 2)) := by ring
      change _ = _ * cis (ε * (φ - Real.pi) / 2)
      rw [h5, cis_add]
      have h6 : cis (-(ε * (Real.pi / 2))) = -(ε * Complex.I) := by
        rcases hε with rfl | rfl
        · rw [one_mul, cis_neg]; unfold cis; push_cast
          rw [Complex.exp_pi_div_two_mul_I]; simp
        · rw [neg_one_mul, neg_neg]; unfold cis; push_cast
          rw [Complex.exp_pi_div_two_mul_I]; simp
      have h7 : Real.sin (ε * φ / 2) = ε * Real.sin (φ / 2) := by
        rcases hε with rfl | rfl
        · simp
        · rw [neg_one_mul, neg_div, Real.sin_neg]; ring
      rw [h6, h7]; push_cast; ring
    rw [h2, Complex.log_exp]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      rcases hε with rfl | rfl <;> linarith [Real.pi_pos]
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      rcases hε with rfl | rfl <;> linarith [Real.pi_pos]
  have h2 := hval 1 (Or.inl rfl)
  have h3 := hval (-1) (Or.inr rfl)
  rw [one_mul] at h2
  rw [neg_one_mul] at h3
  rw [h2, h3]; push_cast; ring

open Classical in
/- The difference quotient of `ψ`, extended by the derivative to the diagonal. -/
noncomputable def quot (ψ : ℂ → ℂ) (q : ℂ × ℂ) : ℂ :=
  if q.1 = q.2 then deriv ψ q.1 else (ψ q.1 - ψ q.2) / (q.1 - q.2)

theorem sub_eq_quot_mul (ψ : ℂ → ℂ) (x y : ℂ) : ψ x - ψ y = quot ψ (x, y) * (x - y) := by
  unfold quot
  by_cases h : x = y
  · simp [h]
  · simp only [h, ite_false]; rw [div_mul_cancel₀ _ (sub_ne_zero.2 h)]

theorem continuousAt_quot {ψ : ℂ → ℂ} {r : ℝ} (hd : DifferentiableOn ℂ ψ (ball 0 r)) {q : ℂ × ℂ}
    (h1 : q.1 ∈ ball (0 : ℂ) r) (h2 : q.2 ∈ ball (0 : ℂ) r) : ContinuousAt (quot ψ) q := by
  have hψc : ∀ x ∈ ball (0 : ℂ) r, ContinuousAt ψ x := fun x hx =>
    (hd.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt
  by_cases h : q.1 = q.2
  · -- strict differentiability on the diagonal
    have han := hd.analyticAt (isOpen_ball.mem_nhds h1)
    have hs := han.hasStrictDerivAt
    have hdc := han.deriv.continuousAt
    have hq : quot ψ q = deriv ψ q.1 := by simp [quot, h]
    rw [Metric.continuousAt_iff', hq]
    intro ε hε
    have h3 := hs.isLittleO.def (c := ε / 2) (by linarith)
    have h4 : ∀ᶠ x : ℂ × ℂ in 𝓝 q, dist (deriv ψ x.1) (deriv ψ q.1) < ε :=
      (ContinuousAt.comp (g := deriv ψ) (f := Prod.fst) hdc continuousAt_fst).eventually
        (ball_mem_nhds _ hε)
    have hqq : q = (q.1, q.1) := Prod.ext rfl h.symm
    have h3' : ∀ᶠ x : ℂ × ℂ in 𝓝 q, ‖ψ x.1 - ψ x.2 - (x.1 - x.2) • deriv ψ q.1‖ ≤
        ε / 2 * ‖x.1 - x.2‖ := by
      rw [hqq]; simpa using h3
    filter_upwards [h3', h4] with x a b
    by_cases hx : x.1 = x.2
    · simp only [quot, hx, ite_true]; rwa [hx] at b
    · simp only [quot, hx, ite_false]
      have hne : x.1 - x.2 ≠ 0 := sub_ne_zero.2 hx
      have hpos : 0 < ‖x.1 - x.2‖ := norm_pos_iff.2 hne
      rw [dist_eq_norm]
      have h5 : (ψ x.1 - ψ x.2) / (x.1 - x.2) - deriv ψ q.1 =
          (ψ x.1 - ψ x.2 - (x.1 - x.2) • deriv ψ q.1) / (x.1 - x.2) := by
        rw [smul_eq_mul]; field_simp
      rw [h5, norm_div, div_lt_iff₀ hpos]
      nlinarith
  · have hne : ∀ᶠ x : ℂ × ℂ in 𝓝 q, x.1 ≠ x.2 :=
      (isClosed_diagonal (X := ℂ)).isOpen_compl.mem_nhds (by simpa using h)
    have hcont : ContinuousAt (fun x : ℂ × ℂ => (ψ x.1 - ψ x.2) / (x.1 - x.2)) q :=
      ((ContinuousAt.comp (g := ψ) (f := Prod.fst) (hψc _ h1) continuousAt_fst).sub
        (ContinuousAt.comp (g := ψ) (f := Prod.snd) (hψc _ h2) continuousAt_snd)).div
        (continuousAt_fst.sub continuousAt_snd) (sub_ne_zero.2 h)
    refine hcont.congr ?_
    filter_upwards [hne] with x hx
    simp [quot, hx]

theorem quot_ne_zero {ψ : ℂ → ℂ} {r : ℝ} (hinj : InjOn ψ (ball 0 r))
    (hd0 : ∀ x ∈ ball (0 : ℂ) r, deriv ψ x ≠ 0) {q : ℂ × ℂ} (h1 : q.1 ∈ ball (0 : ℂ) r)
    (h2 : q.2 ∈ ball (0 : ℂ) r) : quot ψ q ≠ 0 := by
  by_cases h : q.1 = q.2
  · simp only [quot, h, ite_true]; exact hd0 _ h2
  · simp only [quot, h, ite_false]
    exact div_ne_zero (sub_ne_zero.2 fun he => h (hinj h1 h2 he)) (sub_ne_zero.2 h)

private theorem one_sub_mul_mem {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (s : ℝ) :
    1 - ρ * cis s ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]
  refine Complex.mem_slitPlane_of_norm_lt_one ?_
  rwa [norm_neg, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]

/- A path from one side of a ray to the other, closed by a circular arc that crosses the ray, is
not disjoint from both parts of the ray when these are joined to infinity: `z - a` and `z - b`
cannot both have continuous logarithms on the closed curve for `a`, `b` close to the crossing point
on its two sides. -/
theorem false_of_crossing {ψ : ℂ → ℂ} {r δ α θ α' : ℝ} (hd : DifferentiableOn ℂ ψ (ball 0 r))
    (hinj : InjOn ψ (ball 0 r)) (hd0 : ∀ x ∈ ball (0 : ℂ) r, deriv ψ x ≠ 0) (hδ : 0 < δ)
    (hδr : δ < r) (hα : α < θ) (hα' : θ < α') (hα2 : θ - α < 2 * Real.pi)
    (hα2' : α' - θ < 2 * Real.pi) {σ : ℝ → ℂ} (hσ : ContinuousOn σ (Icc 0 1))
    (hσ0 : σ 0 = ψ (δ * cis α)) (hσ1 : σ 1 = ψ (δ * cis α'))
    (hoff : ψ (δ * cis θ) ∉ σ '' Icc 0 1)
    (hlog : ∀ᶠ κ : ℝ in 𝓝[>] 0,
      HasLogOn (σ '' Icc 0 1 ∪ (fun s : ℝ => ψ (δ * cis s)) '' Icc α α')
        (ψ ((δ - κ : ℝ) * cis θ)) ∧
      HasLogOn (σ '' Icc 0 1 ∪ (fun s : ℝ => ψ (δ * cis s)) '' Icc α α')
        (ψ ((δ + κ : ℝ) * cis θ))) : False := by
  set T := σ '' Icc 0 1 ∪ (fun s : ℝ => ψ (δ * cis s)) '' Icc α α' with hT
  have hmem : ∀ t : ℝ, 0 ≤ t → t < r → ∀ s : ℝ, (t : ℂ) * cis s ∈ ball (0 : ℂ) r :=
    fun t h0 h1 s => by
      rwa [mem_ball_zero_iff, norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg h0]
  -- limits as `κ → 0`
  have hκ : Tendsto (fun κ : ℝ => κ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ κ : ℝ in 𝓝[>] 0, 0 < κ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ κ : ℝ in 𝓝[>] 0, κ < δ ∧ δ + κ < r := by
    filter_upwards [hκ.eventually (gt_mem_nhds hδ),
      hκ.eventually (gt_mem_nhds (show (0 : ℝ) < r - δ by linarith))] with κ a b
    exact ⟨a, by linarith⟩
  have hac : Tendsto (fun κ : ℝ => ((δ - κ : ℝ) : ℂ) * cis θ) (𝓝[>] 0) (𝓝 (δ * cis θ)) := by
    have : Continuous fun κ : ℝ => ((δ - κ : ℝ) : ℂ) * cis θ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hbc : Tendsto (fun κ : ℝ => ((δ + κ : ℝ) : ℂ) * cis θ) (𝓝[>] 0) (𝓝 (δ * cis θ)) := by
    have : Continuous fun κ : ℝ => ((δ + κ : ℝ) : ℂ) * cis θ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcm := hmem δ hδ.le hδr θ
  have hψc : ContinuousAt ψ (δ * cis θ) :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hcm)).continuousAt
  -- (1) the explicit increment
  set N : ℝ → ℝ → ℂ := fun κ s => ((s - θ : ℝ) : ℂ) * Complex.I +
    Complex.log (1 - ((δ - κ) / δ : ℝ) * cis (-(s - θ))) -
    Complex.log (1 - (δ / (δ + κ) : ℝ) * cis (s - θ)) with hN
  have hcis1 : ∀ φ : ℝ, (∃ k : ℤ, 2 * Real.pi * k < φ ∧ φ < 2 * Real.pi * (k + 1)) →
      1 - cis φ ∈ Complex.slitPlane := by
    rintro φ ⟨k, h1, h2⟩
    refine Or.inl ?_
    have h3 : (1 - cis φ).re = 1 - Real.cos φ := by
      unfold cis; rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re]
    rw [h3, sub_pos]
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h4 => ?_
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff φ).1 h4
    have h5 : (k : ℝ) < m := by nlinarith [Real.pi_pos]
    have h6 : (m : ℝ) < k + 1 := by nlinarith [Real.pi_pos]
    have h7 : k < m := by exact_mod_cast h5
    have h8 : m < k + 1 := by exact_mod_cast h6
    omega
  have hNlim : ∀ s : ℝ, 1 - cis (-(s - θ)) ∈ Complex.slitPlane → 1 - cis (s - θ) ∈
      Complex.slitPlane → Tendsto (fun κ => N κ s) (𝓝[>] 0) (𝓝 (((s - θ : ℝ) : ℂ) * Complex.I +
        Complex.log (1 - cis (-(s - θ))) - Complex.log (1 - cis (s - θ)))) := by
    intro s h1 h2
    have e1 : Tendsto (fun κ : ℝ => (((δ - κ) / δ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun κ : ℝ => (((δ - κ) / δ : ℝ) : ℂ) := by fun_prop
      have h3 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hδ.ne'] using h3
    have e2 : Tendsto (fun κ : ℝ => ((δ / (δ + κ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have : ContinuousAt (fun κ : ℝ => ((δ / (δ + κ) : ℝ) : ℂ)) 0 :=
        Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.div (by fun_prop) (by simpa using hδ.ne'))
      have h3 := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [hδ.ne'] using h3
    refine (tendsto_const_nhds.add ?_).sub ?_
    · refine Tendsto.clog ?_ h1
      simpa using tendsto_const_nhds.sub (e1.mul_const (cis (-(s - θ))))
    · refine Tendsto.clog ?_ h2
      simpa using tendsto_const_nhds.sub (e2.mul_const (cis (s - θ)))
  have hNinc : Tendsto (fun κ => N κ α' - N κ α) (𝓝[>] 0) (𝓝 (2 * Real.pi * Complex.I)) := by
    have hp := Real.pi_pos
    have a1 := hNlim α' (hcis1 _ ⟨-1, by push_cast; linarith, by push_cast; linarith⟩)
      (hcis1 _ ⟨0, by push_cast; linarith, by push_cast; linarith⟩)
    have a2 := hNlim α (hcis1 _ ⟨0, by push_cast; linarith, by push_cast; linarith⟩)
      (hcis1 _ ⟨-1, by push_cast; linarith, by push_cast; linarith⟩)
    have b1 := log_one_sub_cis_sub (φ := α' - θ) (by linarith) hα2'
    have b2 := log_one_sub_cis_sub (φ := θ - α) (by linarith) hα2
    have h3 := a1.sub a2
    have h4 : -(θ - α) = α - θ := by ring
    have h5 : -(α - θ) = θ - α := by ring
    rw [h4] at b2
    rw [h5] at h3
    convert h3 using 2
    push_cast at b1 b2 ⊢
    linear_combination -b1 - b2
  have hE1 : ∀ᶠ κ in 𝓝[>] 0, ‖N κ α' - N κ α - 2 * Real.pi * Complex.I‖ < 1 := by
    have := (hNinc.sub_const (2 * Real.pi * Complex.I)).norm
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds one_pos)
  -- (2) closeness on the path
  have hσc : IsCompact (σ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hσ
  have hE2 : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ z ∈ σ '' Icc 0 1,
      ‖(z - ψ ((δ - κ : ℝ) * cis θ)) / (z - ψ ((δ + κ : ℝ) * cis θ)) - 1‖ < 1 / 2 := by
    have h1 : Tendsto (fun κ : ℝ => (ψ ((δ - κ : ℝ) * cis θ), ψ ((δ + κ : ℝ) * cis θ))) (𝓝[>] 0)
        (𝓝 (ψ (δ * cis θ), ψ (δ * cis θ))) :=
      (hψc.tendsto.comp hac).prodMk_nhds (hψc.tendsto.comp hbc)
    refine h1.eventually (hσc.eventually_forall_of_forall_eventually
      (P := fun p z => ‖(z - p.1) / (z - p.2) - 1‖ < 1 / 2) fun z hz => ?_)
    have hne : z - ψ (δ * cis θ) ≠ 0 := sub_ne_zero.2 fun h => hoff (h ▸ hz)
    have h2 : ContinuousAt (fun x : (ℂ × ℂ) × ℂ => ‖(x.2 - x.1.1) / (x.2 - x.1.2) - 1‖)
        ((ψ (δ * cis θ), ψ (δ * cis θ)), z) :=
      (((by fun_prop : ContinuousAt (fun x : (ℂ × ℂ) × ℂ => x.2 - x.1.1) _).div (by fun_prop)
        hne).sub continuousAt_const).norm
    exact h2.eventually (gt_mem_nhds (by simp [div_self hne]))
  -- (3) closeness of the difference quotients on the arc
  have hE3 : ∀ᶠ κ : ℝ in 𝓝[>] 0, ∀ s ∈ Icc α α',
      ‖quot ψ (δ * cis s, (δ - κ : ℝ) * cis θ) / quot ψ (δ * cis s, (δ + κ : ℝ) * cis θ) - 1‖ <
        1 / 2 := by
    have h1 := hac.prodMk_nhds hbc
    refine h1.eventually (isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun p (s : ℝ) => ‖quot ψ (δ * cis s, p.1) / quot ψ (δ * cis s, p.2) - 1‖ < 1 / 2)
      fun s hs => ?_)
    have hsm := hmem δ hδ.le hδr s
    have hne := quot_ne_zero hinj hd0 (q := (δ * cis s, δ * cis θ)) hsm hcm
    have hq := continuousAt_quot hd (q := (δ * cis s, δ * cis θ)) hsm hcm
    have hcs := continuous_cis
    have c1 : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => quot ψ (δ * cis x.2, x.1.1))
        ((δ * cis θ, δ * cis θ), s) :=
      ContinuousAt.comp (g := quot ψ) (f := fun x : (ℂ × ℂ) × ℝ => ((δ : ℂ) * cis x.2, x.1.1)) hq
        (by fun_prop)
    have c2 : ContinuousAt (fun x : (ℂ × ℂ) × ℝ => quot ψ (δ * cis x.2, x.1.2))
        ((δ * cis θ, δ * cis θ), s) :=
      ContinuousAt.comp (g := quot ψ) (f := fun x : (ℂ × ℂ) × ℝ => ((δ : ℂ) * cis x.2, x.1.2)) hq
        (by fun_prop)
    exact ((c1.div c2 hne).sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simp [div_self hne]))
  obtain ⟨κ, ⟨⟨La, hLa, hLae⟩, Lb, hLb, hLbe⟩, h1, h2, h3, hκ0, hκδ, hκr⟩ :=
    (hlog.and (hE1.and (hE2.and (hE3.and (hpos.and hsmall))))).exists
  set a := ψ ((δ - κ : ℝ) * cis θ) with ha
  set b := ψ ((δ + κ : ℝ) * cis θ) with hb
  have hlogsmall : ∀ w : ℂ, ‖w - 1‖ < 1 / 2 → w ∈ Complex.slitPlane ∧ ‖Complex.log w‖ ≤ 3 / 4 := by
    intro w hw
    have h4 : w = 1 + (w - 1) := by ring
    refine ⟨h4 ▸ Complex.mem_slitPlane_of_norm_lt_one (by linarith), ?_⟩
    rw [h4]
    have := Complex.norm_log_one_add_half_le_self (z := w - 1) hw.le
    linarith
  have hratio : ∀ z ∈ T, Complex.exp (La z - Lb z) = (z - a) / (z - b) := fun z hz => by
    rw [Complex.exp_sub, hLae z hz, hLbe z hz]
  -- increment along the path
  have hinc1 : ‖(La (σ 1) - Lb (σ 1)) - (La (σ 0) - Lb (σ 0))‖ ≤ 3 / 2 := by
    have hσT : MapsTo σ (Icc 0 1) T := fun s hs => Or.inl ⟨s, hs, rfl⟩
    have h4 := log_increment_eq (γ := fun s => (σ s - a) / (σ s - b)) zero_le_one
      (L := fun s => La (σ s) - Lb (σ s)) (M := fun s => Complex.log ((σ s - a) / (σ s - b)))
      ((hLa.comp hσ hσT).sub (hLb.comp hσ hσT)) (by
        refine ContinuousOn.clog ((hσ.sub continuousOn_const).div (hσ.sub continuousOn_const) ?_)
          fun s hs => (hlogsmall _ (h2 _ ⟨s, hs, rfl⟩)).1
        intro s hs h0
        have := hLbe (σ s) (hσT hs)
        rw [h0] at this; exact Complex.exp_ne_zero _ this)
      (fun s hs => hratio _ (hσT hs))
      (fun s hs => Complex.exp_log (Complex.slitPlane_ne_zero (hlogsmall _ (h2 _ ⟨s, hs, rfl⟩)).1))
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    have h5 := (hlogsmall _ (h2 _ ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩)).2
    have h6 := (hlogsmall _ (h2 _ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)).2
    linarith
  -- increment along the arc
  have hαα : α ≤ α' := by linarith
  set H : ℝ → ℂ := fun s => quot ψ (δ * cis s, (δ - κ : ℝ) * cis θ) /
    quot ψ (δ * cis s, (δ + κ : ℝ) * cis θ) with hH
  have hδκ : 0 < δ + κ := by linarith
  have hC0 : (-(δ / (δ + κ)) : ℂ) ≠ 0 := by
    refine neg_ne_zero.2 (div_ne_zero (by exact_mod_cast hδ.ne') (by exact_mod_cast hδκ.ne'))
  have hr1 : (0 : ℝ) ≤ (δ - κ) / δ := div_nonneg (by linarith) hδ.le
  have hr1' : (δ - κ) / δ < 1 := by rw [div_lt_one hδ]; linarith
  have hr2 : (0 : ℝ) ≤ δ / (δ + κ) := by positivity
  have hr2' : δ / (δ + κ) < 1 := by rw [div_lt_one hδκ]; linarith
  have hexpN : ∀ s : ℝ, Complex.exp (Complex.log (-(δ / (δ + κ))) + N κ s) =
      (δ * cis s - (δ - κ : ℝ) * cis θ) / (δ * cis s - (δ + κ : ℝ) * cis θ) := by
    intro s
    have e1 := Complex.slitPlane_ne_zero (one_sub_mul_mem hr1 hr1' (-(s - θ)))
    have e2 := Complex.slitPlane_ne_zero (one_sub_mul_mem hr2 hr2' (s - θ))
    rw [Complex.exp_add, Complex.exp_log hC0]
    simp only [hN]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_log e1, Complex.exp_log e2]
    change _ * (cis (s - θ) * _ / _) = _
    have e3 : cis s = cis (s - θ) * cis θ := by rw [← cis_add]; congr 1; ring
    have e4 := cis_ne_zero (s - θ)
    have e5 := cis_ne_zero θ
    have e6 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have e7 : (δ : ℂ) + κ ≠ 0 := by exact_mod_cast hδκ.ne'
    have e8 : (δ : ℂ) * cis s - ((δ + κ : ℝ) : ℂ) * cis θ =
        -((δ : ℂ) + κ) * cis θ * (1 - ((δ / (δ + κ) : ℝ) : ℂ) * cis (s - θ)) := by
      rw [e3]; push_cast; field_simp; ring
    have e9 : (δ : ℂ) * cis s - ((δ - κ : ℝ) : ℂ) * cis θ =
        (δ : ℂ) * cis (s - θ) * cis θ * (1 - (((δ - κ) / δ : ℝ) : ℂ) * cis (-(s - θ))) := by
      rw [e3, cis_neg]; push_cast; field_simp
    rw [e8, e9]
    field_simp
  have hinc2 : (La (σ 1) - Lb (σ 1)) - (La (σ 0) - Lb (σ 0)) =
      (N κ α' + Complex.log (H α')) - (N κ α + Complex.log (H α)) := by
    have harcT : MapsTo (fun s : ℝ => ψ (δ * cis s)) (Icc α α') T := fun s hs => Or.inr ⟨s, hs, rfl⟩
    have harcc : ContinuousOn (fun s : ℝ => ψ (δ * cis s)) (Icc α α') :=
      hd.continuousOn.comp ((continuous_const.mul continuous_cis).continuousOn)
        fun s _ => hmem δ hδ.le hδr s
    have hHc : ContinuousOn H (Icc α α') := by
      have k1 : ∀ t : ℝ, 0 ≤ t → t < r →
          ContinuousOn (fun s : ℝ => quot ψ (δ * cis s, (t : ℂ) * cis θ)) (Icc α α') :=
        fun t h0 h1 s _ => (ContinuousAt.comp (g := quot ψ)
          (f := fun s : ℝ => ((δ : ℂ) * cis s, (t : ℂ) * cis θ))
          (continuousAt_quot hd (hmem δ hδ.le hδr s) (hmem t h0 h1 θ))
          ((continuous_const.mul continuous_cis).prodMk
            continuous_const).continuousAt).continuousWithinAt
      exact (k1 _ (by linarith) (by linarith)).div (k1 _ (by linarith) hκr) fun s _ =>
        quot_ne_zero hinj hd0 (hmem δ hδ.le hδr s) (hmem _ (by linarith) hκr θ)
    have hNc : ContinuousOn (N κ) (Icc α α') := by
      have hcc := continuous_cis
      refine (ContinuousOn.add (by fun_prop) ?_).sub ?_
      · exact ContinuousOn.clog (by fun_prop) fun s _ => one_sub_mul_mem hr1 hr1' _
      · exact ContinuousOn.clog (by fun_prop) fun s _ => one_sub_mul_mem hr2 hr2' _
    have h4 := log_increment_eq (γ := fun s => (ψ (δ * cis s) - a) / (ψ (δ * cis s) - b)) hαα
      (L := fun s => La (ψ (δ * cis s)) - Lb (ψ (δ * cis s)))
      (M := fun s => Complex.log (-(δ / (δ + κ))) + N κ s + Complex.log (H s))
      ((hLa.comp harcc harcT).sub (hLb.comp harcc harcT))
      ((continuousOn_const.add hNc).add (hHc.clog fun s hs => (hlogsmall _ (h3 s hs)).1))
      (fun s hs => hratio _ (harcT hs)) (fun s hs => by
        rw [Complex.exp_add, hexpN, Complex.exp_log
          (Complex.slitPlane_ne_zero (hlogsmall _ (h3 s hs)).1), ha, hb, sub_eq_quot_mul,
          sub_eq_quot_mul ψ _ ((δ + κ : ℝ) * cis θ)]
        rw [mul_div_mul_comm, mul_comm])
    rw [hσ1, hσ0, h4]; ring
  have h5 := (hlogsmall _ (h3 α' (right_mem_Icc.2 hαα))).2
  have h6 := (hlogsmall _ (h3 α (left_mem_Icc.2 hαα))).2
  have h7 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; simp
  have h8 : (2 * Real.pi * Complex.I : ℂ) = ((La (σ 1) - Lb (σ 1)) - (La (σ 0) - Lb (σ 0))) -
      (N κ α' - N κ α - 2 * Real.pi * Complex.I) - Complex.log (H α') + Complex.log (H α) := by
    rw [hinc2]; ring
  have h9 : ‖(2 * Real.pi * Complex.I : ℂ)‖ ≤ 3 / 2 + 1 + 3 / 4 + 3 / 4 := by
    rw [h8]
    refine (norm_add_le _ _).trans (add_le_add ?_ h6)
    refine (norm_sub_le _ _).trans (add_le_add ?_ h5)
    exact (norm_sub_le _ _).trans (add_le_add hinc1 h1.le)
  rw [h7] at h9
  linarith [Real.pi_gt_three]

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end

/-!
## Components of preimages of connected unbounded sets
-/

section

open Set Metric Filter Topology

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

theorem isOpenMap_cub (lam : ℂ) : IsOpenMap (cub lam) := by
  rw [isOpenMap_iff_nhds_le]
  intro z
  refine ((differentiable_cub lam).analyticAt
    z).eventually_constant_or_nhds_le_map_nhds.resolve_left fun h => ?_
  -- a polynomial of degree three is not locally constant
  have h1 := ((differentiable_cub lam).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := cub lam z))
      isPreconnected_univ (mem_univ z) h
  have h2 := h1 (mem_univ (0 : ℂ))
  have h3 := h1 (mem_univ (1 : ℂ))
  have h4 := h1 (mem_univ (-1 : ℂ))
  simp only [cub] at h2 h3 h4
  have h5 : (2 : ℂ) = 0 := by linear_combination h3 - h4
  exact two_ne_zero h5

/- In a compact set, a component contained in an open set is contained in a relatively clopen
subset of that open set. -/
theorem exists_clopen_of_component_subset {X : Set ℂ} (hX : IsCompact X) {p : ℂ} (hp : p ∈ X)
    {V : Set ℂ} (hV : IsOpen V) (hC : connectedComponentIn X p ⊆ V) :
    ∃ S : Set ℂ, p ∈ S ∧ S ⊆ X ∩ V ∧ IsCompact S ∧ ∃ O : Set ℂ, IsOpen O ∧ S = X ∩ O := by
  have hXc : CompactSpace X := isCompact_iff_compactSpace.1 hX
  set x : X := ⟨p, hp⟩ with hx
  have h1 := connectedComponent_eq_iInter_isClopen x
  have hVo : IsOpen ((↑) ⁻¹' V : Set X) := hV.preimage continuous_subtype_val
  have hsub : (⋂ s : { s : Set X // IsClopen s ∧ x ∈ s }, (s : Set X)) ⊆ (↑) ⁻¹' V := by
    rw [← h1]
    intro y hy
    refine hC ?_
    rw [connectedComponentIn_eq_image hp]
    exact ⟨y, hy, rfl⟩
  have hdir : Directed (· ⊇ ·) fun s : { s : Set X // IsClopen s ∧ x ∈ s } => (s : Set X) :=
    fun a b => ⟨⟨a ∩ b, a.2.1.inter b.2.1, a.2.2, b.2.2⟩, inter_subset_left, inter_subset_right⟩
  have hne : Nonempty { s : Set X // IsClopen s ∧ x ∈ s } := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨s, hs, hxs⟩, hsV⟩ := exists_subset_nhds_of_isCompact' hdir
    (fun s => s.2.1.isClosed.isCompact) (fun s => s.2.1.isClosed) (hVo.mem_nhdsSet.2 hsub)
  obtain ⟨O, hO, hOs⟩ := isOpen_induced_iff.1 hs.isOpen
  refine ⟨(↑) '' s, ⟨x, hxs, rfl⟩, ?_,
    hs.isClosed.isCompact.image continuous_subtype_val, O, hO, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y.2, hsV hy⟩
  · rw [← hOs, Subtype.image_preimage_coe]

/- A component of the preimage of a closed connected unbounded set is unbounded. -/
theorem not_isBounded_component {lam : ℂ} {J : Set ℂ} (hJ : IsClosed J) (hJc : IsPreconnected J)
    (hJu : ¬ Bornology.IsBounded J) {p : ℂ} (hp : cub lam p ∈ J) :
    ¬ Bornology.IsBounded (connectedComponentIn (cub lam ⁻¹' J) p) := by
  intro hb
  have hF : IsClosed (cub lam ⁻¹' J) := hJ.preimage (continuous_cub lam)
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  set X : Set ℂ := cub lam ⁻¹' J ∩ closedBall 0 (|R| + 1) with hX
  have hpF : p ∈ cub lam ⁻¹' J := hp
  have hpR : ‖p‖ ≤ |R| := (hR p (mem_connectedComponentIn hpF)).trans (le_abs_self R)
  have hpX : p ∈ X := ⟨hpF, by rw [mem_closedBall_zero_iff]; linarith⟩
  have hXc : IsCompact X := (isCompact_closedBall _ _).inter_left hF
  have hcomp : connectedComponentIn X p ⊆ ball 0 (|R| + 1) := by
    intro y hy
    have h1 : y ∈ connectedComponentIn (cub lam ⁻¹' J) p :=
      connectedComponentIn_mono p inter_subset_left hy
    rw [mem_ball_zero_iff]
    linarith [(hR y h1).trans (le_abs_self R)]
  obtain ⟨S, hpS, hSV, hSc, O, hO, hSO⟩ :=
    exists_clopen_of_component_subset hXc hpX isOpen_ball hcomp
  -- the image of the clopen piece is clopen in `J`
  have himg : cub lam '' S ⊆ J := by
    rintro _ ⟨y, hy, rfl⟩; exact (hSV hy).1.1
  have hopen : ∃ W : Set ℂ, IsOpen W ∧ J ∩ W ⊆ cub lam '' S ∧ cub lam '' S ⊆ W := by
    refine ⟨cub lam '' (O ∩ ball 0 (|R| + 1)), isOpenMap_cub lam _ (hO.inter isOpen_ball), ?_, ?_⟩
    · rintro _ ⟨hyJ, y, ⟨hyO, hyB⟩, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rw [hSO]; exact ⟨⟨hyJ, ball_subset_closedBall hyB⟩, hyO⟩
    · refine image_mono fun y hy => ⟨?_, (hSV hy).2⟩
      rw [hSO] at hy; exact hy.2
  obtain ⟨W, hW, hJW, hSW⟩ := hopen
  have hSim : IsClosed (cub lam '' S) := (hSc.image (continuous_cub lam)).isClosed
  have hsub : J ⊆ W := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hJc W (cub lam '' S)ᶜ hW hSim.isOpen_compl
      (fun y _ => ?_) ?_).resolve_right fun h => h hp ⟨p, hpS, rfl⟩
    · by_cases hy : y ∈ cub lam '' S
      · exact Or.inl (hSW hy)
      · exact Or.inr hy
    · rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hyW, hyS⟩
      exact hyS (hJW ⟨hy, hyW⟩)
  exact hJu ((hSc.image (continuous_cub lam)).isBounded.subset fun y hy => hJW ⟨hy, hsub hy⟩)

end MathlibExt.Dynamics.CubicParameterJordanBoundary

end
