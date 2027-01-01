/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SelbergClassFunction
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Topology.Algebra.Module.Cardinality
import MathlibExt.Analysis.Complex.PhragmenLindelofPolynomial

/-!
# A-points of Selberg-class derivatives in windows of unit height

For a positive derivative order and a nonzero target or a nonzero coefficient beyond the first,
the number of a-points with multiplicity in a fixed strip and a unit height window is `O(log T)`.

## References

* [M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui,
  *On the a-Points of the kth Derivative of an L-Function in the Selberg Class*
  (§2 and Lemma 4, p. 8)][chaudhary2024apoints]
-/

namespace MetaMathlibExt

open Filter Asymptotics Complex MeasureTheory Set Metric MeromorphicOn
open scoped Topology

@[expose] public section

namespace SelbergClassFunction

/-- **Holomorphy of Selberg class functions away from $s = 1$.** For a function $F$ in the
Selberg class, $F$ is complex differentiable at every $s \in \mathbb{C}$ with $s \ne 1$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Section 2. -/
theorem differentiableAt_toFun (F : SelbergClassFunction) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ F.toFun s := by
  obtain ⟨m, g, hg, -, hgeq⟩ := F.analyticContinuation
  have hne : (s - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  have hev : F.toFun =ᶠ[nhds s] fun w ↦ g w / (w - 1) ^ m := by
    filter_upwards [isOpen_ne.mem_nhds hs] with w hw
    rw [hgeq w hw, mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hw))]
  exact ((hg s).div ((differentiableAt_id.sub_const 1).pow m) hne).congr_of_eventuallyEq hev

/-- **Counting function of a-points of derivatives.** Let $F$ be a function in the Selberg class,
$k \in \mathbb{N}$, $a \in \mathbb{C}$ and $E_2, E_1, T \in \mathbb{R}$. Then $N_k(a; T, F)$ is the
number of points $\rho$ with $F^{(k)}(\rho) = a$, where $F^{(k)}$ is the $k$-th derivative of $F$,
in the rectangle $E_2 < \operatorname{Re} \rho < E_1$, $0 < \operatorname{Im} \rho < T$, each
counted with its multiplicity as a zero of $F^{(k)} - a$.

A point near which $F^{(k)} - a$ vanishes identically is given multiplicity $0$.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Theorem 1 and Section 2. -/
noncomputable def aPointCount (F : SelbergClassFunction) (k : ℕ) (a : ℂ) (E₂ E₁ T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ {ρ : ℂ | E₂ < ρ.re ∧ ρ.re < E₁ ∧ 0 < ρ.im ∧ ρ.im < T ∧
      iteratedDeriv k F.toFun ρ = a},
    analyticOrderNatAt (fun z ↦ iteratedDeriv k F.toFun z - a) ρ

private lemma beta_bound (x d : ℝ) : ∃ B : ℝ, ∀ z : ℂ, z.re = x →
    ‖betaIntegral z d‖ ≤ B := by
  refine ⟨∫ t : ℝ in 0..1, t ^ (x - 1) * (1 - t) ^ (d - 1), fun z hz ↦ ?_⟩
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  refine intervalIntegral.integral_congr_uIoo ?_
  rw [uIoo_of_le zero_le_one]
  intro t ht
  dsimp only
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht.1,
    show (1 : ℂ) - t = (↑(1 - t) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr ht.2)]
  simp [hz]

private lemma gamma_shift_bound (n : ℕ) (z : ℂ) (hz : z.im ≠ 0) :
    ‖Gamma (z + n)‖ ≤ (1 + ‖z‖ + n) ^ n * ‖Gamma z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + n ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
    rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ hne, norm_mul]
    have hle : ‖z + n‖ ≤ 1 + ‖z‖ + (n + 1) := by
      linarith [norm_add_le z (n : ℂ), Complex.norm_natCast n]
    calc
      _ ≤ (1 + ‖z‖ + (n + 1)) * ((1 + ‖z‖ + (n + 1)) ^ n * ‖Gamma z‖) := by
        gcongr
        exact ih.trans (by gcongr; linarith)
      _ = _ := by push_cast; rw [pow_succ]; ring

-- Shift the denominator to the right of the numerator, where the beta integral bounds the ratio.
private lemma gamma_ratio (x y : ℝ) (hx : 0 < x) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ u w : ℂ, u.re = x → w.re = y → u.im = w.im → w.im ≠ 0 →
      ‖Gamma u‖ ≤ C * (1 + ‖w‖ + N) ^ N * ‖Gamma w‖ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (x - y)
  let d := y + N - x
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨B, hB⟩ := beta_bound x d
  have hG : 0 < ‖Gamma (d : ℂ)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hd)
  refine ⟨max 0 B / ‖Gamma (d : ℂ)‖, N, by positivity, ?_⟩
  intro u w hu hw him hne
  have hshift : u + ↑d = w + N := by
    apply Complex.ext <;> simp [d, hu, hw, him]
  have he := congrArg norm (Gamma_mul_Gamma_eq_betaIntegral (s := u) (t := (d : ℂ)) (hu ▸ hx) hd)
  simp only [norm_mul, hshift] at he
  have hbet := hB u hu
  have h := gamma_shift_bound N w hne
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hG]
  calc
    _ = ‖Gamma (w + N)‖ * ‖betaIntegral u ↑d‖ := he
    _ ≤ ((1 + ‖w‖ + N) ^ N * ‖Gamma w‖) * max 0 B := by gcongr; exact hbet.trans (le_max_right _ _)
    _ = _ := by ring

private lemma gamma_factor_bound (v : ℝ) (μ : ℂ) (a : ℝ) (hv : 0 < v) (hμ : 0 ≤ μ.re)
    (ha : a < 0) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, s.re = a →
    v * s.im + μ.im ≠ 0 →
    ‖Gamma ((v : ℂ) * (1 - (starRingEnd ℂ) s) + μ)‖ ≤ C * (1 + |s.im|) ^ N *
      ‖Gamma ((v : ℂ) * s + μ)‖ := by
  let y := v * a + μ.re
  obtain ⟨C, N, hC, h⟩ := gamma_ratio (v * (1 - a) + μ.re) y
    (add_pos_of_pos_of_nonneg (mul_pos hv (by linarith)) hμ)
  let K := 1 + |y| + |μ.im| + v + N
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨C * K ^ N, N, by positivity, ?_⟩
  intro s hs him
  let w := (v : ℂ) * s + μ
  have hw : w.re = y := by simp [w, y, hs]
  have hi : w.im = v * s.im + μ.im := by simp [w]
  have hfac := h ((v : ℂ) * (1 - (starRingEnd ℂ) s) + μ) w (by simp [hs]) hw
    (by simp [hi]) (hi ▸ him)
  have hb : 1 + ‖w‖ + N ≤ K * (1 + |s.im|) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [hw, hi] at h1
    have h2 := abs_add_le (v * s.im) μ.im
    rw [abs_mul, abs_of_pos hv] at h2
    have hk : v ≤ K := by
      dsimp [K]
      linarith [abs_nonneg y, abs_nonneg μ.im, Nat.cast_nonneg (α := ℝ) N]
    dsimp [K] at *
    nlinarith [mul_le_mul_of_nonneg_right hk (abs_nonneg s.im)]
  refine hfac.trans ?_
  rw [mul_assoc C (K ^ N), ← mul_pow]
  gcongr

private lemma right_bound (F : SelbergClassFunction) {x : ℝ} (hx : 1 < x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, x ≤ s.re → ‖F.toFun s‖ ≤ B := by
  have hx' := (F.lseries (x : ℂ) hx).1
  refine ⟨∑' n, ‖LSeries.term F.coeff x n‖, tsum_nonneg (fun _ ↦ norm_nonneg _), ?_⟩
  intro s hs
  obtain ⟨hsum, heq⟩ := F.lseries s (hx.trans_le hs)
  rw [← heq]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans <| hsum.norm.tsum_le_tsum
    (LSeries.norm_term_le_of_re_le_re F.coeff (s := (x : ℂ)) hs) hx'.norm

private lemma left_bound (F : SelbergClassFunction) {a : ℝ} (ha : a < 0) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, s.re = a →
      (∀ j, F.lam j * s.im + (F.mu j).im ≠ 0) → ‖F.toFun s‖ ≤ C * (1 + |s.im|) ^ N := by
  choose C N hC h using fun j ↦ gamma_factor_bound (F.lam j) (F.mu j) a (F.lam_pos j)
    (F.mu_re_nonneg j) ha
  obtain ⟨B, hB, hright⟩ := right_bound F (x := 1 - a) (by linarith)
  let Q := F.Q ^ (1 - a) / F.Q ^ a
  have hQ : 0 ≤ Q := div_nonneg (Real.rpow_nonneg F.Q_pos.le _) (Real.rpow_nonneg F.Q_pos.le _)
  refine ⟨B * Q * ∏ j, C j, ∑ j, N j,
    mul_nonneg (mul_nonneg hB hQ) (Finset.prod_nonneg (fun j _ ↦ hC j)), ?_⟩
  intro s hs hreg
  let w (j : Fin F.r) := (F.lam j : ℂ) * s + F.mu j
  let u (j : Fin F.r) := (F.lam j : ℂ) * (1 - (starRingEnd ℂ) s) + F.mu j
  have hw (j) : (w j).im ≠ 0 := by simpa [w] using hreg j
  have hu (j) : (u j).im ≠ 0 := by simpa [u] using hreg j
  have hn (z : ℂ) (hz : z.im ≠ 0) (n : ℕ) : z ≠ -↑n :=
    fun he ↦ hz (by simpa using congrArg Complex.im he)
  have he := congrArg norm (F.functionalEquation s (fun h ↦ by simp [h] at hs; linarith)
    (fun h ↦ by simp [h] at hs; linarith) (fun j n ↦ ⟨hn _ (hw j) n, hn _ (hu j) n⟩))
  simp only [norm_mul, norm_prod, Complex.norm_conj, F.norm_omega, one_mul,
    norm_cpow_eq_rpow_re_of_pos F.Q_pos, sub_re, one_re, conj_re, hs] at he
  have hp : (∏ j, ‖Gamma (u j)‖) ≤
      ((∏ j, C j) * (1 + |s.im|) ^ (∑ j, N j)) * ∏ j, ‖Gamma (w j)‖ := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    gcongr with j
    exact h j s hs (hreg j)
  have hP : 0 < ∏ j, ‖Gamma (w j)‖ := Finset.prod_pos fun j _ ↦
    norm_pos_iff.mpr (Gamma_ne_zero (hn _ (hw j)))
  have hQp := Real.rpow_pos_of_pos F.Q_pos a
  apply le_of_mul_le_mul_right (a := F.Q ^ a * ∏ j, ‖Gamma (w j)‖) _ (mul_pos hQp hP)
  rw [← mul_assoc, he]
  calc
    _ ≤ B * F.Q ^ (1 - a) * (((∏ j, C j) * (1 + |s.im|) ^ (∑ j, N j)) * ∏ j, ‖Gamma (w j)‖) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (hright _ (by simp [hs])) (Real.rpow_nonneg F.Q_pos.le _)) hp
        (Finset.prod_nonneg (fun j _ ↦ norm_nonneg _))
        (mul_nonneg hB (Real.rpow_nonneg F.Q_pos.le _))
    _ = _ := by dsimp [Q]; field_simp

private lemma finite_order_strip {g : ℂ → ℂ} (hg : Continuous g) {A ρ : ℝ}
    (hbound : ∀ z, ‖g z‖ ≤ A * Real.exp (‖z‖ ^ ρ)) {a b : ℝ} (hab : a < b) :
    ∃ c : ℝ, c < Real.pi / (b - a) ∧ ∃ B : ℝ, ∀ z : ℂ, a < z.re → z.re < b →
      ‖g z‖ ≤ Real.exp (B * Real.exp (c * |z.im|)) := by
  let c := Real.pi / (b - a) / 2
  have hc : 0 < c := by dsimp [c]; positivity [sub_pos.mpr hab]
  have hc' : c < Real.pi / (b - a) := by dsimp [c] at *; linarith
  let K := 1 + |a| + |b|
  let n := ⌈ρ⌉₊
  let D := (n.factorial : ℝ) / c ^ n * Real.exp (c * K)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  let B := max 0 M + |A| + D
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨c, hc', B, fun z hza hzb ↦ ?_⟩
  have ht : 1 ≤ Real.exp (c * |z.im|) := Real.one_le_exp (by positivity)
  by_cases hz : ‖z‖ < 1
  · have h := hM z (by simpa using hz.le)
    have hB : max 0 M ≤ B := by dsimp [B]; linarith [abs_nonneg A]
    have hm := mul_le_mul_of_nonneg_left ht (le_max_left 0 M)
    linarith [Real.add_one_le_exp (B * Real.exp (c * |z.im|)), le_max_right 0 M,
      mul_le_mul_of_nonneg_right hB (Real.exp_pos (c * |z.im|)).le]
  · have hnorm : ‖z‖ ≤ K + |z.im| := by
      refine (norm_le_abs_re_add_abs_im z).trans ?_
      have hre : |z.re| ≤ |a| + |b| := abs_le.mpr ⟨by linarith [neg_le_abs a, abs_nonneg b],
        by linarith [le_abs_self b, abs_nonneg a]⟩
      dsimp [K]; linarith
    have hpow : ‖z‖ ^ ρ ≤ (K + |z.im|) ^ n := calc
      _ ≤ ‖z‖ ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_gt hz) (Nat.le_ceil _)
      _ ≤ _ := by rw [Real.rpow_natCast]; gcongr
    have he := Real.pow_div_factorial_le_exp (c * (K + |z.im|)) (by dsimp [K]; positivity) n
    have he' : (K + |z.im|) ^ n ≤ D * Real.exp (c * |z.im|) := by
      rw [div_le_iff₀ (by positivity), mul_pow, mul_add, Real.exp_add] at he
      dsimp only [D]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [he]
    refine (hbound z).trans ?_
    calc A * Real.exp (‖z‖ ^ ρ) ≤ Real.exp |A| * Real.exp (‖z‖ ^ ρ) := by
           gcongr; linarith [Real.add_one_le_exp |A|, le_abs_self A]
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hA := mul_le_mul_of_nonneg_left ht (abs_nonneg A)
        dsimp [B]
        nlinarith [hpow.trans he', mul_nonneg (le_max_left 0 M) (Real.exp_pos (c * |z.im|)).le]

private lemma pole_factor_bound (x : ℝ) (s : ℂ) (hs : s.re = x) :
    ‖s - 1‖ ≤ (|x - 1| + 1) * (1 + |s.im|) := by
  have h := Complex.norm_le_abs_re_add_abs_im (s - 1)
  simp [hs] at h
  nlinarith [mul_nonneg (abs_nonneg (x - 1)) (abs_nonneg s.im)]

private lemma strip_bound (F : SelbergClassFunction) {a b : ℝ} (ha : a < 0) (hb : 1 < b) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖F.toFun s‖ ≤ C * (1 + |s.im|) ^ N := by
  obtain ⟨m, g, hg, ⟨ρ, A, hA⟩, hrep⟩ := F.analyticContinuation
  obtain ⟨L, N, hL, hleft⟩ := left_bound F ha
  obtain ⟨B, hB, hright⟩ := right_bound F hb
  let D := max ((|a - 1| + 1) ^ m * L) ((|b - 1| + 1) ^ m * B)
  have hD : 0 ≤ D := (mul_nonneg (by positivity) hL).trans (le_max_left ..)
  have hfac {x : ℝ} {s : ℂ} (hs : s.re = x) (hne : s ≠ 1) {V : ℝ} (hV : 0 ≤ V)
      (h : ‖F.toFun s‖ ≤ V * (1 + |s.im|) ^ N) :
      ‖g s‖ ≤ ((|x - 1| + 1) ^ m * V) * (1 + |s.im|) ^ (m + N) := by
    rw [hrep s hne, norm_mul, norm_pow]
    calc _ ≤ ((|x - 1| + 1) * (1 + |s.im|)) ^ m * (V * (1 + |s.im|) ^ N) := by
               gcongr; exact pole_factor_bound x s hs
         _ = _ := by rw [mul_pow, pow_add]; ring
  -- Extend the left edge estimate across the finitely many excluded Gamma-factor heights.
  have hl (s : ℂ) (hs : s.re = a) : ‖g s‖ ≤ D * (1 + |s.im|) ^ (m + N) := by
    let S := Set.range (fun j ↦ -(F.mu j).im / F.lam j)
    let p (t : ℝ) := (⟨a, t⟩ : ℂ)
    have hclosed : IsClosed {t : ℝ | ‖g (p t)‖ ≤ D * (1 + |t|) ^ (m + N)} := by
      apply isClosed_le _ (by fun_prop)
      have hp : Continuous p := by
        have heq : p = fun t : ℝ ↦ (a : ℂ) + t * I := by
          funext t
          exact (Complex.re_add_im (p t)).symm
        rw [heq]; fun_prop
      exact (hg.continuous.comp hp).norm
    have hsub : Sᶜ ⊆ {t : ℝ | ‖g (p t)‖ ≤ D * (1 + |t|) ^ (m + N)} := by
      intro t ht
      have hr (j) : F.lam j * (p t).im + (F.mu j).im ≠ 0 := by
        intro he
        apply ht
        refine ⟨j, (div_eq_iff (F.lam_pos j).ne').mpr ?_⟩
        change F.lam j * t + (F.mu j).im = 0 at he
        linarith only [he, mul_comm (F.lam j) t]
      have hne : p t ≠ 1 := fun h ↦ by
        have h' : a = 1 := congrArg Complex.re h
        linarith
      exact (hfac (s := p t) rfl hne hL (hleft _ rfl hr)).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    have hd : Dense Sᶜ := Set.Countable.dense_compl ℝ (Set.finite_range _).countable
    have hall := closure_minimal hsub hclosed (hd s.im)
    change ‖g ⟨a, s.im⟩‖ ≤ _ at hall
    simpa [← hs] using hall
  have hr (s : ℂ) (hs : s.re = b) : ‖g s‖ ≤ D * (1 + |s.im|) ^ (m + N) := by
    have hne : s ≠ 1 := fun h ↦ by simp [h] at hs; linarith
    have h := (hright s hs.ge).trans (le_mul_of_one_le_right hB
      (one_le_pow₀ (by linarith [abs_nonneg s.im]) : 1 ≤ (1 + |s.im|) ^ N))
    exact (hfac hs hne hB h).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  have hab : a < b := by linarith
  obtain ⟨K, hK, h⟩ := PhragmenLindelof.exists_norm_le_mul_one_add_abs_im_rpow_of_vertical_strip
    a b (m + N : ℕ) hab (by positivity)
  have hdc : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo a b) :=
    ⟨hg.differentiableOn, hg.continuous.continuousOn⟩
  have hh := h g D hD hdc (finite_order_strip hg.continuous hA hab)
  simp only [Real.rpow_natCast] at hh
  refine ⟨K * D, m + N, mul_nonneg hK.le hD, fun s hs₁ hs₂ ht ↦ ?_⟩
  have hne : s ≠ 1 := fun h ↦ by norm_num [h] at ht
  have hn : 1 ≤ ‖s - 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (s - 1))
  have hle := hh hl hr s hs₁ hs₂
  rw [hrep s hne, norm_mul, norm_pow] at hle
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hn)).trans hle

private lemma term_norm_right (b : ℕ → ℂ) (n N : ℕ) (s : ℂ) (hs : s.re = 2 + N) :
    ‖LSeries.term b s n‖ = ‖LSeries.term b 2 n‖ / (n : ℝ) ^ N := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, ite_eq_right hn, ite_eq_right hn, hs,
    Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), Real.rpow_natCast]
  simp [div_div]

private lemma tail_le (b : ℕ → ℂ) (hb : LSeriesSummable b 2) {l N : ℕ}
    (hmin : ∀ n, 0 < n → n < l → b n = 0) (s : ℂ) (hs : s.re = 2 + N)
    (hsum : LSeriesSummable b s) :
    ‖∑' n, (if n = l then 0 else LSeries.term b s n)‖ ≤
      (∑' n, ‖LSeries.term b 2 n‖) / (l + 1 : ℝ) ^ N := by
  classical
  have h₁ := (hsum.update l 0).norm
  simp only [Function.update_apply] at h₁
  refine (norm_tsum_le_tsum_norm h₁).trans ?_
  rw [← tsum_div_const]
  refine h₁.tsum_le_tsum (fun n ↦ ?_) (hb.norm.div_const _)
  split_ifs with h
  · simp only [norm_zero]; positivity
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    rcases lt_or_ge n l with hn' | hn'
    · simp [LSeries.term_of_ne_zero hn, hmin n (Nat.pos_of_ne_zero hn) hn']
    · rw [term_norm_right b n N s hs]
      gcongr
      exact_mod_cast (by omega : l + 1 ≤ n)

-- On a fixed far-right line the leading Dirichlet term outweighs the entire tail, at every height.
private lemma center_of_coeff (b : ℕ → ℂ) (hb : LSeriesSummable b 2)
    (h : ∃ l, 0 < l ∧ b l ≠ 0) (E : ℝ) :
    ∃ σ c : ℝ, E < σ ∧ 2 ≤ σ ∧ 0 < c ∧ ∀ s : ℂ, s.re = σ → c ≤ ‖LSeries b s‖ := by
  classical
  let l := Nat.find h
  obtain ⟨hl, hbl⟩ : 0 < l ∧ b l ≠ 0 := Nat.find_spec h
  have hmin (n : ℕ) (hn : 0 < n) (hnl : n < l) : b n = 0 :=
    not_ne_iff.mp fun hn' ↦ Nat.find_min h hnl ⟨hn, hn'⟩
  let A := ‖LSeries.term b 2 l‖
  have hA : 0 < A := by
    dsimp [A]; rw [LSeries.norm_term_eq, ite_eq_right hl.ne']; positivity [norm_pos_iff.mpr hbl]
  let B := ∑' n, ‖LSeries.term b 2 n‖
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hq : (l : ℝ) / (l + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul B
  have hev : ∀ᶠ N : ℕ in atTop, B * ((l : ℝ) / (l + 1)) ^ N < A / 2 :=
    hlim.eventually (gt_mem_nhds (by simpa using half_pos hA))
  obtain ⟨N, hN, hE⟩ :=
    (hev.and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop E))).exists
  have hmain : 0 < A / (l : ℝ) ^ N := by positivity
  refine ⟨2 + N, (A / (l : ℝ) ^ N) / 2, by linarith,
    by linarith [Nat.cast_nonneg (α := ℝ) N], half_pos hmain, ?_⟩
  intro s hs
  have hsum := hb.of_re_le_re (s' := s) (by simp [hs])
  have htail := tail_le b hb hmin s hs hsum
  have hrem : B / ((l : ℝ) + 1) ^ N < A / (l : ℝ) ^ N / 2 := by
    rw [div_pow] at hN
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (lt_div_iff₀ (by positivity)).mpr
    field_simp at hN ⊢
    linarith
  have hsplit := hsum.tsum_eq_add_tsum_ite l
  change LSeries b s = _ at hsplit
  have htri := norm_sub_le (LSeries b s) (∑' n, if n = l then 0 else LSeries.term b s n)
  conv_lhs at htri => rw [hsplit, add_sub_cancel_right, term_norm_right b l N s hs]
  change A / (l : ℝ) ^ N ≤ _ at htri
  linarith only [htri, htail.trans_lt hrem]

private lemma center_bound (F : SelbergClassFunction) (k : ℕ) (hk : 1 ≤ k) (a : ℂ)
    (hF : a ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0) (E : ℝ) :
    ∃ σ c : ℝ, E < σ ∧ 2 ≤ σ ∧ 0 < c ∧ ∀ s : ℂ, s.re = σ →
      c ≤ ‖iteratedDeriv k F.toFun s - a‖ := by
  -- Subtract the target at the coefficient of 1; this treats zero and nonzero targets uniformly.
  let b := ((-1 : ℂ) ^ k) • (LSeries.logMul^[k] F.coeff) - a • LSeries.delta
  have hconv := (F.lseries (3 / 2) (by norm_num)).1.abscissaOfAbsConv_le
  have hrepr (s : ℂ) (hs : 2 ≤ s.re) : LSeriesSummable b s ∧
      LSeries b s = iteratedDeriv k F.toFun s - a := by
    have habs : LSeries.abscissaOfAbsConv F.coeff < s.re := hconv.trans_lt (by
      apply EReal.coe_lt_coe_iff.mpr; norm_num; linarith)
    have h₁ := LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul^[k] F.coeff)
      (s := s) (by rwa [LSeries.abscissaOfAbsConv_logPowMul])
    have hd : LSeriesSummable LSeries.delta s := by
      change Summable (fun n ↦ LSeries.term LSeries.delta s n)
      simp_rw [LSeries.term_delta]
      exact (hasSum_ite_eq 1 (1 : ℂ)).summable
    have he : Set.EqOn F.toFun (LSeries F.coeff) {z : ℂ | 1 < z.re} :=
      fun z hz ↦ (F.lseries z hz).2.symm
    have hD := he.iteratedDeriv_of_isOpen (isOpen_lt continuous_const Complex.continuous_re) k
    refine ⟨(h₁.smul _).sub (hd.smul a), ?_⟩
    dsimp only [b]
    rw [show iteratedDeriv k F.toFun s = _ from hD (by change 1 < s.re; linarith),
      LSeries_iteratedDeriv k habs, LSeries_sub (h₁.smul _) (hd.smul a)]
    simp [LSeries_delta]
  obtain ⟨X, -, hX⟩ := F.exists_no_aPoint_right k hk a hF
  have hn : ∃ n, 0 < n ∧ b n ≠ 0 := by
    by_contra! h
    let s : ℂ := (↑(max X 2) : ℂ)
    have hzero := LSeries_congr (g := 0) (fun {n} hn ↦ h n (Nat.pos_of_ne_zero hn)) s
    rw [LSeries_zero, Pi.zero_apply, (hrepr s (le_max_right ..)).2] at hzero
    exact hX s (le_max_left ..) (sub_eq_zero.mp hzero)
  obtain ⟨σ, c, hE, hσ, hc, h⟩ := center_of_coeff b (hrepr 2 (by norm_num)).1 hn E
  exact ⟨σ, c, hE, hσ, hc, fun s hs ↦ (hrepr s (hs ▸ hσ)).2 ▸ h s hs⟩

private lemma divisor_order {f : ℂ → ℂ} {s : Set ℂ} {z : ℂ} (hf : AnalyticOnNhd ℂ f s)
    (hz : z ∈ s) : divisor f s z = (analyticOrderNatAt f z : ℤ) := by
  rw [hf.divisor_apply hz, analyticOrderNatAt]
  cases h : analyticOrderAt f z using ENat.recTopCoe <;> simp

private lemma localized_count {f : ℂ → ℂ} {c : ℂ} {r : ℝ} {S U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hSU : S ⊆ U) (hwin : U \ S ⊆ closedBall c r) :
    let m := analyticOrderNatAt f
    |((∑ᶠ z ∈ U, m z : ℕ) : ℝ) - ((∑ᶠ z ∈ S, m z : ℕ) : ℝ)| ≤
      ((∑ᶠ z, divisor f (closedBall c r) z : ℤ) : ℝ) := by
  classical
  let m := analyticOrderNatAt f
  let D := divisor f (closedBall c r)
  have hD := D.finiteSupport (isCompact_closedBall c r)
  have hw : (U \ S ∩ Function.support m).Finite := by
    apply hD.subset
    rintro z ⟨hz, hm⟩
    change D z ≠ 0
    rw [show D z = (m z : ℤ) from divisor_order hf (hwin hz)]
    exact_mod_cast hm
  dsimp only
  change |((∑ᶠ z ∈ U, m z : ℕ) : ℝ) - ((∑ᶠ z ∈ S, m z : ℕ) : ℝ)| ≤ _
  by_cases hS : (S ∩ Function.support m).Finite
  · have hunion : S ∪ (U \ S) = U := Set.union_sdiff_cancel hSU
    rw [← hunion, finsum_mem_union' disjoint_sdiff_right hS hw, Nat.cast_add, add_sub_cancel_left,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hsupp : Function.support (fun z ↦ D z) ⊆ (hD.toFinset : Set ℂ) :=
      fun z hz ↦ hD.mem_toFinset.mpr hz
    rw [finsum_mem_eq_sum _ hw, finsum_eq_sum_of_support_subset _ hsupp]
    push_cast
    have hsub : hw.toFinset ⊆ hD.toFinset := by
      intro z hz
      have hz' := hw.mem_toFinset.mp hz
      apply hD.mem_toFinset.mpr
      change D z ≠ 0
      rw [show D z = (m z : ℤ) from divisor_order hf (hwin hz'.1)]
      exact_mod_cast hz'.2
    calc
      _ = ∑ z ∈ hw.toFinset, (D z : ℝ) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [show D z = (m z : ℤ) from divisor_order hf (hwin (hw.mem_toFinset.mp hz).1)]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ ↦ by
        exact_mod_cast hf.divisor_nonneg z
  · have hU : (U ∩ Function.support m).Infinite :=
      fun h ↦ hS (h.subset (inter_subset_inter_left _ hSU))
    rw [finsum_mem_eq_zero_of_infinite hU, finsum_mem_eq_zero_of_infinite hS]
    simpa using (show 0 ≤ ((∑ᶠ z, D z : ℤ) : ℝ) by
      exact_mod_cast finsum_nonneg (fun z ↦ hf.divisor_nonneg z))

private lemma coords_le {z c : ℂ} {r : ℝ} (h : dist z c ≤ r) :
    |z.re - c.re| ≤ r ∧ |z.im - c.im| ≤ r := by
  rw [dist_eq_norm] at h
  exact ⟨(abs_re_le_norm (z - c)).trans h, (abs_im_le_norm (z - c)).trans h⟩

private lemma analytic_deriv_off_one (F : SelbergClassFunction) (k : ℕ) :
    AnalyticOnNhd ℂ (iteratedDeriv k F.toFun) {s : ℂ | s ≠ 1} := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    apply DifferentiableOn.analyticOnNhd _ isOpen_ne
    exact fun z hz ↦ (F.differentiableAt_toFun hz).differentiableWithinAt
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.deriv

private lemma disk_bound (F : SelbergClassFunction) (k : ℕ) (a : ℂ) (σ R : ℝ) (hR : 0 ≤ R) :
    ∃ (B : ℝ) (N : ℕ), 1 ≤ B ∧ ∀ T : ℝ, R + 3 ≤ T →
      ∀ z ∈ closedBall (⟨σ, T⟩ : ℂ) R, ‖iteratedDeriv k F.toFun z - a‖ ≤ B * T ^ N := by
  let l := min (-1) (σ - R - 1)
  let u := max 2 (σ + R + 1)
  obtain ⟨C, N, hC, h⟩ := strip_bound F (a := l) (b := u)
    ((min_le_left ..).trans_lt (by norm_num))
    ((by norm_num : (1 : ℝ) < 2).trans_le (le_max_left ..))
  let K := (k.factorial : ℝ) * C * 3 ^ N + ‖a‖
  refine ⟨max 1 K, N, le_max_left .., fun T hT z hz ↦ ?_⟩
  have hT' : 1 ≤ T := by linarith
  have hall (w : ℂ) (hw : dist w z ≤ 1) : l ≤ w.re ∧ w.re ≤ u ∧ 1 ≤ w.im ∧ w.im ≤ 2 * T := by
    have hdist := (dist_triangle w z (⟨σ,T⟩ : ℂ)).trans (add_le_add hw (mem_closedBall.mp hz))
    obtain ⟨h₁,h₂⟩ := coords_le hdist
    change |w.re - σ| ≤ _ at h₁
    change |w.im - T| ≤ _ at h₂
    rw [abs_le] at h₁ h₂
    exact ⟨(min_le_right ..).trans (by linarith), (by linarith : w.re ≤ σ + R + 1).trans
      (le_max_right ..), by linarith, by linarith⟩
  have hdc : DiffContOnCl ℂ F.toFun (ball z 1) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    apply DifferentiableAt.differentiableWithinAt (F.differentiableAt_toFun _)
    intro hw₁
    have hge := (hall w (closure_ball_subset_closedBall hw)).2.2.1
    norm_num [hw₁] at hge
  have hsup (w : ℂ) (hw : w ∈ sphere z 1) : ‖F.toFun w‖ ≤ C * (3 * T) ^ N := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hall w (mem_sphere.mp hw).le
    have hpos : 0 ≤ w.im := by linarith
    have hw' := h w h₁ h₂ (by rwa [abs_of_nonneg hpos])
    rw [abs_of_nonneg hpos] at hw'
    refine hw'.trans ?_
    gcongr; linarith
  have hder := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k zero_lt_one hdc hsup
  simp only [one_pow, div_one, mul_pow] at hder
  have hpow : 1 ≤ T ^ N := one_le_pow₀ hT'
  calc
    _ ≤ ‖iteratedDeriv k F.toFun z‖ + ‖a‖ := norm_sub_le ..
    _ ≤ K * T ^ N := by dsimp [K]; nlinarith [mul_le_mul_of_nonneg_left hpow (norm_nonneg a)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private lemma rectangle_subset {E₂ E₁ σ T : ℝ} (hσ : E₁ < σ) {z : ℂ}
    (h₁ : E₂ < z.re) (h₂ : z.re < E₁) (h₃ : T ≤ z.im) (h₄ : z.im < T + 1) :
    z ∈ closedBall (⟨σ,T⟩ : ℂ) (|σ - E₂| + 2) := by
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  change |z.re - σ| + |z.im - T| ≤ _
  rw [abs_of_nonpos (by linarith : z.re - σ ≤ 0), abs_of_nonneg (sub_nonneg.mpr h₃)]
  linarith [le_abs_self (σ - E₂)]

end SelbergClassFunction

open SelbergClassFunction

/-- **Lemma 4 (a-points of derivatives in windows of unit height).** Let $F$ be a function in the
Selberg class with Dirichlet coefficients $a(n)$, let $k \ge 1$, and let $a \in \mathbb{C}$ be such
that $a \ne 0$ or $a(n) \ne 0$ for some $n \ge 2$. Let $E_2, E_1$ be real numbers and let
$N_k(a; T, F)$ be the number of a-points of the $k$-th derivative $F^{(k)}$, counted with
multiplicity, in $E_2 < \operatorname{Re} s < E_1$, $0 < \operatorname{Im} s < T$. Then
$N_k(a; T + 1, F) - N_k(a; T, F) = O(\log T)$ as $T \to \infty$.

The paper takes $E_1$ and $E_2$ from Lemmas 1 and 3; the bound is stated here for every strip.

Source: M. P. Chaudhary, Salem Guiben, Kamel Mazhouda and Mohammed Mekkaoui, *On the a-Points
of the kth Derivative of an L-Function in the Selberg Class*, INTEGERS 24 (2024), Article A11,
Lemma 4 (`integers-2024-A11-lem-4`). -/
public theorem SelbergClassFunction.aPointCount_unit_window (F : SelbergClassFunction)
    (k : ℕ) (hk : 1 ≤ k) (a : ℂ) (hF : a ≠ 0 ∨ ∃ n, 2 ≤ n ∧ F.coeff n ≠ 0) (E₂ E₁ : ℝ) :
    (fun T : ℝ ↦ (F.aPointCount k a E₂ E₁ (T + 1) : ℝ) - F.aPointCount k a E₂ E₁ T)
      =O[atTop] Real.log := by
  obtain ⟨σ, c, hσ, -, hc, hcenter⟩ := center_bound F k hk a hF E₁
  let r := |σ - E₂| + 2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨B, N, hB, hbound⟩ := disk_bound F k a σ (2 * r) (by positivity)
  let f := fun z ↦ iteratedDeriv k F.toFun z - a
  let S (T : ℝ) := {z : ℂ | E₂ < z.re ∧ z.re < E₁ ∧ 0 < z.im ∧ z.im < T ∧
    iteratedDeriv k F.toFun z = a}
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Asymptotics.IsBigO.of_bound ((|Real.log B - Real.log c| + N) / Real.log 2) ?_
  filter_upwards [eventually_ge_atTop (2 * r + 3), eventually_ge_atTop (Real.exp 1)] with T hT heT
  have hT' : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hlogT : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr heT
  let p : ℂ := ⟨σ, T⟩
  have han : AnalyticOnNhd ℂ f (closedBall p |2 * r|) := by
    intro z hz
    have hh := (coords_le (mem_closedBall.mp hz)).2
    rw [abs_of_pos (by positivity : 0 < 2 * r)] at hh
    change |z.im - T| ≤ _ at hh
    have hne : z ≠ 1 := fun h ↦ by simp [h, abs_of_nonneg hTpos.le] at hh; linarith
    exact (analytic_deriv_off_one F k z hne).sub analyticAt_const
  have hfc : c ≤ ‖f p‖ := hcenter p rfl
  have hnon : f p ≠ 0 := norm_pos_iff.mp (hc.trans_le hfc)
  have hBR : 1 ≤ B * T ^ N := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hT')
  have hj := AnalyticOnNhd.sum_divisor_le (r := r) (R := 2 * r)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos (by positivity : 0 < 2 * r)]; linarith)
    hBR han hnon (fun z hz ↦ hbound T hT z (sphere_subset_closedBall
      (by simpa [abs_of_pos (by positivity : 0 < 2 * r)] using hz)))
  rw [abs_of_pos hr, mul_div_cancel_right₀ 2 hr.ne'] at hj
  rw [abs_of_pos (by positivity : 0 < 2 * r)] at han
  have hmono : S T ⊆ S (T + 1) := fun z ⟨h₁,h₂,h₃,h₄,h₅⟩ ↦ ⟨h₁,h₂,h₃,by linarith,h₅⟩
  -- Strict upper height in the cumulative count puts the lower edge in this difference.
  have hdiff : S (T + 1) \ S T ⊆ closedBall p r := by
    rintro z ⟨⟨h₁,h₂,h₃,h₄,h₅⟩, h⟩
    exact rectangle_subset hσ h₁ h₂ (le_of_not_gt (fun hz ↦ h ⟨h₁,h₂,h₃,hz,h₅⟩)) h₄
  have hcount := localized_count (han.mono (closedBall_subset_closedBall (by linarith : r ≤ 2 * r)))
    hmono hdiff
  simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log T)]
  refine hcount.trans (hj.trans ?_)
  rw [Real.log_div (by linarith : B * T ^ N ≠ 0) (norm_ne_zero_iff.mpr hnon),
    Real.log_mul (by linarith) (pow_ne_zero _ hTpos.ne'), Real.log_pow,
    div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog]
  have hlogc := Real.log_le_log hc hfc
  have hconst := mul_le_mul_of_nonneg_left hlogT (abs_nonneg (Real.log B - Real.log c))
  linarith [le_abs_self (Real.log B - Real.log c)]

end

end MetaMathlibExt
