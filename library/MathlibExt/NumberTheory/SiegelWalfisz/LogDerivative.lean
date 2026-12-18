/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Derivatives of logarithmic derivatives and oscillatory integrals

Three analytic tools used to bound smoothed sums of arithmetic functions through integrals over
a vertical line:

* `exists_norm_iteratedDeriv_logDeriv_le`: the $k$-th derivative of $f'/f$ at a point is at most
  a constant times $(M/|f(s)|)^{k+1}$ when $|f^{(j)}(s)| \le M$ for $j \le k + 1$; the proof
  differentiates $f \cdot (f'/f) = f'$ with Leibniz's rule and inducts on $k$.
* `iteratedDeriv_comp_vertical_line`: derivatives of $u \mapsto f(\sigma + iu)$ are $i^k f^{(k)}$.
* `norm_integral_exp_mul_I_le`: $k$ integrations by parts in $\int e^{iLt} H(t)\,dt$ gain $L^{-k}$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex MeasureTheory Filter Topology

private lemma step (k : ℕ) (D : ℝ) (hD : 0 ≤ D) (f : ℂ → ℂ) (U : Set ℂ) (s : ℂ) (M : ℝ)
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hs : s ∈ U) (hfs : f s ≠ 0)
    (hM : ∀ j ≤ k + 1, ‖iteratedDeriv j f s‖ ≤ M)
    (IH : ∀ m < k, ‖iteratedDeriv m (fun z => deriv f z / f z) s‖ ≤ D * (M / ‖f s‖) ^ (m + 1)) :
    ‖iteratedDeriv k (fun z => deriv f z / f z) s‖ ≤ (1 + 2 ^ k * D) * (M / ‖f s‖) ^ (k + 1) := by
  set g : ℂ → ℂ := fun z => deriv f z / f z
  have hfa : AnalyticAt ℂ f s := hf.analyticOnNhd hU s hs
  have hga : AnalyticAt ℂ g s := hfa.deriv.div hfa hfs
  have hpos : 0 < ‖f s‖ := norm_pos_iff.mpr hfs
  have hM0 : ‖f s‖ ≤ M := by simpa using hM 0 (Nat.zero_le _)
  set R := M / ‖f s‖ with hR
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hpos]; simpa using hM0
  have hR0 : 0 ≤ R := by linarith
  -- f * g = f' near s
  have heq : (fun z => f z * g z) =ᶠ[𝓝 s] deriv f := by
    filter_upwards [hfa.continuousAt.eventually_ne hfs] with z hz
    simp [g, mul_div_cancel₀ _ hz]
  have hL : iteratedDeriv k (fun z => f z * g z) s = iteratedDeriv (k + 1) f s := by
    rw [heq.iteratedDeriv_eq, iteratedDeriv_succ']
  rw [iteratedDeriv_fun_mul (hfa.contDiffAt) (hga.contDiffAt), Finset.sum_range_succ'] at hL
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero,
    Nat.sub_zero] at hL
  -- f s * g^(k) s = f^(k+1) s - Σ
  have key : f s * iteratedDeriv k g s = iteratedDeriv (k + 1) f s -
      ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) f s *
        iteratedDeriv (k - (i + 1)) g s := by
    rw [← hL]; ring
  have hsum : ‖∑ i ∈ Finset.range k, (k.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) f s *
        iteratedDeriv (k - (i + 1)) g s‖ ≤ 2 ^ k * (M * (D * R ^ k)) := by
    calc _ ≤ ∑ i ∈ Finset.range k, ‖(k.choose (i + 1) : ℂ) * iteratedDeriv (i + 1) f s *
          iteratedDeriv (k - (i + 1)) g s‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ) * (M * (D * R ^ k)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
          have hM' : 0 ≤ M := (norm_nonneg _).trans hM0
          refine mul_le_mul_of_nonneg_left (mul_le_mul (hM (i + 1) (by omega)) ?_
            (norm_nonneg _) hM') (Nat.cast_nonneg _)
          calc ‖iteratedDeriv (k - (i + 1)) g s‖ ≤ D * R ^ (k - (i + 1) + 1) :=
                IH _ (by omega)
            _ ≤ D * R ^ k := by
                apply mul_le_mul_of_nonneg_left _ hD
                exact pow_le_pow_right₀ hR1 (by omega)
      _ = (∑ i ∈ Finset.range k, (k.choose (i + 1) : ℝ)) * (M * (D * R ^ k)) := by
          rw [Finset.sum_mul]
      _ ≤ 2 ^ k * (M * (D * R ^ k)) := by
          gcongr
          · have : 0 ≤ M := (norm_nonneg _).trans hM0
            positivity
          · have h2 := Nat.sum_range_choose k
            have : ∑ i ∈ Finset.range k, k.choose (i + 1) ≤ 2 ^ k := by
              rw [← h2, Finset.sum_range_succ']; omega
            exact_mod_cast this
  have hnorm : ‖f s‖ * ‖iteratedDeriv k g s‖ ≤ M + 2 ^ k * (M * (D * R ^ k)) := by
    rw [← norm_mul, key]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ le_rfl) hsum)
  have hMR : M = R * ‖f s‖ := by rw [hR]; field_simp
  rw [hMR] at hnorm
  have h2 : ‖iteratedDeriv k g s‖ ≤ R + 2 ^ k * (R * (D * R ^ k)) := by
    have := hnorm
    rw [show R * ‖f s‖ + 2 ^ k * (R * ‖f s‖ * (D * R ^ k)) =
      ‖f s‖ * (R + 2 ^ k * (R * (D * R ^ k))) by ring] at this
    exact le_of_mul_le_mul_left this hpos
  calc ‖iteratedDeriv k g s‖ ≤ R + 2 ^ k * (R * (D * R ^ k)) := h2
    _ ≤ R ^ (k + 1) + 2 ^ k * D * R ^ (k + 1) := by
        have : R ≤ R ^ (k + 1) := by
          calc R = R ^ 1 := (pow_one R).symm
            _ ≤ R ^ (k + 1) := pow_le_pow_right₀ hR1 (by omega)
        have e : (2:ℝ) ^ k * (R * (D * R ^ k)) = 2 ^ k * D * R ^ (k + 1) := by ring
        rw [e]; linarith
    _ = (1 + 2 ^ k * D) * R ^ (k + 1) := by ring


private lemma upto (k : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ m ≤ k,
    ∀ (f : ℂ → ℂ) (U : Set ℂ) (s : ℂ) (M : ℝ), IsOpen U → DifferentiableOn ℂ f U → s ∈ U →
      f s ≠ 0 → (∀ j ≤ k + 1, ‖iteratedDeriv j f s‖ ≤ M) →
        ‖iteratedDeriv m (fun z => deriv f z / f z) s‖ ≤ D * (M / ‖f s‖) ^ (m + 1) := by
  induction k with
  | zero =>
    refine ⟨1 + 2 ^ 0 * 0, by norm_num, fun m hm f U s M hU hf hs hfs hM => ?_⟩
    obtain rfl : m = 0 := by omega
    exact step 0 0 le_rfl f U s M hU hf hs hfs (fun j hj => hM j hj) (fun m hm => by omega)
  | succ k ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    refine ⟨1 + 2 ^ (k + 1) * D, by positivity, fun m hm f U s M hU hf hs hfs hM => ?_⟩
    have hR1 : 1 ≤ M / ‖f s‖ := by
      have hpos : 0 < ‖f s‖ := norm_pos_iff.mpr hfs
      rw [le_div_iff₀ hpos]; simpa using hM 0 (Nat.zero_le _)
    have hle : D ≤ 1 + 2 ^ (k + 1) * D := by
      have : D ≤ 2 ^ (k + 1) * D := le_mul_of_one_le_left hD.le (one_le_pow₀ (by norm_num))
      linarith
    rcases Nat.lt_or_ge m (k + 1) with hlt | hge
    · calc _ ≤ D * (M / ‖f s‖) ^ (m + 1) :=
            hD' m (by omega) f U s M hU hf hs hfs (fun j hj => hM j (by omega))
        _ ≤ _ := by gcongr
    · obtain rfl : m = k + 1 := by omega
      exact step (k + 1) D hD.le f U s M hU hf hs hfs hM (fun m hm' =>
        hD' m (by omega) f U s M hU hf hs hfs (fun j hj => hM j (by omega)))

/-- **Derivatives of a logarithmic derivative.** For every $k \ge 0$ there is $C > 0$ such that
if $f$ is holomorphic on an open set containing $s$, $f(s) \ne 0$ and
$|f^{(j)}(s)| \le M$ for $0 \le j \le k + 1$, then
$|(f'/f)^{(k)}(s)| \le C (M / |f(s)|)^{k+1}$.

Source: derived here. -/
theorem exists_norm_iteratedDeriv_logDeriv_le (k : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℂ → ℂ) (U : Set ℂ) (s : ℂ) (M : ℝ), IsOpen U → DifferentiableOn ℂ f U → s ∈ U →
      f s ≠ 0 → (∀ j ≤ k + 1, ‖iteratedDeriv j f s‖ ≤ M) →
        ‖iteratedDeriv k (fun z => deriv f z / f z) s‖ ≤ C * (M / ‖f s‖) ^ (k + 1) := by
  obtain ⟨D, hD, h⟩ := upto k
  exact ⟨D, hD, fun f U s M hU hf hs hfs hM => h k le_rfl f U s M hU hf hs hfs hM⟩

/-- **Derivatives along a vertical line.** If $f$ is holomorphic on an open set containing the line
$\operatorname{Re} s = \sigma$, then the $k$-th derivative of $u \mapsto f(\sigma + iu)$ at $t$ is
$i^k f^{(k)}(\sigma + it)$.

Source: derived here. -/
theorem iteratedDeriv_comp_vertical_line (k : ℕ) {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (σ t : ℝ) (ht : ∀ u : ℝ, (σ : ℂ) + u * I ∈ U) :
    iteratedDeriv k (fun u : ℝ => f (σ + u * I)) t = I ^ k * iteratedDeriv k f (σ + t * I) := by
  have hfa := hf.analyticOnNhd hU
  suffices H : iteratedDeriv k (fun u : ℝ => f (σ + u * I)) =
      fun u : ℝ => I ^ k * iteratedDeriv k f (σ + u * I) from congrFun H t
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    have hline : HasDerivAt (fun u : ℝ => (σ : ℂ) + u * I) I u := by
      simpa using ((hasDerivAt_id (u : ℝ)).ofReal_comp.mul_const I).const_add (σ : ℂ)
    have hF : HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f (σ + u * I))
        (σ + u * I) := by
      rw [iteratedDeriv_succ]
      have := ((hfa.iterated_deriv k) _ (ht u)).differentiableAt.hasDerivAt
      rwa [← iteratedDeriv_eq_iterate] at this
    have hc : HasDerivAt (fun u : ℝ => iteratedDeriv k f ((σ : ℂ) + u * I))
        (iteratedDeriv (k + 1) f (σ + u * I) * I) u :=
      HasDerivAt.comp (h₂ := iteratedDeriv k f) (h := fun u : ℝ => (σ : ℂ) + u * I) u hF hline
    rw [(hc.const_mul (I ^ k)).deriv, pow_succ]
    ring

private lemma norm_exp_mul_I (L t : ℝ) : ‖cexp (L * t * I)‖ = 1 := by
  rw [show (L : ℂ) * t * I = ((L * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- **Integration by parts in an oscillatory integral.** If $H : \mathbb{R} \to \mathbb{C}$ is
$k$ times continuously differentiable with $H, H', \dots, H^{(k)}$ integrable, then for $L > 0$
$$\Bigl|\int_{\mathbb{R}} e^{iLt} H(t)\,dt\Bigr| \le L^{-k} \int_{\mathbb{R}} |H^{(k)}(t)|\,dt.$$

Source: derived here. -/
theorem norm_integral_exp_mul_I_le (k : ℕ) {H : ℝ → ℂ} (hH : ContDiff ℝ k H)
    (hint : ∀ j ≤ k, Integrable (iteratedDeriv j H)) {L : ℝ} (hL : 0 < L) :
    ‖∫ t : ℝ, cexp (L * t * I) * H t‖ ≤ (L⁻¹) ^ k * ∫ t : ℝ, ‖iteratedDeriv k H t‖ := by
  induction k generalizing H with
  | zero =>
    simp only [pow_zero, one_mul, iteratedDeriv_zero]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext t
    rw [norm_mul, norm_exp_mul_I, one_mul]
  | succ k ih =>
    have hH2 : ContDiff ℝ ((k : WithTop ℕ∞) + 1) H := by exact_mod_cast hH
    have hH' := (contDiff_succ_iff_deriv.mp hH2)
    have hdiff : Differentiable ℝ H := hH'.1
    have hcd : ContDiff ℝ k (deriv H) := hH'.2.2
    have hint' : ∀ j ≤ k, Integrable (iteratedDeriv j (deriv H)) := fun j hj => by
      rw [← iteratedDeriv_succ']; exact hint (j + 1) (by omega)
    have hLc : (L : ℂ) * I ≠ 0 := by simp [hL.ne']
    set e : ℝ → ℂ := fun t => cexp (L * t * I)
    set u : ℝ → ℂ := fun t => e t / (L * I)
    have he : ∀ t, ‖e t‖ = 1 := fun t => norm_exp_mul_I L t
    have hu : ∀ t, HasDerivAt u (e t) t := fun t => by
      have h1 : HasDerivAt (fun t : ℝ => (L : ℂ) * t * I) (L * I) t := by
        simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp.const_mul (L : ℂ)).mul_const I
      have := (h1.cexp).div_const (L * I)
      simp only [u, e]
      convert this using 1
      rw [mul_div_cancel_right₀ _ hLc]
    have heC : Continuous e := by fun_prop
    have hint0 : Integrable H := by simpa using hint 0 (Nat.zero_le _)
    have hint1 : Integrable (deriv H) := by simpa using hint 1 (by omega)
    have hbound_e : ∀ t, ‖e t‖ ≤ 1 := fun t => (he t).le
    have hbound_u : ∀ t, ‖u t‖ ≤ L⁻¹ := fun t => by
      simp only [u, norm_div, he, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, abs_of_pos hL, one_div, le_refl]
    have huC : Continuous u := by fun_prop
    have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable (u := u) (u' := e) (v := H)
      (v' := deriv H) (fun t _ => hu t) (fun t _ => (hdiff t).hasDerivAt)
      (hint1.bdd_mul huC.aestronglyMeasurable (Filter.Eventually.of_forall hbound_u))
      (hint0.bdd_mul heC.aestronglyMeasurable (Filter.Eventually.of_forall hbound_e))
      (hint0.bdd_mul huC.aestronglyMeasurable (Filter.Eventually.of_forall hbound_u))
    have hrw : ∫ t, e t * H t = -(1 / (L * I)) * ∫ t, e t * deriv H t := by
      have : ∫ t, u t * deriv H t = (1 / (L * I)) * ∫ t, e t * deriv H t := by
        rw [← integral_const_mul]; congr 1; funext t; simp only [u]; ring
      rw [neg_mul, ← this]
      rw [hIBP]; ring
    change ‖∫ t, e t * H t‖ ≤ _
    rw [hrw, norm_mul, norm_neg, iteratedDeriv_succ']
    have hn : ‖1 / ((L : ℂ) * I)‖ = L⁻¹ := by
      simp [Complex.norm_real, abs_of_pos hL]
    rw [hn, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih hcd hint') (inv_nonneg.mpr hL.le)

end MathlibExt.NumberTheory.SiegelWalfisz
