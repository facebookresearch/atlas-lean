/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.RudinShapiro
import MathlibExt.Analysis.Calculus.DividedDifference
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.IntervalCases

/-!
# The rescaled Rudin–Shapiro cosine polynomial

For $T = 2^{t+10}$ and $\sigma = \sqrt{2^{t+1}}$ let
$H(x) = e^{ix}\alpha(x) + e^{2ix}\beta(x)$, with $\alpha(x) = \sigma^{-1} P_t(e^{ix/T})$ and
$\beta(x) = \sigma^{-1} Q_t(e^{ix/T})$. We write $H$ as a finite exponential sum (`hFun t 0`),
compute all its derivatives (`hFun t m`) and prove Lemmas 3.4, 3.5, 3.7 and 3.9 of Balister et al.

## Main results

* `norm_hFun_le`: $|H^{(m)}| \le 2^m + 2$ for $m \le 4$ (Lemma 3.7); the proof also shows that
  $H^{(m)}$ is within $1/8$ of $i^m e^{ix}\alpha + (2i)^m e^{2ix}\beta$, and that some
  $|\operatorname{Re} H^{(m)}(x)|$, $m \le 3$, is at least $1/4$ (Lemma 3.5).
* `exists_good_cell`: among seven consecutive cells of length $\eta < 2^{-11}$ one has
  $|\operatorname{Re} H| \ge \eta^3/2^7$ throughout (Lemma 3.4), from the divided-difference mean
  value theorem.
* `fRe_ge_half_near_zero`, `fRe_ge_half_near_Tpi`: $\operatorname{Re} H \ge 1/2$ near $0$ and
  near $T\pi$ for odd $t$ (Lemma 3.9).
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Finset
open Complex (I)
open MathlibExt.Analysis.Calculus.DividedDifference

/-- **Block offset.** $T = 2^{t+10}$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Section 3 (the offset $T$, defined after Lemma 3.2). -/
def rsShift (t : ℕ) : ℕ := 2 ^ (t + 10)

/-- **Normalization.** $\sigma_t = \sqrt{2^{t+1}}$, the bound on $|P_t|$ and $|Q_t|$ on the unit
circle, where $P_t$ and $Q_t$ are the Rudin–Shapiro polynomials, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: Balister et al., *Flat Littlewood polynomials exist*, Ann. of Math. 192 (2020),
Section 3 (the factor $2^{-(t+1)/2}$ in the definitions of $\alpha$ and $\beta$). -/
noncomputable def rsNorm (t : ℕ) : ℝ := √(2 ^ (t + 1))

/-- **Positivity of $T$.** $0 < T$ for $T = 2^{t+10}$. -/
theorem rsShift_pos (t : ℕ) : 0 < (rsShift t : ℝ) := by unfold rsShift; positivity

/-- **Positivity of $\sigma_t$.** $0 < \sigma_t$ for $\sigma_t = \sqrt{2^{t+1}}$. -/
theorem rsNorm_pos (t : ℕ) : 0 < rsNorm t := by unfold rsNorm; positivity

/-- **Square of $\sigma_t$.** $\sigma_t^2 = 2^{t+1}$ for $\sigma_t = \sqrt{2^{t+1}}$. -/
theorem rsNorm_sq (t : ℕ) : rsNorm t ^ 2 = 2 ^ (t + 1) := Real.sq_sqrt (by positivity)

/-- **Point of the unit circle.** $w = e^{ix/T}$. -/
private noncomputable def wPt (t : ℕ) (x : ℝ) : ℂ := Complex.exp (((x / rsShift t : ℝ) : ℂ) * I)

/-- **$w$ is on the unit circle.** $|e^{ix/T}| = 1$. -/
private theorem norm_wPt (t : ℕ) (x : ℝ) : ‖wPt t x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- **Exponential term.** For complex $c$, real $\omega$ and $x$, and a natural number $m$, the
value $c\,(i\omega)^m e^{i\omega x}$, the $m$-th derivative of $x \mapsto c\,e^{i\omega x}$.

Source: defined here. -/
noncomputable def trigTerm (c : ℂ) (ω : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  c * ((ω : ℂ) * I) ^ m * Complex.exp ((ω : ℂ) * x * I)

/-- **Derivative of an exponential term.** The derivative of $c\,(i\omega)^m e^{i\omega x}$ is
$c\,(i\omega)^{m+1} e^{i\omega x}$. -/
private theorem hasDerivAt_trigTerm (c : ℂ) (ω : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (trigTerm c ω m) (trigTerm c ω (m + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => (ω : ℂ) * y * I) ((ω : ℂ) * I) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp.const_mul (ω : ℂ)).mul_const I
  have h2 : HasDerivAt (trigTerm c ω m)
      (c * ((ω : ℂ) * I) ^ m * (Complex.exp ((ω : ℂ) * x * I) * ((ω : ℂ) * I))) x :=
    h1.cexp.const_mul (c * ((ω : ℂ) * I) ^ m)
  exact h2.congr_deriv (by simp only [trigTerm, pow_succ]; ring)

/-- **Derivatives of $H$.** For natural numbers $t$ and $m$ and real $x$,

$$H^{(m)}(x) = \sigma_t^{-1} \sum_{k < 2^t} \big(p_t(k)\,(i\omega_k)^m e^{i\omega_k x}
+ q_t(k)\,(i\omega'_k)^m e^{i\omega'_k x}\big)$$

with $\omega_k = 1 + k/T$, $\omega'_k = 2 + k/T$, $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$;
here $p_t(k)$ and $q_t(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and
$Q_t$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. For $m = 0$ this is the function $H$.

Source: a form of the function $H$ of Balister et al., *Flat Littlewood polynomials exist*,
Ann. of Math. 192 (2020), Section 3 (for $m = 0$), with its $m$-th derivatives defined here. -/
noncomputable def hFun (t m : ℕ) (x : ℝ) : ℂ :=
  ((rsNorm t : ℂ))⁻¹ * ∑ k ∈ range (2 ^ t),
    (trigTerm (rsP t k) (1 + (k : ℝ) / (rsShift t : ℝ)) m x +
      trigTerm (rsQ t k) (2 + (k : ℝ) / (rsShift t : ℝ)) m x)

/-- **Derivative of $H^{(m)}$.** The derivative of `hFun t m` is `hFun t (m + 1)`. -/
private theorem hasDerivAt_hFun (t m : ℕ) (x : ℝ) : HasDerivAt (hFun t m) (hFun t (m + 1) x) x := by
  have h : HasDerivAt (fun y => ∑ k ∈ range (2 ^ t),
      (trigTerm (rsP t k) (1 + (k : ℝ) / (rsShift t : ℝ)) m y +
        trigTerm (rsQ t k) (2 + (k : ℝ) / (rsShift t : ℝ)) m y))
      (∑ k ∈ range (2 ^ t),
        (trigTerm (rsP t k) (1 + (k : ℝ) / (rsShift t : ℝ)) (m + 1) x +
          trigTerm (rsQ t k) (2 + (k : ℝ) / (rsShift t : ℝ)) (m + 1) x)) x :=
    HasDerivAt.fun_sum fun k _ => (hasDerivAt_trigTerm _ _ _ x).add (hasDerivAt_trigTerm _ _ _ x)
  exact h.const_mul _

/-- **Real part of $H^{(m)}$.** The real part $\operatorname{Re} H^{(m)}(x)$, where

$$H^{(m)}(x) = \sigma_t^{-1} \sum_{k < 2^t} \big(p_t(k)\,(i\omega_k)^m e^{i\omega_k x}
+ q_t(k)\,(i\omega'_k)^m e^{i\omega'_k x}\big)$$

with $\omega_k = 1 + k/T$, $\omega'_k = 2 + k/T$, $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$;
here $p_t(k)$ and $q_t(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and
$Q_t$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$.

Source: defined here. -/
noncomputable def fRe (t m : ℕ) (x : ℝ) : ℝ := (hFun t m x).re

/-- **Derivative of $\operatorname{Re} H^{(m)}$.** The derivative of `fRe t m` is
`fRe t (m + 1)`. -/
private theorem hasDerivAt_fRe (t m : ℕ) (x : ℝ) : HasDerivAt (fRe t m) (fRe t (m + 1) x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_hFun t m x)
  exact h

/-- **Iterated derivatives of $\operatorname{Re} H$.** -/
private theorem iteratedDeriv_fRe (t m : ℕ) : iteratedDeriv m (fRe t 0) = fRe t m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    exact (hasDerivAt_fRe t m x).deriv

/-- **Smoothness of $\operatorname{Re} H$.** -/
private theorem contDiff_fRe (t k : ℕ) : ContDiff ℝ k (fRe t 0) := by
  exact_mod_cast contDiff_of_differentiable_iteratedDeriv (n := (k : ℕ∞)) fun m _ => by
    rw [iteratedDeriv_fRe]
    exact fun x => (hasDerivAt_fRe t m x).differentiableAt

private theorem trigTerm_expand (c : ℂ) (a : ℝ) (k : ℕ) {Tr : ℝ} (hT : Tr ≠ 0) (m : ℕ) (x : ℝ) :
    trigTerm c (a + k / Tr) m x = ∑ l ∈ range (m + 1), (m.choose l : ℂ) * ((Tr : ℂ) ^ l)⁻¹ *
      (((a : ℂ) * I) ^ (m - l) * Complex.exp ((a : ℂ) * x * I) *
        (((k : ℂ) * I) ^ l * c * Complex.exp (((x / Tr : ℝ) : ℂ) * I) ^ k)) := by
  have hT' : (Tr : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT
  have e1 : Complex.exp (((a + k / Tr : ℝ) : ℂ) * x * I) =
      Complex.exp ((a : ℂ) * x * I) * Complex.exp (((x / Tr : ℝ) : ℂ) * I) ^ k := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have e2 : (((a + k / Tr : ℝ) : ℂ) * I) ^ m = ∑ l ∈ range (m + 1),
      ((k : ℂ) / Tr * I) ^ l * ((a : ℂ) * I) ^ (m - l) * (m.choose l : ℂ) := by
    rw [← add_pow]
    push_cast
    ring
  unfold trigTerm
  rw [e1, e2, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [div_eq_mul_inv, mul_pow, inv_pow]
  ring

/-- **Expansion of $H^{(m)}$ (Leibniz rule).** $H^{(m)}(x) = \sigma^{-1} \sum_{l \le m} \binom{m}{l}
T^{-l} \big(i^{m-l} e^{ix} D^l P_t(w) + (2i)^{m-l} e^{2ix} D^l Q_t(w)\big)$ with $w = e^{ix/T}$. -/
private theorem hFun_eq (t m : ℕ) (x : ℝ) : hFun t m x = ((rsNorm t : ℂ))⁻¹ *
    ∑ l ∈ range (m + 1), (m.choose l : ℂ) * ((rsShift t : ℂ) ^ l)⁻¹ *
      (I ^ (m - l) * Complex.exp (x * I) * rsDP t l (wPt t x) +
        (2 * I) ^ (m - l) * Complex.exp (((2 * x : ℝ) : ℂ) * I) * rsDQ t l (wPt t x)) := by
  have hT : (rsShift t : ℝ) ≠ 0 := (rsShift_pos t).ne'
  unfold hFun
  congr 1
  simp_rw [trigTerm_expand (hT := hT), ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [rsDP, rsDQ, wPt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_mul]
  ring

/-- **Main term of $H^{(m)}$.** $i^m e^{ix}\alpha(x) + (2i)^m e^{2ix}\beta(x)$. -/
private noncomputable def mainTerm (t m : ℕ) (x : ℝ) : ℂ :=
  I ^ m * Complex.exp (x * I) * (((rsNorm t : ℂ))⁻¹ * rsDP t 0 (wPt t x)) +
    (2 * I) ^ m * Complex.exp (((2 * x : ℝ) : ℂ) * I) * (((rsNorm t : ℂ))⁻¹ * rsDQ t 0 (wPt t x))

private theorem numeric_bound (m : ℕ) (hm : m ≤ 4) :
    ∑ l ∈ range m, (m.choose (l + 1) : ℝ) * ((1024 : ℝ) ^ (l + 1))⁻¹ * (1 + 2 ^ (m - (l + 1)))
      ≤ 1 / 8 := by
  interval_cases m <;> norm_num [Finset.sum_range_succ, Nat.choose]

/-- **$H^{(m)}$ is close to its main term (Balister et al., Lemma 3.7, first bound).** For
$m \le 4$, $|H^{(m)}(x) - (i^m e^{ix}\alpha(x) + (2i)^m e^{2ix}\beta(x))| \le 1/8$. -/
private theorem norm_hFun_sub_main (t m : ℕ) (x : ℝ) (hm : m ≤ 4) :
    ‖hFun t m x - mainTerm t m x‖ ≤ 1 / 8 := by
  set σ := rsNorm t with hσdef
  have hσ : 0 < σ := rsNorm_pos t
  set w := wPt t x with hwdef
  have hw : ‖w‖ = 1 := norm_wPt t x
  set T : ℝ := (rsShift t : ℝ) with hTdef
  have hrest : hFun t m x - mainTerm t m x = ((σ : ℂ))⁻¹ * ∑ l ∈ range m,
      (m.choose (l + 1) : ℂ) * ((rsShift t : ℂ) ^ (l + 1))⁻¹ *
        (I ^ (m - (l + 1)) * Complex.exp (x * I) * rsDP t (l + 1) w +
          (2 * I) ^ (m - (l + 1)) * Complex.exp (((2 * x : ℝ) : ℂ) * I) * rsDQ t (l + 1) w) := by
    rw [hFun_eq, Finset.sum_range_succ']
    simp only [mainTerm, Nat.choose_zero_right, pow_zero, Nat.sub_zero, Nat.cast_one, inv_one,
      one_mul]
    ring
  have hterm : ∀ l ∈ range m, ‖(m.choose (l + 1) : ℂ) * ((rsShift t : ℂ) ^ (l + 1))⁻¹ *
      (I ^ (m - (l + 1)) * Complex.exp (x * I) * rsDP t (l + 1) w +
        (2 * I) ^ (m - (l + 1)) * Complex.exp (((2 * x : ℝ) : ℂ) * I) * rsDQ t (l + 1) w)‖ ≤
      (m.choose (l + 1) : ℝ) * ((1024 : ℝ) ^ (l + 1))⁻¹ * (1 + 2 ^ (m - (l + 1))) * σ := by
    intro l _
    have hP : ‖rsDP t (l + 1) w‖ ≤ 2 ^ ((l + 1) * t) * σ := norm_rsDP_le_pow t (l + 1) hw
    have hQ : ‖rsDQ t (l + 1) w‖ ≤ 2 ^ ((l + 1) * t) * σ := norm_rsDQ_le_pow t (l + 1) hw
    have hsum : ‖I ^ (m - (l + 1)) * Complex.exp (x * I) * rsDP t (l + 1) w +
        (2 * I) ^ (m - (l + 1)) * Complex.exp (((2 * x : ℝ) : ℂ) * I) * rsDQ t (l + 1) w‖ ≤
        (1 + 2 ^ (m - (l + 1))) * (2 ^ ((l + 1) * t) * σ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_I,
        Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]
      simp only [one_pow, one_mul, mul_one]
      have : (0 : ℝ) ≤ 2 ^ (m - (l + 1)) := by positivity
      nlinarith
    have hTpow : ((rsShift t : ℝ) ^ (l + 1)) = 2 ^ ((l + 1) * t) * 1024 ^ (l + 1) := by
      simp only [rsShift]
      push_cast
      rw [← pow_mul, show (1024 : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc (m.choose (l + 1) : ℝ) * ((rsShift t : ℝ) ^ (l + 1))⁻¹ * ‖_‖
        ≤ (m.choose (l + 1) : ℝ) * ((rsShift t : ℝ) ^ (l + 1))⁻¹ *
            ((1 + 2 ^ (m - (l + 1))) * (2 ^ ((l + 1) * t) * σ)) := by gcongr
      _ = _ := by
        rw [hTpow]
        field_simp
  rw [hrest, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ]
  calc σ⁻¹ * ‖∑ l ∈ range m, _‖
      ≤ σ⁻¹ * ∑ l ∈ range m,
          (m.choose (l + 1) : ℝ) * ((1024 : ℝ) ^ (l + 1))⁻¹ * (1 + 2 ^ (m - (l + 1))) * σ := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ∑ l ∈ range m,
          (m.choose (l + 1) : ℝ) * ((1024 : ℝ) ^ (l + 1))⁻¹ * (1 + 2 ^ (m - (l + 1))) := by
        rw [← Finset.sum_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one]
    _ ≤ 1 / 8 := numeric_bound m hm

/-- **Bound for $\alpha$.** $|\alpha(x)| = |\sigma_t^{-1} P_t(e^{ix/T})| \le 1$. -/
private theorem norm_alpha_le (t : ℕ) (x : ℝ) : ‖((rsNorm t : ℂ))⁻¹ * rsDP t 0 (wPt t x)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rsNorm_pos t)]
  rw [inv_mul_le_iff₀ (rsNorm_pos t), mul_one]
  exact norm_rsDP_le t (norm_wPt t x)

/-- **Bound for $\beta$.** $|\beta(x)| = |\sigma_t^{-1} Q_t(e^{ix/T})| \le 1$. -/
private theorem norm_beta_le (t : ℕ) (x : ℝ) : ‖((rsNorm t : ℂ))⁻¹ * rsDQ t 0 (wPt t x)‖ ≤ 1 := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rsNorm_pos t)]
  rw [inv_mul_le_iff₀ (rsNorm_pos t), mul_one]
  exact norm_rsDQ_le t (norm_wPt t x)

/-- **Upper bound for $H^{(m)}$ (Balister et al., Lemma 3.7, second bound).**
$|H^{(m)}(x)| \le 2^m + 2$ for every natural number $t$, natural number $m \le 4$ and real $x$,
where

$$H^{(m)}(x) = \sigma_t^{-1} \sum_{k < 2^t} \big(p_t(k)\,(i\omega_k)^m e^{i\omega_k x}
+ q_t(k)\,(i\omega'_k)^m e^{i\omega'_k x}\big)$$

with $\omega_k = 1 + k/T$, $\omega'_k = 2 + k/T$, $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$;
here $p_t(k)$ and $q_t(k)$ are the coefficients of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and
$Q_t$, given by $P_0 = Q_0 = 1$, $P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and
$Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem norm_hFun_le (t m : ℕ) (x : ℝ) (hm : m ≤ 4) : ‖hFun t m x‖ ≤ 2 ^ m + 2 := by
  have h1 := norm_hFun_sub_main t m x hm
  have h2 : ‖mainTerm t m x‖ ≤ 1 + 2 ^ m := by
    have hα := norm_alpha_le t x
    have hβ := norm_beta_le t x
    unfold mainTerm
    generalize ((rsNorm t : ℂ))⁻¹ * rsDP t 0 (wPt t x) = α at hα ⊢
    generalize ((rsNorm t : ℂ))⁻¹ * rsDQ t 0 (wPt t x) = β at hβ ⊢
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_ofNat, one_pow, one_mul, mul_one]
    have : (0 : ℝ) ≤ 2 ^ m := by positivity
    nlinarith
  calc ‖hFun t m x‖ = ‖(hFun t m x - mainTerm t m x) + mainTerm t m x‖ := by ring_nf
    _ ≤ ‖hFun t m x - mainTerm t m x‖ + ‖mainTerm t m x‖ := norm_add_le _ _
    _ ≤ 2 ^ m + 2 := by linarith

/-- **Lipschitz bound.** For $m \le 3$,
$|\operatorname{Re} H^{(m)}(y) - \operatorname{Re} H^{(m)}(x)| \le (2^{m+1} + 2)|y - x|$. -/
private theorem abs_fRe_sub_le (t m : ℕ) (hm : m ≤ 3) (x y : ℝ) :
    |fRe t m y - fRe t m x| ≤ (2 ^ (m + 1) + 2) * |y - x| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fRe t m) (s := Set.univ)
    (fun z _ => (hasDerivAt_fRe t m z).differentiableAt)
    (fun z _ => by
      rw [(hasDerivAt_fRe t m z).deriv, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_hFun_le t (m + 1) z (by omega)))
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  simpa [Real.norm_eq_abs] using this

/-- **Some low derivative of $\operatorname{Re} H$ is large (Balister et al., Lemma 3.5).** For
every $x$ there is $m \le 3$ with $|\operatorname{Re} H^{(m)}(x)| \ge 1/4$. -/
private theorem exists_large_deriv (t : ℕ) (x : ℝ) : ∃ m ≤ 3, 1 / 4 ≤ |fRe t m x| := by
  by_contra hcon
  push Not at hcon
  set A := Complex.exp (x * I) * (((rsNorm t : ℂ))⁻¹ * rsDP t 0 (wPt t x)) with hA
  set B := Complex.exp (((2 * x : ℝ) : ℂ) * I) * (((rsNorm t : ℂ))⁻¹ * rsDQ t 0 (wPt t x))
    with hB
  have hmain : ∀ m, mainTerm t m x = I ^ m * A + (2 * I) ^ m * B := by
    intro m; simp only [mainTerm, hA, hB]; ring
  have hE : ∀ m ≤ 3, |(I ^ m * A + (2 * I) ^ m * B).re| < 3 / 8 := fun m hm => by
    have h1 := norm_hFun_sub_main t m x (by omega)
    have h2 : |(hFun t m x - mainTerm t m x).re| ≤ 1 / 8 := (Complex.abs_re_le_norm _).trans h1
    have h3 := hcon m hm
    rw [Complex.sub_re] at h2
    rw [← hmain]
    unfold fRe at h3
    rw [abs_le] at h2
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith
  have hnorm : ‖A‖ ^ 2 + ‖B‖ ^ 2 = 1 := by
    have hσ := rsNorm_pos t
    rw [hA, hB, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hσ, one_mul, one_mul, mul_pow, mul_pow, ← mul_add,
      rs_normSq t (norm_wPt t x), ← rsNorm_sq, inv_pow, inv_mul_cancel₀ (by positivity)]
  have hI2 : I ^ 2 = -1 := Complex.I_sq
  have hI3 : I ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have key : ∀ m : ℕ,
      (I ^ m * A + (2 * I) ^ m * B).re = (I ^ m * A).re + 2 ^ m * (I ^ m * B).re := by
    intro m
    rw [show (2 * I) ^ m * B = (((2 : ℝ) ^ m : ℝ) : ℂ) * (I ^ m * B) by push_cast; ring,
      Complex.add_re, Complex.re_ofReal_mul]
  have e0 : (I ^ 0 * A + (2 * I) ^ 0 * B).re = A.re + B.re := by rw [key]; simp
  have e1 : (I ^ 1 * A + (2 * I) ^ 1 * B).re = -A.im - 2 * B.im := by
    rw [key, pow_one, Complex.I_mul_re, Complex.I_mul_re]; ring
  have e2 : (I ^ 2 * A + (2 * I) ^ 2 * B).re = -A.re - 4 * B.re := by
    rw [key, hI2]; simp only [neg_one_mul, Complex.neg_re]; ring
  have e3 : (I ^ 3 * A + (2 * I) ^ 3 * B).re = A.im + 8 * B.im := by
    rw [key, hI3]; simp only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]; ring
  have h0 := hE 0 (by norm_num)
  have h1 := hE 1 (by norm_num)
  have h2 := hE 2 (by norm_num)
  have h3 := hE 3 (by norm_num)
  rw [e0, abs_lt] at h0
  rw [e1, abs_lt] at h1
  rw [e2, abs_lt] at h2
  rw [e3, abs_lt] at h3
  have ha1 : A.re ^ 2 ≤ (5 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hb1 : B.re ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have ha2 : A.im ^ 2 ≤ (5 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hb2 : B.im ^ 2 ≤ (1 / 8) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hnorm
  nlinarith

/-- **Good cells (Balister et al., Lemma 3.4).** Let $t$ be a natural number, $a$ real and
$0 < \eta < 2^{-11}$. Among the seven cells $[a + i\eta, a + (i+1)\eta]$, $i \le 6$, some cell has
$|\operatorname{Re} H| \ge \eta^3/2^7$ throughout, where

$$H(x) = \sigma_t^{-1} \sum_{k < 2^t}
\big(p_t(k)\, e^{i(1 + k/T)x} + q_t(k)\, e^{i(2 + k/T)x}\big),$$

with $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$; here $p_t(k)$ and $q_t(k)$ are the coefficients
of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and $Q_t$, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem exists_good_cell (t : ℕ) {η : ℝ} (hη0 : 0 < η) (hη : η < 1 / 2048) (a : ℝ) :
    ∃ i : ℕ, i ≤ 6 ∧ ∀ x, a + i * η ≤ x → x ≤ a + (i + 1) * η → η ^ 3 / 128 ≤ |fRe t 0 x| := by
  by_contra hcon
  push Not at hcon
  choose! xs hxs using hcon
  set ε := η ^ 3 / 128 with hε
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨m, hm3, hm⟩ := exists_large_deriv t (xs 0)
  have hx0 := hxs 0 (by norm_num)
  have hεsmall : ε < 1 / 4 := by
    have : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1
    rw [hε]; linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · linarith [hx0.2.2]
  -- the points `y l = xs (2 l)`
  have hspace : ∀ i j : ℕ, j ≤ 6 → i + 2 ≤ j → η ≤ xs j - xs i := by
    intro i j hj hij
    have hi := hxs i (by omega)
    have hj' := hxs j hj
    have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hij
    nlinarith [hi.2.1, hj'.1]
  let y : Fin (m + 1) → ℝ := fun l => xs (2 * l)
  have hy_mono : StrictMono y := by
    intro l l' hll'
    have hl' : (l' : ℕ) ≤ m := Nat.lt_succ_iff.1 l'.2
    have hlt : (l : ℕ) < l' := hll'
    have := hspace (2 * l) (2 * l') (by omega) (by omega)
    simp only [y]
    linarith
  obtain ⟨ξ, hξ, hξeq⟩ :=
    exists_iteratedDeriv_eq_factorial_mul_sum_div_prod
      (fun j hj => (contDiff_fRe t m).differentiable_iteratedDeriv j (by exact_mod_cast hj))
      hy_mono
  rw [iteratedDeriv_fRe] at hξeq
  have hsep : ∀ i j : Fin (m + 1), i ≠ j → η ≤ |y i - y j| := by
    intro i j hij
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
    have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.1 j.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := hspace (2 * i) (2 * j) (by omega) (by omega)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact this
    · have := hspace (2 * j) (2 * i) (by omega) (by omega)
      rw [abs_of_nonneg (by linarith)]
      exact this
  have hprod : ∀ i, η ^ m ≤ |∏ j ∈ Finset.univ.erase i, (y i - y j)| := by
    intro i
    rw [Finset.abs_prod]
    have hcard : (Finset.univ.erase i).card = m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rfl
    calc η ^ m = ∏ _j ∈ Finset.univ.erase i, η := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ Finset.univ.erase i, |y i - y j| :=
          Finset.prod_le_prod₀ (fun _ _ => hη0.le) fun j hj =>
            hsep i j (Finset.ne_of_mem_erase hj).symm
  have hηm : 0 < η ^ m := pow_pos hη0 m
  have hdd : |∑ i, fRe t 0 (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)| ≤
      (m + 1) * (ε / η ^ m) := by
    calc |∑ i, fRe t 0 (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)|
        ≤ ∑ i, |fRe t 0 (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m + 1), ε / η ^ m := by
          apply Finset.sum_le_sum
          intro i _
          have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
          rw [abs_div]
          exact div_le_div₀ (by positivity) (hxs (2 * i) (by omega)).2.2.le hηm (hprod i)
      _ = (m + 1) * (ε / η ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hη3m : η ^ 3 ≤ η ^ m := pow_le_pow_of_le_one hη0.le hη1 hm3
  have hεη : ε / η ^ m ≤ 1 / 128 := by
    rw [div_le_iff₀ hηm, hε]
    linarith
  have hfact : ((m.factorial : ℝ)) * (m + 1) ≤ 24 := by
    interval_cases m <;> norm_num [Nat.factorial]
  have hfξ : |fRe t m ξ| ≤ 24 / 128 := by
    rw [hξeq, abs_mul, abs_of_nonneg (by positivity)]
    calc (m.factorial : ℝ) * |∑ i, fRe t 0 (y i) / ∏ j ∈ Finset.univ.erase i, (y i - y j)|
        ≤ (m.factorial : ℝ) * ((m + 1) * (ε / η ^ m)) := by gcongr
      _ = ((m.factorial : ℝ) * (m + 1)) * (ε / η ^ m) := by ring
      _ ≤ 24 * (1 / 128) := by gcongr
      _ = 24 / 128 := by norm_num
  have hξx : |ξ - xs 0| ≤ 7 * η := by
    have hy0 : y 0 = xs 0 := by simp [y]
    have hylast : y (Fin.last m) = xs (2 * m) := by simp [y]
    rw [hy0, hylast] at hξ
    have h2m := hxs (2 * m) (by omega)
    have : ((2 * m : ℕ) : ℝ) + 1 ≤ 7 := by
      have : 2 * m + 1 ≤ 7 := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith [hξ.1])]
    nlinarith [hξ.2, h2m.2.1, hx0.1]
  have hlip := abs_fRe_sub_le t m hm3 ξ (xs 0)
  have hpow : (2 : ℝ) ^ (m + 1) + 2 ≤ 18 := by
    have : (2 : ℝ) ^ (m + 1) ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have : |fRe t m (xs 0)| ≤ |fRe t m ξ| + |fRe t m (xs 0) - fRe t m ξ| := by
    have := abs_sub_abs_le_abs_sub (fRe t m (xs 0)) (fRe t m ξ)
    linarith
  have hlip' : |fRe t m (xs 0) - fRe t m ξ| ≤ 18 * (7 * η) := by
    calc |fRe t m (xs 0) - fRe t m ξ| ≤ (2 ^ (m + 1) + 2) * |xs 0 - ξ| := hlip
      _ ≤ 18 * (7 * η) := by
          rw [abs_sub_comm]
          exact mul_le_mul hpow hξx (abs_nonneg _) (by norm_num)
  linarith

private theorem rsNorm_odd (u : ℕ) : rsNorm (2 * u + 1) = 2 ^ (u + 1) := by
  rw [rsNorm, show 2 * u + 1 + 1 = (u + 1) * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]

private theorem hFun_zero_eq (t : ℕ) (x : ℝ) : hFun t 0 x = ((rsNorm t : ℂ))⁻¹ *
    (Complex.exp (x * I) * rsDP t 0 (wPt t x) +
      Complex.exp (((2 * x : ℝ) : ℂ) * I) * rsDQ t 0 (wPt t x)) := by
  rw [hFun_eq]
  simp

/-- **Value at $0$ (cf. the proof of Balister et al., Lemma 3.9).** For odd $t$,
$\operatorname{Re} H(0) = 1$. -/
private theorem fRe_zero_at_zero {t : ℕ} (ht : Odd t) : fRe t 0 0 = 1 := by
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨h1, h2, -, -⟩ := rs_values_odd u
  have hw : wPt (2 * u + 1) 0 = 1 := by simp [wPt]
  rw [fRe, hFun_zero_eq, hw, h1, h2, rsNorm_odd]
  have h2u : (2 : ℂ) ^ (u + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  simp [h2u]

/-- **Value at $T\pi$ (cf. the proof of Balister et al., Lemma 3.9).** For odd $t$,
$\operatorname{Re} H(T\pi) = 1$. -/
private theorem fRe_zero_at_Tpi {t : ℕ} (ht : Odd t) : fRe t 0 (rsShift t * Real.pi) = 1 := by
  obtain ⟨u, rfl⟩ := ht
  obtain ⟨-, -, h3, h4⟩ := rs_values_odd u
  have hT : (rsShift (2 * u + 1) : ℝ) ≠ 0 := (rsShift_pos _).ne'
  have hw : wPt (2 * u + 1) (rsShift (2 * u + 1) * Real.pi) = -1 := by
    rw [wPt, mul_div_cancel_left₀ _ hT]
    exact Complex.exp_pi_mul_I
  have he1 : Complex.exp (((rsShift (2 * u + 1) * Real.pi : ℝ) : ℂ) * I) = 1 := by
    have : ((rsShift (2 * u + 1) * Real.pi : ℝ) : ℂ) * I =
        ((2 ^ (2 * u + 1 + 9) : ℕ) : ℂ) * (2 * Real.pi * I) := by
      simp only [rsShift]; push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have he2 : Complex.exp (((2 * (rsShift (2 * u + 1) * Real.pi) : ℝ) : ℂ) * I) = 1 := by
    have : ((2 * (rsShift (2 * u + 1) * Real.pi) : ℝ) : ℂ) * I =
        ((2 ^ (2 * u + 1 + 10) : ℕ) : ℂ) * (2 * Real.pi * I) := by
      simp only [rsShift]; push_cast; ring
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  rw [fRe, hFun_zero_eq, hw, h3, h4, he1, he2, rsNorm_odd]
  have h2u : (2 : ℂ) ^ (u + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  simp [h2u]

/-- **$\operatorname{Re} H$ near $0$ (Balister et al., Lemma 3.9).** For odd $t$ and
$|x| \le 1/8$, $\operatorname{Re} H(x) \ge 1/2$, where

$$H(x) = \sigma_t^{-1} \sum_{k < 2^t}
\big(p_t(k)\, e^{i(1 + k/T)x} + q_t(k)\, e^{i(2 + k/T)x}\big),$$

with $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$; here $p_t(k)$ and $q_t(k)$ are the coefficients
of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and $Q_t$, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem fRe_ge_half_near_zero {t : ℕ} (ht : Odd t) {x : ℝ} (hx : |x| ≤ 1 / 8) :
    1 / 2 ≤ fRe t 0 x := by
  have h := abs_fRe_sub_le t 0 (by norm_num) 0 x
  rw [fRe_zero_at_zero ht, sub_zero] at h
  have := (abs_le.1 h).1
  norm_num at this
  linarith

/-- **$\operatorname{Re} H$ near $T\pi$ (Balister et al., Lemma 3.9).** For odd $t$ and
$|x - T\pi| \le 1/8$, $\operatorname{Re} H(x) \ge 1/2$, where

$$H(x) = \sigma_t^{-1} \sum_{k < 2^t}
\big(p_t(k)\, e^{i(1 + k/T)x} + q_t(k)\, e^{i(2 + k/T)x}\big),$$

with $T = 2^{t+10}$ and $\sigma_t = \sqrt{2^{t+1}}$; here $p_t(k)$ and $q_t(k)$ are the coefficients
of $z^k$ in the Rudin–Shapiro polynomials $P_t$ and $Q_t$, given by $P_0 = Q_0 = 1$,
$P_{s+1}(z) = P_s(z) + z^{2^s} Q_s(z)$ and $Q_{s+1}(z) = P_s(z) - z^{2^s} Q_s(z)$. -/
theorem fRe_ge_half_near_Tpi {t : ℕ} (ht : Odd t) {x : ℝ}
    (hx : |x - rsShift t * Real.pi| ≤ 1 / 8) :
    1 / 2 ≤ fRe t 0 x := by
  have h := abs_fRe_sub_le t 0 (by norm_num) (rsShift t * Real.pi) x
  rw [fRe_zero_at_Tpi ht] at h
  have := (abs_le.1 h).1
  norm_num at this
  linarith

end MathlibExt.Analysis.FlatLittlewood
