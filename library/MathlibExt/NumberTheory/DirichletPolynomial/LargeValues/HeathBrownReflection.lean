/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownMajorant
public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.HeathBrownPoisson
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ApproxFunctionalEquation
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The reflection step of Heath-Brown's large values estimate

Let $\mathcal T$ be a $1$-separated finite set of reals in an interval of length $T$ and
$S(L) = \sum_{t_1, t_2 \in \mathcal T} |\sum_{L \le n \le 2L} n^{i(t_1 - t_2)}|^2$. We show
that for every $\eta \in (0, 1/2]$ there is $C$ such that, for $T \ge 4$ and integers $L \ge 2$
with $5L/4 \le T$,
$$\frac{S(L)}{L} \le C T^{6\eta} \Bigl(|\mathcal T| L + \max_{K \le 3T^{1 + \eta}/L}
\frac{S(K)}{K}\Bigr):$$
a double sum of length $L$ is controlled by double sums of the reflected length $T/L$
([Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified)).

The proof majorizes the block $[L, 2L]$ by the smooth weights $w(n/X)^2$ at the scales
$X = 5L/6$ and $X = 5L/4$. For each pair $(t_1, t_2)$ with $\tau = t_1 - t_2$, Poisson
summation and the approximate functional equation give
$|\sum_n w(n/X)^2 n^{i\tau}|^2 \lesssim X^2 |\tau|^{-1}
(\int_{|u| \le T^{\eta}} |\sum_{m \le M} m^{-i(\tau + u)}| \, du)^2$ when $|\tau| \ge T^{\eta}$;
the pairs with $|\tau| < T^{\eta}$ are few by separation. On each dyadic range of $|\tau|$ the
cutoff $M$ is fixed, so Cauchy–Schwarz in $u$, the majorant principle (dropping $m^{-iu}$) and
the dyadic decomposition of $[1, M]$ bound the sum over the pairs by the double sums $S(K)$,
$K \le M$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset MeasureTheory
open scoped FourierTransform

/-! ### Elementary inequalities -/

-- Cauchy–Schwarz for an integral over `[-a, a]`.
private lemma sq_integral_le {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in (-a)..a, f u) ^ 2 ≤ 2 * a * ∫ u in (-a)..a, f u ^ 2 := by
  rcases ha.eq_or_lt with h0 | hpos
  · subst h0
    simp
  set I0 := ∫ u in (-a)..a, f u with hI0
  set J := ∫ u in (-a)..a, f u ^ 2 with hJ
  set c := I0 / (2 * a) with hc
  have h1 : 0 ≤ ∫ u in (-a)..a, (f u - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
  have h2 : ∫ u in (-a)..a, (f u - c) ^ 2 = J - 2 * c * I0 + c ^ 2 * (2 * a) := by
    have e : ∀ u, (f u - c) ^ 2 = (f u ^ 2 - 2 * c * f u) + c ^ 2 := fun u => by ring
    simp_rw [e]
    have hc1 : Continuous fun u => f u ^ 2 - 2 * c * f u := by fun_prop
    have hc2 : Continuous fun u => f u ^ 2 := by fun_prop
    have hc3 : Continuous fun u => 2 * c * f u := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
      (hc2.intervalIntegrable _ _) (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h3 : c * (2 * a) = I0 := by rw [hc]; field_simp
  have h4 : c ^ 2 * (2 * a) = c * I0 := by rw [← h3]; ring
  have h5 : c * I0 ≤ J := by linarith
  have h6 : I0 ^ 2 = 2 * a * (c * I0) := by rw [← h3]; ring
  rw [h6]
  exact mul_le_mul_of_nonneg_left h5 (by linarith)

private lemma sum_range_two_pow (J : ℕ) : ∑ i ∈ range J, (2 : ℝ) ^ i = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

-- `⌊log₂ ⌊x⌋⌋ + 1 ≪_η x ^ η`.
private lemma log_two_floor_le {η : ℝ} (hη : 0 < η) {x : ℝ} (hx : 1 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) + 1 ≤ (1 / (η * Real.log 2) + 1) * x ^ η := by
  have hn : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hpow : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hpow' : (2 : ℝ) ^ Nat.log 2 ⌊x⌋₊ ≤ x :=
    le_trans (by exact_mod_cast hpow) (Nat.floor_le (by linarith))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow'
  have h2 : Real.log x ≤ x ^ η / η := Real.log_le_rpow_div (by linarith) hη
  have h3 : 1 ≤ x ^ η := Real.one_le_rpow hx hη.le
  have h4 : (Nat.log 2 ⌊x⌋₊ : ℝ) ≤ x ^ η / (η * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc (Nat.log 2 ⌊x⌋₊ : ℝ) * (η * Real.log 2) = η * ((Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2) := by
          ring
      _ ≤ η * (x ^ η / η) := mul_le_mul_of_nonneg_left (h1.trans h2) hη.le
      _ = x ^ η := by field_simp
  have e : (1 / (η * Real.log 2) + 1) * x ^ η = x ^ η / (η * Real.log 2) + x ^ η := by ring
  rw [e]
  linarith

/-! ### Sums over pairs of the dual polynomials -/

private lemma continuous_dualNorm (M : ℕ) (c : ℂ) :
    Continuous fun u : ℝ => ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (c + u)))‖ := by
  refine continuous_norm.comp (continuous_finsetSum _ fun m hm => ?_)
  have hm0 : (m : ℂ) ≠ 0 := by
    have := (mem_Icc.mp hm).1
    exact_mod_cast (show m ≠ 0 by omega)
  exact Continuous.const_cpow (by fun_prop) (Or.inl hm0)

-- For fixed `u`, the dual polynomials over the pairs are majorized by the coefficients `1`.
private lemma sum_norm_sq_dual_le (𝒯 : Finset ℝ) (M : ℕ) (u : ℝ) (P : Finset (ℝ × ℝ))
    (hP : P ⊆ 𝒯 ×ˢ 𝒯) :
    ∑ p ∈ P, ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖ ^ 2 ≤
      diffSum 𝒯 (Icc 1 M) (fun _ => 1) := by
  have hpos : ∀ m ∈ Icc 1 M, 0 < m := fun m hm => by
    have := (mem_Icc.mp hm).1
    omega
  set b : ℕ → ℂ := fun m => (m : ℂ) ^ (-(I * u)) with hb
  have hb1 : ∀ m ∈ Icc 1 M, ‖b m‖ ≤ 1 := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hm
    simp only [b]
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hm0]
    simp
  have key : ∀ t₁ t₂ : ℝ, ∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u))) =
      ∑ m ∈ Icc 1 M, b m * (m : ℂ) ^ (I * (t₂ - t₁)) := by
    intro t₁ t₂
    refine sum_congr rfl fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (hpos m hm).ne'
    simp only [b]
    rw [← cpow_add _ _ hm0]
    congr 1
    push_cast
    ring
  calc ∑ p ∈ P, ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖ ^ 2
      ≤ ∑ p ∈ 𝒯 ×ˢ 𝒯, ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hP fun _ _ _ => sq_nonneg _
    _ = ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ m ∈ Icc 1 M, b m * (m : ℂ) ^ (I * (t₂ - t₁))‖ ^ 2 := by
        rw [sum_product]
        simp_rw [key]
    _ = diffSum 𝒯 (Icc 1 M) b := by
        rw [sum_comm]
        rfl
    _ ≤ 1 ^ 2 * diffSum 𝒯 (Icc 1 M) (fun _ => 1) :=
        diffSum_le_of_norm_le_const subset_rfl hpos zero_le_one hb1
    _ = _ := by ring

-- Cauchy–Schwarz in `u` and the majorant principle over a set of pairs.
private lemma sum_sq_integral_dual_le (𝒯 : Finset ℝ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (P : Finset (ℝ × ℝ)) (hP : P ⊆ 𝒯 ×ˢ 𝒯) :
    ∑ p ∈ P, (∫ u in (-a)..a,
        ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2 ≤
      (2 * a) ^ 2 * diffSum 𝒯 (Icc 1 M) (fun _ => 1) := by
  set g : ℝ × ℝ → ℝ → ℝ := fun p u =>
    ‖∑ m ∈ Icc 1 M, (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖ with hg
  have hgc : ∀ p, Continuous (g p) := fun p => continuous_dualNorm M _
  calc ∑ p ∈ P, (∫ u in (-a)..a, g p u) ^ 2
      ≤ ∑ p ∈ P, 2 * a * ∫ u in (-a)..a, g p u ^ 2 :=
        sum_le_sum fun p _ => sq_integral_le (hgc p) ha
    _ = 2 * a * ∫ u in (-a)..a, ∑ p ∈ P, g p u ^ 2 := by
        rw [← mul_sum, intervalIntegral.integral_finsetSum]
        exact fun p _ => ((hgc p).pow 2).intervalIntegrable _ _
    _ ≤ 2 * a * ∫ _ in (-a)..a, diffSum 𝒯 (Icc 1 M) (fun _ => 1) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
          ((continuous_finsetSum _ fun p _ => (hgc p).pow 2).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun u _ => sum_norm_sq_dual_le 𝒯 M u P hP)
          (by linarith)
    _ = (2 * a) ^ 2 * diffSum 𝒯 (Icc 1 M) (fun _ => 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

-- The dyadic blocks of `[1, M]`.
private lemma diffSum_Icc_one_le_of_blocks (𝒯 : Finset ℝ) (M : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ K : ℕ, 1 ≤ K → K ≤ M → diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) ≤ K * β) :
    diffSum 𝒯 (Icc 1 M) (fun _ => 1) ≤ ((Nat.log 2 M : ℕ) + 1 : ℝ) * (2 * M * β) := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp [diffSum]
  refine (diffSum_Icc_one_le 𝒯 M).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hblock : ∀ i ∈ range (Nat.log 2 M + 1),
      diffSum 𝒯 (Icc (2 ^ i) (2 * 2 ^ i)) (fun _ => 1) ≤ (2 : ℝ) ^ i * β := by
    intro i hi
    have hi' : i ≤ Nat.log 2 M := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h1 : 2 ^ i ≤ M :=
      (Nat.pow_le_pow_right (by norm_num) hi').trans (Nat.pow_log_le_self 2 (by omega))
    have := hβ (2 ^ i) (Nat.one_le_two_pow) h1
    simpa using this
  refine (sum_le_sum hblock).trans ?_
  rw [← sum_mul, sum_range_two_pow]
  have h2 : (2 : ℝ) ^ (Nat.log 2 M + 1) ≤ 2 * M := by
    rw [pow_succ, mul_comm]
    have := Nat.pow_log_le_self 2 (show M ≠ 0 by omega)
    have : ((2 ^ Nat.log 2 M : ℕ) : ℝ) ≤ M := by exact_mod_cast this
    push_cast at this
    linarith
  nlinarith

/-! ### One pair -/

private lemma norm_weightSqSum_le_add_one {X : ℝ} (hX : 1 ≤ X) (τ : ℝ) :
    ‖weightSqSum X τ‖ ≤ X + 1 := by
  unfold weightSqSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      ‖((weight ((n : ℝ) / X) ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ (I * τ)‖ ≤ 1 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by
      have := (mem_Icc.mp hn).1
      have h2 : (1 : ℕ) ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h; rw [Nat.ceil_eq_zero] at h; linarith)
      exact_mod_cast h2.trans this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      show ((n : ℂ)) = ((n : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      Real.rpow_zero, mul_one]
    have h0 := weight_nonneg ((n : ℝ) / X)
    have h1 := weight_le_one ((n : ℝ) / X)
    nlinarith
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  rcases le_or_gt ⌈X⌉₊ (⌊2 * X⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]
    push_cast
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le]
    push_cast
    linarith

-- Poisson summation and the approximate functional equation for one pair.
private lemma norm_sq_weightSqSum_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X T τ M : ℝ, 1 ≤ X → X ≤ T → T ^ η ≤ |τ| → |τ| ≤ T →
      T ^ η * |τ| / X ≤ M → M ≤ T ^ 2 →
      ‖weightSqSum X τ‖ ^ 2 ≤ C * X ^ 2 * ((∫ u in (-T ^ η)..(T ^ η),
          ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (τ + u)))‖) ^ 2 / |τ| + 1 / T) := by
  obtain ⟨CA, hCA0, hCA⟩ := norm_tsum_fourier_hFun_ne_zero_le_integral η η 1 hη hη zero_le_one
  set j := ⌈1 / η⌉₊ with hj
  obtain ⟨Cj, hCj⟩ := fourier_hFun_decay_time j
  have hCj0 : 0 ≤ Cj := by
    have := hCj 0 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at this
    exact le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg le_rfl _)) this
  refine ⟨3 * (Cj ^ 2 + CA ^ 2), by positivity, fun X T τ M hX hXT hτ hτT hM hMT => ?_⟩
  have hT1 : 1 ≤ T := hX.trans hXT
  have hTpos : 0 < T := by linarith
  have hTη : 0 < T ^ η := Real.rpow_pos_of_pos hTpos η
  have hτpos : 0 < |τ| := lt_of_lt_of_le hTη hτ
  set I0 := ∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (τ + u)))‖ with hI0
  have h1 := norm_weightSqSum_le (by linarith : 1 ≤ X) τ
  have h2 := hCA X T τ M hX hXT hτ hτT hM hMT
  -- The main term `ĥ_τ(0)` is at most `C_j / T`.
  have h3 : ‖𝓕 (hFun τ) 0‖ ≤ Cj / T := by
    have hd := hCj τ 0
    simp only [abs_zero, add_zero, one_pow, mul_one] at hd
    have hτj : T ≤ |τ| ^ j := by
      have hηj : 1 ≤ η * j := by
        have := Nat.le_ceil (1 / η)
        rw [← hj] at this
        rw [div_le_iff₀ hη] at this
        linarith
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ T ^ (η * j) := Real.rpow_le_rpow_of_exponent_le hT1 hηj
        _ = (T ^ η) ^ j := by rw [Real.rpow_mul hTpos.le, Real.rpow_natCast]
        _ ≤ |τ| ^ j := pow_le_pow_left₀ hTη.le hτ j
    rw [le_div_iff₀ hTpos]
    calc ‖𝓕 (hFun τ) 0‖ * T ≤ ‖𝓕 (hFun τ) 0‖ * |τ| ^ j :=
          mul_le_mul_of_nonneg_left hτj (norm_nonneg _)
      _ ≤ Cj := hd
  set x := X * (Cj / T) with hx
  set y := X * (CA * |τ| ^ (-(1 : ℝ) / 2) * I0) with hy
  set z := X * (CA * T ^ (-(1 : ℝ))) with hz
  have hX0 : 0 ≤ X := by linarith
  have hF : ‖weightSqSum X τ‖ ≤ x + y + z := by
    calc ‖weightSqSum X τ‖ ≤ X * ‖𝓕 (hFun τ) 0‖ +
          X * ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun τ) ((m : ℤ) * X)‖ := h1
      _ ≤ X * (Cj / T) + X * (CA * |τ| ^ (-(1 : ℝ) / 2) * I0 + CA * T ^ (-(1 : ℝ))) := by
          gcongr
      _ = x + y + z := by rw [hx, hy, hz]; ring
  have hsq : ‖weightSqSum X τ‖ ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
    have h0 : 0 ≤ ‖weightSqSum X τ‖ := norm_nonneg _
    have : ‖weightSqSum X τ‖ ^ 2 ≤ (x + y + z) ^ 2 := pow_le_pow_left₀ h0 hF 2
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
  have hy2 : y ^ 2 = X ^ 2 * CA ^ 2 * (I0 ^ 2 / |τ|) := by
    have e : (|τ| ^ (-(1 : ℝ) / 2)) ^ 2 = 1 / |τ| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      rw [Real.rpow_neg_one, inv_eq_one_div]
    rw [hy]
    calc (X * (CA * |τ| ^ (-(1 : ℝ) / 2) * I0)) ^ 2 =
        X ^ 2 * CA ^ 2 * (|τ| ^ (-(1 : ℝ) / 2)) ^ 2 * I0 ^ 2 := by ring
      _ = X ^ 2 * CA ^ 2 * (I0 ^ 2 / |τ|) := by rw [e]; ring
  have hT2 : 1 / T ^ 2 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) hTpos]
    nlinarith
  have hx2 : x ^ 2 ≤ X ^ 2 * Cj ^ 2 * (1 / T) := by
    rw [hx]
    calc (X * (Cj / T)) ^ 2 = X ^ 2 * Cj ^ 2 * (1 / T ^ 2) := by field_simp
      _ ≤ X ^ 2 * Cj ^ 2 * (1 / T) := by gcongr
  have hz2 : z ^ 2 ≤ X ^ 2 * CA ^ 2 * (1 / T) := by
    rw [hz, Real.rpow_neg_one]
    calc (X * (CA * T⁻¹)) ^ 2 = X ^ 2 * CA ^ 2 * (1 / T ^ 2) := by field_simp
      _ ≤ X ^ 2 * CA ^ 2 * (1 / T) := by gcongr
  have hq0 : 0 ≤ I0 ^ 2 / |τ| := by positivity
  have hT0 : 0 ≤ 1 / T := by positivity
  have e1 : 0 ≤ X ^ 2 * Cj ^ 2 * (I0 ^ 2 / |τ|) := by positivity
  have e2 : 0 ≤ X ^ 2 * CA ^ 2 * (1 / T) := by positivity
  calc ‖weightSqSum X τ‖ ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := hsq
    _ ≤ 3 * (X ^ 2 * Cj ^ 2 * (1 / T) + X ^ 2 * CA ^ 2 * (I0 ^ 2 / |τ|) +
        X ^ 2 * CA ^ 2 * (1 / T)) := by rw [hy2]; linarith
    _ ≤ 3 * (Cj ^ 2 + CA ^ 2) * X ^ 2 * (I0 ^ 2 / |τ| + 1 / T) := by
        have : 3 * (Cj ^ 2 + CA ^ 2) * X ^ 2 * (I0 ^ 2 / |τ| + 1 / T) =
            3 * (X ^ 2 * Cj ^ 2 * (I0 ^ 2 / |τ|) + X ^ 2 * Cj ^ 2 * (1 / T) +
              X ^ 2 * CA ^ 2 * (I0 ^ 2 / |τ|) + X ^ 2 * CA ^ 2 * (1 / T)) := by ring
        rw [this]
        linarith

/-! ### All pairs at one scale -/

-- The pairs at distance less than `a`.
private lemma card_near_le (𝒯 : Finset ℝ) (hsep : Separated 𝒯 1) {a : ℝ} (ha : 0 ≤ a) :
    (((𝒯 ×ˢ 𝒯).filter fun p : ℝ × ℝ => |p.1 - p.2| < a).card : ℝ) ≤ 𝒯.card * (2 * a + 1) := by
  rw [natCast_card_filter, sum_product]
  have h : ∀ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (if |t₁ - t₂| < a then (1 : ℝ) else 0) ≤ 2 * a + 1 := by
    intro t₁ _
    rw [← natCast_card_filter]
    refine card_le_add_one_of_separated (a := t₁ - a) (L := 2 * a) (by linarith) ?_ ?_
    · intro t ht
      obtain ⟨_, h⟩ := mem_filter.mp ht
      rw [abs_lt] at h
      constructor <;> linarith
    · intro s hs t ht hst
      exact hsep s (mem_filter.mp hs).1 t (mem_filter.mp ht).1 hst
  calc ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, (if |t₁ - t₂| < a then (1 : ℝ) else 0)
      ≤ ∑ _t₁ ∈ 𝒯, (2 * a + 1) := sum_le_sum h
    _ = 𝒯.card * (2 * a + 1) := by rw [sum_const, nsmul_eq_mul]

-- One dyadic class of distances.
private lemma class_bound (𝒯 : Finset ℝ) (P : Finset (ℝ × ℝ)) (hP : P ⊆ 𝒯 ×ˢ 𝒯) {X a β J C₁ : ℝ}
    (k : ℕ) (hX : 1 ≤ X) (ha : 1 ≤ a) (hβ0 : 0 ≤ β) (hC₁ : 0 ≤ C₁)
    (hJ : ((Nat.log 2 ⌊2 ^ (k + 1) * a ^ 2 / X⌋₊ : ℕ) : ℝ) + 1 ≤ J)
    (hβ : ∀ K : ℕ, 1 ≤ K → K ≤ ⌊2 ^ (k + 1) * a ^ 2 / X⌋₊ →
      diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) ≤ K * β) :
    ∑ p ∈ P, C₁ * X ^ 2 * ((∫ u in (-a)..a, ‖∑ m ∈ Icc 1 ⌊2 ^ (k + 1) * a ^ 2 / X⌋₊,
        (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2 / (2 ^ k * a)) ≤
      16 * C₁ * X * a ^ 3 * J * β := by
  set M := 2 ^ (k + 1) * a ^ 2 / X with hM
  have hXpos : 0 < X := by linarith
  have hapos : 0 < a := by linarith
  have hM0 : 0 ≤ M := by positivity
  have hD := diffSum_Icc_one_le_of_blocks 𝒯 ⌊M⌋₊ hβ0 hβ
  have hD' : diffSum 𝒯 (Icc 1 ⌊M⌋₊) (fun _ => 1) ≤ J * (2 * M * β) := by
    refine hD.trans ?_
    have hfl : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le hM0
    have hJ0 : 0 ≤ J := le_trans (by positivity) hJ
    calc ((Nat.log 2 ⌊M⌋₊ : ℕ) + 1 : ℝ) * (2 * ⌊M⌋₊ * β) ≤ J * (2 * ⌊M⌋₊ * β) :=
          mul_le_mul_of_nonneg_right hJ (by positivity)
      _ ≤ J * (2 * M * β) := by gcongr
  have hI := sum_sq_integral_dual_le 𝒯 ⌊M⌋₊ hapos.le P hP
  have e : ∑ p ∈ P, C₁ * X ^ 2 * ((∫ u in (-a)..a, ‖∑ m ∈ Icc 1 ⌊M⌋₊,
        (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2 / (2 ^ k * a)) =
      C₁ * X ^ 2 / (2 ^ k * a) * ∑ p ∈ P, (∫ u in (-a)..a, ‖∑ m ∈ Icc 1 ⌊M⌋₊,
        (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    ring
  rw [e]
  have hc0 : 0 ≤ C₁ * X ^ 2 / (2 ^ k * a) := by positivity
  calc C₁ * X ^ 2 / (2 ^ k * a) * ∑ p ∈ P, (∫ u in (-a)..a, ‖∑ m ∈ Icc 1 ⌊M⌋₊,
        (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2
      ≤ C₁ * X ^ 2 / (2 ^ k * a) * ((2 * a) ^ 2 * (J * (2 * M * β))) := by
        refine mul_le_mul_of_nonneg_left (hI.trans ?_) hc0
        exact mul_le_mul_of_nonneg_left hD' (by positivity)
    _ = 16 * C₁ * X * a ^ 3 * J * β := by
        rw [hM]
        field_simp
        ring

-- The class of a distance.
private lemma class_facts {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) :
    2 ^ Nat.log 2 ⌊t / a⌋₊ * a ≤ t ∧ t < 2 ^ (Nat.log 2 ⌊t / a⌋₊ + 1) * a := by
  have h1 : 1 ≤ t / a := by rw [le_div_iff₀ ha]; linarith
  have hfl : 1 ≤ ⌊t / a⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hp1 : 2 ^ Nat.log 2 ⌊t / a⌋₊ ≤ ⌊t / a⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hp2 : ⌊t / a⌋₊ < 2 ^ (Nat.log 2 ⌊t / a⌋₊ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have e1 : ((2 ^ Nat.log 2 ⌊t / a⌋₊ : ℕ) : ℝ) ≤ t / a :=
    le_trans (by exact_mod_cast hp1) (Nat.floor_le (by positivity))
  have e2 : t / a < ((2 ^ (Nat.log 2 ⌊t / a⌋₊ + 1) : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one (t / a)
    have h3 : ((⌊t / a⌋₊ : ℕ) : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊t / a⌋₊ + 1) : ℕ) : ℝ) := by
      exact_mod_cast hp2
    linarith
  push_cast at e1 e2
  constructor
  · rwa [le_div_iff₀ ha] at e1
  · rwa [div_lt_iff₀ ha] at e2

-- The cutoffs of the dyadic classes.
private lemma cutoff_bounds {η T X a : ℝ} (hη : 0 < η) (hX : 1 ≤ X) (hT4 : 4 ≤ T)
    (ha : a = T ^ η) (hη2 : η ≤ 1 / 2) :
    ∀ k < Nat.log 2 ⌊T / a⌋₊ + 1, 2 ^ (k + 1) * a ^ 2 / X ≤ 2 * T ^ (1 + η) / X ∧
      2 ^ (k + 1) * a ^ 2 / X ≤ T ^ 2 := by
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hXpos : 0 < X := by linarith
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_rpow hT1 hη.le
  have hapos : 0 < a := by linarith
  have haT : a ≤ T := by
    rw [ha]
    calc T ^ η ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have h2a : 2 * a ≤ T := by
    have h1 : a ≤ T ^ ((1 : ℝ) / 2) := by rw [ha]; exact Real.rpow_le_rpow_of_exponent_le hT1 hη2
    have h2 : T ^ ((1 : ℝ) / 2) * T ^ ((1 : ℝ) / 2) = T := by
      rw [← Real.rpow_add hTpos]
      norm_num
    have h3 : 2 ≤ T ^ ((1 : ℝ) / 2) := by
      by_contra h
      push Not at h
      have h0 : 0 ≤ T ^ ((1 : ℝ) / 2) := by positivity
      nlinarith
    nlinarith
  have hTη1 : T ^ (1 + η) = T * a := by
    rw [Real.rpow_add hTpos, Real.rpow_one, ha]
  intro k hk
  have hTa1 : 1 ≤ T / a := by rw [le_div_iff₀ hapos]; linarith
  have hfl : 1 ≤ ⌊T / a⌋₊ := Nat.le_floor (by exact_mod_cast hTa1)
  have hk' : k ≤ Nat.log 2 ⌊T / a⌋₊ := Nat.lt_succ_iff.mp hk
  have h2k : ((2 ^ k : ℕ) : ℝ) ≤ T / a := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hk').trans
      (Nat.pow_log_le_self 2 (by omega))
  push_cast at h2k
  have h2k' : 2 ^ k * a ≤ T := by rwa [le_div_iff₀ hapos] at h2k
  have hnum : 2 ^ (k + 1) * a ^ 2 ≤ 2 * T * a := by
    rw [pow_succ]
    nlinarith
  constructor
  · rw [hTη1]
    exact div_le_div_of_nonneg_right (by linarith) hXpos.le
  · calc 2 ^ (k + 1) * a ^ 2 / X ≤ 2 ^ (k + 1) * a ^ 2 := div_le_self (by positivity) hX
      _ ≤ 2 * T * a := hnum
      _ ≤ T * T := by nlinarith
      _ = T ^ 2 := by ring

-- The pairs at distance at least `T ^ η`, by dyadic classes.
private lemma far_pairs_le {η C₁ X T β : ℝ} (𝒯 : Finset ℝ) (hη : 0 < η) (hX : 1 ≤ X)
    (hXT : X ≤ T) (hβ0 : 0 ≤ β) (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ X T τ M : ℝ, 1 ≤ X → X ≤ T → T ^ η ≤ |τ| → |τ| ≤ T →
      T ^ η * |τ| / X ≤ M → M ≤ T ^ 2 →
      ‖weightSqSum X τ‖ ^ 2 ≤ C₁ * X ^ 2 * ((∫ u in (-T ^ η)..(T ^ η),
          ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (τ + u)))‖) ^ 2 / |τ| + 1 / T))
    (hdiff : ∀ p ∈ 𝒯 ×ˢ 𝒯, |p.1 - p.2| ≤ T)
    (hMk : ∀ k < Nat.log 2 ⌊T / T ^ η⌋₊ + 1, 2 ^ (k + 1) * (T ^ η) ^ 2 / X ≤ 2 * T ^ (1 + η) / X ∧
      2 ^ (k + 1) * (T ^ η) ^ 2 / X ≤ T ^ 2)
    (hβ : ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ 2 * T ^ (1 + η) / X →
      diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) ≤ K * β) :
    ∑ p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => ¬ |p.1 - p.2| < T ^ η),
        ‖weightSqSum X (p.1 - p.2)‖ ^ 2 ≤
      ((Nat.log 2 ⌊T / T ^ η⌋₊ + 1 : ℕ) : ℝ) *
        (16 * C₁ * X * (T ^ η) ^ 3 * (((Nat.log 2 ⌊T ^ 2⌋₊ : ℕ) : ℝ) + 1) * β) +
      (𝒯.card : ℝ) ^ 2 * (C₁ * X ^ 2 * (1 / T)) := by
  have hT1 : 1 ≤ T := hX.trans hXT
  have hTpos : 0 < T := by linarith
  have hXpos : 0 < X := by linarith
  have ha1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hapos : 0 < T ^ η := by linarith
  have hPbsub : (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => ¬ |p.1 - p.2| < T ^ η) ⊆ 𝒯 ×ˢ 𝒯 :=
    filter_subset _ _
  have hgK : ∀ p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => ¬ |p.1 - p.2| < T ^ η),
      (fun p : ℝ × ℝ => Nat.log 2 ⌊|p.1 - p.2| / T ^ η⌋₊) p ∈
        range (Nat.log 2 ⌊T / T ^ η⌋₊ + 1) := by
    intro p hp
    rw [mem_range]
    refine Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor ?_))
    exact div_le_div_of_nonneg_right (hdiff p (hPbsub hp)) hapos.le
  have hfar : ∀ p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => ¬ |p.1 - p.2| < T ^ η),
      ‖weightSqSum X (p.1 - p.2)‖ ^ 2 ≤
      C₁ * X ^ 2 * ((∫ u in (-T ^ η)..(T ^ η), ‖∑ m ∈ Icc 1
        ⌊2 ^ (Nat.log 2 ⌊|p.1 - p.2| / T ^ η⌋₊ + 1) * (T ^ η) ^ 2 / X⌋₊,
        (m : ℂ) ^ (-(I * (((p.1 - p.2 : ℝ) : ℂ) + u)))‖) ^ 2 /
          (2 ^ Nat.log 2 ⌊|p.1 - p.2| / T ^ η⌋₊ * T ^ η)) +
      C₁ * X ^ 2 * (1 / T) := by
    intro p hp
    have hτa : T ^ η ≤ |p.1 - p.2| := not_lt.mp (mem_filter.mp hp).2
    have hτT := hdiff p (hPbsub hp)
    obtain ⟨hk1, hk2⟩ := class_facts hapos hτa
    have hM := hMk _ (mem_range.mp (hgK p hp))
    have hAFE : T ^ η * |p.1 - p.2| / X ≤
        2 ^ (Nat.log 2 ⌊|p.1 - p.2| / T ^ η⌋₊ + 1) * (T ^ η) ^ 2 / X := by
      refine div_le_div_of_nonneg_right ?_ hXpos.le
      nlinarith
    have h := hC₁ X T (p.1 - p.2) _ hX hXT hτa hτT hAFE hM.2
    refine h.trans ?_
    rw [mul_add]
    gcongr
  refine (sum_le_sum hfar).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_fiberwise_of_maps_to hgK]
    refine (sum_le_sum (g := fun _ : ℕ =>
      16 * C₁ * X * (T ^ η) ^ 3 * (((Nat.log 2 ⌊T ^ 2⌋₊ : ℕ) : ℝ) + 1) * β)
      fun k hk => ?_).trans (le_of_eq ?_)
    · have hk' := mem_range.mp hk
      rw [sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]]
      refine class_bound 𝒯 _ ((filter_subset _ _).trans hPbsub) k hX ha1 hβ0 hC₁0 ?_ ?_
      · have hfl : ⌊2 ^ (k + 1) * (T ^ η) ^ 2 / X⌋₊ ≤ ⌊T ^ 2⌋₊ :=
          Nat.floor_le_floor (hMk k hk').2
        have := Nat.log_mono_right (b := 2) hfl
        exact_mod_cast Nat.add_le_add_right this 1
      · intro K' hK' hK'M
        refine hβ K' hK' ?_
        exact le_trans (le_trans (by exact_mod_cast hK'M) (Nat.floor_le (by positivity)))
          (hMk k hk').1
    · rw [sum_const, card_range, nsmul_eq_mul]
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc ((((𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => ¬ |p.1 - p.2| < T ^ η)).card : ℕ) : ℝ)
        ≤ ((𝒯 ×ˢ 𝒯).card : ℝ) := by exact_mod_cast card_le_card hPbsub
      _ = (𝒯.card : ℝ) ^ 2 := by rw [card_product]; push_cast; ring

-- The final algebra at one scale.
private lemma scale_algebra {η T X R a β C₁ c K J : ℝ} (hη : 0 < η) (hT1 : 1 ≤ T) (hX : 1 ≤ X)
    (hR0 : 0 ≤ R) (hR : R ≤ 2 * T) (ha : a = T ^ η) (hβ0 : 0 ≤ β) (hC₁0 : 0 ≤ C₁) (hc0 : 0 ≤ c)
    (hJ0 : 0 ≤ J) (hK : K ≤ c * T ^ η) (hJ : J ≤ c * T ^ (2 * η)) :
    R * (2 * a + 1) * (X + 1) ^ 2 +
        (K * (16 * C₁ * X * a ^ 3 * J * β) + R ^ 2 * (C₁ * X ^ 2 * (1 / T))) ≤
      (12 + 2 * C₁ + 16 * C₁ * c ^ 2) * T ^ (6 * η) * X * (R * X + β) := by
  have hTpos : 0 < T := by linarith
  have ha1 : 1 ≤ a := by rw [ha]; exact Real.one_le_rpow hT1 hη.le
  have ha3 : a ^ 3 = T ^ (3 * η) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
    norm_num
    ring_nf
  have h6 : T ^ (6 * η) = T ^ η * T ^ (3 * η) * T ^ (2 * η) := by
    rw [← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
    ring_nf
  have hT6 : 1 ≤ T ^ (6 * η) := Real.one_le_rpow hT1 (by linarith)
  have haT6 : a ≤ T ^ (6 * η) := by
    rw [ha]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hKJ : K * a ^ 3 * J ≤ c ^ 2 * T ^ (6 * η) := by
    rw [ha3, h6]
    calc K * T ^ (3 * η) * J ≤ (c * T ^ η) * T ^ (3 * η) * (c * T ^ (2 * η)) := by gcongr
      _ = c ^ 2 * (T ^ η * T ^ (3 * η) * T ^ (2 * η)) := by ring
  have hnear : R * (2 * a + 1) * (X + 1) ^ 2 ≤ 12 * T ^ (6 * η) * X * (R * X) := by
    have e1 : 2 * a + 1 ≤ 3 * T ^ (6 * η) := by linarith
    have e2 : (X + 1) ^ 2 ≤ 4 * X ^ 2 := by nlinarith
    calc R * (2 * a + 1) * (X + 1) ^ 2 ≤ R * (3 * T ^ (6 * η)) * (4 * X ^ 2) := by gcongr
      _ = 12 * T ^ (6 * η) * X * (R * X) := by ring
  have hfar : K * (16 * C₁ * X * a ^ 3 * J * β) ≤ 16 * C₁ * c ^ 2 * T ^ (6 * η) * X * β := by
    have e : K * (16 * C₁ * X * a ^ 3 * J * β) = (K * a ^ 3 * J) * (16 * C₁ * X * β) := by ring
    rw [e]
    calc (K * a ^ 3 * J) * (16 * C₁ * X * β) ≤ (c ^ 2 * T ^ (6 * η)) * (16 * C₁ * X * β) :=
          mul_le_mul_of_nonneg_right hKJ (by positivity)
      _ = 16 * C₁ * c ^ 2 * T ^ (6 * η) * X * β := by ring
  have hone : R ^ 2 * (C₁ * X ^ 2 * (1 / T)) ≤ 2 * C₁ * T ^ (6 * η) * X * (R * X) := by
    have e1 : R ^ 2 * (1 / T) ≤ 2 * R := by
      rw [sq, mul_assoc, mul_one_div]
      have : R / T ≤ 2 := by rw [div_le_iff₀ hTpos]; linarith
      nlinarith
    calc R ^ 2 * (C₁ * X ^ 2 * (1 / T)) = C₁ * X ^ 2 * (R ^ 2 * (1 / T)) := by ring
      _ ≤ C₁ * X ^ 2 * (2 * R) := by gcongr
      _ ≤ C₁ * X ^ 2 * (2 * R) * T ^ (6 * η) := le_mul_of_one_le_right (by positivity) hT6
      _ = 2 * C₁ * T ^ (6 * η) * X * (R * X) := by ring
  have h1 : 0 ≤ (12 + 2 * C₁) * T ^ (6 * η) * X * β := by positivity
  have h2 : 0 ≤ 16 * C₁ * c ^ 2 * T ^ (6 * η) * X * (R * X) := by positivity
  have e : (12 + 2 * C₁ + 16 * C₁ * c ^ 2) * T ^ (6 * η) * X * (R * X + β) =
      12 * T ^ (6 * η) * X * (R * X) + 2 * C₁ * T ^ (6 * η) * X * (R * X) +
        16 * C₁ * c ^ 2 * T ^ (6 * η) * X * β + (12 + 2 * C₁) * T ^ (6 * η) * X * β +
        16 * C₁ * c ^ 2 * T ^ (6 * η) * X * (R * X) := by ring
  rw [e]
  linarith

-- Bound for the double sum of the smoothly weighted sums at one scale.
private lemma sum_norm_sq_weightSqSum_le {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X T T₀ β : ℝ) (𝒯 : Finset ℝ), 1 ≤ X → X ≤ T → 4 ≤ T →
      (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) → Separated 𝒯 1 → 0 ≤ β →
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ 2 * T ^ (1 + η) / X →
        diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) ≤ K * β) →
      ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖weightSqSum X (t₁ - t₂)‖ ^ 2 ≤
        C * T ^ (6 * η) * X * (𝒯.card * X + β) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_sq_weightSqSum_le hη
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 ≤ 1 / (η * Real.log 2) + 1 := by positivity
  refine ⟨12 + 2 * C₁ + 16 * C₁ * (1 / (η * Real.log 2) + 1) ^ 2, by positivity, ?_⟩
  intro X T T₀ β 𝒯 hX hXT hT4 h𝒯 hsep hβ0 hβ
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have ha1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hR : (𝒯.card : ℝ) ≤ 2 * T := by
    have := card_le_add_one_of_separated (by linarith) h𝒯 hsep
    linarith
  have hdiff : ∀ p ∈ 𝒯 ×ˢ 𝒯, |p.1 - p.2| ≤ T := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    have e1 := h𝒯 p.1 h1
    have e2 := h𝒯 p.2 h2
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hMk := cutoff_bounds hη hX hT4 rfl hη2
  rw [← sum_product' (f := fun t₁ t₂ : ℝ => ‖weightSqSum X (t₁ - t₂)‖ ^ 2),
    ← sum_filter_add_sum_filter_not (𝒯 ×ˢ 𝒯) (fun p : ℝ × ℝ => |p.1 - p.2| < T ^ η)]
  have hnear : ∑ p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => |p.1 - p.2| < T ^ η),
      ‖weightSqSum X (p.1 - p.2)‖ ^ 2 ≤ 𝒯.card * (2 * T ^ η + 1) * (X + 1) ^ 2 := by
    calc ∑ p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => |p.1 - p.2| < T ^ η),
          ‖weightSqSum X (p.1 - p.2)‖ ^ 2
        ≤ ∑ _p ∈ (𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => |p.1 - p.2| < T ^ η), (X + 1) ^ 2 :=
          sum_le_sum fun p _ =>
            pow_le_pow_left₀ (norm_nonneg _) (norm_weightSqSum_le_add_one hX _) 2
      _ = (((𝒯 ×ˢ 𝒯).filter (fun p : ℝ × ℝ => |p.1 - p.2| < T ^ η)).card : ℝ) *
          (X + 1) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 𝒯.card * (2 * T ^ η + 1) * (X + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (card_near_le 𝒯 hsep (by linarith)) (by positivity)
  have hfar := far_pairs_le 𝒯 hη hX hXT hβ0 hC₁0 hC₁ hdiff hMk hβ
  have hK : (((Nat.log 2 ⌊T / T ^ η⌋₊ + 1 : ℕ) : ℝ)) ≤ (1 / (η * Real.log 2) + 1) * T ^ η := by
    have h2 : Nat.log 2 ⌊T / T ^ η⌋₊ ≤ Nat.log 2 ⌊T⌋₊ :=
      Nat.log_mono_right (Nat.floor_le_floor (div_le_self hTpos.le ha1))
    have h3 := log_two_floor_le hη hT1
    have : ((Nat.log 2 ⌊T / T ^ η⌋₊ : ℕ) : ℝ) ≤ ((Nat.log 2 ⌊T⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast
    linarith
  have hJ : ((Nat.log 2 ⌊T ^ 2⌋₊ : ℕ) : ℝ) + 1 ≤ (1 / (η * Real.log 2) + 1) * T ^ (2 * η) := by
    have h3 := log_two_floor_le hη (show 1 ≤ T ^ 2 by nlinarith)
    have e : (T ^ 2) ^ η = T ^ (2 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTpos.le]
      norm_num
    rwa [e] at h3
  have halg := scale_algebra hη hT1 hX (Nat.cast_nonneg _) hR rfl hβ0 hC₁0 hc0
    (by positivity) hK hJ
  linarith

/-! ### Majorizing a block by the smooth weights -/

private lemma diffSum_weight_eq (𝒯 : Finset ℝ) (X : ℝ) :
    diffSum 𝒯 (Icc ⌈X⌉₊ ⌊2 * X⌋₊) (fun n => ((weight ((n : ℝ) / X) ^ 2 : ℝ) : ℂ)) =
      ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖weightSqSum X (t₁ - t₂)‖ ^ 2 := by
  simp only [diffSum, weightSqSum, Complex.ofReal_sub]

-- A set of integers inside the plateau `[6X/5, 9X/5]` of `w(·/X)`.
private lemma diffSum_le_weight (𝒯 : Finset ℝ) {s : Finset ℕ} {X : ℝ} (hX : 0 < X)
    (hs : ∀ n ∈ s, 6 / 5 * X ≤ n ∧ (n : ℝ) ≤ 9 / 5 * X) :
    diffSum 𝒯 s (fun _ => 1) ≤ ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖weightSqSum X (t₁ - t₂)‖ ^ 2 := by
  rw [← diffSum_weight_eq]
  refine diffSum_le_of_norm_le (c := fun n => weight ((n : ℝ) / X) ^ 2) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := hs n hn
    rw [mem_Icc]
    exact ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
  · intro n hn
    have h1 := (mem_Icc.mp hn).1
    have h : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr hX
    omega
  · intro n hn
    obtain ⟨h1, h2⟩ := hs n hn
    have hw : weight ((n : ℝ) / X) = 1 := by
      refine weight_eq_one ⟨?_, ?_⟩
      · rw [le_div_iff₀ hX]; linarith
      · rw [div_le_iff₀ hX]; linarith
    rw [norm_one, hw, one_pow]
  · intro n _
    positivity

-- The block `[L, 2L]` inside the plateaus at the scales `5L/6` and `5L/4`.
private lemma diffSum_block_le_weight (𝒯 : Finset ℝ) (L : ℕ) (hL : 1 ≤ L) :
    diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ≤
      2 * ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖weightSqSum (5 * L / 6) (t₁ - t₂)‖ ^ 2 +
      2 * ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖weightSqSum (5 * L / 4) (t₁ - t₂)‖ ^ 2 := by
  have he : Icc L (2 * L) = Icc L (3 * L / 2) ∪ Ioc (3 * L / 2) (2 * L) := by
    ext n
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint (Icc L (3 * L / 2)) (Ioc (3 * L / 2) (2 * L)) := by
    rw [disjoint_left]
    intro n h1 h2
    simp only [mem_Icc, mem_Ioc] at h1 h2
    omega
  rw [he]
  refine (diffSum_union_le 𝒯 hd _).trans ?_
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have e1 := diffSum_le_weight 𝒯 (X := 5 * L / 6) (s := Icc L (3 * L / 2)) (by positivity)
    fun n hn => by
      rw [mem_Icc] at hn
      have h1 : (L : ℝ) ≤ n := by exact_mod_cast hn.1
      have h2 : 2 * (n : ℝ) ≤ 3 * L := by exact_mod_cast (show 2 * n ≤ 3 * L by omega)
      constructor <;> linarith
  have e2 := diffSum_le_weight 𝒯 (X := 5 * L / 4) (s := Ioc (3 * L / 2) (2 * L)) (by positivity)
    fun n hn => by
      rw [mem_Ioc] at hn
      have h1 : 3 * (L : ℝ) ≤ 2 * n := by exact_mod_cast (show 3 * L ≤ 2 * n by omega)
      have h2 : (n : ℝ) ≤ 2 * L := by exact_mod_cast hn.2
      constructor <;> linarith
  linarith

/-! ### The reflection bound -/

/-- **Reflection of double sums over difference sets.** For every $\eta \in (0, 1/2]$ there is
$C \ge 0$ such that the following holds for every real $T \ge 4$ and every $1$-separated finite
set $\mathcal T$ contained in an interval of length $T$. Write
$S(K) = \sum_{t_1, t_2 \in \mathcal T} |\sum_{K \le n \le 2K} n^{i(t_1 - t_2)}|^2$. If $L \ge 2$
is an integer with $5L/4 \le T$ and $\beta$ bounds $S(K)/K$ for all integers
$1 \le K \le 3T^{1 + \eta}/L$, then $S(L)/L \le C T^{6\eta} (|\mathcal T| L + \beta)$. -/
public theorem exists_diffSum_block_le_reflect {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T T₀ β : ℝ) (𝒯 : Finset ℝ), 4 ≤ T →
      (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) → Separated 𝒯 1 → ∀ L : ℕ, 2 ≤ L →
      5 * (L : ℝ) / 4 ≤ T →
      (∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ 3 * T ^ (1 + η) / L →
        diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) / K ≤ β) →
      diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) / L ≤ C * T ^ (6 * η) * (𝒯.card * L + β) := by
  obtain ⟨C₇, hC₇0, hC₇⟩ := sum_norm_sq_weightSqSum_le hη hη2
  refine ⟨7 * C₇, by positivity, fun T T₀ β 𝒯 hT4 h𝒯 hsep L hL2 hLT hβ => ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hTpos : 0 < T := by linarith
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hLpos : (0 : ℝ) < L := by linarith
  have hTη : T ≤ T ^ (1 + η) := by
    have := Real.rpow_le_rpow_of_exponent_le hT1 (show (1 : ℝ) ≤ 1 + η by linarith)
    rwa [Real.rpow_one] at this
  have hβ0 : 0 ≤ β := by
    have h1 : ((1 : ℕ) : ℝ) ≤ 3 * T ^ (1 + η) / L := by
      rw [Nat.cast_one, le_div_iff₀ hLpos]
      linarith
    refine le_trans ?_ (hβ 1 le_rfl h1)
    exact div_nonneg (diffSum_nonneg _ _ _) (by positivity)
  have hβX : ∀ X : ℝ, 5 * L / 6 ≤ X → ∀ K : ℕ, 1 ≤ K → (K : ℝ) ≤ 2 * T ^ (1 + η) / X →
      diffSum 𝒯 (Icc K (2 * K)) (fun _ => 1) ≤ K * β := by
    intro X hX K hK hKX
    have hXpos : 0 < X := by linarith
    have hK' : (K : ℝ) ≤ 3 * T ^ (1 + η) / L := by
      refine hKX.trans ?_
      rw [div_le_div_iff₀ hXpos hLpos]
      have : 0 ≤ T ^ (1 + η) := by positivity
      nlinarith
    have h := hβ K hK hK'
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    rw [div_le_iff₀ hKpos] at h
    linarith
  have h1 := hC₇ (5 * L / 6) T T₀ β 𝒯 (by linarith) (by linarith) hT4 h𝒯 hsep hβ0
    (hβX _ le_rfl)
  have h2 := hC₇ (5 * L / 4) T T₀ β 𝒯 (by linarith) (by linarith) hT4 h𝒯 hsep hβ0
    (hβX _ (by linarith))
  have h3 := diffSum_block_le_weight 𝒯 L (by omega)
  rw [div_le_iff₀ hLpos]
  have hQ : 0 ≤ C₇ * T ^ (6 * η) := by positivity
  have hA : 0 ≤ C₇ * T ^ (6 * η) * ((𝒯.card : ℝ) * L ^ 2) := by positivity
  have hB : 0 ≤ C₇ * T ^ (6 * η) * (L * β) := by positivity
  linarith

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
