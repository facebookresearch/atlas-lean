/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.StatementsAnalytic
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.ApproxFunctionalEquation
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.GramPoisson
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.KeyPropAssemblyAuxHuxley
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.TwoTailAux

/-!
# The bound for the piece $S_2$

This file proves the bound for the piece $S_2$ of the cubic trace of the Gram kernel,
[Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 6.1)][guth2024largevalues]: for every natural $k \ge 1$,
$$|S_2| \lessapprox N^2 |W|^2 + T N |W|^{2 - 1/k} + N^2 |W|^{2 - 3/(4k)} T^{1/(2k)},$$
from the approximate functional equation (Lemma 6.2) and Heath-Brown's double sum bound
(Theorem 1.6); since the approximate functional equation is proved, the bound follows from
Heath-Brown's bound alone.

The three cyclic triple sums making up $S_2$ are equal after relabelling. In each, the factor
$g_0(t_3 - t_1) = N \hat h_{t_3 - t_1}(0)$ is negligible unless $t_1 = t_3$, and the diagonal
$t_1 = t_3$ is bounded by $N \sum_{t_1, t_2} |g'(t_1 - t_2)|^2$, using
$2 |g'(s)| |g'(-s)| \le |g'(s)|^2 + |g'(-s)|^2$ in place of the conjugation identity
$g'(-s) = \overline{g'(s)}$. The pair $t_1 = t_2$ is negligible; for $t_1 \ne t_2$ the
difference lies in a dyadic range $2^i \le |t_1 - t_2| < 2^{i + 1}$, on which the approximate
functional equation with the cutoff $2 T^{\eta} 2^i / N$ and the Cauchy–Schwarz inequality in the
shift $u$ bound $|g'(t_1 - t_2)|^2$ by $2^{-i}$ times the mean square of a Dirichlet polynomial
of length about $2^i / N$. Summing over all pairs, the moment bound proved from Heath-Brown's
theorem (by Hölder's inequality and the divisor bound) applies for each shift $u$.

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*][guth2024largevalues]
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset MeasureTheory
open scoped FourierTransform

/-! ### Symmetry -/

private lemma tripleSum_rotate (W : Finset ℝ) (f g h : ℝ → ℂ) :
    tripleSum W f g h = tripleSum W h f g := by
  unfold tripleSum
  refine ((sum_congr rfl fun _ _ => sum_comm).trans sum_comm).trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma cubicPiece2_eq (N : ℕ) (W : Finset ℝ) :
    cubicPiece2 N W = 3 * tripleSum W (gramTail N) (gramTail N) (gramMain N) := by
  unfold cubicPiece2
  rw [tripleSum_rotate W (gramTail N) (gramMain N) (gramTail N),
    tripleSum_rotate W (gramMain N) (gramTail N) (gramTail N),
    tripleSum_rotate W (gramTail N) (gramMain N) (gramTail N)]
  ring

/-! ### The Cauchy–Schwarz inequality on an interval -/

private lemma sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    (∫ u in a..b, f u) ^ 2 ≤ (b - a) * ∫ u in a..b, f u ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set I₁ := ∫ u in a..b, f u with hI₁
  set I₂ := ∫ u in a..b, f u ^ 2 with hI₂
  set c := I₁ / (b - a) with hc
  have hba : 0 < b - a := sub_pos.mpr hlt
  have key : ∫ u in a..b, 2 * c * f u ≤ ∫ u in a..b, (f u ^ 2 + c ^ 2) :=
    intervalIntegral.integral_mono_on hab ((continuous_const.mul hf).intervalIntegrable _ _)
      (((hf.pow 2).add continuous_const).intervalIntegrable _ _)
      fun u _ => by nlinarith [sq_nonneg (f u - c)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((by fun_prop : Continuous fun u => f u ^ 2).intervalIntegrable a b)
    ((by fun_prop : Continuous fun _ : ℝ => c ^ 2).intervalIntegrable a b),
    intervalIntegral.integral_const, smul_eq_mul] at key
  have h1 : 2 * c * I₁ = 2 * (I₁ ^ 2 / (b - a)) := by
    rw [hc]
    ring
  have h2 : (b - a) * c ^ 2 = I₁ ^ 2 / (b - a) := by
    rw [hc]
    field_simp
  rw [h1, h2] at key
  have h3 : I₁ ^ 2 / (b - a) ≤ I₂ := by linarith
  rw [div_le_iff₀ hba] at h3
  linarith

/-! ### Mean squares of shifted Dirichlet polynomials -/

private lemma continuous_norm_sq_dirichlet (L : ℕ) (t : ℝ) :
    Continuous fun u : ℝ => ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (t + u)))‖ ^ 2 := by
  refine (continuous_norm.comp (continuous_finsetSum _ fun m hm => ?_)).pow 2
  refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
  exact Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega)

private lemma sum_norm_sq_shift_le (hH : HeathBrownBound) (k : ℕ) (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (T T₀ u : ℝ) (W : Finset ℝ),
      1 ≤ T → (L : ℝ) ≤ T ^ 2 → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2 ≤
        C * T ^ δ * ((W.card : ℝ) ^ 2 * L + (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (L : ℝ) ^ 2 +
          (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L) := by
  obtain ⟨C, hC0, hC⟩ := sum_norm_sq_dirichlet_diff_le hH k hk hδ
  refine ⟨C, hC0, fun L T T₀ u W hT hL hW hsep => ?_⟩
  set a : ℕ → ℂ := fun m => (m : ℂ) ^ (-(I * u)) with ha
  have ha1 : ∀ m, ‖a m‖ ≤ 1 := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [ha, Nat.cast_zero]
      rcases eq_or_ne (-(I * (u : ℂ))) 0 with h | h
      · rw [h, cpow_zero, norm_one]
      · rw [zero_cpow h, norm_zero]
        exact zero_le_one
    · simp only [ha]
      rw [norm_natCast_cpow_of_pos hm]
      simp
  refine le_trans (le_of_eq ?_) (hC L a T T₀ W hT hL ha1 hW hsep)
  rw [sum_comm]
  refine sum_congr rfl fun t₂ _ => sum_congr rfl fun t₁ _ => ?_
  congr 2
  refine sum_congr rfl fun m hm => ?_
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega)
  simp only [ha]
  rw [← cpow_add _ _ hm0]
  congr 1
  push_cast
  ring

/-! ### The approximate functional equation on a dyadic range -/

-- The hypothesis is the approximate functional equation as it is stated, where the error term
-- `CA * T ^ (-100)` lies inside the integral over the shift.
private lemma norm_sq_tail_le_of_dyadic {ε η CA : ℝ} (hη1 : η ≤ 1)
    (hCA : ∀ (X T t M : ℝ), 1 ≤ X → X ≤ T → T ^ ε ≤ |t| → |t| ≤ T → T ^ η * |t| / X ≤ M →
      M ≤ T ^ 2 →
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X)‖ ≤
        CA * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ η)..(T ^ η),
          (‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ + CA * T ^ (-100 : ℝ)))
    {N : ℕ} {T t : ℝ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ T) (hTt : T ^ ε ≤ |t|) (htT : |t| ≤ T)
    {i : ℕ} (hi₁ : (2 : ℝ) ^ i ≤ |t|) (hi₂ : |t| < 2 * 2 ^ i) :
    ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ ^ 2 ≤
      4 * CA ^ 2 * T ^ η / 2 ^ i * (∫ u in (-T ^ η)..(T ^ η),
        ‖∑ m ∈ Icc 1 ⌊min (2 * T ^ η * 2 ^ i / N) (T ^ 2)⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ ^ 2) +
      8 * CA ^ 4 * T ^ (-198 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have ht0 : 0 < |t| := lt_of_lt_of_le (by positivity) hi₁
  have hU0 : 0 ≤ T ^ η := by positivity
  have hUT : T ^ η ≤ T := by
    calc T ^ η ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 hη1
      _ = T := Real.rpow_one T
  set M := min (2 * T ^ η * 2 ^ i / N) (T ^ 2) with hM
  have hM₁ : T ^ η * |t| / N ≤ M := by
    refine le_min ?_ ?_
    · exact div_le_div_of_nonneg_right (by nlinarith) hNpos.le
    · rw [div_le_iff₀ hNpos]
      calc T ^ η * |t| ≤ T * T := mul_le_mul hUT htT (abs_nonneg _) hT0.le
        _ ≤ T ^ 2 * N := by nlinarith
  have hc : Continuous fun u : ℝ => ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ := by
    refine continuous_norm.comp (continuous_finsetSum _ fun m hm => ?_)
    refine Continuous.const_cpow (by fun_prop) (Or.inl ?_)
    exact Nat.cast_ne_zero.mpr (by have := (mem_Icc.mp hm).1; omega)
  have h := hCA N T t M hN1 hNT hTt htT hM₁ (min_le_right _ _)
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    smul_eq_mul] at h
  set F := ∫ (u : ℝ) in (-T ^ η)..(T ^ η), ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖
    with hF
  set G := ∫ (u : ℝ) in (-T ^ η)..(T ^ η),
    ‖∑ m ∈ Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ ^ 2 with hG
  set x := ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ with hx
  set p := |t| ^ (-(1 : ℝ) / 2) with hp
  have hF0 : 0 ≤ F :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ => norm_nonneg _
  have hFG : F ^ 2 ≤ 2 * T ^ η * G := by
    have := sq_intervalIntegral_le hc (by linarith : -T ^ η ≤ T ^ η)
    calc F ^ 2 ≤ (T ^ η - -T ^ η) * G := this
      _ = 2 * T ^ η * G := by ring
  have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
  have hp0 : 0 ≤ p := by positivity
  have hsq : p ^ 2 ≤ 1 / 2 ^ i := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by positivity) hi₁
  have hsq1 : p ^ 2 ≤ 1 := hsq.trans (by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num))
  have hT200 : (T ^ η) ^ 2 * (T ^ (-100 : ℝ)) ^ 2 ≤ T ^ (-198 : ℝ) := by
    calc (T ^ η) ^ 2 * (T ^ (-100 : ℝ)) ^ 2 ≤ T ^ 2 * (T ^ (-100 : ℝ)) ^ 2 := by gcongr
      _ = T ^ (-198 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hT0.le,
          ← Real.rpow_add hT0]
        norm_num
  have hx0 : 0 ≤ x := norm_nonneg _
  have h' : x ≤ CA * p * F + 2 * CA ^ 2 * p * T ^ η * T ^ (-100 : ℝ) := by
    calc x ≤ CA * p * (F + (T ^ η - -T ^ η) * (CA * T ^ (-100 : ℝ))) := h
      _ = CA * p * F + 2 * CA ^ 2 * p * T ^ η * T ^ (-100 : ℝ) := by ring
  calc x ^ 2 ≤ (CA * p * F + 2 * CA ^ 2 * p * T ^ η * T ^ (-100 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hx0 h' 2
    _ ≤ 2 * CA ^ 2 * p ^ 2 * F ^ 2 +
        8 * CA ^ 4 * p ^ 2 * ((T ^ η) ^ 2 * (T ^ (-100 : ℝ)) ^ 2) := by
        nlinarith [sq_nonneg (CA * p * F - 2 * CA ^ 2 * p * T ^ η * T ^ (-100 : ℝ))]
    _ ≤ 2 * CA ^ 2 * (1 / 2 ^ i) * (2 * T ^ η * G) + 8 * CA ^ 4 * 1 * T ^ (-198 : ℝ) := by
        gcongr
    _ = 4 * CA ^ 2 * T ^ η / 2 ^ i * G + 8 * CA ^ 4 * T ^ (-198 : ℝ) := by ring

/-! ### Reduction to the square of the tail of the Gram kernel -/

private lemma norm_tripleSum_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ), 1 ≤ N → (N : ℝ) ≤ T →
      (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
      ‖tripleSum W (gramTail N) (gramTail N) (gramMain N)‖ ≤
        (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2 +
        C * (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 := by
  obtain ⟨Cd, hCd⟩ := fourier_hFun_decay_time ⌈2 / ε⌉₊
  obtain ⟨C1, hC1⟩ := norm_tsum_fourier_hFun_ne_zero_le 0
  have hC10 : 0 ≤ C1 := by
    have h := hC1 1 le_rfl 0
    simp only [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨2 * |Cd| * C1 ^ 2, by positivity, fun N T T₀ W hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  have hsep1 : Separated W 1 := fun s hs t ht hst => hTε.trans (hsep s hs t ht hst)
  set w : ℝ := (W.card : ℝ) with hw
  have hw2 : w ≤ 2 * T :=
    (card_le_add_one_of_separated hT0.le hW hsep1).trans (by linarith)
  have hw0 : 0 ≤ w := by positivity
  set x : ℝ → ℝ := fun s => ‖gramTail N s‖ with hx
  have hx0 : ∀ s, 0 ≤ x s := fun s => norm_nonneg _
  have hxle : ∀ s, x s ≤ N * C1 := by
    intro s
    simp only [hx]
    rw [norm_gramTail]
    have h := hC1 N hN s
    simp only [pow_zero, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (by positivity)
  set E := (N : ℝ) * |Cd| * T ^ (-2 : ℝ) with hE
  have hE0 : 0 ≤ E := by positivity
  have hg0 : ∀ t₁ ∈ W, ∀ t₃ ∈ W,
      ‖gramMain N (t₃ - t₁)‖ ≤ (if t₃ = t₁ then (N : ℝ) else 0) + E := by
    intro t₁ h₁ t₃ h₃
    have hgm : ‖gramMain N (t₃ - t₁)‖ = N * ‖𝓕 (hFun (t₃ - t₁)) 0‖ := by
      rw [gramMain, norm_mul, Complex.norm_natCast]
    rw [hgm]
    split_ifs with h
    · have := norm_fourier_hFun_le (t₃ - t₁) 0
      nlinarith
    · have hsep' := hsep t₃ h₃ t₁ h₁ h
      have hd := hCd (t₃ - t₁) 0
      rw [abs_zero, add_zero, one_pow, mul_one] at hd
      have hj : (2 : ℝ) ≤ ε * ⌈2 / ε⌉₊ := by
        have := Nat.le_ceil (2 / ε)
        rw [div_le_iff₀ hε] at this
        linarith
      have hTj : T ^ (2 : ℝ) ≤ |t₃ - t₁| ^ ⌈2 / ε⌉₊ := by
        calc T ^ (2 : ℝ) ≤ T ^ (ε * ⌈2 / ε⌉₊) := Real.rpow_le_rpow_of_exponent_le hT1 hj
          _ = (T ^ ε) ^ ⌈2 / ε⌉₊ := Real.rpow_mul_natCast hT0.le _ _
          _ ≤ |t₃ - t₁| ^ ⌈2 / ε⌉₊ := pow_le_pow_left₀ (by positivity) hsep' _
      have hT2 : 0 < T ^ (2 : ℝ) := by positivity
      have hF : ‖𝓕 (hFun (t₃ - t₁)) 0‖ ≤ |Cd| * T ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hT0.le, ← div_eq_mul_inv, le_div_iff₀ hT2]
        calc ‖𝓕 (hFun (t₃ - t₁)) 0‖ * T ^ (2 : ℝ)
            ≤ ‖𝓕 (hFun (t₃ - t₁)) 0‖ * |t₃ - t₁| ^ ⌈2 / ε⌉₊ := by gcongr
          _ ≤ Cd := hd
          _ ≤ |Cd| := le_abs_self Cd
      calc (N : ℝ) * ‖𝓕 (hFun (t₃ - t₁)) 0‖ ≤ N * (|Cd| * T ^ (-2 : ℝ)) := by gcongr
        _ = 0 + E := by rw [hE]; ring
  -- the bound on the diagonal `t₁ = t₃`
  have hdiag : ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) * x (t₂ - t₁) ≤
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) ^ 2 := by
    have hswap : ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₂ - t₁) ^ 2 = ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) ^ 2 :=
      sum_comm
    calc ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) * x (t₂ - t₁)
        ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, (x (t₁ - t₂) ^ 2 / 2 + x (t₂ - t₁) ^ 2 / 2) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => by
            nlinarith [sq_nonneg (x (a - b) - x (b - a))]
      _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) ^ 2) / 2 +
          (∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₂ - t₁) ^ 2) / 2 := by
          simp only [sum_add_distrib, sum_div]
      _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) ^ 2 := by
          rw [hswap]
          ring
  -- the off-diagonal terms
  have hoff : ∀ t₁ ∈ W, ∀ t₂ ∈ W, ∑ t₃ ∈ W, x (t₁ - t₂) * x (t₂ - t₃) ≤ w * (N * C1) ^ 2 := by
    intro t₁ _ t₂ _
    calc ∑ t₃ ∈ W, x (t₁ - t₂) * x (t₂ - t₃) ≤ ∑ _t₃ ∈ W, (N * C1) * (N * C1) :=
          sum_le_sum fun _ _ => mul_le_mul (hxle _) (hxle _) (hx0 _) (by positivity)
      _ = w * (N * C1) ^ 2 := by
          rw [sum_const, nsmul_eq_mul, hw]
          ring
  have hsq : ∀ s, x s ^ 2 = (N : ℝ) ^ 2 *
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun s) ((m : ℤ) * N)‖ ^ 2 := by
    intro s
    simp only [hx]
    rw [norm_gramTail]
    ring
  have hNwT : (N : ℝ) * w * T ^ (-2 : ℝ) ≤ 2 := by
    have hTT : T ^ (-2 : ℝ) * T ^ 2 = 1 := by
      rw [Real.rpow_neg hT0.le, Real.rpow_two]
      field_simp
    calc (N : ℝ) * w * T ^ (-2 : ℝ) ≤ T * (2 * T) * T ^ (-2 : ℝ) := by gcongr
      _ = 2 * (T ^ (-2 : ℝ) * T ^ 2) := by ring
      _ = 2 := by rw [hTT, mul_one]
  calc ‖tripleSum W (gramTail N) (gramTail N) (gramMain N)‖
      ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
          x (t₁ - t₂) * x (t₂ - t₃) * ‖gramMain N (t₃ - t₁)‖ := by
        unfold tripleSum
        refine (norm_sum_le _ _).trans (sum_le_sum fun t₁ _ => (norm_sum_le _ _).trans
          (sum_le_sum fun t₂ _ => (norm_sum_le _ _).trans (le_of_eq
            (sum_congr rfl fun t₃ _ => ?_))))
        rw [norm_mul, norm_mul]
    _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ t₃ ∈ W,
          x (t₁ - t₂) * x (t₂ - t₃) * ((if t₃ = t₁ then (N : ℝ) else 0) + E) :=
        sum_le_sum fun t₁ h₁ => sum_le_sum fun t₂ _ => sum_le_sum fun t₃ h₃ =>
          mul_le_mul_of_nonneg_left (hg0 t₁ h₁ t₃ h₃) (mul_nonneg (hx0 _) (hx0 _))
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, (x (t₁ - t₂) * x (t₂ - t₁) * N +
          E * ∑ t₃ ∈ W, x (t₁ - t₂) * x (t₂ - t₃)) := by
        refine sum_congr rfl fun t₁ h₁ => sum_congr rfl fun t₂ _ => ?_
        simp only [mul_add, sum_add_distrib]
        congr 1
        · rw [sum_eq_single t₁ (fun b _ hb => by simp only [hb, ↓reduceIte, mul_zero])
            (fun h => absurd h₁ h)]
          simp only [↓reduceIte]
        · rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ t₁ ∈ W, ∑ t₂ ∈ W, (x (t₁ - t₂) * x (t₂ - t₁) * N + E * (w * (N * C1) ^ 2)) :=
        sum_le_sum fun t₁ h₁ => sum_le_sum fun t₂ h₂ => by
          gcongr
          exact hoff t₁ h₁ t₂ h₂
    _ = N * ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) * x (t₂ - t₁) + w * w * (E * (w * (N * C1) ^ 2)) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul, ← hw]
        ring
    _ ≤ N * ∑ t₁ ∈ W, ∑ t₂ ∈ W, x (t₁ - t₂) ^ 2 + w * w * (E * (w * (N * C1) ^ 2)) := by
        gcongr
    _ = (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2 +
          |Cd| * C1 ^ 2 * (N : ℝ) ^ 2 * w ^ 2 * ((N : ℝ) * w * T ^ (-2 : ℝ)) := by
        simp only [hsq, ← mul_sum]
        rw [hE]
        ring
    _ ≤ (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2 +
          |Cd| * C1 ^ 2 * (N : ℝ) ^ 2 * w ^ 2 * 2 := by
        gcongr
    _ = _ := by ring

/-! ### The sum of the squares of the tails -/

-- The cutoff of the approximate functional equation on the dyadic range
-- `2 ^ i ≤ |t| < 2 ^ (i + 1)`.
private def tailCutoff (U T : ℝ) (N i : ℕ) : ℕ := ⌊min (2 * U * 2 ^ i / N) (T ^ 2)⌋₊

-- The mean square over the shifts `|u| ≤ U` of the Dirichlet polynomial with that cutoff.
private def shiftMeanSq (U T : ℝ) (N i : ℕ) (t : ℝ) : ℝ :=
  ∫ u in (-U)..U, ‖∑ m ∈ Icc 1 (tailCutoff U T N i), (m : ℂ) ^ (-(I * (t + u)))‖ ^ 2

-- The bound for the square of the tail at a difference in the dyadic range `i`.
private def pairBound (CA U T : ℝ) (N i : ℕ) (t : ℝ) : ℝ :=
  4 * CA ^ 2 * U / 2 ^ i * shiftMeanSq U T N i t + 8 * CA ^ 4 * T ^ (-198 : ℝ)

private lemma shiftMeanSq_nonneg {U : ℝ} (hU : 0 ≤ U) (T : ℝ) (N i : ℕ) (t : ℝ) :
    0 ≤ shiftMeanSq U T N i t :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity

private lemma pairBound_nonneg {U T : ℝ} (hU : 0 ≤ U) (hT : 0 < T) (CA : ℝ) (N i : ℕ) (t : ℝ) :
    0 ≤ pairBound CA U T N i t := by
  have := shiftMeanSq_nonneg hU T N i t
  unfold pairBound
  positivity

private lemma norm_sq_tail_le_sum {ε δ CA C0 : ℝ} (hε : 0 < ε) (hδ1 : δ / 4 ≤ 1)
    (hCA : ∀ (X T t M : ℝ), 1 ≤ X → X ≤ T → T ^ ε ≤ |t| → |t| ≤ T →
      T ^ (δ / 4) * |t| / X ≤ M → M ≤ T ^ 2 →
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * X)‖ ≤
        CA * |t| ^ (-(1 : ℝ) / 2) * ∫ u in (-T ^ (δ / 4))..(T ^ (δ / 4)),
          (‖∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (m : ℂ) ^ (-(I * (t + u)))‖ + CA * T ^ (-100 : ℝ)))
    (hC0 : ∀ (N : ℕ), 1 ≤ N → ∀ t : ℝ,
      ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun t) ((m : ℤ) * N)‖ * (N : ℝ) ^ 1 ≤ C0 * (1 + |t|) ^ 1)
    {N : ℕ} {T T₀ : ℝ} {W : Finset ℝ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W (T ^ ε))
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ W) (h₂ : t₂ ∈ W) :
    ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2 ≤
      C0 ^ 2 / (N : ℝ) ^ 2 +
        ∑ i ∈ range (Nat.log 2 ⌊T⌋₊ + 1), pairBound CA (T ^ (δ / 4)) T N i (t₁ - t₂) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  have hS0 : ∀ t, 0 ≤ ∑ i ∈ range (Nat.log 2 ⌊T⌋₊ + 1), pairBound CA (T ^ (δ / 4)) T N i t :=
    fun t => sum_nonneg fun i _ => pairBound_nonneg (by positivity) hT0 CA N i t
  by_cases h : t₁ = t₂
  · rw [h, sub_self]
    have h0 := hC0 N hN 0
    rw [abs_zero, add_zero, one_pow, mul_one, pow_one] at h0
    have h0' : ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun 0) ((m : ℤ) * N)‖ ≤ C0 / N := by
      rw [le_div_iff₀ hNpos]
      exact h0
    have := pow_le_pow_left₀ (norm_nonneg _) h0' 2
    rw [div_pow] at this
    linarith [hS0 0]
  have hTt := hsep t₁ h₁ t₂ h₂ h
  have htT : |t₁ - t₂| ≤ T := by
    have a₁ := hW t₁ h₁
    have a₂ := hW t₂ h₂
    rw [Set.mem_Icc] at a₁ a₂
    rw [abs_le]
    constructor <;> linarith
  have ht1 : 1 ≤ |t₁ - t₂| := hTε.trans hTt
  have hfl : ⌊|t₁ - t₂|⌋₊ ≠ 0 := (Nat.floor_pos.mpr ht1).ne'
  have hi₁ : (2 : ℝ) ^ (Nat.log 2 ⌊|t₁ - t₂|⌋₊) ≤ |t₁ - t₂| := by
    have h2 := Nat.pow_log_le_self 2 hfl
    calc (2 : ℝ) ^ (Nat.log 2 ⌊|t₁ - t₂|⌋₊) = ((2 ^ (Nat.log 2 ⌊|t₁ - t₂|⌋₊) : ℕ) : ℝ) := by
          push_cast
          rfl
      _ ≤ (⌊|t₁ - t₂|⌋₊ : ℝ) := by exact_mod_cast h2
      _ ≤ |t₁ - t₂| := Nat.floor_le (abs_nonneg _)
  have hi₂ : |t₁ - t₂| < 2 * 2 ^ (Nat.log 2 ⌊|t₁ - t₂|⌋₊) := by
    have h1 := Nat.lt_floor_add_one |t₁ - t₂|
    have h2 := Nat.lt_pow_succ_log_self (b := 2) one_lt_two ⌊|t₁ - t₂|⌋₊
    have h3 : ((⌊|t₁ - t₂|⌋₊ + 1 : ℕ) : ℝ) ≤
        ((2 ^ (Nat.log 2 ⌊|t₁ - t₂|⌋₊).succ : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    rw [pow_succ] at h3
    linarith
  have hiJ : Nat.log 2 ⌊|t₁ - t₂|⌋₊ ∈ range (Nat.log 2 ⌊T⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (Nat.floor_le_floor htT)))
  have h' := norm_sq_tail_le_of_dyadic hδ1 hCA hN hNT hTt htT hi₁ hi₂
  calc _ ≤ pairBound CA (T ^ (δ / 4)) T N (Nat.log 2 ⌊|t₁ - t₂|⌋₊) (t₁ - t₂) := h'
    _ ≤ ∑ i ∈ range (Nat.log 2 ⌊T⌋₊ + 1), pairBound CA (T ^ (δ / 4)) T N i (t₁ - t₂) :=
        single_le_sum (fun i _ => pairBound_nonneg (by positivity) hT0 CA N i _) hiJ
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

private lemma sum_shiftMeanSq_le {δ CM : ℝ} (k : ℕ)
    (hCM : ∀ (L : ℕ) (T T₀ u : ℝ) (W : Finset ℝ),
      1 ≤ T → (L : ℝ) ≤ T ^ 2 → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2 ≤
        CM * T ^ δ * ((W.card : ℝ) ^ 2 * L + (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (L : ℝ) ^ 2 +
          (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L))
    {U T T₀ : ℝ} {W : Finset ℝ} (N i : ℕ) (hU : 0 ≤ U) (hT : 1 ≤ T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W 1) :
    ∑ t₁ ∈ W, ∑ t₂ ∈ W, shiftMeanSq U T N i (t₁ - t₂) ≤
      2 * U * (CM * T ^ δ * ((W.card : ℝ) ^ 2 * (tailCutoff U T N i : ℝ) +
        (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (tailCutoff U T N i : ℝ) ^ 2 +
        (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) *
          (tailCutoff U T N i : ℝ))) := by
  have hLT : (tailCutoff U T N i : ℝ) ≤ T ^ 2 :=
    (Nat.floor_le (le_min (by positivity) (by positivity))).trans (min_le_right _ _)
  set L := tailCutoff U T N i with hL
  have hcont : ∀ t₁ t₂ : ℝ, Continuous fun u : ℝ =>
      ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2 :=
    fun t₁ t₂ => continuous_norm_sq_dirichlet L (t₁ - t₂)
  have e : ∫ u in (-U)..U, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
      ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2 =
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, shiftMeanSq U T N i (t₁ - t₂) := by
    rw [intervalIntegral.integral_finsetSum fun t₁ _ =>
      (continuous_finsetSum _ fun t₂ _ => hcont t₁ t₂).intervalIntegrable _ _]
    exact sum_congr rfl fun t₁ _ => intervalIntegral.integral_finsetSum fun t₂ _ =>
      (hcont t₁ t₂).intervalIntegrable _ _
  rw [← e]
  calc ∫ u in (-U)..U, ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2
      ≤ ∫ _u in (-U)..U, CM * T ^ δ * ((W.card : ℝ) ^ 2 * L +
          (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (L : ℝ) ^ 2 +
          (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L) :=
        intervalIntegral.integral_mono_on (by linarith)
          ((continuous_finsetSum _ fun t₁ _ => continuous_finsetSum _ fun t₂ _ =>
            hcont t₁ t₂).intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _)
          fun u _ => hCM L T T₀ u W hT hLT hW hsep
    _ = _ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

private lemma cube_div_mul_le {N T U w L : ℝ} (k i : ℕ) (hN : 0 < N) (hU : 1 ≤ U)
    (hw : 0 ≤ w) (hT : 0 ≤ T) (hL0 : 0 ≤ L) (hL : L ≤ 2 * U * 2 ^ i / N)
    (h2i : (2 : ℝ) ^ i ≤ T) :
    N ^ 3 / 2 ^ i * (w ^ 2 * L + w ^ ((2 : ℝ) - 1 / k) * L ^ 2 +
      w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L) ≤
      4 * U ^ 2 * (N ^ 2 * w ^ 2 + T * N * w ^ ((2 : ℝ) - 1 / k) +
        N ^ 2 * w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) := by
  have h2U : 2 * U ≤ 4 * U ^ 2 := by nlinarith
  have hN0 : N ≠ 0 := hN.ne'
  calc N ^ 3 / 2 ^ i * (w ^ 2 * L + w ^ ((2 : ℝ) - 1 / k) * L ^ 2 +
        w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L)
      ≤ N ^ 3 / 2 ^ i * (w ^ 2 * (2 * U * 2 ^ i / N) +
          w ^ ((2 : ℝ) - 1 / k) * (2 * U * 2 ^ i / N) ^ 2 +
          w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * (2 * U * 2 ^ i / N)) := by
        gcongr
    _ = (2 * U) * (N ^ 2 * w ^ 2) + 4 * U ^ 2 * (N * w ^ ((2 : ℝ) - 1 / k)) * 2 ^ i +
        (2 * U) * (N ^ 2 * w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) := by
        field_simp
        ring
    _ ≤ (4 * U ^ 2) * (N ^ 2 * w ^ 2) + 4 * U ^ 2 * (N * w ^ ((2 : ℝ) - 1 / k)) * T +
        (4 * U ^ 2) * (N ^ 2 * w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right h2U (by positivity))
          (mul_le_mul_of_nonneg_left h2i (by positivity)))
          (mul_le_mul_of_nonneg_right h2U (by positivity))
    _ = _ := by ring

private lemma pairBound_sum_algebra {N U Q w Mo Tg Gs E CA CM : ℝ} (i : ℕ) (hN : 0 < N)
    (hU : 0 ≤ U) (hCM : 0 ≤ CM) (hQ1 : 1 ≤ Q) (hTg0 : 0 ≤ Tg) (hU4 : U ^ 4 = Q)
    (hG : Gs ≤ 2 * U * (CM * Q * Mo)) (hMo : N ^ 3 / 2 ^ i * Mo ≤ 4 * U ^ 2 * Tg)
    (hNw : N ^ 2 * w ^ 2 ≤ Tg) (hNE : N * E ≤ 1) :
    N ^ 3 * (4 * CA ^ 2 * U / 2 ^ i * Gs + w * w * (8 * CA ^ 4 * E)) ≤
      (32 * CA ^ 2 * CM + 8 * CA ^ 4) * Q ^ 2 * Tg := by
  have hQ2 : 8 * CA ^ 4 * Tg ≤ 8 * CA ^ 4 * (Q ^ 2 * Tg) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hTg0 (one_le_pow₀ hQ1)) (by positivity)
  have s₁ := mul_le_mul_of_nonneg_left hG
    (by positivity : (0 : ℝ) ≤ 4 * CA ^ 2 * U / 2 ^ i * N ^ 3)
  have s₂ := mul_le_mul_of_nonneg_left hNE (by positivity : (0 : ℝ) ≤ 8 * CA ^ 4 * (N ^ 2 * w ^ 2))
  have hQ0 : 0 ≤ Q := by linarith
  calc N ^ 3 * (4 * CA ^ 2 * U / 2 ^ i * Gs + w * w * (8 * CA ^ 4 * E))
      = 4 * CA ^ 2 * U / 2 ^ i * N ^ 3 * Gs + 8 * CA ^ 4 * (N ^ 2 * w ^ 2) * (N * E) := by ring
    _ ≤ 4 * CA ^ 2 * U / 2 ^ i * N ^ 3 * (2 * U * (CM * Q * Mo)) +
        8 * CA ^ 4 * (N ^ 2 * w ^ 2) * 1 := add_le_add s₁ s₂
    _ = 8 * CA ^ 2 * CM * U ^ 2 * Q * (N ^ 3 / 2 ^ i * Mo) + 8 * CA ^ 4 * (N ^ 2 * w ^ 2) := by
        ring
    _ ≤ 8 * CA ^ 2 * CM * U ^ 2 * Q * (4 * U ^ 2 * Tg) + 8 * CA ^ 4 * Tg :=
        add_le_add (mul_le_mul_of_nonneg_left hMo (by positivity))
          (mul_le_mul_of_nonneg_left hNw (by positivity))
    _ = 32 * CA ^ 2 * CM * Q * U ^ 4 * Tg + 8 * CA ^ 4 * Tg := by ring
    _ ≤ 32 * CA ^ 2 * CM * Q * U ^ 4 * Tg + 8 * CA ^ 4 * (Q ^ 2 * Tg) := add_le_add le_rfl hQ2
    _ = (32 * CA ^ 2 * CM + 8 * CA ^ 4) * Q ^ 2 * Tg := by
        rw [hU4]
        ring

private lemma sum_pairBound_le {δ CA CM : ℝ} (k : ℕ) (hδ0 : 0 < δ) (hCM0 : 0 ≤ CM)
    (hCM : ∀ (L : ℕ) (T T₀ u : ℝ) (W : Finset ℝ),
      1 ≤ T → (L : ℝ) ≤ T ^ 2 → (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W 1 →
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, ‖∑ m ∈ Icc 1 L, (m : ℂ) ^ (-(I * (((t₁ - t₂ : ℝ) : ℂ) + u)))‖ ^ 2 ≤
        CM * T ^ δ * ((W.card : ℝ) ^ 2 * L + (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) * (L : ℝ) ^ 2 +
          (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) * L))
    {N : ℕ} {T T₀ : ℝ} {W : Finset ℝ} (hN : 1 ≤ N) (hNT : (N : ℝ) ≤ T)
    (hW : ∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) (hsep : Separated W 1) {i : ℕ}
    (h2i : (2 : ℝ) ^ i ≤ T) :
    (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W, pairBound CA (T ^ (δ / 4)) T N i (t₁ - t₂) ≤
      (32 * CA ^ 2 * CM + 8 * CA ^ 4) * (T ^ δ) ^ 2 * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
        T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
        (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hU1 : 1 ≤ T ^ (δ / 4) := Real.one_le_rpow hT1 (by positivity)
  have hQ1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ0.le
  have hU4 : (T ^ (δ / 4)) ^ 4 = T ^ δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
    congr 1
    push_cast
    ring
  have hG := sum_shiftMeanSq_le (U := T ^ (δ / 4)) k hCM N i (by positivity) hT1 hW hsep
  have hLX : (tailCutoff (T ^ (δ / 4)) T N i : ℝ) ≤ 2 * T ^ (δ / 4) * 2 ^ i / N :=
    (Nat.floor_le (le_min (by positivity) (by positivity))).trans (min_le_left _ _)
  have hMo := cube_div_mul_le k i hNpos hU1 (by positivity : (0 : ℝ) ≤ W.card) hT0.le
    (Nat.cast_nonneg _) hLX h2i
  have hNw : (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
      T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
      (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) := by
    have : 0 ≤ T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) := by positivity
    have : 0 ≤ (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) *
      T ^ ((1 : ℝ) / (2 * k)) := by positivity
    linarith
  have hNT198 : (N : ℝ) * T ^ (-198 : ℝ) ≤ 1 := by
    calc (N : ℝ) * T ^ (-198 : ℝ) ≤ T * T ^ (-198 : ℝ) := by gcongr
      _ = T ^ (-197 : ℝ) := by
        rw [show (-197 : ℝ) = 1 + -198 by norm_num, Real.rpow_add hT0, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
  have hBsum : ∑ t₁ ∈ W, ∑ t₂ ∈ W, pairBound CA (T ^ (δ / 4)) T N i (t₁ - t₂) =
      4 * CA ^ 2 * T ^ (δ / 4) / 2 ^ i *
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, shiftMeanSq (T ^ (δ / 4)) T N i (t₁ - t₂) +
        (W.card : ℝ) * (W.card : ℝ) * (8 * CA ^ 4 * T ^ (-198 : ℝ)) := by
    simp only [pairBound, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    ring
  rw [hBsum]
  exact pairBound_sum_algebra i hNpos (by positivity) hCM0 hQ1 (le_trans (by positivity) hNw)
    hU4 hG hMo hNw hNT198

private lemma sum_norm_sq_tail_le (hA : ApproxFunctionalEquation) (hH : HeathBrownBound) (k : ℕ)
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (T T₀ : ℝ) (W : Finset ℝ), 1 ≤ N → (N : ℝ) ≤ T →
      (∀ t ∈ W, t ∈ Set.Icc T₀ (T₀ + T)) → Separated W (T ^ ε) →
      (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2 ≤
        C * T ^ η * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 + T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
          (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) := by
  set δ := min η 1 / 3 with hδ
  have hδ0 : 0 < δ := by
    rw [hδ]
    exact div_pos (lt_min hη one_pos) (by norm_num)
  have hδη : 3 * δ ≤ η := by
    have := min_le_left η 1
    rw [hδ]
    linarith
  have hδ1 : δ / 4 ≤ 1 := by
    have := min_le_right η 1
    rw [hδ]
    linarith
  obtain ⟨CA, hCA⟩ := hA ε hε (δ / 4) (by positivity)
  obtain ⟨CM, hCM0, hCM⟩ := sum_norm_sq_shift_le hH k hk hδ0
  obtain ⟨CJ, hCJ0, hCJ⟩ := natLog_two_add_one_le_rpow hδ0
  obtain ⟨C0, hC0⟩ := norm_tsum_fourier_hFun_ne_zero_le 1
  have hC00 : 0 ≤ C0 := by
    have h := hC0 1 le_rfl 0
    rw [abs_zero, add_zero, one_pow, mul_one, Nat.cast_one, one_pow, mul_one] at h
    exact (norm_nonneg _).trans h
  refine ⟨C0 ^ 2 + CJ * (32 * CA ^ 2 * CM + 8 * CA ^ 4), by positivity,
    fun N T T₀ W hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hTε : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  have hsep1 : Separated W 1 := fun s hs t ht hst => hTε.trans (hsep s hs t ht hst)
  have hQ1 : 1 ≤ T ^ δ := Real.one_le_rpow hT1 hδ0.le
  have hpt := fun t₁ (h₁ : t₁ ∈ W) t₂ (h₂ : t₂ ∈ W) =>
    norm_sq_tail_le_sum hε hδ1 hCA hC0 hN hNT hW hsep h₁ h₂
  have hclass : ∀ i ∈ range (Nat.log 2 ⌊T⌋₊ + 1),
      (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W, pairBound CA (T ^ (δ / 4)) T N i (t₁ - t₂) ≤
        (32 * CA ^ 2 * CM + 8 * CA ^ 4) * (T ^ δ) ^ 2 * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 +
          T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
          (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k))) := by
    intro i hi
    have h2i : (2 : ℝ) ^ i ≤ T := by
      have hi' : i ≤ Nat.log 2 ⌊T⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hfl : ⌊T⌋₊ ≠ 0 := (Nat.floor_pos.mpr hT1).ne'
      have := (Nat.pow_le_pow_right (by norm_num : 0 < 2) hi').trans (Nat.pow_log_le_self 2 hfl)
      calc (2 : ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) := by
            push_cast
            rfl
        _ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast this
        _ ≤ T := Nat.floor_le hT0.le
    exact sum_pairBound_le k hδ0 hCM0 hCM hN hNT hW hsep1 h2i
  have hJ' : ((Nat.log 2 ⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ CJ * T ^ δ := by
    have hfl : 1 ≤ ⌊T⌋₊ := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hT1).ne'
    calc ((Nat.log 2 ⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ CJ * (⌊T⌋₊ : ℝ) ^ δ := hCJ _ hfl
      _ ≤ CJ * T ^ δ := by
          gcongr
          exact Nat.floor_le hT0.le
  have hQ3 : (T ^ δ) ^ 3 ≤ T ^ η := by
    calc (T ^ δ) ^ 3 = T ^ (δ * 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
          norm_num
      _ ≤ T ^ η := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  set J := Nat.log 2 ⌊T⌋₊ + 1 with hJ
  set Q := T ^ δ with hQ
  set w : ℝ := (W.card : ℝ) with hw
  set Tg := (N : ℝ) ^ 2 * w ^ 2 + T * N * w ^ ((2 : ℝ) - 1 / k) +
    (N : ℝ) ^ 2 * w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) with hTg
  set B := fun i t => pairBound CA (T ^ (δ / 4)) T N i t with hB
  have hTg0 : 0 ≤ Tg := by positivity
  have hNw' : (N : ℝ) * w ^ 2 ≤ Tg := by
    rw [hTg]
    have : 0 ≤ T * N * w ^ ((2 : ℝ) - 1 / k) := by positivity
    have : 0 ≤ (N : ℝ) ^ 2 * w ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) := by
      positivity
    have : (N : ℝ) * w ^ 2 ≤ (N : ℝ) ^ 2 * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have hswap : ∑ t₁ ∈ W, ∑ t₂ ∈ W, ∑ i ∈ range J, B i (t₁ - t₂) =
      ∑ i ∈ range J, ∑ t₁ ∈ W, ∑ t₂ ∈ W, B i (t₁ - t₂) :=
    (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
  calc (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
        ‖∑' m : {m : ℤ // m ≠ 0}, 𝓕 (hFun (t₁ - t₂)) ((m : ℤ) * N)‖ ^ 2
      ≤ (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          (C0 ^ 2 / (N : ℝ) ^ 2 + ∑ i ∈ range J, B i (t₁ - t₂)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t₁ h₁ => sum_le_sum fun t₂ h₂ =>
          hpt t₁ h₁ t₂ h₂) (by positivity)
    _ = C0 ^ 2 * ((N : ℝ) * w ^ 2) +
        ∑ i ∈ range J, (N : ℝ) ^ 3 * ∑ t₁ ∈ W, ∑ t₂ ∈ W, B i (t₁ - t₂) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← hw]
        rw [hswap, mul_add, mul_sum]
        congr 1
        field_simp
    _ ≤ C0 ^ 2 * Tg + ∑ _i ∈ range J, (32 * CA ^ 2 * CM + 8 * CA ^ 4) * Q ^ 2 * Tg :=
        add_le_add (mul_le_mul_of_nonneg_left hNw' (by positivity)) (sum_le_sum hclass)
    _ = C0 ^ 2 * Tg + (J : ℝ) * ((32 * CA ^ 2 * CM + 8 * CA ^ 4) * Q ^ 2 * Tg) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ C0 ^ 2 * (Q ^ 3 * Tg) + (CJ * Q) * ((32 * CA ^ 2 * CM + 8 * CA ^ 4) * Q ^ 2 * Tg) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hTg0 (one_le_pow₀ hQ1)) (by positivity))
          (mul_le_mul_of_nonneg_right hJ' (by positivity))
    _ = (C0 ^ 2 + CJ * (32 * CA ^ 2 * CM + 8 * CA ^ 4)) * (Q ^ 3 * Tg) := by ring
    _ ≤ (C0 ^ 2 + CJ * (32 * CA ^ 2 * CM + 8 * CA ^ 4)) * (T ^ η * Tg) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ3 hTg0) (by positivity)
    _ = _ := by
        rw [hTg, hw]
        ring

/-! ### The bound for $S_2$ -/

/-- **Bound for the piece $S_2$.** If the approximate functional equation (Lemma 6.2) and
Heath-Brown's double sum bound (Theorem 1.6) hold, then for every $\varepsilon > 0$, every
natural $k \ge 1$ and every $\eta > 0$ there is $C$ such that for natural $N \ge 1$, real
$T \ge N$ and every finite set $W$ contained in an interval of length $T$ and
$T^{\varepsilon}$-separated,
$$|S_2| \le C T^{\eta} \bigl(N^2 |W|^2 + T N |W|^{2 - 1/k}
+ N^2 |W|^{2 - 3/(4k)} T^{1/(2k)}\bigr).$$

Source: [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
(Proposition 6.1)][guth2024largevalues]. -/
public theorem twoTailBound_of_approxFunctionalEquation_of_heathBrownBound
    (hA : ApproxFunctionalEquation) (hH : HeathBrownBound) : TwoTailBound := by
  intro ε hε k hk η hη
  obtain ⟨C₁, hC₁0, hC₁⟩ := norm_tripleSum_le hε
  obtain ⟨C₂, hC₂0, hC₂⟩ := sum_norm_sq_tail_le hA hH k hk hε hη
  refine ⟨3 * (C₂ + C₁), fun N T T₀ W hN hNT hW hsep => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : 1 ≤ T := hN1.trans hNT
  have hTη : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  set Tg := (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 + T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) +
    (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) * T ^ ((1 : ℝ) / (2 * k)) with hTg
  have hTg0 : 0 ≤ Tg := by positivity
  have hNw : (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 ≤ T ^ η * Tg := by
    refine le_trans ?_ (le_mul_of_one_le_left hTg0 hTη)
    rw [hTg]
    have : 0 ≤ T * N * (W.card : ℝ) ^ ((2 : ℝ) - 1 / k) := by positivity
    have : 0 ≤ (N : ℝ) ^ 2 * (W.card : ℝ) ^ ((2 : ℝ) - 3 / (4 * k)) *
      T ^ ((1 : ℝ) / (2 * k)) := by positivity
    linarith
  have h₁ := hC₁ N T T₀ W hN hNT hW hsep
  have h₂ := hC₂ N T T₀ W hN hNT hW hsep
  rw [cubicPiece2_eq, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num]
  calc 3 * ‖tripleSum W (gramTail N) (gramTail N) (gramMain N)‖
      ≤ 3 * (C₂ * T ^ η * Tg + C₁ * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2)) := by
        have : C₁ * (N : ℝ) ^ 2 * (W.card : ℝ) ^ 2 = C₁ * ((N : ℝ) ^ 2 * (W.card : ℝ) ^ 2) := by
          ring
        linarith
    _ ≤ 3 * (C₂ * T ^ η * Tg + C₁ * (T ^ η * Tg)) := by gcongr
    _ = 3 * (C₂ + C₁) * T ^ η * Tg := by ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
