/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.SemiDiscreteSISStrongOrder.SmallMoments
public import MathlibExt.Probability.DoobLpInequality
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Moments of a discrete martingale with small increments

On a probability space, let `M_n = ∑_{k < n} h_k` be a discrete martingale with `N` steps, where
`0 < Δ ≤ 1` and `N Δ ≤ T`, whose increments are `O(Δ^(3/2))` in all moments and orthogonal to the
powers of the past values.
Then `max_{n ≤ N} |M_n|` is `O(Δ)` in all moments (`momentO_sup_martingale`): for `j ≥ 1`, one step
multiplies `E M_n^(2j)` by at most `1 + 4^j Δ`, up to an error `4^j Δ E (h_n / √Δ)^(2j)`, because
the term linear in `h_n` has mean zero (`integral_sum_pow_le`); Doob's inequality then bounds the
maximum absolute value.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For `j ≥ 1` and `0 ≤ r ≤ 1`, the power `(x + r u)^(2j)` exceeds its expansion to first order in
`r` by at most `4^j r² (x^(2j) + u^(2j))`. -/
private theorem add_pow_even_le {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x u : ℝ) :
    (x + r * u) ^ (2 * j) ≤ x ^ (2 * j) + (2 * j : ℕ) * (x ^ (2 * j - 1) * (r * u)) +
      4 ^ j * r ^ 2 * (x ^ (2 * j) + u ^ (2 * j)) := by
  obtain ⟨q, hq⟩ : ∃ q, 2 * j = q + 2 := ⟨2 * j - 2, by omega⟩
  have h4 : (4 : ℝ) ^ j = 2 ^ (q + 2) := by
    rw [← hq, pow_mul]
    norm_num
  have hev : Even (q + 2) := hq ▸ even_two_mul j
  rw [h4, hq, show q + 2 - 1 = q + 1 by omega]
  set V := x ^ (q + 2) + u ^ (q + 2) with hV
  have hV0 : 0 ≤ V := add_nonneg (hev.pow_nonneg x) (hev.pow_nonneg u)
  have hexp : (x + r * u) ^ (q + 2) = ∑ i ∈ Finset.range (q + 1),
      (r * u) ^ (i + 2) * x ^ (q + 2 - (i + 2)) * ((q + 2).choose (i + 2) : ℝ) +
      ((q + 2 : ℕ) : ℝ) * (x ^ (q + 1) * (r * u)) + x ^ (q + 2) := by
    rw [add_comm x, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, pow_one, Nat.choose_one_right]
    rw [show q + 2 - 1 = q + 1 by omega]
    ring_nf
  have hterm : ∀ i ∈ Finset.range (q + 1),
      (r * u) ^ (i + 2) * x ^ (q + 2 - (i + 2)) * ((q + 2).choose (i + 2) : ℝ) ≤
        r ^ 2 * V * ((q + 2).choose (i + 2) : ℝ) := by
    intro i hi
    have hi' : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (Nat.cast_nonneg _)
    rw [abs_mul, abs_pow, abs_pow, abs_mul, abs_of_nonneg hr0, mul_pow, mul_assoc]
    have h1 : r ^ (i + 2) ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by omega)
    have h2 : |u| ^ (i + 2) * |x| ^ (q + 2 - (i + 2)) ≤ V := by
      set m := max |x| |u|
      have hm0 : 0 ≤ m := (abs_nonneg x).trans (le_max_left _ _)
      calc |u| ^ (i + 2) * |x| ^ (q + 2 - (i + 2)) ≤ m ^ (i + 2) * m ^ (q + 2 - (i + 2)) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
              (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _) (by positivity)
              (by positivity)
        _ = m ^ (q + 2) := by
            rw [← pow_add]
            congr 1
            omega
        _ ≤ V := by
            rw [hV, ← hev.pow_abs x, ← hev.pow_abs u]
            rcases max_choice |x| |u| with h | h
            · rw [show m = |x| from h]
              exact le_add_of_nonneg_right (by positivity)
            · rw [show m = |u| from h]
              exact le_add_of_nonneg_left (by positivity)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hchoose : ∑ i ∈ Finset.range (q + 1), ((q + 2).choose (i + 2) : ℝ) ≤ 2 ^ (q + 2) := by
    have h := Nat.sum_range_choose (q + 2)
    have h' : (∑ i ∈ Finset.range (q + 3), ((q + 2).choose i : ℝ)) = 2 ^ (q + 2) := by
      exact_mod_cast h
    have e : ∑ i ∈ Finset.range (q + 3), ((q + 2).choose i : ℝ) =
        ∑ i ∈ Finset.range (q + 1), ((q + 2).choose (i + 2) : ℝ) +
          ((q + 2).choose (0 + 1) : ℝ) + ((q + 2).choose 0 : ℝ) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h1 : (0 : ℝ) ≤ ((q + 2).choose (0 + 1) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ ((q + 2).choose 0 : ℝ) := Nat.cast_nonneg _
    rw [← h', e]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hfin := mul_le_mul_of_nonneg_left hchoose (mul_nonneg (sq_nonneg r) hV0)
  rw [hexp]
  nlinarith [hsum, hfin]

/-- **Even moments of a sum of small increments.** Let `j ≥ 1`, `0 < Δ ≤ 1` and `A ≥ 0`, and let
every `h_n` have all moments. If, for `n < N`, `h_n` is orthogonal to `(∑_{k < n} h_k)^(2j - 1)`
and `E h_n^(2j) ≤ A Δ^j`, then `E (∑_{k < n} h_k)^(2j) ≤ (1 + 4^j Δ)^n n 4^j Δ A` for `n ≤ N`. -/
private theorem integral_sum_pow_le [IsProbabilityMeasure P] {h : ℕ → Ω → ℝ} {N j : ℕ} (hj : 1 ≤ j)
    {Δ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ ≤ 1) (hh : ∀ n, AllMoments (h n) P)
    (horth : ∀ n < N, ∫ ω, (∑ k ∈ Finset.range n, h k ω) ^ (2 * j - 1) * h n ω ∂P = 0)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ n < N, ∫ ω, h n ω ^ (2 * j) ∂P ≤ A * Δ ^ j) :
    ∀ n ≤ N, ∫ ω, (∑ k ∈ Finset.range n, h k ω) ^ (2 * j) ∂P ≤
      (1 + 4 ^ j * Δ) ^ n * (n * (4 ^ j * Δ) * A) := by
  set θ : ℝ := 4 ^ j * Δ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hM (n : ℕ) : AllMoments (fun ω ↦ ∑ k ∈ Finset.range n, h k ω) P :=
    AllMoments.sum fun k _ ↦ hh k
  intro n
  induction n with
  | zero =>
    intro _
    have : 2 * j ≠ 0 := by omega
    simp [this]
  | succ n ih =>
    intro hn
    have hnN : n < N := hn
    have ih' := ih hnN.le
    set M : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, h k ω with hMdef
    set r := Real.sqrt Δ with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hΔ0
    have hr1 : r ≤ 1 := Real.sqrt_le_one.2 hΔ1
    have hr2 : r ^ 2 = Δ := Real.sq_sqrt hΔ0.le
    have hrj : r ^ (2 * j) = Δ ^ j := by rw [pow_mul, hr2]
    have hle (ω : Ω) : (∑ k ∈ Finset.range (n + 1), h k ω) ^ (2 * j) ≤ M ω ^ (2 * j) +
        (2 * j : ℕ) * (M ω ^ (2 * j - 1) * h n ω) +
          θ * (M ω ^ (2 * j) + (Δ ^ j)⁻¹ * h n ω ^ (2 * j)) := by
      have h1 := add_pow_even_le hj hr0.le hr1 (M ω) (h n ω / r)
      rw [mul_div_cancel₀ _ hr0.ne', hr2, div_pow, hrj, div_eq_inv_mul] at h1
      rw [Finset.sum_range_succ]
      exact h1
    have i1 := (hM n).integrable_pow (2 * j)
    have i2 : Integrable (fun ω ↦ M ω ^ (2 * j - 1) * h n ω) P :=
      (((hM n).pow (2 * j - 1)).mul (hh n)).integrable
    have i3 := (hh n).integrable_pow (2 * j)
    have iL := (hM (n + 1)).integrable_pow (2 * j)
    have i12 : Integrable (fun ω ↦ M ω ^ (2 * j) + (2 * j : ℕ) * (M ω ^ (2 * j - 1) * h n ω)) P :=
      i1.add (i2.const_mul _)
    have i4 : Integrable (fun ω ↦ M ω ^ (2 * j) + (Δ ^ j)⁻¹ * h n ω ^ (2 * j)) P :=
      i1.add (i3.const_mul _)
    have hmono := integral_mono iL (i12.add (i4.const_mul θ)) hle
    have hsplit : ∫ ω, ((fun ω ↦ M ω ^ (2 * j) + (2 * j : ℕ) * (M ω ^ (2 * j - 1) * h n ω)) +
        fun ω ↦ θ * (M ω ^ (2 * j) + (Δ ^ j)⁻¹ * h n ω ^ (2 * j))) ω ∂P =
        ∫ ω, M ω ^ (2 * j) ∂P + θ * (∫ ω, M ω ^ (2 * j) ∂P +
          (Δ ^ j)⁻¹ * ∫ ω, h n ω ^ (2 * j) ∂P) := by
      refine (integral_add i12 (i4.const_mul θ)).trans ?_
      rw [integral_add i1 (i2.const_mul _), integral_const_mul, horth n hnN, integral_const_mul,
        integral_add i1 (i3.const_mul _), integral_const_mul, mul_zero, add_zero]
    have hinc : (Δ ^ j)⁻¹ * ∫ ω, h n ω ^ (2 * j) ∂P ≤ A := by
      rw [inv_mul_le_iff₀ (pow_pos hΔ0 _)]
      exact (hA n hnN).trans_eq (mul_comm _ _)
    refine (hmono.trans_eq hsplit).trans ?_
    have h5 : (1 : ℝ) ≤ (1 + θ) ^ (n + 1) := one_le_pow₀ (by linarith)
    have h6 : θ * A ≤ (1 + θ) ^ (n + 1) * (θ * A) :=
      le_mul_of_one_le_left (mul_nonneg hθ0 hA0) h5
    have h7 := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 + θ)
    have h8 := mul_le_mul_of_nonneg_left hinc hθ0
    calc _ = (1 + θ) * ∫ ω, M ω ^ (2 * j) ∂P + θ * ((Δ ^ j)⁻¹ * ∫ ω, h n ω ^ (2 * j) ∂P) := by
          ring
      _ ≤ (1 + θ) * ((1 + θ) ^ n * (n * θ * A)) + (1 + θ) ^ (n + 1) * (θ * A) := by linarith
      _ = _ := by
          push_cast
          ring

/-- **The maximum of a discrete martingale with small increments.** On a probability space, let
`0 < Δ ≤ 1` and `N Δ ≤ T`. If the increments of the martingales `M_n = ∑_{k < n} h_k` have all
moments, are orthogonal to the powers of the past values, and are `O(√Δ Δ)` in all moments for
`n < N`, then `max_{n ≤ N} |M_n| = O(Δ)` in all moments. All bounds are uniform in the index `i`. -/
theorem momentO_sup_martingale [IsProbabilityMeasure P] {ι : Type*} {Δ : ι → ℝ}
    (hΔ0 : ∀ i, 0 < Δ i) (hΔ1 : ∀ i, Δ i ≤ 1) {N : ι → ℕ} {T : ℝ} (hN : ∀ i, N i * Δ i ≤ T)
    {𝒢 : ι → Filtration ℕ mΩ} {h : ι → ℕ → Ω → ℝ}
    (hM : ∀ i, Martingale (fun n ω ↦ ∑ k ∈ Finset.range n, h i k ω) (𝒢 i) P)
    (hh : ∀ i n, AllMoments (h i n) P)
    (horth : ∀ i j n, ∫ ω, (∑ k ∈ Finset.range n, h i k ω) ^ j * h i n ω ∂P = 0)
    (hO : MomentO (fun x : {x : ι × ℕ // x.2 < N x.1} ↦ h x.1.1 x.1.2)
      (fun x ↦ Real.sqrt (Δ x.1.1) * Δ x.1.1) P) :
    MomentO (fun i ω ↦ (Finset.range (N i + 1)).sup' Finset.nonempty_range_add_one
      fun n ↦ |∑ k ∈ Finset.range n, h i k ω|) Δ P := by
  have hMa (i : ι) (n : ℕ) : AllMoments (fun ω ↦ ∑ k ∈ Finset.range n, h i k ω) P :=
    AllMoments.sum fun k _ ↦ hh i k
  have hmeas (i : ι) : AEStronglyMeasurable (fun ω ↦ (Finset.range (N i + 1)).sup'
      Finset.nonempty_range_add_one fun n ↦ |∑ k ∈ Finset.range n, h i k ω|) P := by
    have h1 : AEStronglyMeasurable ((Finset.range (N i + 1)).sup' Finset.nonempty_range_add_one
        fun n ω ↦ |∑ k ∈ Finset.range n, h i k ω|) P :=
      Finset.sup'_induction _ _ (p := fun f : Ω → ℝ ↦ AEStronglyMeasurable f P)
        (fun _ h1 _ h2 ↦ h1.sup h2) fun n _ ↦ (hMa i n).meas.norm
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [Finset.sup'_apply]
  refine ⟨hmeas, fun j ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact ⟨1, zero_le_one, fun i ↦ by simp⟩
  obtain ⟨C, hC, hb⟩ := hO.bound j
  have hp1 : (1 : ℝ) < ((2 * j : ℕ) : ℝ) := by
    have : 1 < 2 * j := by omega
    exact_mod_cast this
  set p : ℝ := ((2 * j : ℕ) : ℝ) with hp
  have hN' (i : ι) : (N i : ℝ) * Δ i ≤ |T| := (hN i).trans (le_abs_self T)
  have hp0 : 0 ≤ p / (p - 1) := div_nonneg (by linarith) (by linarith)
  refine ⟨(p / (p - 1)) ^ (2 * j) * (Real.exp (4 ^ j * |T|) * (|T| * 4 ^ j * C)), by positivity,
    fun i ↦ ?_⟩
  -- the moment of the last value
  have hlast : ∫ ω, (∑ k ∈ Finset.range (N i), h i k ω) ^ (2 * j) ∂P ≤
      Real.exp (4 ^ j * |T|) * (|T| * 4 ^ j * C) * Δ i ^ (2 * j) := by
    have h1 := integral_sum_pow_le (h := h i) (N := N i) hj (hΔ0 i) (hΔ1 i) (hh i)
      (fun n _ ↦ horth i (2 * j - 1) n) (A := C * Δ i ^ (2 * j))
      (mul_nonneg hC (pow_nonneg (hΔ0 i).le _))
      (fun n hn ↦ by
        refine (hb ⟨(i, n), hn⟩).2.trans_eq ?_
        simp only
        rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (hΔ0 i).le]
        ring) (N i) le_rfl
    refine h1.trans ?_
    have h2 : (1 + 4 ^ j * Δ i) ^ N i ≤ Real.exp (4 ^ j * |T|) := by
      calc (1 + 4 ^ j * Δ i) ^ N i ≤ Real.exp (4 ^ j * Δ i) ^ N i := by
            refine pow_le_pow_left₀ (by have := (hΔ0 i).le; positivity) ?_ _
            rw [add_comm]
            exact Real.add_one_le_exp _
        _ = Real.exp (4 ^ j * (N i * Δ i)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hN' i) (by positivity))
    have h3 : (N i : ℝ) * (4 ^ j * Δ i) * (C * Δ i ^ (2 * j)) ≤
        |T| * 4 ^ j * C * Δ i ^ (2 * j) := by
      have h4 := mul_le_mul_of_nonneg_right (hN' i)
        (by have := (hΔ0 i).le; positivity : 0 ≤ 4 ^ j * C * Δ i ^ (2 * j))
      calc _ = (N i : ℝ) * Δ i * (4 ^ j * C * Δ i ^ (2 * j)) := by ring
        _ ≤ |T| * (4 ^ j * C * Δ i ^ (2 * j)) := h4
        _ = _ := by ring
    rw [mul_assoc (Real.exp _)]
    exact mul_le_mul h2 h3 (by have := (hΔ0 i).le; positivity) (Real.exp_pos _).le
  -- Doob's inequality
  have hD := (hM i).doob_lp_maximal_ineq hp1 (N i)
  set S : Ω → ℝ := fun ω ↦ (Finset.range (N i + 1)).sup' Finset.nonempty_range_add_one
    fun n ↦ |∑ k ∈ Finset.range n, h i k ω| with hS
  have hS0 (ω : Ω) : 0 ≤ S ω :=
    (abs_nonneg _).trans (Finset.le_sup' (fun n ↦ |∑ k ∈ Finset.range n, h i k ω|)
      (Finset.mem_range.2 (Nat.succ_pos (N i))))
  have e1 (ω : Ω) : ENNReal.ofReal (S ω) ^ p = ENNReal.ofReal (S ω ^ (2 * j)) := by
    rw [hp, ENNReal.rpow_natCast, ENNReal.ofReal_pow (hS0 ω)]
  have e2 (ω : Ω) : ENNReal.ofReal |∑ k ∈ Finset.range (N i), h i k ω| ^ p =
      ENNReal.ofReal ((∑ k ∈ Finset.range (N i), h i k ω) ^ (2 * j)) := by
    rw [hp, ENNReal.rpow_natCast, ← ENNReal.ofReal_pow (abs_nonneg _),
      (even_two_mul j).pow_abs]
  have hD' : ∫⁻ ω, ENNReal.ofReal (S ω ^ (2 * j)) ∂P ≤ ENNReal.ofReal ((p / (p - 1)) ^ (2 * j) *
      ∫ ω, (∑ k ∈ Finset.range (N i), h i k ω) ^ (2 * j) ∂P) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
      ((hMa i (N i)).integrable_pow (2 * j))
      (Eventually.of_forall fun ω ↦ (even_two_mul j).pow_nonneg _)]
    have h1 := hD
    simp only [e2] at h1
    rw [hp, Real.rpow_natCast, ← hp] at h1
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ (e1 ω).symm)) h1
  have hint : Integrable (fun ω ↦ S ω ^ (2 * j)) P :=
    (lintegral_ofReal_ne_top_iff_integrable ((hmeas i).pow _)
      (Eventually.of_forall fun ω ↦ pow_nonneg (hS0 ω) _)).1
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD')
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω ↦ pow_nonneg (hS0 ω) _)] at hD'
  have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg fun ω ↦ (even_two_mul j).pow_nonneg _))).1 hD'
  refine h2.trans ?_
  rw [mul_assoc ((p / (p - 1)) ^ (2 * j))]
  exact mul_le_mul_of_nonneg_left hlast (by positivity)

end WantedExt.Biology.Epidemiology.SemiDiscreteSISStrongOrderWanted.Internal
