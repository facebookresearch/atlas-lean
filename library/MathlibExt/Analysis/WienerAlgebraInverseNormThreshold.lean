/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Inverse bounds in the analytic Wiener algebra

Source: W. K. Hayman and E. F. Lingham, Research Problems in Function Theory, Fiftieth Anniversary
Edition (2019), arXiv:1809.07200, Problem 5.42 (H. S. Shapiro). UnsolvedMath record UM-02305042
(`AMR-022-5042`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`InverseBounded δ` says that some `M` bounds `∑ |bₙ|` (all partial sums) for every `f = ∑ aₙ zⁿ`
with `∑ |aₙ| ≤ 1` and `|f| ≥ δ` on the open disc; the coefficients `bₙ` of `1/f` are characterized
by `HasSum` on the open disc. The normalization `∑ |aₙ| ≤ 1` is Nikolski's (`‖f‖_{W₊} ≤ 1` in his
definition (0.2.5) of `c₁(δ)`); the problem normalizes `∑ |aₙ| = 1`. The answer is stated as `sInf
{δ > 0 | InverseBounded δ} = 1/2`, Nikolski's `δ₁(W₊, 𝔻) = 1/2`; for `f ∈ W₊`, `|f| ≥ δ` on the open
disc is the same as on the closed disc of bounded characters of `ℤ₊` used there.
-/

@[expose] public section

namespace MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted

/-- `M` bounds the inverse coefficients at level `δ`: whenever `f(z) = ∑ aₙ zⁿ` has
`∑ |aₙ| ≤ 1` (Nikolski's normalization `‖f‖_{W₊} ≤ 1`) and `|f(z)| ≥ δ` on the unit disc, the
Taylor coefficients `bₙ` of `1 / f` satisfy `∑ |bₙ| ≤ M` (stated for all partial sums). -/
def InverseBoundedBy (δ M : ℝ) : Prop :=
  ∀ a b : ℕ → ℂ, Summable (fun n => ‖a n‖) → ∑' n, ‖a n‖ ≤ 1 →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖∑' n, a n * z ^ n‖) →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => b n * z ^ n) (∑' n, a n * z ^ n)⁻¹) →
    ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ≤ M

/-- `∑ |bₙ|` can be bounded in terms of `δ`: one constant `M`, depending on `δ` only, satisfies
`∑ |bₙ| ≤ M` for every eligible `f` at once (`InverseBoundedBy δ M`), while the norm `∑ |bₙ|`
itself varies with `f`. -/
def InverseBounded (δ : ℝ) : Prop :=
  ∃ M : ℝ, InverseBoundedBy δ M

/-- Hayman–Lingham Problem 5.42 (H. S. Shapiro), answered in Nikolski's normalization: the infimum
of those `δ > 0` for which the norms `∑ |bₙ|` can be bounded in terms of `δ` (`InverseBounded δ`:
`∑ |bₙ| ≤ M_δ` for every eligible `f`, with one `M_δ` for all of them, not one per `f`) is `1 / 2`.
The order of quantifiers matters: for a single `f ∈ W₊` with `|f| ≥ δ > 0` on the disc, `1 / f`
always has absolutely summable coefficients by Wiener's lemma, so a bound depending on `f` would
change the question. -/
def criticalDeltaIsOneHalf : Prop :=
  sInf {δ : ℝ | 0 < δ ∧ InverseBounded δ} = 1 / 2

open Finset Filter FormalMultilinearSeries
open scoped Topology NNReal ENNReal

private theorem seriesAt (c : ℕ → ℂ)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n => c n * z ^ n)) :
    HasFPowerSeriesAt (fun z : ℂ => ∑' n, c n * z ^ n) (ofScalars ℂ c) 0 := by
  have hr : 1 ≤ (ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r _ hr => ?_
    have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
    have hz : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hr'
    apply (ofScalars ℂ c).le_radius_of_tendsto
    simpa [ofScalars_norm, norm_mul, norm_pow, Complex.norm_real] using
      (h _ hz).tendsto_atTop_zero.norm
  have hs := ((ofScalars ℂ c).hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).hasFPowerSeriesAt
  change HasFPowerSeriesAt (ofScalarsSum c) (ofScalars ℂ c) 0 at hs
  simpa only [ofScalarsSum_eq_tsum, smul_eq_mul] using hs

private theorem inverse_eq (a b : ℕ → ℂ) (δ : ℝ) (hδ : 0 < δ)
    (ha : Summable fun n => ‖a n‖)
    (hf : ∀ z ∈ Metric.ball (0 : ℂ) 1, δ ≤ ‖∑' n, a n * z ^ n‖)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n => b n * z ^ n) (∑' n, a n * z ^ n)⁻¹) (n : ℕ) :
    ∑ k ∈ range (n + 1), a k * b (n - k) = if n = 0 then 1 else 0 := by
  let c (n : ℕ) := ∑ k ∈ range (n + 1), a k * b (n - k)
  let e (n : ℕ) : ℂ := if n = 0 then 1 else 0
  have hc (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasSum (fun n => c n * z ^ n) 1 := by
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have h1 : Summable fun n => ‖a n * z ^ n‖ := ha.of_nonneg_of_le (fun _ => norm_nonneg _) <|
      fun n => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz'.le)
    have h2 := (hb z hz).summable.norm
    have hid (n : ℕ) :
        (∑ k ∈ range (n + 1), (a k * z ^ k) * (b (n - k) * z ^ (n - k))) = c n * z ^ n := by
      dsimp only [c]
      rw [sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkn : k + (n - k) = n := by have := mem_range.mp hk; omega
      calc _ = (a k * b (n - k)) * (z ^ k * z ^ (n - k)) := by ring
           _ = _ := by rw [← pow_add, hkn]
    have hs := (summable_norm_sum_mul_range_of_summable_norm h1 h2).of_norm.hasSum
    simp_rw [hid] at hs
    have he := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm h1 h2
    simp_rw [hid] at he
    rw [(hb z hz).tsum_eq, mul_inv_cancel₀ (norm_pos_iff.mp (hδ.trans_le (hf z hz)))] at he
    rwa [← he] at hs
  have he (z : ℂ) : HasSum (fun n => e n * z ^ n) 1 := by
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    funext n
    by_cases h : n = 0 <;> simp [e, h]
  have hcs := seriesAt c fun z hz => (hc z hz).summable
  have hes := seriesAt e fun z _ => (he z).summable
  have heq := hcs.eq_formalMultilinearSeries_of_eventually hes (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact (hc z hz).tsum_eq.trans (he z).tsum_eq.symm)
  exact congrFun ((ofScalars_series_eq_iff ℂ c e).mp heq) n

private theorem triangle_le (x y : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (hy : ∀ n, 0 ≤ y n) (N : ℕ) :
    (∑ n ∈ range N, ∑ k ∈ range (n + 1), x k * y (n - k)) ≤
      (∑ k ∈ range N, x k) * ∑ j ∈ range N, y j := by
  rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
  · apply Finset.sum_le_sum_of_injOn (fun p : Σ _ : ℕ, ℕ => (p.2, p.1 - p.2))
    · rintro ⟨n, k⟩ hp ⟨m, l⟩ hq he
      simp only [Finset.mem_coe, mem_sigma, mem_range] at hp hq
      simp only [Prod.mk.injEq] at he
      obtain rfl : k = l := he.1
      obtain rfl : n = m := by omega
      rfl
    · intro p hp
      obtain ⟨⟨n, k⟩, h, rfl⟩ := mem_image.mp hp
      simp only [mem_sigma, mem_range] at h
      simp only [mem_product, mem_range]
      omega
    · intro _ _; exact le_rfl
    · intro p _ _; exact mul_nonneg (hx _) (hy _)

private theorem bounded_above_half {δ : ℝ} (hd : 1 / 2 < δ) : InverseBounded δ := by
  refine ⟨1 / (2 * δ - 1), ?_⟩
  intro a b ha ha1 hf hb N
  have h0 : δ ≤ ‖a 0‖ := by
    have h := hf 0 (Metric.mem_ball_self zero_lt_one)
    simpa [zero_pow_eq] using h
  have hc := inverse_eq a b δ (by linarith) ha hf hb
  have hbase : ‖a 0‖ * ‖b 0‖ = 1 := by simpa [norm_mul] using congrArg norm (hc 0)
  have hrec (n : ℕ) : ‖a 0‖ * ‖b (n + 1)‖ ≤ ∑ k ∈ range (n + 1), ‖a (k + 1)‖ * ‖b (n - k)‖ := by
    have h := hc (n + 1)
    rw [sum_range_succ'] at h
    simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.add_one_ne_zero, ite_false] at h
    have he : a 0 * b (n + 1) = -(∑ k ∈ range (n + 1), a (k + 1) * b (n - k)) := by
      linear_combination h
    rw [← norm_mul, he, norm_neg]
    simpa only [norm_mul] using norm_sum_le (range (n + 1)) (fun k => a (k + 1) * b (n - k))
  cases N with
  | zero => simp only [range_zero, sum_empty]; exact div_nonneg zero_le_one (by linarith)
  | succ n =>
    let S := ∑ j ∈ range (n + 1), ‖b j‖
    have htail : (∑ k ∈ range n, ‖a (k + 1)‖) ≤ 1 - ‖a 0‖ := by
      have h := (ha.sum_le_tsum (range (n + 1)) (fun k _ => norm_nonneg _)).trans ha1
      rw [sum_range_succ'] at h
      linarith
    have hsub : (∑ j ∈ range n, ‖b j‖) ≤ S := by simp [S, sum_range_succ, norm_nonneg]
    have htri := triangle_le (fun k => ‖a (k + 1)‖) (fun j => ‖b j‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) n
    have htail0 : 0 ≤ 1 - ‖a 0‖ := (sum_nonneg fun _ _ => norm_nonneg _).trans htail
    have hsum : ‖a 0‖ * S ≤ 1 + (1 - ‖a 0‖) * S := calc
      _ = 1 + ∑ j ∈ range n, ‖a 0‖ * ‖b (j + 1)‖ := by
        dsimp only [S]; rw [sum_range_succ', mul_add, mul_sum, hbase, add_comm]
      _ ≤ _ := add_le_add_right ((sum_le_sum (fun j _ => hrec j)).trans (htri.trans
        (mul_le_mul htail hsub (sum_nonneg fun _ _ => norm_nonneg _) htail0))) 1
    change S ≤ 1 / (2 * δ - 1)
    apply (le_div_iff₀ (by linarith)).2
    have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
    nlinarith [mul_nonneg (sub_nonneg.mpr h0) hS]

-- We represent polynomials by finite families of labeled monomials (with repetitions).
-- Keeping the labels lets us multiply without having to track a polynomial's support.
private def bin {α R : Type*} [Fintype α] [AddCommMonoid R]
    (d : α → ℕ) (w : α → R) (n : ℕ) : R := ∑ i, if d i = n then w i else 0

private theorem bin_hasSum {α R : Type*} [Fintype α] [AddCommMonoid R] [TopologicalSpace R]
    [ContinuousAdd R] (d : α → ℕ) (w : α → R) : HasSum (bin d w) (∑ i, w i) :=
  hasSum_sum fun i _ => hasSum_ite_eq' (d i) (w i)

private theorem bin_eval {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ) (z : ℂ) :
    HasSum (fun n => ((bin d w n : ℝ) : ℂ) * z ^ n) (∑ i, (w i : ℂ) * z ^ (d i)) := by
  refine (bin_hasSum d (fun i => (w i : ℂ) * z ^ (d i))).congr_fun fun n => ?_
  simp only [bin, Complex.ofReal_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : d i = n <;> simp [h]

private theorem bin_abs_le {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ) (n : ℕ) :
    |bin d w n| ≤ bin d (fun i => |w i|) n := by
  unfold bin
  exact (Finset.abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun i _ => by split_ifs <;> simp)

private theorem bin_total {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ)
    (N : ℕ) (h : ∀ i, d i < N) : ∑ n ∈ range N, bin d w n = ∑ i, w i := by
  rw [← (bin_hasSum d w).tsum_eq]
  symm
  apply tsum_eq_sum
  intro n hn
  apply sum_eq_zero
  intro i _
  have hne : d i ≠ n := fun he => hn (mem_range.mpr (he ▸ h i))
  simp [hne]

private abbrev wd {α : Type*} (d : α → ℕ) {m : ℕ} (x : Fin m → α) := ∑ i, d (x i)
private abbrev wt {α : Type*} (w : α → ℝ) {m : ℕ} (x : Fin m → α) := ∏ i, w (x i)

private theorem row_mass {α : Type*} [Fintype α] (w : α → ℝ) (h : ∑ i, |w i| = 1) (m : ℕ) :
    ∑ x : Fin m → α, |wt w x| = 1 := by
  simp only [wt, Finset.abs_prod]
  rw [← Fintype.sum_pow (fun i => |w i|) m, h, one_pow]

private theorem row_value {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ) (z : ℂ) (m : ℕ) :
    ∑ x : Fin m → α, (wt w x : ℂ) * z ^ (wd d x) = (∑ i, (w i : ℂ) * z ^ (d i)) ^ m := by
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro x _
  simp only [wd, wt, Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private theorem row_zero {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ)
    {S : ℕ} (h : ∀ i, S ≤ d i) (m n : ℕ) (hn : n < m * S) :
    bin (wd d (m := m)) (wt w) n = 0 := by
  apply sum_eq_zero
  intro x _
  have hx : m * S ≤ wd d x := by
    simpa using sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => h (x i))
  simp [show wd d x ≠ n by omega]

-- Geometric inversion. Each row has mass one, but evaluating at |z|<1 makes the
-- array absolutely summable: every monomial in row m has degree at least m.
private theorem geometric_rows {α : Type*} [Fintype α] (d : α → ℕ) (w : α → ℝ)
    (hd : ∀ i, 1 ≤ d i) (hw : ∑ i, |w i| = 1) (z : ℂ) (hz : ‖z‖ < 1)
    (hP : ‖∑ i, (w i : ℂ) * z ^ (d i)‖ < 1) :
    HasSum (fun n => ((∑' m : ℕ, bin (wd d (m := m)) (wt w) n : ℝ) : ℂ) * z ^ n)
      (1 - ∑ i, (w i : ℂ) * z ^ (d i))⁻¹ := by
  let c (m n : ℕ) := bin (wd d (m := m)) (wt w) n
  let g (p : ℕ × ℕ) : ℂ := (c p.1 p.2 : ℂ) * z ^ p.2
  have hrow (m : ℕ) : HasSum (fun n => g (m, n)) ((∑ i, (w i : ℂ) * z ^ (d i)) ^ m) := by
    rw [← row_value d w]
    exact bin_eval (wd d (m := m)) (wt w) z
  have hsum : Summable (fun p => ‖g p‖) := by
    refine (summable_prod_of_nonneg (fun p => norm_nonneg (g p))).2
      ⟨fun m => (hrow m).summable.norm, ?_⟩
    refine (summable_geometric_of_lt_one (norm_nonneg z) hz).of_nonneg_of_le
      (fun _ => tsum_nonneg (fun _ => norm_nonneg _)) fun m => ?_
    let v (x : Fin m → α) := |wt w x| * ‖z‖ ^ m
    have hmass : ∑ x, v x = ‖z‖ ^ m := by rw [← sum_mul, row_mass w hw, one_mul]
    rw [← hmass, ← (bin_hasSum (wd d) v).tsum_eq]
    refine ((hrow m).summable.norm).tsum_le_tsum (fun n => ?_) (bin_hasSum _ _).summable
    change ‖(c m n : ℂ) * z ^ n‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
    refine (mul_le_mul_of_nonneg_right (bin_abs_le (wd d (m := m)) (wt w) n)
      (pow_nonneg (norm_nonneg _) _)).trans ?_
    unfold bin
    rw [sum_mul]
    apply sum_le_sum
    intro x _
    split_ifs with h
    · have hm : m ≤ n := by
        have := sum_le_sum (s := (univ : Finset (Fin m))) (fun i _ => hd (x i))
        simpa [← h, wd] using this
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg _) hz.le hm) (abs_nonneg _)
    · simp
  have hs : HasSum g (1 - ∑ i, (w i : ℂ) * z ^ (d i))⁻¹ := by
    have hf := hsum.of_norm.hasSum
    have hh := hf.prod_fiberwise hrow
    exact hh.unique (hasSum_geometric_of_norm_lt_one hP) ▸ hf
  apply ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hs).prod_fiberwise
  intro n
  have hc : Summable (fun m => c m n) := by
    apply summable_of_ne_finset_zero (s := range (n + 1))
    intro m hm
    exact row_zero d w hd m n (by simpa using (show n < m by simp at hm; omega))
  exact ((Complex.ofRealCLM.hasSum hc.hasSum).mul_right (z ^ n))

-- The modulus is strictly less than one: equality in the first triangle inequality
-- would force z=1, where the last monomial has the opposite sign.
private theorem base_gap (B : ℕ) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(1 + z - z ^ B) / 3‖ ≤ q := by
  let f (z : ℂ) := ‖(1 + z - z ^ B) / 3‖
  have hcont : Continuous f := by unfold f; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  have hv' : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv
  refine ⟨f v, norm_nonneg _, ?_, fun z hz => hmax (by simpa [Metric.mem_closedBall] using hz)⟩
  by_cases he : v = 1
  · norm_num [f, he]
  have hlt : ‖1 + v‖ < 2 := by
    have hpar := parallelogram_law_with_norm ℝ (1 : ℂ) v
    have hpos : 0 < ‖(1 : ℂ) - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    simp only [norm_one, one_pow] at hpar
    nlinarith [sq_nonneg ‖1 + v‖, sq_pos_of_pos hpos, norm_nonneg v,
      mul_nonneg (sub_nonneg.mpr hv') (by positivity : 0 ≤ 1 + ‖v‖)]
  have h := norm_sub_le ((1 : ℂ) + v) (v ^ B)
  rw [norm_pow] at h
  dsimp [f]
  rw [norm_div]
  norm_num
  linarith [pow_le_one₀ (norm_nonneg v) hv' (n := B)]

private def low (i : Fin 3) : ℕ := if i = 1 then 1 else 0
private def high (i : Fin 3) : ℕ := if i = 2 then 1 else 0
private noncomputable def trit (i : Fin 3) : ℝ := (-1) ^ high i / 3

private theorem trit_mass : ∑ i, |trit i| = 1 := by norm_num [Fin.sum_univ_three, trit, high]

private theorem trit_eval (B : ℕ) (z : ℂ) :
    ∑ i : Fin 3, (trit i : ℂ) * z ^ (low i + B * high i) = (1 + z - z ^ B) / 3 := by
  norm_num [Fin.sum_univ_three, trit, low, high]; ring

private theorem trit_sign {m : ℕ} (u : Fin m → Fin 3) :
    (-1 : ℝ) ^ (∑ i, high (u i)) * (∏ i, trit (u i)) = |∏ i, trit (u i)| := by
  have h : ∏ i, trit (u i) = (-1 : ℝ) ^ (∑ i, high (u i)) / 3 ^ m := by
    simp only [trit, prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ, Fintype.card_fin]
  rw [h, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity : 0 < (3 : ℝ) ^ m),
    ← mul_div_assoc, ← sq, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

-- Base B digits record the two nonconstant choices. Short words therefore have
-- no carries, even though their individual monomials need not be distinct.
private theorem packets (K B : ℕ) (hB : K < B) {q : ℝ} (hq : 0 ≤ q)
    (hgap : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(1 + z - z ^ B) / 3‖ ≤ q) (k : ℕ) :
    ∃ (α : Type) (_ : Fintype α) (d : α → ℕ) (w : α → ℝ) (S : ℕ) (σ : ℕ → ℝ),
      0 < S ∧ (∀ i, S ≤ d i) ∧ (∑ i, |w i|) = 1 ∧ (∀ n, |σ n| = 1) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ i, (w i : ℂ) * z ^ (d i)‖ ≤ q ^ k) ∧
      ∀ m < K, ∀ x : Fin m → α,
        wd d x / S = m ∧ σ (wd d x) * wt w x = |wt w x| := by
  induction k with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, 1, fun _ => 1, by decide,
      fun _ => le_rfl, by simp, fun _ => by simp, ?_, ?_⟩
    · intro z hz; simpa using hz
    · intro m _ x; simp [wd, wt]
  | succ k ih =>
    obtain ⟨α, inst, d, w, S, σ, hS, hd, hw, hσ, hp, hs⟩ := ih
    let R := B * B
    have hR : 0 < R := Nat.mul_pos (by omega) (by omega)
    let d' (i : Fin 3 × α) := low i.1 + B * high i.1 + R * d i.2
    let w' (i : Fin 3 × α) := trit i.1 * w i.2
    let σ' (n : ℕ) : ℝ := (-1) ^ ((n % R) / B) * σ (n / R)
    refine ⟨Fin 3 × α, inferInstance, d', w', R * S, σ', Nat.mul_pos hR hS, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact (Nat.mul_le_mul_left R (hd i.2)).trans (Nat.le_add_left ..)
    · simp only [w', Fintype.sum_prod_type, abs_mul, ← mul_sum, hw, mul_one, trit_mass]
    · intro n; simp [σ', abs_mul, hσ]
    · intro z hz
      have he : ∑ i, (w' i : ℂ) * z ^ (d' i) =
          ((1 + z - z ^ B) / 3) * ∑ i, (w i : ℂ) * (z ^ R) ^ (d i) := by
        rw [← trit_eval, Fintype.sum_mul_sum, Fintype.sum_prod_type]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
        simp only [w', d', Complex.ofReal_mul, pow_add, pow_mul]; ring
      rw [he, norm_mul, pow_succ']
      exact mul_le_mul (hgap _ hz) (hp _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz))
        (norm_nonneg _) hq
    · intro m hm x
      let u (i : Fin m) := (x i).1
      let v (i : Fin m) := (x i).2
      let A := ∑ i, low (u i)
      let C := ∑ i, high (u i)
      have ha : A < B := lt_of_le_of_lt (by
        simpa [A] using sum_le_sum (s := (univ : Finset (Fin m)))
          (fun i _ => show low (u i) ≤ 1 by unfold low; split <;> decide)) (hm.trans hB)
      have hc : C < B := lt_of_le_of_lt (by
        simpa [C] using sum_le_sum (s := (univ : Finset (Fin m)))
          (fun i _ => show high (u i) ≤ 1 by unfold high; split <;> decide)) (hm.trans hB)
      have hac : A + B * C < R := calc
        _ < B + B * C := Nat.add_lt_add_right ha _
        _ = B * (C + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hc
      have hdeg : wd d' x = A + B * C + R * wd d v := by
        simp [wd, d', A, C, u, v, sum_add_distrib, mul_sum]
      have hdiv : (wd d' x) / R = wd d v := by
        rw [hdeg, Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt hac, zero_add]
      have hmod : (wd d' x) % R / B = C := by
        rw [hdeg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hac,
          Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt ha, zero_add]
      have hold := hs m hm v
      refine ⟨by rw [← Nat.div_div_eq_div_mul, hdiv, hold.1], ?_⟩
      have hwt : wt w' x = (∏ i, trit (u i)) * wt w v := by simp [wt, w', u, v, prod_mul_distrib]
      simp only [σ', hmod, hdiv, hwt, abs_mul]
      calc _ = ((-1 : ℝ) ^ C * ∏ i, trit (u i)) * (σ (wd d v) * wt w v) := by ring
           _ = _ := by rw [hold.2, trit_sign u]

private theorem unbounded_below_half {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1 / 2) :
    ¬ InverseBounded δ := by
  classical
  rintro ⟨M, hM⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (max M 0)
  let B := K + 1
  obtain ⟨q, hq, hq1, hgap⟩ := base_gap B
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - 2 * δ by linarith) hq1
  obtain ⟨α, inst, d, w, S, σ, hS, hd, hw, hσ, hp, hdecode⟩ :=
    packets K B (Nat.lt_succ_self _) hq hgap k
  let P (z : ℂ) := ∑ i, (w i : ℂ) * z ^ (d i)
  let e (n : ℕ) : ℝ := if n = 0 then 1 else 0
  let a (n : ℕ) : ℂ := ((e n - bin d w n : ℝ) : ℂ) / 2
  let c (m n : ℕ) : ℝ := bin (wd d (m := m)) (wt w) n
  let v (n : ℕ) : ℝ := ∑' m, c m n
  let b (n : ℕ) : ℂ := 2 * (v n : ℂ)
  have he : HasSum e 1 := hasSum_ite_eq 0 1
  have hmaj := (he.add (bin_hasSum d (fun i => |w i|))).div_const 2
  rw [hw, show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at hmaj
  have hle (n : ℕ) : ‖a n‖ ≤ (e n + bin d (fun i => |w i|) n) / 2 := by
    simp only [a, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    calc |e n - bin d w n| ≤ |e n| + |bin d w n| := abs_sub _ _
         _ ≤ _ := add_le_add (le_of_eq (abs_of_nonneg (by dsimp [e]; positivity)))
           (bin_abs_le d w n)
  have ha := hmaj.summable.of_nonneg_of_le (fun n => norm_nonneg (a n)) hle
  have ha1 := (ha.tsum_le_tsum hle hmaj.summable).trans_eq hmaj.tsum_eq
  have hval (z : ℂ) : ∑' n, a n * z ^ n = (1 - P z) / 2 := by
    have he' : HasSum (fun n => (e n : ℂ) * z ^ n) 1 := by
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      funext n; by_cases hn : n = 0 <;> simp [e, hn]
    apply HasSum.tsum_eq
    apply ((he'.sub (bin_eval d w z)).div_const 2).congr_fun
    intro n
    simp only [a, Complex.ofReal_sub]; ring
  have hM' := hM a b ha ha1 (by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have h := norm_sub_norm_le (1 : ℂ) (P z)
    have hl := (hp z hz'.le).trans_lt hk
    change ‖P z‖ < 1 - 2 * δ at hl
    rw [hval, norm_div, Complex.norm_ofNat]
    rw [norm_one] at h
    linarith) (by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
    have hg := geometric_rows d w (fun i => hS.trans_le (hd i)) hw z hz'
      ((hp z hz'.le).trans_lt (hk.trans (by linarith)))
    rw [hval, inv_div]
    convert hg.mul_left 2 using 1
    · funext n; dsimp [b, v, c]; ring
    · simp only [P, div_eq_mul_inv]) (K * S)
  have hcut (n : ℕ) (hn : n < K * S) : v n = ∑ m ∈ range K, c m n := by
    apply tsum_eq_sum
    intro m hm
    have hm' : K ≤ m := Nat.le_of_not_gt (fun h => hm (mem_range.mpr h))
    exact row_zero d w hd _ _ (hn.trans_le (Nat.mul_le_mul_right S hm'))
  have hsign (n : ℕ) (hn : n < K * S) : σ n * v n =
      ∑ m ∈ range K, bin (wd d (m := m)) (fun x => |wt w x|) n := by
    rw [hcut n hn, mul_sum]
    apply sum_congr rfl; intro m hm
    dsimp only [c, bin]; rw [mul_sum]
    apply sum_congr rfl; intro x _
    split_ifs with hx
    · rw [← hx]; exact (hdecode m (mem_range.mp hm) x).2
    · rw [mul_zero]
  have hsum : ∑ n ∈ range (K * S), σ n * v n = (K : ℝ) := by
    rw [sum_congr rfl (fun n hn => hsign n (mem_range.mp hn)), sum_comm]
    have hr (m : ℕ) (hm : m ∈ range K) :
        ∑ n ∈ range (K * S), bin (wd d (m := m)) (fun x => |wt w x|) n = 1 := by
      rw [bin_total, row_mass w hw]
      intro x
      apply (Nat.div_lt_iff_lt_mul hS).mp
      rwa [(hdecode m (mem_range.mp hm) x).1, ← mem_range]
    rw [sum_congr rfl hr]; simp
  have hbound : (K : ℝ) ≤ ∑ n ∈ range (K * S), |v n| := by
    rw [← hsum]
    refine sum_le_sum fun n _ => (le_abs_self _).trans_eq ?_
    rw [abs_mul, hσ, one_mul]
  simp only [b, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, ← mul_sum] at hM'
  linarith [le_max_left M 0, le_max_right M 0]

private theorem threshold_from_bounds
    (hi : ∀ {δ : ℝ}, 1 / 2 < δ → InverseBounded δ)
    (lo : ∀ {δ : ℝ}, 0 < δ → δ < 1 / 2 → ¬ InverseBounded δ) : criticalDeltaIsOneHalf := by
  let A := {δ : ℝ | 0 < δ ∧ InverseBounded δ}
  change sInf A = 1 / 2
  have hne : A.Nonempty := ⟨1, zero_lt_one, hi (by norm_num)⟩
  have hbd : BddBelow A := ⟨0, fun _ hx => hx.1.le⟩
  apply le_antisymm
  · by_contra! h
    obtain ⟨x, hx, hx'⟩ := exists_between h
    exact hx'.not_ge (csInf_le hbd (show x ∈ A from ⟨by linarith, hi hx⟩))
  · exact le_csInf hne fun x hx => le_of_not_gt (fun h => lo hx.1 h hx.2)

/--
**Nikolski's critical constant 1/2 for the analytic Wiener algebra.**
For $f(z) = \sum a_n z^n$ with $\sum |a_n| \le 1$ and $|f(z)| \ge \delta$ on the open unit disc,
write $1/f(z) = \sum b_n z^n$. The infimum of the $\delta > 0$ for which one constant $M$ bounds
$\sum |b_n|$ for every such $f$ is $1/2$.

Source claims: N. Nikolski, In search of the invisible spectrum, Ann. Inst. Fourier 49 (1999),
Theorem B, pp. 1932–1933: "$\delta_1(A, \hat S_b) = 1/2$ and
$c_1(\delta, A, \hat S_b) = 1/(2\delta - 1)$ for $1/2 < \delta \le 1$. In particular,
$\delta_1(W_+, \bar{\mathbb D}) = 1/2$; $c_1(\delta, W_+, \bar{\mathbb D}) = 1/(2\delta - 1)$
$(1/2 < \delta \le 1)$ for the analytic Wiener algebra $W_+$". W. K. Hayman and E. F. Lingham,
*Research Problems in Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2,
Problem 5.42 (H. S. Shapiro), pp. 101–102: "(b) if $\delta < \frac12$, $M$ cannot be bounded in
terms of $\delta$ (Katznelson (no citation)). (c) if $\delta > 2^{-\frac12}$, $M$ can be bounded in
terms of $\delta$ (Katznelson (no citation), Newman (no citation)). What is the infimum of those
$\delta$ such that $M$ can be bounded in terms of $\delta$? (A likely guess is $\frac12$)."

Source: N. Nikolski, In search of the invisible spectrum, Ann. Inst. Fourier (Grenoble) 49 (1999),
no. 6, 1925–1998, Theorem B and §2.3.1, pp. 1932–1933 and 1953, <https://doi.org/10.5802/aif.1743>,
in the normalization $\sum |a_n| \le 1$; W. K. Hayman and E. F. Lingham, *Research Problems in
Function Theory*, Fiftieth Anniversary Edition (2019), arXiv:1809.07200v2, Problem 5.42, pp.
101–102.
-/
public theorem criticalDeltaIsOneHalf_holds : criticalDeltaIsOneHalf := by
  exact threshold_from_bounds bounded_above_half unbounded_below_half

end MathlibExt.Analysis.WienerAlgebraInverseNormThresholdAMR22Problem5042Wanted
