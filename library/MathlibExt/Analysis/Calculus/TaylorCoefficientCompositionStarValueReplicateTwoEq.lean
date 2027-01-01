/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import MathlibExt.NumberTheory.MultipleZeta.Series
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues


/-!
# Nested sums of reciprocal squares

This file proves `MetaMathlibExt.starValue_replicate_two_eq`: for every natural number `k`, the
multiple zeta-star value `ζ⋆({2}^k)` equals `2 π^(2k) |(2^(2k-1) - 1) B_(2k)| / (2k)!` and
`2 (1 - 2^(1-2k)) ζ(2k)`.

The case `k = 0` is the empty index. For `k ≥ 1`, the sum is truncated to weakly decreasing
tuples whose entries are at most `N`. Splitting off the largest entry gives a recursion in `N` and
`k`, solved by the partial-fraction formula
`∑_{n=1}^{N} 2 (-1)^(n+1) C(2N, N+n) / C(2N, N) n^(-2k)`. As `N → ∞`, dominated convergence gives
`2 ∑_{n ≥ 1} (-1)^(n+1) n^(-2k)`; splitting this series into even and odd terms gives
`2 (1 - 2^(1-2k)) ζ(2k)`, and the evaluation of `ζ(2k)` by Bernoulli numbers in Mathlib gives the
first form.

## Main theorems

* `MetaMathlibExt.starValue_replicate_two_eq`

## References

* Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26 (2026),
  Article A114, Theorem 2.
-/

open Filter Finset
open scoped ENNReal Topology

namespace MetaMathlibExt

namespace StarValueReplicateTwo

/-- The reciprocal square `1 / n ^ 2`. -/
private noncomputable def w (n : ℕ) : ℝ := ((n : ℝ) ^ 2)⁻¹

private lemma w_nonneg (n : ℕ) : 0 ≤ w n := by
  unfold w
  positivity

/-- The ratio `∏_{i < n} (N - i) / (N + 1 + i)`, equal to `C(2N, N + n) / C(2N, N)`. -/
private noncomputable def ratio (N n : ℕ) : ℝ :=
  ∏ i ∈ range n, ((N : ℝ) - i) / ((N : ℝ) + 1 + i)

private lemma ratio_zero (N : ℕ) : ratio N 0 = 1 := by
  simp [ratio]

private lemma ratio_succ (N n : ℕ) :
    ratio N (n + 1) = ratio N n * (((N : ℝ) - n) / ((N : ℝ) + 1 + n)) := by
  rw [ratio, ratio, prod_range_succ]

private lemma ratio_eq_zero {N n : ℕ} (h : N < n) : ratio N n = 0 :=
  prod_eq_zero (i := N) (mem_range.2 h) (by simp)

private lemma ratio_succ_left (N n : ℕ) :
    ratio (N + 1) n * (((N : ℝ) + 1 - n) * ((N : ℝ) + 1 + n)) =
      ((N : ℝ) + 1) ^ 2 * ratio N n := by
  induction n with
  | zero => simp [ratio_zero]; ring
  | succ n ih =>
    rw [ratio_succ, ratio_succ]
    push_cast
    have h1 : ((N : ℝ) + 1 + 1 + n) ≠ 0 := by positivity
    have h2 : ((N : ℝ) + 1 + n) ≠ 0 := by positivity
    field_simp
    linear_combination ((N : ℝ) - n) * ((N : ℝ) + 2 + n) * ih

private lemma sum_ratio_aux {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    ∑ n ∈ range M, (-1) ^ n * ratio N (n + 1) =
      1 / 2 - (-1) ^ M * (ratio N M * ((N : ℝ) - M) / (2 * N)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  induction M with
  | zero => simp [ratio_zero]; field_simp; norm_num
  | succ M ih =>
    rw [sum_range_succ, ih]
    have key : ratio N (M + 1) * ((N : ℝ) + 1 + M) = ratio N M * ((N : ℝ) - M) := by
      rw [ratio_succ]
      have : ((N : ℝ) + 1 + M) ≠ 0 := by positivity
      field_simp
    push_cast
    field_simp
    rw [pow_succ]
    linear_combination ((-1 : ℝ) ^ M) * key

private lemma sum_ratio {N : ℕ} (hN : N ≠ 0) :
    ∑ n ∈ range N, 2 * (-1) ^ n * ratio N (n + 1) = 1 := by
  have h := sum_ratio_aux hN N
  simp only [sub_self, mul_zero, zero_div] at h
  simp_rw [mul_assoc, ← mul_sum, h]
  norm_num

/-- The closed form `∑_{n < N} 2 (-1)^n C(2N, N + n + 1) / C(2N, N) / (n + 1) ^ (2k)`. -/
private noncomputable def closedForm (k N : ℕ) : ℝ :=
  ∑ n ∈ range N, 2 * (-1) ^ n * ratio N (n + 1) * w (n + 1) ^ k

private lemma closedForm_zero {N : ℕ} (hN : N ≠ 0) : closedForm 0 N = 1 := by
  simpa [closedForm] using sum_ratio hN

private lemma ratio_mul_w_sub (N n : ℕ) :
    ratio (N + 1) (n + 1) * (w (n + 1) - w (N + 1)) = ratio N (n + 1) * w (n + 1) := by
  have h := ratio_succ_left N (n + 1)
  push_cast at h ⊢
  unfold w
  push_cast
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  linear_combination h

private lemma closedForm_succ_succ (k N : ℕ) :
    closedForm (k + 1) (N + 1) = closedForm (k + 1) N + w (N + 1) * closedForm k (N + 1) := by
  have h : closedForm (k + 1) (N + 1) =
      ∑ n ∈ range (N + 1), 2 * (-1) ^ n * ratio N (n + 1) * w (n + 1) ^ (k + 1) +
        w (N + 1) * closedForm k (N + 1) := by
    unfold closedForm
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    linear_combination (2 * (-1) ^ n * w (n + 1) ^ k) * (ratio_mul_w_sub N n)
  rw [h, sum_range_succ, ratio_eq_zero (Nat.lt_succ_self N)]
  simp [closedForm]

/-- The sum of `∏ᵢ 1 / mᵢ ^ 2` over `N ≥ m₁ ≥ ⋯ ≥ mₖ ≥ 1`, defined by recursion on `k`. -/
private noncomputable def trunc : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k + 1, N => ∑ n ∈ range N, w (n + 1) * trunc k (n + 1)

private lemma trunc_nonneg : ∀ k N, 0 ≤ trunc k N
  | 0, _ => zero_le_one
  | k + 1, _ => sum_nonneg fun _ _ => mul_nonneg (w_nonneg _) (trunc_nonneg k _)

private lemma trunc_succ_succ (k N : ℕ) :
    trunc (k + 1) (N + 1) = trunc (k + 1) N + w (N + 1) * trunc k (N + 1) := by
  simp only [trunc]
  rw [sum_range_succ]

private lemma trunc_eq_closedForm : ∀ k N, N ≠ 0 → trunc k N = closedForm k N
  | 0, _, hN => (closedForm_zero hN).symm
  | k + 1, N, _ => by
    clear ‹N ≠ 0›
    induction N with
    | zero => simp [trunc, closedForm]
    | succ N ih =>
      rw [trunc_succ_succ, closedForm_succ_succ, ih, trunc_eq_closedForm k (N + 1) (by omega)]

private lemma trunc_eq_closedForm_succ (k N : ℕ) : trunc (k + 1) N = closedForm (k + 1) N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [trunc, closedForm]
  · exact trunc_eq_closedForm (k + 1) N hN.ne'

private lemma tendsto_ratio (n : ℕ) : Tendsto (fun N : ℕ => ratio N n) atTop (𝓝 1) := by
  have h : ∀ i ∈ range n,
      Tendsto (fun N : ℕ => ((N : ℝ) - i) / ((N : ℝ) + 1 + i)) atTop (𝓝 1) := by
    intro i _
    have hd : Tendsto (fun N : ℕ => (N : ℝ) + 1 + i) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h0 := (tendsto_const_nhds (x := (2 * (i : ℝ) + 1))).div_atTop hd
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    rw [sub_zero] at h1
    refine h1.congr' (Eventually.of_forall fun N => ?_)
    have : ((N : ℝ) + 1 + i) ≠ 0 := by positivity
    field_simp
    ring
  simpa [ratio] using tendsto_finsetProd (range n) h

private lemma abs_ratio_le (N n : ℕ) : |ratio N n| ≤ 1 := by
  rw [ratio, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1 + i), div_le_one (by positivity),
    abs_le]
  constructor <;> linarith [(N.cast_nonneg : (0 : ℝ) ≤ N), (i.cast_nonneg : (0 : ℝ) ≤ i)]

private lemma w_pow (n j : ℕ) : w n ^ j = 1 / (n : ℝ) ^ (2 * j) := by
  rw [w, inv_pow, ← pow_mul, one_div]

private lemma summable_w_pow {j : ℕ} (hj : j ≠ 0) : Summable fun n : ℕ => w (n + 1) ^ j := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < 2 * j))
  simpa only [w_pow, Nat.cast_add, Nat.cast_one] using h

private lemma tendsto_closedForm (k : ℕ) :
    Tendsto (fun N => closedForm (k + 1) N) atTop
      (𝓝 (∑' n : ℕ, 2 * (-1) ^ n * w (n + 1) ^ (k + 1))) := by
  have hc : ∀ N, closedForm (k + 1) N =
      ∑' n : ℕ, 2 * (-1) ^ n * ratio N (n + 1) * w (n + 1) ^ (k + 1) := by
    intro N
    refine (tsum_eq_sum fun n hn => ?_).symm
    rw [ratio_eq_zero (by simpa using hn)]
    ring
  simp_rw [hc]
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => 2 * w (n + 1) ^ (k + 1))
    ((summable_w_pow (Nat.succ_ne_zero k)).mul_left 2) (fun n => ?_)
    (Eventually.of_forall fun N n => ?_)
  · simpa using ((tendsto_ratio (n + 1)).const_mul (2 * (-1) ^ n)).mul_const (w (n + 1) ^ (k + 1))
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_two, abs_of_nonneg (pow_nonneg (w_nonneg _) _)]
    have := abs_ratio_le N (n + 1)
    have : 0 ≤ w (n + 1) ^ (k + 1) := pow_nonneg (w_nonneg _) _
    nlinarith

private lemma w_two_mul (n : ℕ) : w (2 * n + 2) = w (n + 1) / 4 := by
  unfold w
  push_cast
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

private lemma tsum_alternating_aux {f : ℕ → ℝ} {c : ℝ}
    (hodd : ∀ n, f (2 * n + 1) = f n / c) :
    ∑' n : ℕ, 2 * (-1) ^ n * f n = 2 * (1 - 2 / c) * ∑' n : ℕ, f n := by
  by_cases hf : Summable f
  swap
  · have hg : ¬ Summable (fun n => 2 * (-1 : ℝ) ^ n * f n) := by
      intro hs
      apply hf
      have habs : Summable fun n => |2 * (-1 : ℝ) ^ n * f n| := hs.abs
      have h2 : Summable fun n => |f n| := by
        refine (habs.div_const 2).congr fun n => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, abs_two]
        ring
      exact summable_abs_iff.mp h2
    rw [tsum_eq_zero_of_not_summable hg, tsum_eq_zero_of_not_summable hf, mul_zero]
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    have hodd0 : ∀ n, f (2 * n + 1) = 0 := fun n => by rw [hodd, div_zero]
    have hfe : Summable fun n => f (2 * n) :=
      hf.comp_injective (mul_right_injective₀ two_ne_zero)
    have hfo : Summable fun n => f (2 * n + 1) := by
      simp only [hodd0]
      exact summable_zero
    have hF := tsum_even_add_odd hfe hfo
    have e1 : ∀ k, 2 * (-1 : ℝ) ^ (2 * k) * f (2 * k) = 2 * f (2 * k) := by
      intro k
      rw [pow_mul]
      norm_num
    have h1 : Summable fun k => 2 * (-1 : ℝ) ^ (2 * k) * f (2 * k) := by
      simp only [e1]
      exact hfe.mul_left 2
    have h2 : Summable fun k => 2 * (-1 : ℝ) ^ (2 * k + 1) * f (2 * k + 1) := by
      simp only [hodd0, mul_zero]
      exact summable_zero
    have hg := tsum_even_add_odd (f := fun n => 2 * (-1 : ℝ) ^ n * f n) h1 h2
    rw [← hg, ← hF]
    simp only [e1, hodd0, mul_zero, tsum_zero, add_zero, tsum_mul_left, div_zero, sub_zero,
      mul_one]
  have hfe : Summable fun n => f (2 * n) :=
    hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hfo : Summable fun n => f (2 * n + 1) := by
    simp only [hodd]
    exact hf.div_const _
  have hsplit := tsum_even_add_odd hfe hfo
  have e1 : ∀ k, 2 * (-1 : ℝ) ^ (2 * k) * f (2 * k) = 2 * f (2 * k) := by
    intro k
    rw [pow_mul]
    norm_num
  have e2 : ∀ k, 2 * (-1 : ℝ) ^ (2 * k + 1) * f (2 * k + 1) = -(2 * f (2 * k + 1)) := by
    intro k
    rw [pow_succ, pow_mul]
    norm_num
  have h1 : Summable fun k => 2 * (-1 : ℝ) ^ (2 * k) * f (2 * k) := by
    simp only [e1]
    exact hfe.mul_left 2
  have h2 : Summable fun k => 2 * (-1 : ℝ) ^ (2 * k + 1) * f (2 * k + 1) := by
    simp only [e2]
    exact (hfo.mul_left 2).neg
  have hg := tsum_even_add_odd (f := fun n => 2 * (-1 : ℝ) ^ n * f n) h1 h2
  simp only [e1, e2] at hg
  have ho : ∑' n, f (2 * n + 1) = (∑' n, f n) / c := by
    simp only [hodd]
    exact tsum_div_const
  have he : ∑' n, f (2 * n) = ∑' n, f n - (∑' n, f n) / c := by
    rw [← ho]
    linarith
  rw [← hg, tsum_neg, tsum_mul_left, tsum_mul_left, ho, he]
  field_simp
  ring

private lemma tsum_alternating_eq {j : ℕ} :
    ∑' n : ℕ, 2 * (-1) ^ n * w (n + 1) ^ j =
      2 * (1 - 2 / 4 ^ j) * ∑' n : ℕ, w (n + 1) ^ j :=
  tsum_alternating_aux fun n => by
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by ring, w_two_mul, div_pow]

private lemma riemannZeta_eq_tsum_w {j : ℕ} (hj : j ≠ 0) :
    riemannZeta (2 * j) = ((∑' n : ℕ, w (n + 1) ^ j : ℝ) : ℂ) := by
  have h := zeta_eq_tsum_one_div_nat_add_one_cpow (s := 2 * j) (by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
    linarith)
  rw [h, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [w_pow, show (2 * (j : ℂ)) = ((2 * j : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
  push_cast
  ring

open MultipleZeta

/-- The reciprocal square as an extended nonnegative real. -/
private noncomputable def wE (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (w n)

/-- The sum of `∏ᵢ 1 / mᵢ ^ 2` over weakly decreasing `k`-tuples `m` with entries at most `N`,
in `ℝ≥0∞`. -/
private noncomputable def boundedSum (k N : ℕ) : ℝ≥0∞ :=
  ∑' m : WeaklyDecreasingTuple k, if ∀ i, (m.1 i : ℕ) ≤ N then ∏ i, wE (m.1 i) else 0

private lemma antitone_cons {k : ℕ} {a : ℕ+} {f : Fin k → ℕ+} (hf : Antitone f)
    (ha : ∀ i, f i ≤ a) : Antitone (Fin.cons a f : Fin (k + 1) → ℕ+) := by
  cases k with
  | zero =>
    intro i j _
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  | succ k => exact antitone_vecCons.2 ⟨ha 0, hf⟩

/-- Weakly decreasing `(k + 1)`-tuples with first entry `a` are weakly decreasing `k`-tuples
bounded by `a`. -/
private def fiberEquiv (k : ℕ) (a : ℕ+) :
    {m : WeaklyDecreasingTuple (k + 1) // m.1 0 = a} ≃
      {m : WeaklyDecreasingTuple k | ∀ i, (m.1 i : ℕ) ≤ a} where
  toFun b := ⟨⟨Fin.tail b.1.1, fun _ _ hij => b.1.2 (Fin.succ_le_succ_iff.2 hij)⟩,
    fun i => PNat.coe_le_coe _ _ |>.2 ((b.1.2 (Fin.zero_le i.succ)).trans_eq b.2)⟩
  invFun c := ⟨⟨Fin.cons a c.1.1, antitone_cons c.1.2 fun i => PNat.coe_le_coe _ _ |>.1 (c.2 i)⟩,
    by simp⟩
  left_inv b := by
    obtain ⟨⟨m, hm⟩, hb⟩ := b
    subst hb
    exact Subtype.ext (Subtype.ext (Fin.cons_self_tail m))
  right_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    simp

private lemma tsum_succ_eq (k : ℕ) (F : ℕ+ → ℝ≥0∞) :
    ∑' m : WeaklyDecreasingTuple (k + 1), F (m.1 0) * ∏ i : Fin k, wE (m.1 i.succ) =
      ∑' a : ℕ+, F a * boundedSum k a := by
  rw [← (Equiv.sigmaFiberEquiv fun m : WeaklyDecreasingTuple (k + 1) => m.1 0).tsum_eq,
    tsum_sigma']
  refine tsum_congr fun a => ?_
  have h : ∀ b : {m : WeaklyDecreasingTuple (k + 1) // m.1 0 = a},
      F (b.1.1 0) * ∏ i : Fin k, wE (b.1.1 i.succ) =
        F a * ∏ i : Fin k, wE ((fiberEquiv k a b).1.1 i) := by
    intro b
    rw [b.2]
    simp only [fiberEquiv, Equiv.coe_fn_mk, Fin.tail]
  simp only [Equiv.sigmaFiberEquiv_apply]
  rw [tsum_congr h, ENNReal.tsum_mul_left, (fiberEquiv k a).tsum_eq
    (fun c => ∏ i : Fin k, wE (c.1.1 i)), boundedSum,
    _root_.tsum_subtype {m : WeaklyDecreasingTuple k | ∀ i, (m.1 i : ℕ) ≤ a}
      (fun m => ∏ i, wE (m.1 i))]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

private lemma tsum_pnat_eq_sum_range (N : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑' a : ℕ+, (if (a : ℕ) ≤ N then g a else 0) = ∑ n ∈ range N, g (n + 1) := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n => if n ≤ N then g n else 0)]
  rw [tsum_eq_sum (s := range N) fun n hn => by
    rw [ite_eq_right]
    simpa using hn]
  refine sum_congr rfl fun n hn => ?_
  rw [ite_eq_left (by simpa [Nat.succ_le_iff] using hn)]

private lemma boundedSum_succ (k N : ℕ) :
    boundedSum (k + 1) N = ∑ n ∈ range N, wE (n + 1) * boundedSum k (n + 1) := by
  have h : ∀ m : WeaklyDecreasingTuple (k + 1),
      (if ∀ i, (m.1 i : ℕ) ≤ N then ∏ i, wE (m.1 i) else 0) =
        (if (m.1 0 : ℕ) ≤ N then wE (m.1 0) else 0) * ∏ i : Fin k, wE (m.1 i.succ) := by
    intro m
    have hiff : (∀ i, (m.1 i : ℕ) ≤ N) ↔ (m.1 0 : ℕ) ≤ N :=
      ⟨fun h => h 0, fun h i => le_trans (PNat.coe_le_coe _ _ |>.2 (m.2 (Fin.zero_le i))) h⟩
    rw [Fin.prod_univ_succ]
    by_cases h0 : (m.1 0 : ℕ) ≤ N
    · rw [ite_eq_left (hiff.2 h0), ite_eq_left h0]
    · rw [ite_eq_right (mt hiff.1 h0), ite_eq_right h0, zero_mul]
  rw [boundedSum, tsum_congr h, tsum_succ_eq k (fun a => if (a : ℕ) ≤ N then wE a else 0)]
  simp only [ite_mul, zero_mul]
  exact tsum_pnat_eq_sum_range N (fun n => wE n * boundedSum k n)

private lemma boundedSum_eq_ofReal : ∀ k N, boundedSum k N = ENNReal.ofReal (trunc k N)
  | 0, N => by
    rw [boundedSum, tsum_eq_single WeaklyDecreasingTuple.empty fun b hb => absurd b.eq_empty hb]
    simp [trunc]
  | k + 1, N => by
    rw [boundedSum_succ, trunc, ENNReal.ofReal_sum_of_nonneg fun n _ =>
      mul_nonneg (w_nonneg _) (trunc_nonneg _ _)]
    refine sum_congr rfl fun n _ => ?_
    rw [boundedSum_eq_ofReal k, wE, ENNReal.ofReal_mul (w_nonneg _)]

private lemma tsum_tuple_eq (k : ℕ) :
    ∑' m : WeaklyDecreasingTuple (k + 1), ∏ i, w (m.1 i) =
      ∑' n : ℕ, w (n + 1) * trunc k (n + 1) := by
  have hne : ∀ m : WeaklyDecreasingTuple (k + 1), ∏ i, wE (m.1 i) ≠ ∞ := fun m =>
    ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have h1 : ∑' m : WeaklyDecreasingTuple (k + 1), ∏ i, w (m.1 i) =
      (∑' m : WeaklyDecreasingTuple (k + 1), ∏ i, wE (m.1 i)).toReal := by
    rw [ENNReal.tsum_toReal_eq hne]
    refine tsum_congr fun m => ?_
    rw [ENNReal.toReal_prod]
    exact prod_congr rfl fun i _ => (ENNReal.toReal_ofReal (w_nonneg _)).symm
  have h2 : ∑' m : WeaklyDecreasingTuple (k + 1), ∏ i, wE (m.1 i) =
      ∑' n : ℕ, ENNReal.ofReal (w (n + 1) * trunc k (n + 1)) := by
    have h : ∀ m : WeaklyDecreasingTuple (k + 1),
        ∏ i, wE (m.1 i) = wE (m.1 0) * ∏ i : Fin k, wE (m.1 i.succ) := fun m =>
      Fin.prod_univ_succ _
    rw [tsum_congr h, tsum_succ_eq k (fun a => wE a)]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => wE n * boundedSum k n)]
    refine tsum_congr fun n => ?_
    rw [boundedSum_eq_ofReal, wE, ENNReal.ofReal_mul (w_nonneg _)]
  rw [h1, h2, ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  exact tsum_congr fun n => ENNReal.toReal_ofReal (mul_nonneg (w_nonneg _) (trunc_nonneg _ _))

private lemma hasSum_trunc (k : ℕ) :
    HasSum (fun n : ℕ => w (n + 1) * trunc k (n + 1))
      (∑' n : ℕ, 2 * (-1) ^ n * w (n + 1) ^ (k + 1)) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg
    (fun n => mul_nonneg (w_nonneg _) (trunc_nonneg _ _)) _).2 ?_
  refine (tendsto_closedForm k).congr fun N => ?_
  rw [← trunc_eq_closedForm_succ]
  rfl

private lemma starValue_replicate_eq (k : ℕ) :
    starValue (Index.replicate k 2) (Index.replicate_isAdmissibleOrEmpty k le_rfl) =
      ∑' m : WeaklyDecreasingTuple k, ∏ i, w (m.1 i) := by
  unfold starValue starSummand
  simp only [Index.replicate_entry, PNat.val_ofNat, ← prod_inv_distrib]
  rw [Index.replicate_depth]
  rfl

end StarValueReplicateTwo

@[expose] public section

open StarValueReplicateTwo in
/-- **Nested sums of reciprocal squares.** For every natural number $k$, the multiple zeta-star
value
$$\zeta^\star(\{2\}^k) =
\sum_{n_1 \ge n_2 \ge \cdots \ge n_k \ge 1} \frac{1}{n_1^2 n_2^2 \cdots n_k^2},$$
which is $1$ for $k = 0$, satisfies
$$\zeta^\star(\{2\}^k) = \frac{2\pi^{2k} |(2^{2k-1} - 1) B_{2k}|}{(2k)!} =
2\,(1 - 2^{1-2k})\,\zeta(2k),$$
where $B_{2k}$ is the $2k$-th Bernoulli number and $\zeta$ is the Riemann zeta function. The
right-hand side is $2\eta(2k)$ for Dirichlet's eta function $\eta(s) = (1 - 2^{1-s})\,\zeta(s)$;
at $k = 0$ all three expressions equal $1$, since $\zeta(0) = -1/2$.

Source: Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26
(2026), Article A114, Theorem 2. -/
public theorem starValue_replicate_two_eq (k : ℕ) :
    MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
        (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) =
        2 * Real.pi ^ (2 * k) * |((2 : ℝ) ^ ((2 * k : ℤ) - 1) - 1) * bernoulli (2 * k)| /
          (2 * k).factorial ∧
      ((MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
          (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) : ℝ) : ℂ) =
        2 * ((1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * k)) * riemannZeta (2 * k)) := by
  have hS0 : ∀ k, 0 ≤ MultipleZeta.starValue (MultipleZeta.Index.replicate k 2)
      (MultipleZeta.Index.replicate_isAdmissibleOrEmpty k le_rfl) := fun k => by
    rw [starValue_replicate_eq]
    exact tsum_nonneg fun m => prod_nonneg fun i _ => w_nonneg _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : MultipleZeta.starValue (MultipleZeta.Index.replicate 0 2)
        (MultipleZeta.Index.replicate_isAdmissibleOrEmpty 0 le_rfl) = 1 :=
      MultipleZeta.starValue_empty _
    rw [h0]
    refine ⟨by norm_num, by norm_num [riemannZeta_zero]⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hS0j := hS0 (j + 1)
  set S := MultipleZeta.starValue (MultipleZeta.Index.replicate (j + 1) 2)
    (MultipleZeta.Index.replicate_isAdmissibleOrEmpty (j + 1) le_rfl) with hS_def
  set z : ℝ := ∑' n : ℕ, w (n + 1) ^ (j + 1) with hz_def
  have hS : S = 2 * (1 - 2 / 4 ^ (j + 1)) * z := by
    rw [hS_def, starValue_replicate_eq, tsum_tuple_eq, (hasSum_trunc j).tsum_eq,
      tsum_alternating_eq]
  have hZ : riemannZeta (2 * ((j + 1 : ℕ) : ℂ)) = (z : ℂ) :=
    riemannZeta_eq_tsum_w (Nat.succ_ne_zero j)
  have hzB : z = (-1) ^ (j + 1 + 1) * 2 ^ (2 * (j + 1) - 1) * Real.pi ^ (2 * (j + 1)) *
      bernoulli (2 * (j + 1)) / (2 * (j + 1)).factorial := by
    have h := hZ.symm.trans (riemannZeta_two_mul_nat (Nat.succ_ne_zero j))
    exact_mod_cast h
  have hzpow : (2 : ℂ) ^ ((1 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) = 2 / 4 ^ (j + 1) := by
    rw [zpow_sub₀ two_ne_zero, zpow_one,
      show (2 * ((j + 1 : ℕ) : ℤ)) = ((2 * (j + 1) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul]
    norm_num
  have hC : ((S : ℝ) : ℂ) =
      2 * ((1 - (2 : ℂ) ^ ((1 : ℤ) - 2 * ((j + 1 : ℕ) : ℤ))) *
        riemannZeta (2 * ((j + 1 : ℕ) : ℂ))) := by
    rw [hS, hZ, hzpow]
    push_cast
    ring
  have hX : (2 : ℝ) ^ ((2 * ((j + 1 : ℕ) : ℤ)) - 1) = 2 ^ (2 * j + 1) := by
    rw [show (2 * ((j + 1 : ℕ) : ℤ)) - 1 = ((2 * j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  have h4 : (4 : ℝ) ^ (j + 1) = 2 * 2 ^ (2 * j + 1) := by
    rw [pow_succ, pow_succ, pow_mul]
    norm_num
    ring
  set Y : ℝ := (2 ^ (2 * j + 1) - 1) * (bernoulli (2 * (j + 1)) : ℝ) with hY_def
  have hSB : S = 2 * Real.pi ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) *
      ((-1) ^ j * Y) := by
    rw [hS, hzB, show 2 * (j + 1) - 1 = 2 * j + 1 by omega, h4, hY_def]
    field_simp
    ring
  have hpos : 0 < 2 * Real.pi ^ (2 * (j + 1)) / ((2 * (j + 1)).factorial : ℝ) := by
    have := Real.pi_pos
    positivity
  have hY : 0 ≤ (-1) ^ j * Y := (mul_nonneg_iff_of_pos_left hpos).1 (hSB ▸ hS0j)
  have habs : |Y| = (-1) ^ j * Y := by
    rw [← abs_of_nonneg hY, abs_mul ((-1 : ℝ) ^ j) Y, abs_pow, abs_neg, abs_one, one_pow,
      one_mul]
  refine ⟨?_, hC⟩
  rw [hX, ← hY_def, habs, hSB]
  ring

end

end MetaMathlibExt
