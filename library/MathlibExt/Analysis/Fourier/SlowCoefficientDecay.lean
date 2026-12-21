/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Arbitrarily slow decay of Fourier coefficients

Place summable weights at increasingly sparse frequencies. The Fourier series then converges
uniformly, while the selected coefficients dominate any prescribed null sequence infinitely often.
-/

public section

open Set Function Filter Topology Real

namespace AddCircle

/-- **Realization of summable Fourier data on a prescribed sequence of frequencies.**
On the circle of period $T>0$, let $j_n$ be distinct integers and let $w_n$ be complex numbers
with $\sum_n |w_n|<\infty$. There is a continuous complex-valued function whose normalized
Fourier coefficient at $j_n$ is $w_n$ for every $n$, and whose other Fourier coefficients are zero.

Source: The slow-decay problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8, Exercise 11.8.13,
p. 207. Realization of prescribed sparse data for any positive period is derived here. -/
theorem exists_continuous_sparse_fourier {T : ℝ} [Fact (0 < T)] {j : ℕ → ℤ} (hj : Injective j)
    {w : ℕ → ℂ} (hw : Summable fun n => ‖w n‖) :
    ∃ f : C(AddCircle T, ℂ), (∀ n, fourierCoeff f (j n) = w n) ∧
      ∀ k ∉ range j, fourierCoeff f k = 0 := by
  classical
  let c := extend j w (fun _ => 0)
  have hin (n : ℕ) : c (j n) = w n := hj.extend_apply _ _ _
  have hout (k : ℤ) (hk : k ∉ range j) : c k = 0 := extend_apply' _ _ k hk
  have hsum : Summable fun k => ‖c k‖ := by
    apply (hj.summable_iff (f := fun k => ‖c k‖) (fun k hk => by simp [hout k hk])).mp
    simpa only [comp_def, hin] using hw
  let f (x : AddCircle T) := ∑' k : ℤ, fourier k x • c k
  have hc : Continuous f := by
    apply continuous_tsum (fun k => (fourier k).continuous.smul continuous_const) hsum
    intro k x
    change ‖fourier k x • c k‖ ≤ ‖c k‖
    simp [fourier_apply]
  have he : fourierCoeff f = c := fourierCoeff_tsum_fourier_smul hsum
  exact ⟨⟨f, hc⟩, fun n => (congrFun he (j n)).trans (hin n),
    fun k hk => (congrFun he k).trans (hout k hk)⟩

/-- **Sparse Fourier coefficients can dominate a prescribed null sequence.**
For every real sequence $a_k\to0$ and every period $T>0$, there are a continuous complex-valued
function on the circle of period $T$ and strictly increasing natural frequencies $j_n$ such that
$a_{j_n}\le 2^{-n}$ and the Fourier coefficient at $j_n$ is exactly $2^{-n}$. At all integer
frequencies outside this sequence the coefficients vanish.

Source: The slow-decay problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.8, Exercise 11.8.13,
p. 207. The geometric coefficients, exact support and arbitrary positive period are derived here. -/
theorem exists_geometric_fourier_subsequence {T : ℝ} [Fact (0 < T)] {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    ∃ (f : C(AddCircle T, ℂ)) (j : ℕ → ℕ), StrictMono j ∧
      (∀ n, a (j n) ≤ (1 / 2 : ℝ) ^ n ∧ fourierCoeff f (j n) = ((1 / 2 : ℝ) ^ n : ℝ)) ∧
      ∀ k : ℤ, k ∉ range (fun n => (j n : ℤ)) → fourierCoeff f k = 0 := by
  have htail (n : ℕ) := eventually_atTop.mp (ha.eventually_lt_const
    (by positivity : 0 < (1 / 2 : ℝ) ^ n))
  choose B hB using htail
  let j : ℕ → ℕ := Nat.rec (B 0) (fun n prev => max (prev + 1) (B (n + 1)))
  have hj : StrictMono j := strictMono_nat_of_lt_succ (fun n =>
    (Nat.lt_succ_self (j n)).trans_le (le_max_left _ _))
  have hge (n) : B n ≤ j n := by cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  let J (n : ℕ) : ℤ := Int.ofNat (j n)
  have hJ : Injective J := fun _ _ he => hj.injective (Int.ofNat.inj he)
  let w (n : ℕ) : ℂ := Complex.ofReal ((1 / 2 : ℝ) ^ n)
  have hw' (n : ℕ) : ‖w n‖ = (1 / 2 : ℝ) ^ n :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (by positivity))
  have hw : Summable (fun n => ‖w n‖) := by simpa only [hw'] using summable_geometric_two
  obtain ⟨f, hf, hzero⟩ := exists_continuous_sparse_fourier (T := T) hJ hw
  exact ⟨f, j, hj, fun n => ⟨(hB n _ (hge n)).le, hf n⟩, hzero⟩

private theorem coeff_conjugate {T : ℝ} [Fact (0 < T)] (g : AddCircle T → ℂ) (k : ℤ) :
    fourierCoeff (fun x => (starRingEnd ℂ) (g x)) k = (starRingEnd ℂ) (fourierCoeff g (-k)) := by
  simp only [fourierCoeff, neg_neg, smul_eq_mul, ← integral_conj, map_mul, fourier_neg]

/-- **Fourier coefficients of continuous periodic functions have no universal decay rate.**
Given any real sequence $a_k\to0$, there is a continuous real-valued $2\pi$-periodic function
such that for every natural number $N$ there is $k\ge N$ with $|\widehat f(k)|\ge a_k$.
The complex Fourier coefficients are normalized over $[-\pi,\pi]$.

Source: The existence of a continuous $2\pi$-periodic function with this lower bound is posed as
an exercise in Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3,
§11.8, Exercise 11.8.13, p. 207. The choice of a real-valued witness is derived here. -/
theorem exists_periodic_fourier_coefficients_slow_decay {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Periodic f (2 * π) ∧ ∀ N : ℕ, ∃ k ≥ N,
      a k ≤ ‖fourierCoeffOn (neg_lt_self pi_pos) (fun x => (f x : ℂ)) (k : ℤ)‖ := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  obtain ⟨g, j, hj, hv, hz⟩ := exists_geometric_fourier_subsequence (T := 2 * π) ha
  let f (x : ℝ) := 2 * (g (x : AddCircle (2 * π))).re
  refine ⟨f, continuous_const.mul (Complex.continuous_re.comp
    (g.continuous.comp QuotientAddGroup.continuous_mk)),
    fun x => congrArg (fun t => 2 * (g t).re) (coe_add_period _ x), fun N => ?_⟩
  let k := j (N + 1)
  have hk : N < k := (Nat.lt_succ_self N).trans_le (hj.id_le (N + 1))
  refine ⟨k, hk.le, ?_⟩
  let u (x : AddCircle (2 * π)) := g x + (starRingEnd ℂ) (g x)
  have he : fourierCoeffOn (neg_lt_self pi_pos) (fun x => (f x : ℂ)) k = fourierCoeff u k := by
    rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ (-π)]
    simp only [fourier_coe_apply, sub_neg_eq_add, ← two_mul, show -π + 2 * π = π by ring, f, u,
      Complex.add_conj]
  have hneg : -(k : ℤ) ∉ range (fun n => (j n : ℤ)) := by
    rintro ⟨n, heq⟩
    change (j n : ℤ) = -(k : ℤ) at heq
    omega
  have hu : fourierCoeff u k = fourierCoeff g k + (starRingEnd ℂ) (fourierCoeff g (-(k : ℤ))) := by
    have h := fourierCoeff.add (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((Complex.continuous_conj.comp g.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    exact (congrFun h (k : ℤ)).trans (congrArg (fourierCoeff g k + ·) (coeff_conjugate g k))
  rw [he, hu, hz _ hneg, map_zero, add_zero, (hv (N + 1)).2, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  exact (hv (N + 1)).1

end AddCircle
