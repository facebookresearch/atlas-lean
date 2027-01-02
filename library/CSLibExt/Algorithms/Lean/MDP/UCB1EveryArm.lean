/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.UCB1.Basic

/-!
# Every arm is played infinitely often by UCB1

For rewards in `[0, 1]`, every run satisfying `IsUCB1Run` explores every arm infinitely often.
More explicitly, after a deterministic time exponential in `m`, every arm has been played more
than `m` times. No probability or independence assumption is used.

The formal run predicate is `Cslib.MachineLearning.UCB1.IsUCB1Run`: it permits any order for
the first play of each arm and arbitrary tie-breaking among later index maximizers.

## Main results

* `count_gt_and_tendsto_count`: the explicit deterministic lower bound on every arm's play count
  and the fact that this count tends to infinity.

## References

L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo planning*, ECML 2006, LNCS 4212,
282–293 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.UCB1

open Cslib.MachineLearning.UCB1
open Real Finset Filter

variable {K : ℕ} {x : Fin K → ℕ → ℝ} {A : ℕ → Fin K}

-- The explicit rate used in `count_gt_and_tendsto_count`.
private theorem count_gt (hA : IsUCB1Run x A)
    (hx : ∀ j n, x j n ∈ Set.Icc (0 : ℝ) 1) (a : Fin K) {m t : ℕ}
    (ht : K + ⌈Real.exp (2 * m)⌉₊ + K * (4 * m + 1) < t) :
    m < Nat.count (A · = a) t := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · have hKt : K ≤ t := by omega
    have hcount : 1 ≤ Nat.count (A · = a) t :=
      (hA.1 a).ge.trans (Nat.count_monotone _ hKt)
    omega
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
  by_contra hnot
  have hcat : Nat.count (A · = a) t ≤ m := Nat.le_of_not_gt hnot
  let s₀ := K + ⌈Real.exp (2 * m)⌉₊
  have hs₀t : s₀ < t := by
    dsimp [s₀]
    omega
  have hplayed {s : ℕ} (hs₀s : s₀ ≤ s) (hst : s < t) :
      Nat.count (A · = A s) s ≤ 4 * m := by
    let ca := Nat.count (A · = a) s
    let cb := Nat.count (A · = A s) s
    have hKs : K ≤ s := by
      dsimp [s₀] at hs₀s
      omega
    have hceil : ⌈Real.exp (2 * m)⌉₊ ≤ s := by
      dsimp [s₀] at hs₀s
      omega
    have hexp : Real.exp (2 * (m : ℝ)) ≤ (s : ℝ) := (Nat.ceil_le).mp hceil
    have hspos : (0 : ℝ) < s := (Real.exp_pos _).trans_le hexp
    have hlog : 2 * (m : ℝ) ≤ Real.log s :=
      (Real.le_log_iff_exp_le hspos).mpr (by simpa using hexp)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlogpos : 0 < Real.log s := by nlinarith
    have hca1 : 1 ≤ ca := by
      dsimp [ca]
      exact (hA.1 a).ge.trans (Nat.count_monotone _ hKs)
    have hcb1 : 1 ≤ cb := by
      dsimp [cb]
      exact (hA.1 (A s)).ge.trans (Nat.count_monotone _ hKs)
    have hcam : ca ≤ m := by
      dsimp [ca]
      exact (Nat.count_monotone _ hst.le).trans hcat
    have hca0 : (0 : ℝ) < ca := by exact_mod_cast hca1
    have hcb0 : (0 : ℝ) < cb := by exact_mod_cast hcb1
    let ua : ℝ := 2 * Real.log s / ca
    let ub : ℝ := 2 * Real.log s / cb
    have hua0 : 0 ≤ ua := by positivity
    have hub0 : 0 ≤ ub := by positivity
    have hua4 : 4 ≤ ua := by
      dsimp [ua]
      rw [le_div_iff₀ hca0]
      have hcam' : (ca : ℝ) ≤ m := by exact_mod_cast hcam
      nlinarith
    have hsqrta2 : 2 ≤ √ua := by
      nlinarith [Real.sq_sqrt hua0, Real.sqrt_nonneg ua]
    have hmean_a : 0 ≤ (∑ n ∈ range ca, x a n) / ca := by
      exact div_nonneg (sum_nonneg fun n hn ↦ (hx a n).1) hca0.le
    have hsum_b : (∑ n ∈ range cb, x (A s) n) ≤ (cb : ℝ) := by
      calc
        (∑ n ∈ range cb, x (A s) n) ≤ ∑ n ∈ range cb, (1 : ℝ) :=
          sum_le_sum fun n hn ↦ (hx (A s) n).2
        _ = (cb : ℝ) := by simp
    have hmean_b : (∑ n ∈ range cb, x (A s) n) / cb ≤ 1 :=
      (div_le_one hcb0).mpr hsum_b
    have hidx := hA.2 s hKs a
    change (∑ n ∈ range ca, x a n) / ca + √ua ≤
      (∑ n ∈ range cb, x (A s) n) / cb + √ub at hidx
    by_contra hcbm
    have hbig : 4 * m < cb := Nat.lt_of_not_ge hcbm
    have hca_cb : (4 : ℝ) * ca < cb := by
      exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left 4 hcam) hbig
    have hnum : 0 < 2 * Real.log s := by positivity
    have hua_eq : ua * ca = 2 * Real.log s := by
      dsimp [ua]
      field_simp
    have hub_eq : ub * cb = 2 * Real.log s := by
      dsimp [ub]
      field_simp
    have hubpos : 0 < ub := by positivity
    have hmul' := mul_lt_mul_of_pos_left hca_cb hubpos
    have hmul : 4 * ub * ca < ub * cb := by nlinarith
    have hub_lt : 4 * ub < ua := by
      nlinarith [hua_eq, hub_eq, hmul]
    have hsqrt_lt : 2 * √ub < √ua := by
      nlinarith [Real.sq_sqrt hua0, Real.sq_sqrt hub0, Real.sqrt_nonneg ua,
        Real.sqrt_nonneg ub]
    nlinarith
  let d := t - s₀
  have hs₀d : s₀ + d = t := Nat.add_sub_of_le hs₀t.le
  have htail (b : Fin K) : Nat.count (fun n ↦ A (s₀ + n) = b) d ≤ 4 * m + 1 := by
    have hall (n : ℕ) (hn : n ≤ d) :
        Nat.count (fun r ↦ A (s₀ + r) = b) n ≤ 4 * m + 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
          have ihn := ih (by omega)
          rw [Nat.count_succ]
          by_cases hb : A (s₀ + n) = b
          · rw [ite_eq_left hb]
            have hsnt : s₀ + n < t := by omega
            have hp := hplayed (s := s₀ + n) (by omega) hsnt
            have hp' : Nat.count (A · = b) (s₀ + n) ≤ 4 * m := by simpa [hb] using hp
            have hadd := Nat.count_add (fun r ↦ A r = b) s₀ n
            have hle : Nat.count (fun r ↦ A (s₀ + r) = b) n ≤
                Nat.count (A · = b) (s₀ + n) := by
              rw [hadd]
              omega
            omega
          · rw [ite_eq_right hb]
            omega
    exact hall d le_rfl
  have hsum (n : ℕ) : (∑ b : Fin K, Nat.count (fun r ↦ A (s₀ + r) = b) n) = n := by
    induction n with
    | zero => simp
    | succ n ih =>
        simp only [Nat.count_succ, sum_add_distrib, ih]
        simp
  have hd : d ≤ K * (4 * m + 1) := by
    calc
      d = ∑ b : Fin K, Nat.count (fun r ↦ A (s₀ + r) = b) d := (hsum d).symm
      _ ≤ ∑ _b : Fin K, (4 * m + 1) := sum_le_sum fun b _ ↦ htail b
      _ = K * (4 * m + 1) := by simp
  have ht' : t ≤ s₀ + K * (4 * m + 1) := by omega
  dsimp [s₀] at ht'
  omega

/-- **UCB1 plays every arm infinitely often, at a logarithmic rate.** Consider $K$ arms. The
$n$-th play of arm $j$ gives a reward $x_j(n) \in [0,1]$. UCB1 plays each arm once among its first
$K$ plays, in any order. After $t \ge K$ plays, write $n_j(t)$ for the number of times arm $j$ has
been played and $\bar{x}_j(t)$ for the mean of its observed rewards. The next arm maximizes

$$
\bar{x}_j(t) + \sqrt{\frac{2\ln t}{n_j(t)}},
$$

with ties broken arbitrarily. For every arm $a$:

1. for every $m \in \mathbb{N}$ and every $t > K + \lceil e^{2m}\rceil + K(4m+1)$,
   $n_a(t) > m$;
2. $n_a(t) \to \infty$ as $t \to \infty$.

The statements are deterministic and require neither independence nor a probability measure.

Source: derived here. Background: L. Kocsis and Cs. Szepesvári, *Bandit based Monte-Carlo
planning*, ECML 2006, LNCS 4212, 282–293 (not read; unverified). -/
theorem count_gt_and_tendsto_count (hA : IsUCB1Run x A)
    (hx : ∀ j n, x j n ∈ Set.Icc (0 : ℝ) 1) (a : Fin K) :
    (∀ {m t : ℕ}, K + ⌈Real.exp (2 * m)⌉₊ + K * (4 * m + 1) < t →
      m < Nat.count (A · = a) t) ∧
      Tendsto (fun t ↦ Nat.count (A · = a) t) atTop atTop := by
  refine ⟨fun ht ↦ count_gt hA hx a ht, ?_⟩
  refine tendsto_atTop.2 fun m ↦ ?_
  let T := K + ⌈Real.exp (2 * ((m + 1 : ℕ) : ℝ))⌉₊ + K * (4 * (m + 1) + 1) + 1
  filter_upwards [eventually_ge_atTop T] with t ht
  have hcount := count_gt hA hx a (m := m + 1) (t := t) (by
    dsimp [T] at ht ⊢
    omega)
  omega

end Cslib.Algorithms.Lean.MarkovDecision.UCB1
