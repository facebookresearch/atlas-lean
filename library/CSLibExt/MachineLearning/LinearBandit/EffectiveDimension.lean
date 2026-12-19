/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Effective dimension of a diagonal regularizer

For a horizon $T$ and numbers $0 < \lambda_1 \le \dots \le \lambda_N$, the effective dimension
is the largest $d \in \{1, \dots, N\}$ with $(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$.

The definition below takes any real numbers $\lambda_1, \dots, \lambda_N$ and any natural horizon.
When $\lambda_1 > 0$, the effective dimension lies in $\{1, \dots, N\}$, satisfies the inequality,
and is at least every index of $\{1, \dots, N\}$ that satisfies it; every larger index fails it.
When moreover $\lambda_1 \le \dots \le \lambda_N$, the indices that satisfy the inequality are
exactly those up to the effective dimension. When $\lambda_1 > 0$, the effective dimension is also
nondecreasing in the horizon, since $T / \log(1 + T/\lambda_1)$ then is; this needs neither the
positivity of the other entries nor their order.

## Implementation notes

The numbers are indexed from $0$: the entry of index $j$ is $\lambda_{j+1}$, and the index $j$
stands for $d = j + 1$, so that the inequality reads
$j\,\lambda_{j+1} \le T / \log(1 + T/\lambda_1)$. The effective dimension is the largest $j + 1$
over the indices $j$ that satisfy it, and $0$ when there is none. Division by zero gives zero, so
the right side is $0$ at $T = 0$.

## References

* [M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*
  (§4.1, Definition 1, PDF p. 3; Algorithm 1, PDF p. 4)][spectral2014valko]
-/

@[expose] public section

open Finset Real

namespace Cslib.MachineLearning.LinearBandit

variable {N : ℕ}

/-- **Effective dimension of a diagonal regularizer.** Let $N \ge 1$, let $\lambda_1, \dots,
\lambda_N$ be real numbers and let $T \ge 0$ be an integer. The effective dimension for the horizon
$T$ is the largest $d \in \{1, \dots, N\}$ with

$$
(d - 1)\, \lambda_d \le \frac{T}{\log(1 + T/\lambda_1)},
$$

and $0$ if no $d$ satisfies this. The right side is read with $x / 0 = 0$, $\log 0 = 0$ and
$\log x = \log \lvert x \rvert$ for $x < 0$; in particular it is $0$ when $T = 0$.

Source: [M. Valko, R. Munos, B. Kveton and T. Kocák, *Spectral Bandits for Smooth Graph Functions*
(§4.1, Definition 1, PDF p. 3; Algorithm 1, PDF p. 4)][spectral2014valko], for a number $T \ge 1$
of rounds and $0 < \lambda_1 \le \dots \le \lambda_N$. The definition here assumes neither the
order, nor the signs, nor $T \ge 1$. -/
noncomputable def effectiveDimension [NeZero N] (lam : Fin N → ℝ) (T : ℕ) : ℕ :=
  -- The index `j` stands for `d = j + 1`, and `lam j` for `λ_{j+1}`.
  (univ.filter fun j : Fin N ↦ (j : ℝ) * lam j ≤ T / log (1 + T / lam 0)).sup fun j ↦ j.val + 1

-- The right side `T / log (1 + T / λ)` is nonnegative for `λ > 0` and `T ≥ 0`.
private theorem div_log_one_add_div_nonneg {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    0 ≤ T / log (1 + T / lam) :=
  div_nonneg hT (log_nonneg (by have := div_nonneg hT hlam.le; linarith))

-- The right side `T / log (1 + T / λ)` is nondecreasing in `T ≥ 0`, as `log (1 + T / λ)` is concave
-- in `T` and vanishes at `T = 0`.
private theorem div_log_one_add_div_mono {lam t T : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    (htT : t ≤ T) : t / log (1 + t / lam) ≤ T / log (1 + T / lam) := by
  rcases ht.eq_or_lt with h0 | htpos
  · rw [← h0, zero_div]
    exact div_log_one_add_div_nonneg hlam (ht.trans htT)
  have hTpos : 0 < T := htpos.trans_le htT
  have hlt : 0 < log (1 + t / lam) := log_pos (by have := div_pos htpos hlam; linarith)
  have hlT : 0 < log (1 + T / lam) := log_pos (by have := div_pos hTpos hlam; linarith)
  -- Concavity between `1` and `1 + T / λ`: `log (1 + t / λ) ≥ (t / T) log (1 + T / λ)`.
  have hθ0 : 0 ≤ t / T := div_nonneg ht hTpos.le
  have hθ1 : t / T ≤ 1 := (div_le_one hTpos).2 htT
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := 1 + T / lam)
    (Set.mem_Ioi.2 one_pos) (Set.mem_Ioi.2 (by have := div_pos hTpos hlam; linarith))
    (sub_nonneg.2 hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, log_one, mul_zero, zero_add] at hconc
  have heq : (1 - t / T) * 1 + t / T * (1 + T / lam) = 1 + t / lam := by
    field_simp
    ring
  rw [heq] at hconc
  rw [div_le_div_iff₀ hlt hlT]
  calc t * log (1 + T / lam) = T * (t / T * log (1 + T / lam)) := by field_simp
    _ ≤ T * log (1 + t / lam) := mul_le_mul_of_nonneg_left hconc hTpos.le

/-- **The effective dimension is at most the number of entries.** Let $N \ge 1$, let
$\lambda_1, \dots, \lambda_N$ be real numbers and let $T \ge 0$ be an integer. The effective
dimension for the horizon $T$ is the largest $d \in \{1, \dots, N\}$ with
$(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$, and $0$ if there is none; the right side is read
with $x / 0 = 0$, $\log 0 = 0$ and $\log x = \log \lvert x \rvert$ for $x < 0$, so that it is $0$
when $T = 0$. The effective dimension is at most $N$. -/
theorem effectiveDimension_le [NeZero N] (lam : Fin N → ℝ) (T : ℕ) :
    effectiveDimension lam T ≤ N :=
  Finset.sup_le fun j _ ↦ j.isLt

/- Maximality: every `d = j + 1` that satisfies the inequality is at most the effective
dimension. -/
theorem le_effectiveDimension [NeZero N] {lam : Fin N → ℝ} {T : ℕ} {j : Fin N}
    (hj : (j : ℝ) * lam j ≤ T / log (1 + T / lam 0)) : j.val + 1 ≤ effectiveDimension lam T :=
  le_sup (f := fun j : Fin N ↦ j.val + 1) (mem_filter.2 ⟨mem_univ j, hj⟩)

/-- **Indices above the effective dimension fail its inequality.** Let $N \ge 1$, let
$\lambda_1, \dots, \lambda_N$ be real numbers and let $T \ge 0$ be an integer. The effective
dimension for the horizon $T$ is the largest $d \in \{1, \dots, N\}$ with
$(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$, and $0$ if there is none; the right side is read
with $x / 0 = 0$, $\log 0 = 0$ and $\log x = \log \lvert x \rvert$ for $x < 0$, so that it is $0$
when $T = 0$. Every $d \in \{1, \dots, N\}$ larger than the effective dimension has
$(d - 1)\lambda_d > T / \log(1 + T/\lambda_1)$; when no index satisfies the inequality, this holds
for every $d \in \{1, \dots, N\}$. -/
theorem lt_of_effectiveDimension_le [NeZero N] {lam : Fin N → ℝ} {T : ℕ} {j : Fin N}
    (hj : effectiveDimension lam T ≤ j.val) : (T : ℝ) / log (1 + T / lam 0) < j * lam j := by
  by_contra h
  have := le_effectiveDimension (not_lt.1 h)
  omega

/- Admissibility: when `0 < lam 0`, the effective dimension is some `d = j + 1` that satisfies the
inequality. -/
theorem exists_effectiveDimension_eq [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0) (T : ℕ) :
    ∃ j : Fin N, j.val + 1 = effectiveDimension lam T ∧
      (j : ℝ) * lam j ≤ T / log (1 + T / lam 0) := by
  have h0 : (0 : Fin N) ∈ univ.filter fun j : Fin N ↦ (j : ℝ) * lam j ≤ T / log (1 + T / lam 0) :=
    mem_filter.2 ⟨mem_univ 0, by
      simpa using div_log_one_add_div_nonneg hpos (Nat.cast_nonneg (α := ℝ) T)⟩
  obtain ⟨j, hj, hsup⟩ := exists_mem_eq_sup _ ⟨0, h0⟩ fun j : Fin N ↦ j.val + 1
  exact ⟨j, hsup.symm, (mem_filter.1 hj).2⟩

/-- **The effective dimension is at least one.** Let $N \ge 1$, let $\lambda_1, \dots, \lambda_N$
be real numbers with $\lambda_1 > 0$ and let $T \ge 0$ be an integer. The effective dimension for
the horizon $T$ is the largest $d \in \{1, \dots, N\}$ with
$(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$, and $0$ if there is none; the right side is $0$
when $T = 0$, as $x / 0 = 0$. The effective dimension is at least $1$. -/
theorem one_le_effectiveDimension [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0) (T : ℕ) :
    1 ≤ effectiveDimension lam T := by
  obtain ⟨j, hj, -⟩ := exists_effectiveDimension_eq hpos T
  omega

/-- **The effective dimension is the largest index satisfying its inequality.** Let $N \ge 1$, let
$\lambda_1, \dots, \lambda_N$ be real numbers with $\lambda_1 > 0$ and let $T \ge 0$ be an integer.
The effective dimension for the horizon $T$ is the largest $d \in \{1, \dots, N\}$ with
$(d - 1)\lambda_d \le T / \log(1 + T/\lambda_1)$, and $0$ if there is none; the right side is $0$
when $T = 0$, as $x / 0 = 0$. The effective dimension lies in $\{1, \dots, N\}$ and satisfies the
inequality, and every $d \in \{1, \dots, N\}$ that satisfies it is at most the effective
dimension: it is the greatest element of the set of such $d$. -/
theorem isGreatest_effectiveDimension [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0) (T : ℕ) :
    IsGreatest {d | ∃ j : Fin N, j.val + 1 = d ∧ (j : ℝ) * lam j ≤ T / log (1 + T / lam 0)}
      (effectiveDimension lam T) :=
  ⟨exists_effectiveDimension_eq hpos T, fun _ ⟨_, hd, hj⟩ ↦ hd ▸ le_effectiveDimension hj⟩

/-- **The indices satisfying the inequality under an ordered spectrum.** Let $N \ge 1$, let
$0 < \lambda_1 \le \dots \le \lambda_N$ and let $T \ge 0$ be an integer. The effective dimension
$d$ for the horizon $T$ is the largest $k \in \{1, \dots, N\}$ with
$(k - 1)\lambda_k \le T / \log(1 + T/\lambda_1)$, and $0$ if there is none; the right side is $0$
when $T = 0$, as $x / 0 = 0$. Then an index $d' \in \{1, \dots, N\}$ satisfies
$(d' - 1)\lambda_{d'} \le T / \log(1 + T/\lambda_1)$ if and only if $d' \le d$. -/
theorem mul_le_iff_lt_effectiveDimension [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0)
    (hmono : Monotone lam) {T : ℕ} (j : Fin N) :
    (j : ℝ) * lam j ≤ T / log (1 + T / lam 0) ↔ j.val < effectiveDimension lam T := by
  refine ⟨fun hj ↦ le_effectiveDimension hj, fun hj ↦ ?_⟩
  obtain ⟨k, hk, hkle⟩ := exists_effectiveDimension_eq hpos T
  have hjk : j ≤ k := Fin.le_def.2 (by omega)
  have hlamj : 0 ≤ lam j := hpos.le.trans (hmono (Fin.zero_le j))
  calc (j : ℝ) * lam j ≤ k * lam j :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hlamj
    _ ≤ k * lam k := mul_le_mul_of_nonneg_left (hmono hjk) (Nat.cast_nonneg _)
    _ ≤ _ := hkle

/-- **The effective dimension is nondecreasing in the horizon.** Let $N \ge 1$ and let
$\lambda_1, \dots, \lambda_N$ be real numbers with $\lambda_1 > 0$. For an integer $t \ge 0$, the
effective dimension for the horizon $t$ is the largest $d \in \{1, \dots, N\}$ with
$(d - 1)\lambda_d \le t / \log(1 + t/\lambda_1)$, and $0$ if there is none; the right side is $0$
when $t = 0$, as $x / 0 = 0$. If $t \le T$ are nonnegative integers, the effective dimension for the
horizon $t$ is at most the one for the horizon $T$. -/
theorem effectiveDimension_mono [NeZero N] {lam : Fin N → ℝ} (hpos : 0 < lam 0) :
    Monotone (effectiveDimension lam) := fun t T htT ↦
  Finset.sup_le fun j hj ↦ le_effectiveDimension ((mem_filter.1 hj).2.trans
    (div_log_one_add_div_mono hpos (Nat.cast_nonneg t) (by exact_mod_cast htT)))

end Cslib.MachineLearning.LinearBandit
