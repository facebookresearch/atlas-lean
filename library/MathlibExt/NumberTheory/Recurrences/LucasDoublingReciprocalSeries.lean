/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LucasSequence
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import MathlibExt.NumberTheory.Recurrences.LucasSequenceDivisibilityIsLucasFrobeniusPseudoprimeOfIsEulerLucasPseudoprime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Reciprocal series of Lucas sequences with doubling subscripts

For a nonzero integer `P`, positive starting index `k`, and positive cut-off `n`,
we prove the finite reciprocal sum for Lucas parameters `(P, -1)` and its infinite-series
limit. The two doubling identities telescope all terms after the initial pair. The real Binet
roots show that every denominator is nonzero and that even-indexed companion terms are at least
`2`, so the remainder decays geometrically. The source allows any nonzero real parameter;
the integer specialization here uses the library's integer Lucas sequences.

## References

- Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences 27
  (2024), Article 24.6.2, pp. 1–57, Proposition 12 (p. 23) and equation (68) (p. 24).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
- Stanley Rabinowitz, *A Note on the Sum $1/w_{k2^n}$*, Missouri Journal of Mathematical Sciences
  10 (1998), pp. 141–146, equation (4), the starting reciprocal identity in Adegoke, §3.7.
-/

namespace MathlibExt.NumberTheory.Recurrences.LucasDoublingReciprocalSeries

open Filter MetaMathlibExt
open MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
open scoped Topology BigOperators

/-- **Reciprocal series of Lucas sequences with doubling subscripts.** Let $P \ne 0$ be an
integer and let $U_m = U_m(P, -1)$ and $V_m = V_m(P, -1)$ be the Lucas sequences with parameters
$(P, -1)$, so $U_0 = 0$, $U_1 = 1$, $V_0 = 2$, $V_1 = P$, and both satisfy
$X_{m+2} = P X_{m+1} + X_m$. For every integer $k \ge 1$ and every integer $n \ge 1$,
$$\sum_{j=0}^{n} \frac{2^j V_{k 2^j}}{U_{k 2^j}^2} = \frac{2(-1)^k + V_k}{U_k^2} +
\frac{2(1 - (-1)^k) V_{2k}}{U_{2k}^2} - \frac{2^{n+1}}{U_{k 2^n}^2},$$
and the real series $\sum_{j \ge 0} 2^j V_{k 2^j} / U_{k 2^j}^2$ has sum
$$\frac{2(-1)^k + V_k}{U_k^2} + \frac{2(1 - (-1)^k) V_{2k}}{U_{2k}^2}.$$

The paper's real parameter $p$ is restricted here to integers $P$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 12
(`jis-2024-24.6.2-prop-12`). -/
public theorem sum_two_pow_lucasV_div_lucasU_sq_doubling
    (P : ℤ) (hP : P ≠ 0) (k : ℕ) (hk : 0 < k) :
    (∀ n : ℕ, 0 < n →
      ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j *
          (lucasV ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) ^ 2 =
        ((-1 : ℝ) ^ k * 2 + (lucasV ⟨P, -1, by norm_num⟩ k : ℝ)) /
            (lucasU ⟨P, -1, by norm_num⟩ k : ℝ) ^ 2 +
          2 * (1 - (-1 : ℝ) ^ k) * (lucasV ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) ^ 2 -
          (2 : ℝ) ^ (n + 1) / (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ n) : ℝ) ^ 2) ∧
      HasSum (fun j : ℕ => (2 : ℝ) ^ j *
          (lucasV ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (k * 2 ^ j) : ℝ) ^ 2)
        (((-1 : ℝ) ^ k * 2 + (lucasV ⟨P, -1, by norm_num⟩ k : ℝ)) /
            (lucasU ⟨P, -1, by norm_num⟩ k : ℝ) ^ 2 +
          2 * (1 - (-1 : ℝ) ^ k) * (lucasV ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) /
            (lucasU ⟨P, -1, by norm_num⟩ (2 * k) : ℝ) ^ 2) := by
  let A : LucasSequenceParams := ⟨P, -1, by norm_num⟩
  let U : ℕ → ℝ := fun i => lucasU A i
  let V : ℕ → ℝ := fun i => lucasV A i
  let d := Real.sqrt ((P : ℝ) ^ 2 + 4)
  let a := ((P : ℝ) + d) / 2
  let b := ((P : ℝ) - d) / 2
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hd2 : d ^ 2 = (P : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hab : a ≠ b := by dsimp [a, b]; linarith
  have hprod : a * b = -1 := by dsimp [a, b]; nlinarith [hd2]
  have hsum : a + b = (P : ℝ) := by dsimp [a, b]; ring
  have hsq : a ^ 2 ≠ b ^ 2 := by
    intro h
    have hp : a + b ≠ 0 := hsum ▸ (by exact_mod_cast hP : (P : ℝ) ≠ 0)
    have hz : (a - b) * (a + b) = 0 := by nlinarith
    exact (mul_ne_zero (sub_ne_zero.mpr hab) hp) hz
  have hq : a * b = (A.q : ℝ) := by change a * b = ((-1 : ℤ) : ℝ); simpa using hprod
  have hB := (lucas_binet_formulas_of_field A a b hsum hq).1 hab
  have hU (i : ℕ) (hi : 0 < i) : U i ≠ 0 := by
    change (lucasU A i : ℝ) ≠ 0
    rw [(hB i).1]
    refine div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hab)
    intro heq
    apply hsq
    apply (pow_left_inj₀ (sq_nonneg a) (sq_nonneg b) hi.ne').mp
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 i, pow_mul, pow_mul, heq]
  have hV (i : ℕ) : 2 ≤ V (2 * i) := by
    change 2 ≤ (lucasV A (2 * i) : ℝ)
    rw [(hB _).2, Nat.mul_comm 2 i, pow_mul, pow_mul]
    have h := (mul_pow a b i).symm.trans (congrArg (fun x : ℝ => x ^ i) hprod)
    have h' : |a ^ i * b ^ i| = 1 := by rw [h, abs_pow, abs_neg, abs_one, one_pow]
    have h₁ := (abs_le.mp (le_of_eq h')).1
    have h₂ := (abs_le.mp (le_of_eq h')).2
    rcases le_total 0 (a ^ i * b ^ i) with hpos | hneg
    · rw [abs_of_nonneg hpos] at h'
      nlinarith [sq_nonneg (a ^ i - b ^ i)]
    · rw [abs_of_nonpos hneg] at h'
      nlinarith [sq_nonneg (a ^ i + b ^ i)]
  let K : ℕ → ℕ := fun j => k * 2 ^ j
  have hK (j : ℕ) : K (j + 1) = 2 * K j := by simp only [K, pow_succ]; ac_rfl
  have hK0 : K 0 = k := by simp [K]
  have hnU (j : ℕ) : U (K j) ≠ 0 := hU _ (Nat.mul_pos hk (by positivity))
  have hstepU (j : ℕ) : U (K (j + 1)) = U (K j) * V (K j) := by
    rw [hK]
    dsimp only [U, V]
    exact_mod_cast lucasU_two_mul_eq_lucasU_mul_lucasV A (K j)
  have hstepV (j : ℕ) : V (K (j + 1)) = V (K j) ^ 2 - 2 * (-1 : ℝ) ^ K j := by
    rw [hK]
    dsimp only [V]
    have h : lucasV A (2 * K j) = lucasV A (K j) ^ 2 - 2 * (-1 : ℤ) ^ K j :=
      lucasV_two_mul A (K j)
    exact_mod_cast h
  have hnV (j : ℕ) : V (K j) ≠ 0 := by
    intro h
    exact hnU (j + 1) (by rw [hstepU, h, mul_zero])
  have hposV (j : ℕ) : 2 ≤ V (K (j + 1)) := hK j ▸ hV (K j)
  let f : ℕ → ℝ := fun j => (2 : ℝ) ^ j * V (K j) / U (K j) ^ 2
  let r : ℕ → ℝ := fun j => (2 : ℝ) ^ (j + 1) / U (K j) ^ 2
  let c : ℝ := ((-1 : ℝ) ^ k * 2 + V k) / U k ^ 2 +
    2 * (1 - (-1 : ℝ) ^ k) * V (2 * k) / U (2 * k) ^ 2
  have htel (j : ℕ) : f (j + 2) = r (j + 1) - r (j + 2) := by
    have heven : (-1 : ℝ) ^ K (j + 1) = 1 := by rw [hK, pow_mul]; norm_num
    have hv := hstepV (j + 1)
    rw [heven, mul_one] at hv
    dsimp only [f, r]
    rw [hstepU (j + 1), hv, pow_succ (2 : ℝ) (j + 2)]
    field_simp [hnU, hnV]
  have hinit : ∑ j ∈ Finset.range (1 + 1), f j = c - r 1 := by
    have h01 : K 1 = 2 * k := by simpa only [hK0] using hK 0
    have hv : V (2 * k) = V k ^ 2 - 2 * (-1 : ℝ) ^ k := by
      simpa only [hK0, h01] using hstepV 0
    have hu : U (2 * k) = U k * V k := by simpa only [hK0, h01] using hstepU 0
    have huv : V k ≠ 0 := by simpa only [hK0] using hnV 0
    have hsign : (-1 : ℝ) ^ (k * 2) = 1 := by rw [Nat.mul_comm, pow_mul]; norm_num
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, r, c, hK0, h01,
      pow_zero, pow_one, one_mul, hu, hv]
    field_simp [hU k hk, huv]
    ring_nf
    rw [hsign]
    ring
  have hfinite (n : ℕ) (hn : 0 < n) : ∑ j ∈ Finset.range (n + 1), f j = c - r n := by
    induction n, hn using Nat.le_induction with
    | base => exact hinit
    | succ n hn ihn =>
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [Finset.sum_range_succ, ihn, show 1 + j + 1 = j + 2 by omega, htel,
        show 1 + j = j + 1 by omega]
      ring
  have hr (j : ℕ) : 0 ≤ r j := by dsimp [r]; positivity
  have hrstep (j : ℕ) : r (j + 2) ≤ (1 / 2 : ℝ) * r (j + 1) := by
    have hV2 : 4 ≤ V (K (j + 1)) ^ 2 := by nlinarith [hposV j]
    have hs : r (j + 2) = r (j + 1) * (2 / V (K (j + 1)) ^ 2) := by
      dsimp only [r]
      rw [hstepU (j + 1), pow_succ (2 : ℝ) (j + 2), mul_pow, div_mul_div_comm]
    rw [hs, mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (by linarith)) (hr _)
  have hrgeo (j : ℕ) : r (j + 1) ≤ (1 / 2 : ℝ) ^ j * r 1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        r (j + 1 + 1) ≤ (1 / 2 : ℝ) * r (j + 1) := hrstep j
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j * r 1) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (j + 1) * r 1 := by rw [pow_succ]; ring
  have hr0 : Tendsto (fun j => r (j + 1)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 1)
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun j => hr (j + 1)) hrgeo
  refine ⟨hfinite, ?_⟩
  have htail : HasSum (fun j : ℕ => f (j + 1)) (c - f 0) := by
    have hnn (j : ℕ) : 0 ≤ f (j + 1) :=
      div_nonneg (mul_nonneg (by positivity) ((by norm_num : (0 : ℝ) ≤ 2).trans (hposV j)))
        (sq_nonneg _)
    refine (hasSum_iff_tendsto_nat_of_nonneg hnn _).2 ?_
    apply (tendsto_add_atTop_iff_nat 1).mp
    have h := tendsto_const_nhds (x := c) |>.sub hr0 |>.sub (tendsto_const_nhds (x := f 0))
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    have hsum := Finset.sum_range_succ' f (n + 1)
    rw [hfinite (n + 1) (Nat.succ_pos _)] at hsum
    linarith
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one] using htail

end MathlibExt.NumberTheory.Recurrences.LucasDoublingReciprocalSeries
