/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Sampling.WithoutReplacement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Serfling's bound for sampling without replacement

Drawing without replacement tells more and more about the rest of the population. How much
sharper is the concentration? The exponent of Hoeffding's bound grows by the factor
$N/(N - n + 1)$.

**Setting.** A population is a finite set $s$ of $N$ units with values $c_i \in [0, R]$, where
$R > 0$, and mean $\mu = \frac{1}{N} \sum_{i \in s} c_i$ ($\mu = 0$ for $N = 0$, by the convention
$x/0 = 0$). The samples of $n$ units are the $\binom{N}{n}$ subsets $S \subseteq s$ with $n$
elements, each counted once, and the sum of a sample is $\sum_{i \in S} c_i$.

* `card_sample_tail_le_serfling`: for every $n \in \mathbb{N}$ and $t \ge 0$, at most
  $\exp(-2 n t^2 N/(N - n + 1)) \binom{N}{n}$ samples of $n$ units have a sum at least
  $n\mu + t n R$.
* `card_sample_lower_tail_le_serfling`: the same bound for the samples with a sum at most
  $n\mu - t n R$.

**Reading.** As a share of all samples, the bound is $\exp(-2 n t^2 N/(N - n + 1))$, against
$\exp(-2 n t^2)$ in Hoeffding's bound for sampling without replacement. For $N \ge 1$ the factor
$N/(N - n + 1)$ is $1$ for samples of one unit and $N$ for samples of the whole population.

## References

* R. J. Serfling, *Probability Inequalities for the Sum in Sampling
  without Replacement*, The Annals of Statistics 2 (1974).
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, Journal of the
  American Statistical Association 58 (1963).
-/

@[expose] public section

open Finset

namespace Finset

variable {ι : Type*}

/-! ### A bound on a sum of inverse squares -/

-- `∑_{k = 1}^{n} 1 / (N - k)² ≤ n (N - n + 1) / (N (N - n)²)` for `n < N`.
private theorem sum_inv_sq_le {N n : ℕ} (hn : n < N) :
    ∑ k ∈ range n, 1 / ((N : ℝ) - (k + 1)) ^ 2 ≤
      n * (N - n + 1) / (N * ((N : ℝ) - n) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have ih := ih (by omega)
    have hm : (0 : ℝ) < N - (n + 1) := by
      have : ((n + 1 : ℕ) : ℝ) < N := by exact_mod_cast hn
      push_cast at this
      linarith
    have hN : (0 : ℝ) < N := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have hm1 : (0 : ℝ) < N - n := by linarith
    -- the step of the right side is at least the new term
    have key : n * (N - n + 1) / (N * ((N : ℝ) - n) ^ 2) + 1 / ((N : ℝ) - (n + 1)) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * (N - ((n + 1 : ℕ) : ℝ) + 1) /
          (N * ((N : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) := by
      push_cast
      set m : ℝ := (N : ℝ) - (n + 1) with hmdef
      have hNm : (N : ℝ) = n + 1 + m := by rw [hmdef]; ring
      have e1 : (N : ℝ) - n = m + 1 := by rw [hNm]; ring
      rw [e1]
      rw [hNm]
      rw [← sub_nonneg]
      have hD : (0 : ℝ) < n + 1 + m := by positivity
      have e : (n + 1) * (m + 1) / ((n + 1 + m) * m ^ 2) -
          (n * (m + 1 + 1) / ((n + 1 + m) * (m + 1) ^ 2) + 1 / m ^ 2) =
          n * m / ((n + 1 + m) * m ^ 2 * (m + 1) ^ 2) := by
        field_simp
        ring
      rw [e]
      positivity
    linarith

/-! ### Adding one unit to a subset -/

-- Each `(k + 1)`-subset arises from `k + 1` pairs of a `k`-subset and a unit outside it.
private theorem sum_sum_sdiff_insert [DecidableEq ι] (s : Finset ι) (k : ℕ) (F : Finset ι → ℝ) :
    ∑ S ∈ powersetCard k s, ∑ y ∈ s \ S, F (insert y S) =
      (k + 1) * ∑ S ∈ powersetCard (k + 1) s, F S := by
  have h2 : (k + 1 : ℝ) * ∑ S ∈ powersetCard (k + 1) s, F S =
      ∑ S ∈ powersetCard (k + 1) s, ∑ _y ∈ S, F S := by
    rw [mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [sum_const, (mem_powersetCard.1 hS).2, nsmul_eq_mul]
    push_cast
    ring
  rw [h2, sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, y⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨insert_subset h.2.1 h.1.1, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem h.2.2, h.1.2]
  · rintro ⟨S, y⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    refine ⟨⟨(erase_subset _ _).trans h.1.1, ?_⟩, h.1.1 h.2, notMem_erase _ _⟩
    rw [card_erase_of_mem h.2, h.1.2]
    rfl
  · rintro ⟨S, y⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨S, y⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨S, y⟩ _
    rfl

/-! ### The exponential moment along the draws -/

-- One more draw: the mean over the units left of the exponential of the normalized deviation.
private theorem step_le (s : Finset ι) (c : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (l : ℝ) {k : ℕ} (hk : k + 1 < #s) :
    ((k : ℝ) + 1) * ∑ S ∈ powersetCard (k + 1) s, Real.exp (l * ((∑ i ∈ S, c i -
        ((k + 1 : ℕ) : ℝ) * ((∑ i ∈ s, c i) / #s)) / ((#s : ℝ) - ((k + 1 : ℕ) : ℝ)))) ≤
      ((#s : ℝ) - k) * Real.exp ((l * R) ^ 2 / (8 * ((#s : ℝ) - ((k + 1 : ℕ) : ℝ)) ^ 2)) *
        ∑ S ∈ powersetCard k s, Real.exp (l * ((∑ i ∈ S, c i - k * ((∑ i ∈ s, c i) / #s)) /
          ((#s : ℝ) - k))) := by
  classical
  set N : ℝ := (#s : ℝ) with hNdef
  set μ := (∑ i ∈ s, c i) / #s with hμ
  have hN1 : ((k + 1 : ℕ) : ℝ) < N := by rw [hNdef]; exact_mod_cast hk
  push_cast at hN1 ⊢
  have hNk1 : (0 : ℝ) < N - (k + 1) := by linarith
  have hNk : (0 : ℝ) < N - k := by linarith
  have hN0 : (0 : ℝ) < N := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hsum : ∑ i ∈ s, c i = N * μ := by
    have h0 : (#s : ℝ) ≠ 0 := hN0.ne'
    rw [hμ, hNdef]
    field_simp
  rw [← sum_sum_sdiff_insert s k (fun S => Real.exp (l * ((∑ i ∈ S, c i - (k + 1) * μ) /
    (N - (k + 1)))))]
  rw [mul_sum]
  refine sum_le_sum fun S hS => ?_
  obtain ⟨hSs, hSk⟩ := mem_powersetCard.1 hS
  have hcard : (#(s \ S) : ℝ) = N - k := by
    rw [card_sdiff_of_subset hSs, Nat.cast_sub (card_le_card hSs), hSk]
  have hne : (s \ S).Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #(s \ S) := by rw [hcard]; exact hNk
    exact_mod_cast this
  have hsd : ∑ i ∈ s \ S, c i = N * μ - ∑ i ∈ S, c i := by
    rw [sum_sdiff_eq_sub hSs, hsum]
  set A := ∑ i ∈ S, c i
  set θ := l / (N - (k + 1))
  have hins : ∀ y ∈ s \ S, Real.exp (l * ((∑ i ∈ insert y S, c i - (k + 1) * μ) /
      (N - (k + 1)))) = Real.exp (l * ((A - (k + 1) * μ) / (N - (k + 1)))) *
        Real.exp (θ * c y) := by
    intro y hy
    rw [sum_insert (mem_sdiff.1 hy).2, ← Real.exp_add]
    congr 1
    simp only [θ]
    field_simp
    ring
  rw [sum_congr rfl hins, ← mul_sum]
  have hav := avg_exp_le (s \ S) c hR (fun i hi => hc i (mem_sdiff.1 hi).1) hne θ
  rw [hcard, div_le_iff₀ hNk, hsd] at hav
  have hexp : l * ((A - (k + 1) * μ) / (N - (k + 1))) + (θ * ((N * μ - A) / (N - k)) +
      (θ * R) ^ 2 / 8) = (l * R) ^ 2 / (8 * (N - (k + 1)) ^ 2) + l * ((A - k * μ) / (N - k)) := by
    simp only [θ]
    field_simp
    ring
  calc Real.exp (l * ((A - (k + 1) * μ) / (N - (k + 1)))) * ∑ y ∈ s \ S, Real.exp (θ * c y)
      ≤ Real.exp (l * ((A - (k + 1) * μ) / (N - (k + 1)))) *
          (Real.exp (θ * ((N * μ - A) / (N - k)) + (θ * R) ^ 2 / 8) * (N - k)) :=
        mul_le_mul_of_nonneg_left hav (Real.exp_pos _).le
    _ = (N - k) * Real.exp (l * ((A - (k + 1) * μ) / (N - (k + 1))) +
          (θ * ((N * μ - A) / (N - k)) + (θ * R) ^ 2 / 8)) := by
        rw [Real.exp_add (l * ((A - (k + 1) * μ) / (N - (k + 1))))]
        ring
    _ = (N - k) * Real.exp ((l * R) ^ 2 / (8 * (N - (k + 1)) ^ 2)) *
          Real.exp (l * ((A - k * μ) / (N - k))) := by
        rw [hexp, Real.exp_add]
        ring

-- The exponential moment of the normalized deviation of a sample of `n < N` units.
private theorem sum_exp_le (s : Finset ι) (c : ι → ℝ) {R : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (l : ℝ) {n : ℕ} (hn : n < #s) :
    ∑ S ∈ powersetCard n s, Real.exp (l * ((∑ i ∈ S, c i - n * ((∑ i ∈ s, c i) / #s)) /
        (#s - n))) ≤
      ((#s).choose n : ℝ) * Real.exp ((l * R) ^ 2 / 8 *
        ∑ k ∈ range n, 1 / ((#s : ℝ) - (k + 1)) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by omega)
    have hstep := step_le s c hR hc l (k := n) hn
    have hNn : (0 : ℝ) < (#s : ℝ) - n := by
      have : (n : ℝ) < #s := by exact_mod_cast (show n < #s by omega)
      linarith
    have hchoose : ((#s).choose (n + 1) : ℝ) * (n + 1) = ((#s).choose n : ℝ) * (#s - n) := by
      have h := Nat.choose_succ_right_eq (#s) n
      have h' : (((#s).choose (n + 1) * (n + 1) : ℕ) : ℝ) = (((#s).choose n * (#s - n) : ℕ) : ℝ) :=
        by rw [h]
      push_cast [Nat.cast_sub (show n ≤ #s by omega)] at h'
      exact h'
    have hpos : (0 : ℝ) < n + 1 := by positivity
    rw [← mul_le_mul_iff_of_pos_left hpos]
    refine hstep.trans ?_
    calc ((#s : ℝ) - n) * Real.exp ((l * R) ^ 2 / (8 * ((#s : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)) *
          ∑ S ∈ powersetCard n s, Real.exp (l * ((∑ i ∈ S, c i - n * ((∑ i ∈ s, c i) / #s)) /
            ((#s : ℝ) - n)))
      _ ≤ ((#s : ℝ) - n) * Real.exp ((l * R) ^ 2 / (8 * ((#s : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2)) *
          (((#s).choose n : ℝ) * Real.exp ((l * R) ^ 2 / 8 *
            ∑ k ∈ range n, 1 / ((#s : ℝ) - (k + 1)) ^ 2)) := by
          gcongr
      _ = (n + 1) * (((#s).choose (n + 1) : ℝ) * Real.exp ((l * R) ^ 2 / 8 *
            ∑ k ∈ range (n + 1), 1 / ((#s : ℝ) - (k + 1)) ^ 2)) := by
          rw [sum_range_succ, mul_add, Real.exp_add]
          have e : (l * R) ^ 2 / (8 * ((#s : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) =
              (l * R) ^ 2 / 8 * (1 / ((#s : ℝ) - (n + 1)) ^ 2) := by
            push_cast
            field_simp
          rw [e]
          linear_combination (Real.exp ((l * R) ^ 2 / 8 *
            ∑ k ∈ range n, 1 / ((#s : ℝ) - (k + 1)) ^ 2) *
              Real.exp ((l * R) ^ 2 / 8 * (1 / ((#s : ℝ) - (n + 1)) ^ 2))) * hchoose.symm
      _ = _ := by ring

/-! ### Serfling's bound -/

-- The count of subsets of fewer than `#s` units in the upper tail.
private theorem card_tail_le_of_lt (s : Finset ι) (c : ι → ℝ) {R t : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) {n : ℕ} (hn : n < #s) (ht : 0 ≤ t) :
    (#{S ∈ powersetCard n s |
        n * ((∑ i ∈ s, c i) / #s) + t * n * R ≤ ∑ i ∈ S, c i} : ℝ) ≤
      Real.exp (-(2 * n * t ^ 2) * #s / (#s - n + 1)) * ((#s).choose n : ℝ) := by
  set N : ℝ := (#s : ℝ) with hNdef
  set μ := (∑ i ∈ s, c i) / #s with hμ
  have hnN : (n : ℝ) < N := by rw [hNdef]; exact_mod_cast hn
  have hNn : (0 : ℝ) < N - n := by linarith
  have hNn1 : (0 : ℝ) < N - n + 1 := by linarith
  have hN0 : (0 : ℝ) < N := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  set l : ℝ := 4 * t * N * (N - n) / (R * (N - n + 1)) with hl
  have hl0 : 0 ≤ l := by positivity
  set a : ℝ := t * n * R / (N - n) with ha
  -- Chernoff: every subset of the tail has normalized deviation at least `a`
  have h1 : (#{S ∈ powersetCard n s | n * μ + t * n * R ≤ ∑ i ∈ S, c i} : ℝ) *
      Real.exp (l * a) ≤
        ∑ S ∈ powersetCard n s, Real.exp (l * ((∑ i ∈ S, c i - n * μ) / (N - n))) := by
    calc (#{S ∈ powersetCard n s | n * μ + t * n * R ≤ ∑ i ∈ S, c i} : ℝ) * Real.exp (l * a)
        = ∑ _S ∈ powersetCard n s with n * μ + t * n * R ≤ ∑ i ∈ _S, c i,
            Real.exp (l * a) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ S ∈ powersetCard n s with n * μ + t * n * R ≤ ∑ i ∈ S, c i,
            Real.exp (l * ((∑ i ∈ S, c i - n * μ) / (N - n))) := by
          refine sum_le_sum fun S hS => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl0)
          rw [ha]
          exact div_le_div_of_nonneg_right (by linarith [(mem_filter.1 hS).2]) hNn.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun S _ _ => (Real.exp_pos _).le
  have h2 := sum_exp_le s c hR hc l hn
  have h3 : ∑ k ∈ range n, 1 / ((#s : ℝ) - (k + 1)) ^ 2 ≤
      n * (N - n + 1) / (N * (N - n) ^ 2) := sum_inv_sq_le hn
  have h4 : ((#s).choose n : ℝ) * Real.exp ((l * R) ^ 2 / 8 *
      ∑ k ∈ range n, 1 / ((#s : ℝ) - (k + 1)) ^ 2) ≤
        ((#s).choose n : ℝ) * Real.exp ((l * R) ^ 2 / 8 * (n * (N - n + 1) / (N * (N - n) ^ 2))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 (by positivity)))
      (by positivity)
  have h5 : (l * R) ^ 2 / 8 * (n * (N - n + 1) / (N * (N - n) ^ 2)) =
      -(2 * n * t ^ 2) * N / (N - n + 1) + l * a := by
    rw [hl, ha]
    field_simp
    ring
  rw [h5, Real.exp_add, ← mul_assoc] at h4
  have h6 := (h1.trans h2).trans h4
  rw [mul_comm (((#s).choose n : ℝ))] at h6
  exact le_of_mul_le_mul_right h6 (Real.exp_pos _)

/-- **Serfling's bound: the exponent of Hoeffding's bound for sampling without replacement grows by
the factor $N/(N - n + 1)$.** Let $s$ be a finite set of $N$ units with values $c_i \in [0, R]$,
where $R > 0$, and mean $\mu = \frac{1}{N} \sum_{i \in s} c_i$ ($\mu = 0$ for $N = 0$, by the
convention $x/0 = 0$), and let $n \in \mathbb{N}$ and $t \ge 0$. Then the number of subsets
$S \subseteq s$ with $n$ elements and $\sum_{i \in S} c_i \ge n\mu + t n R$ is at most
$$\exp\Bigl(-\frac{2 n t^2 N}{N - n + 1}\Bigr) \binom{N}{n}.$$
For $n > N$ no such subset exists and the right side is $0$, also when $N - n + 1 \le 0$ (with
$x/0 = 0$ for $n = N + 1$).

Source: in substance, R. J. Serfling, *Probability Inequalities for the Sum in Sampling without
Replacement*, The Annals of Statistics 2 (1974), with its martingale argument; written here as a
count of subsets, in the form of the bound for sampling without replacement of W. Hoeffding,
*Probability Inequalities for Sums of Bounded Random Variables*, Journal of the American Statistical
Association 58 (1963). Derived here: this form, for every $n$ and every finite set, with its proof.
-/
theorem card_sample_tail_le_serfling (s : Finset ι) (c : ι → ℝ) {R t : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (n : ℕ) (ht : 0 ≤ t) :
    (#{S ∈ powersetCard n s |
        n * ((∑ i ∈ s, c i) / #s) + t * n * R ≤ ∑ i ∈ S, c i} : ℝ) ≤
      Real.exp (-(2 * n * t ^ 2) * #s / (#s - n + 1)) * ((#s).choose n : ℝ) := by
  rcases lt_trichotomy n (#s) with hn | rfl | hn
  · exact card_tail_le_of_lt s c hR hc hn ht
  · -- the only subset is `s` itself
    have hle : (#{S ∈ powersetCard (#s) s |
        (#s : ℕ) * ((∑ i ∈ s, c i) / #s) + t * (#s : ℕ) * R ≤ ∑ i ∈ S, c i} : ℝ) ≤ 1 := by
      have h1 : #(powersetCard (#s) s) = 1 := by rw [powersetCard_self, card_singleton]
      exact_mod_cast (card_filter_le _ _).trans h1.le
    rcases eq_or_lt_of_le ht with rfl | htpos
    · refine hle.trans (le_of_eq ?_)
      simp
    rcases Nat.eq_zero_or_pos (#s) with h0 | hpos
    · refine hle.trans (le_of_eq ?_)
      simp [h0]
    · have hempty : ({S ∈ powersetCard (#s) s |
          (#s : ℕ) * ((∑ i ∈ s, c i) / #s) + t * (#s : ℕ) * R ≤ ∑ i ∈ S, c i} :
            Finset (Finset ι)) = ∅ := by
        rw [powersetCard_self, filter_eq_empty_iff]
        intro S hS
        rw [mem_singleton] at hS
        subst hS
        have hN : (0 : ℝ) < #S := by exact_mod_cast hpos
        rw [mul_div_cancel₀ _ hN.ne']
        have : 0 < t * (#S : ℕ) * R := by positivity
        linarith
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
  · rw [powersetCard_eq_empty.2 hn, filter_empty, card_empty, Nat.cast_zero,
      Nat.choose_eq_zero_of_lt hn, Nat.cast_zero, mul_zero]

/-- **Serfling's bound for the lower tail: at most $\exp(-2 n t^2 N/(N - n + 1)) \binom{N}{n}$
samples of $n$ units without replacement have a sum at most $n\mu - t n R$.** Let $s$ be a finite
set of $N$ units with values $c_i \in [0, R]$, where $R > 0$, and mean
$\mu = \frac{1}{N} \sum_{i \in s} c_i$ ($\mu = 0$ for $N = 0$, by the convention $x/0 = 0$), and
let $n \in \mathbb{N}$ and $t \ge 0$. Then the number of subsets $S \subseteq s$ with $n$ elements
and $\sum_{i \in S} c_i \le n\mu - t n R$ is at most
$$\exp\Bigl(-\frac{2 n t^2 N}{N - n + 1}\Bigr) \binom{N}{n}.$$
For $n > N$ no such subset exists and the right side is $0$.

Source: in substance, R. J. Serfling, *Probability Inequalities for the Sum in Sampling without
Replacement*, The Annals of Statistics 2 (1974), with its martingale argument; written here as a
count of subsets. Derived here: this form, for every $n$ and every finite set, with its proof. -/
theorem card_sample_lower_tail_le_serfling (s : Finset ι) (c : ι → ℝ) {R t : ℝ} (hR : 0 < R)
    (hc : ∀ i ∈ s, 0 ≤ c i ∧ c i ≤ R) (n : ℕ) (ht : 0 ≤ t) :
    (#{S ∈ powersetCard n s |
        ∑ i ∈ S, c i ≤ n * ((∑ i ∈ s, c i) / #s) - t * n * R} : ℝ) ≤
      Real.exp (-(2 * n * t ^ 2) * #s / (#s - n + 1)) * ((#s).choose n : ℝ) := by
  rcases Nat.eq_zero_or_pos (#s) with h0 | hpos
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : #(powersetCard 0 s) = 1 := by rw [powersetCard_zero, card_singleton]
      have h2 : (#{S ∈ powersetCard 0 s | ∑ i ∈ S, c i ≤
          ((0 : ℕ) : ℝ) * ((∑ i ∈ s, c i) / #s) - t * ((0 : ℕ) : ℝ) * R} : ℝ) ≤ 1 := by
        exact_mod_cast (card_filter_le _ _).trans h1.le
      refine h2.trans (le_of_eq ?_)
      simp
    · rw [powersetCard_eq_empty.2 (by omega), filter_empty, card_empty, Nat.cast_zero]
      positivity
  have hN : (0 : ℝ) < #s := by exact_mod_cast hpos
  have hc' : ∀ i ∈ s, 0 ≤ R - c i ∧ R - c i ≤ R := fun i hi => by
    constructor <;> linarith [hc i hi]
  have h := card_sample_tail_le_serfling s (fun i => R - c i) hR hc' n ht
  refine le_of_eq_of_le ?_ h
  congr 2
  refine filter_congr fun S hS => ?_
  have hSn := (mem_powersetCard.1 hS).2
  simp only [sum_sub_distrib, sum_const, hSn, nsmul_eq_mul]
  have e : ((#s : ℝ) * R - ∑ i ∈ s, c i) / (#s : ℝ) = R - (∑ i ∈ s, c i) / #s := by
    field_simp
  rw [e]
  constructor <;> intro h <;> linarith

end Finset
