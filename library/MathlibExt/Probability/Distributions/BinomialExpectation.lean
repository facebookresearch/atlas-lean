/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BinomialTail
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial expectations of monotone functions

For `h : ℕ → ℝ` and `p : ℝ`, the weighted sum `∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j` is,
for `p ∈ [0, 1]`, the expectation of `h` under the binomial law `Bin(n, p)`. Abel summation
writes it as `h 0 + ∑_{k < n} (h (k + 1) - h k) P(Bin(n, p) ≥ k + 1)` in terms of the upper tails
`ProbabilityTheory.binomTail`, whose monotonicity and derivative in `p` then give those of the
expectation: the expectation of a nondecreasing `h` is nondecreasing in `p ∈ [0, 1]`, and strictly
increasing with a positive derivative on `(0, 1)` when moreover `h 0 < h n`. This is the
stochastic monotonicity of the binomial family in its success probability.

## Main results

* `ProbabilityTheory.sum_binomial_mul_pow`: the generating function,
  `∑_j C(n, j) p^j (1 - p)^(n - j) x^j = (1 - p + p x)^n` for all real `p` and `x`.
* `ProbabilityTheory.sum_binomial_mul_eq_add_sum_binomTail`: Abel summation.
* `ProbabilityTheory.hasDerivAt_sum_binomial_mul`: the derivative in `p`,
  `∑_{k < n} (h (k + 1) - h k) n C(n - 1, k) p^k (1 - p)^(n - 1 - k)`.
* `ProbabilityTheory.monotoneOn_sum_binomial_mul`,
  `ProbabilityTheory.strictMonoOn_sum_binomial_mul`,
  `ProbabilityTheory.sum_sub_mul_binomial_pos`: monotonicity in `p` for nondecreasing `h`,
  strict monotonicity and a positive derivative on `(0, 1)` when also `h 0 < h n`.

## References

* W. Feller, *An Introduction to Probability Theory and Its Applications*, vol. I, 3rd ed.,
  Wiley (1968) (the binomial distribution).
* T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, *Moran-type bounds for the fixation
  probability in a frequency-dependent Wright–Fisher model*, J. Math. Biol. 76 (2018), 1–35,
  <https://doi.org/10.1007/s00285-017-1137-2>, a proof step of Theorem 5 (Section 5.2): its
  coupling realises binomial variables with success probabilities `η ≤ ξ` as sums of Bernoulli
  indicators of the same uniform variables, so that the binomial laws increase stochastically in
  the success probability.
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-- **Generating function of the binomial weights.** For every natural number `n` and all real
`p` and `x`, `∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) x^j = (1 - p + p x)^n`; for `p ∈ [0, 1]`
this is `E[x^X]` for `X ∼ Bin(n, p)`.

Source: derived here from the binomial theorem (`add_pow`). -/
theorem sum_binomial_mul_pow (n : ℕ) (p x : ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * x ^ j =
      (1 - p + p * x) ^ n := by
  rw [show 1 - p + p * x = p * x + (1 - p) by ring, add_pow]
  exact sum_congr rfl fun j _ => by ring

/-- **Abel summation of a binomial weighted sum.** For every natural number `n`, real `p` and
`h : ℕ → ℝ`,
`∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j = h 0 + ∑_{k < n} (h (k + 1) - h k) T(k + 1)`,
where `T(m) = ∑_{m ≤ j ≤ n} C(n, j) p^j (1 - p)^(n - j)` is `ProbabilityTheory.binomTail n m p`,
the upper tail `P(Bin(n, p) ≥ m)` for `p ∈ [0, 1]`.

Source: derived here, by summation by parts. -/
theorem sum_binomial_mul_eq_add_sum_binomTail (n : ℕ) (p : ℝ) (h : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) * h j =
      h 0 + ∑ k ∈ range n, (h (k + 1) - h k) * binomTail n (k + 1) p := by
  set b : ℕ → ℝ := fun j => (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) with hb
  have hsum : ∑ j ∈ range (n + 1), b j = 1 := by
    have h1 := binomTail_zero n p
    have hI : Icc 0 n = range (n + 1) := by ext i; simp
    rwa [binomTail, hI] at h1
  have htel (j : ℕ) : h j = h 0 + ∑ k ∈ range j, (h (k + 1) - h k) := by
    rw [sum_range_sub]
    ring
  have hswap : ∑ j ∈ range (n + 1), ∑ k ∈ range j, b j * (h (k + 1) - h k) =
      ∑ k ∈ range n, ∑ j ∈ Icc (k + 1) n, b j * (h (k + 1) - h k) := by
    refine sum_comm' fun j k => ?_
    simp only [mem_range, mem_Icc]
    omega
  calc ∑ j ∈ range (n + 1), b j * h j
      = ∑ j ∈ range (n + 1), (b j * h 0 + ∑ k ∈ range j, b j * (h (k + 1) - h k)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [htel j, mul_add, mul_sum]
    _ = h 0 * ∑ j ∈ range (n + 1), b j +
          ∑ j ∈ range (n + 1), ∑ k ∈ range j, b j * (h (k + 1) - h k) := by
        rw [sum_add_distrib, ← sum_mul]
        ring
    _ = h 0 + ∑ k ∈ range n, (h (k + 1) - h k) * binomTail n (k + 1) p := by
        rw [hsum, mul_one, hswap]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [binomTail, mul_sum]
        exact sum_congr rfl fun j _ => by rw [hb]; ring

/-- **Derivative of a binomial weighted sum in the success probability.** For every natural number
`n`, `h : ℕ → ℝ` and real `p`, the function `q ↦ ∑_{j=0}^{n} C(n, j) q^j (1 - q)^(n - j) h j` has
derivative `∑_{k < n} (h (k + 1) - h k) n C(n - 1, k) p^k (1 - p)^(n - 1 - k)` at `p`.

Source: derived here, from Abel summation
(`ProbabilityTheory.sum_binomial_mul_eq_add_sum_binomTail`) and the derivative of the upper
tails (`ProbabilityTheory.hasDerivAt_binomTail`). -/
theorem hasDerivAt_sum_binomial_mul (n : ℕ) (h : ℕ → ℝ) (p : ℝ) :
    HasDerivAt
      (fun q => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) * h j)
      (∑ k ∈ range n, (h (k + 1) - h k) *
        (n * ((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k))) p := by
  have hfun : (fun q => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) * h j)
      = fun q => h 0 + ∑ k ∈ range n, (h (k + 1) - h k) * binomTail n (k + 1) q :=
    funext fun q => sum_binomial_mul_eq_add_sum_binomTail n q h
  rw [hfun]
  refine (HasDerivAt.fun_sum fun k hk => ?_).const_add (h 0)
  have hkn : k + 1 ≤ n := mem_range.mp hk
  have hd := (hasDerivAt_binomTail (Nat.le_add_left 1 k) hkn p).const_mul (h (k + 1) - h k)
  have he : n - (k + 1) = n - 1 - k := by omega
  simpa only [Nat.add_sub_cancel, he] using hd

/-- **Binomial expectations of nondecreasing functions are nondecreasing in `p`.** If
`h k ≤ h (k + 1)` for every `k < n`, then
`p ↦ ∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j` is monotone on `[0, 1]`: the binomial laws
increase in the usual stochastic order as the success probability increases.

Source: T. Chumley, O. Aydogmus, A. Matzavinos and A. Roitershtein, J. Math. Biol. 76 (2018),
1–35, a proof step of Theorem 5 (Section 5.2), whose coupling orders binomial variables with
ordered success probabilities; derived here from Abel
summation and the monotonicity of the upper tails (`ProbabilityTheory.monotoneOn_binomTail`). -/
theorem monotoneOn_sum_binomial_mul {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ k < n, h k ≤ h (k + 1)) :
    MonotoneOn
      (fun q => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) * h j)
      (Set.Icc 0 1) := by
  intro p hp q hq hpq
  simp only [sum_binomial_mul_eq_add_sum_binomTail]
  gcongr with k hk
  · exact sub_nonneg.mpr (hmono k (mem_range.mp hk))
  · exact monotoneOn_binomTail n (k + 1) hp hq hpq

-- If `h` is nondecreasing on `{0, …, n}` and `h 0 < h n`, some increment `h (k + 1) - h k`,
-- `k < n`, is positive.
private theorem exists_lt_succ_of_lt {n : ℕ} {h : ℕ → ℝ} (hlt : h 0 < h n) :
    ∃ k < n, h k < h (k + 1) := by
  by_contra hcon
  push Not at hcon
  have : ∀ m ≤ n, h m ≤ h 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih => exact (hcon m (by omega)).trans (ih (by omega))
  linarith [this n le_rfl]

/-- **Strict increase of binomial expectations in `p`.** If `h k ≤ h (k + 1)` for every `k < n`
and `h 0 < h n`, then `p ↦ ∑_{j=0}^{n} C(n, j) p^j (1 - p)^(n - j) h j` is strictly increasing on
`[0, 1]`.

Source: derived here from Abel summation and the strict monotonicity of the upper tails
(`ProbabilityTheory.strictMonoOn_binomTail`). -/
theorem strictMonoOn_sum_binomial_mul {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ k < n, h k ≤ h (k + 1))
    (hlt : h 0 < h n) :
    StrictMonoOn
      (fun q => ∑ j ∈ range (n + 1), (n.choose j : ℝ) * q ^ j * (1 - q) ^ (n - j) * h j)
      (Set.Icc 0 1) := by
  intro p hp q hq hpq
  simp only [sum_binomial_mul_eq_add_sum_binomTail]
  obtain ⟨k₀, hk₀n, hk₀⟩ := exists_lt_succ_of_lt hlt
  have key : ∑ k ∈ range n, (h (k + 1) - h k) * binomTail n (k + 1) p <
      ∑ k ∈ range n, (h (k + 1) - h k) * binomTail n (k + 1) q := by
    refine sum_lt_sum (fun k hk => ?_) ⟨k₀, mem_range.mpr hk₀n, ?_⟩
    · exact mul_le_mul_of_nonneg_left (monotoneOn_binomTail n (k + 1) hp hq hpq.le)
        (sub_nonneg.mpr (hmono k (mem_range.mp hk)))
    · exact mul_lt_mul_of_pos_left
        (strictMonoOn_binomTail (Nat.le_add_left 1 k₀) hk₀n hp hq hpq) (sub_pos.mpr hk₀)
  linarith

/-- **The derivative of a binomial expectation is positive on `(0, 1)`.** If `h k ≤ h (k + 1)`
for every `k < n` and `h 0 < h n`, then for `0 < p < 1` the derivative
`∑_{k < n} (h (k + 1) - h k) n C(n - 1, k) p^k (1 - p)^(n - 1 - k)` of
`q ↦ ∑_{j=0}^{n} C(n, j) q^j (1 - q)^(n - j) h j` at `p`
(`ProbabilityTheory.hasDerivAt_sum_binomial_mul`) is positive.

Source: derived here; each term is nonnegative and the term of an increment `h k < h (k + 1)` is
positive. -/
theorem sum_sub_mul_binomial_pos {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ k < n, h k ≤ h (k + 1))
    (hlt : h 0 < h n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < ∑ k ∈ range n, (h (k + 1) - h k) *
      (n * ((n - 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n - 1 - k)) := by
  obtain ⟨k₀, hk₀n, hk₀⟩ := exists_lt_succ_of_lt hlt
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  refine sum_pos' (fun k hk => ?_) ⟨k₀, mem_range.mpr hk₀n, ?_⟩
  · have := sub_nonneg.mpr (hmono k (mem_range.mp hk))
    positivity
  · have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hc : (0 : ℝ) < ((n - 1).choose k₀ : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have := sub_pos.mpr hk₀
    positivity

end ProbabilityTheory
