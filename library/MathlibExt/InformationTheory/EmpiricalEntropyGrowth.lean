/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.EmpiricalEntropyBias
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Estimating entropy from samples

The diversity of a policy, or of any law $p$ on a finite set, is often measured from $N$ samples by
the entropy of their empirical law, the plug-in entropy $\hat H_N = -\sum_i (c_i/N) \log (c_i/N)$,
where $c_i$ counts the samples equal to $i$. It underestimates the entropy
$H(p) = -\sum_i p_i \log p_i$ on average. This file shows that $\hat H_N$ is at most $\log N$ and
that its mean does not decrease with $N$, extends the bound on the bias to laws with zero weights,
and gives an unbiased estimate of the collision probability.

* `empirical_entropy_growth`: the plug-in entropy of $N$ samples is at most $\log N$; its mean does
  not decrease when a sample is added; with $K$ the number of answers of positive probability and $N
  \ge 1$, $H(p) - \log(1 + (K - 1)/N) \le \mathbb E \hat H_N \le H(p)$; and, for $N \ge 2$, the
  fraction of ordered pairs of distinct samples that agree has mean $\sum_i p_i^2$.

## Implementation notes

The counts of $N$ samples follow the multinomial law `multinomialReal N p`, summed over
`piAntidiag univ N` as in `InformationTheory.empirical_entropy_bias`, which proves the bounds on
the bias for laws with positive weights. Laws with zero weights reduce to that case on the
subtype of the support: counts off the support have probability zero, and the multinomial
coefficients, the powers and the plug-in entropy do not change when such counts are removed.

Every positive frequency is at least $1/N$, so $-\log (c_i/N) \le \log N$, which gives the cap.
For the growth, write the frequencies of $N + 1$ samples as the average, with the weights
$c_j/(N + 1)$, of the frequencies $(c - e_j)/N$ left when one sample equal to $j$ is removed.
By the concavity of $x \mapsto -x \log x$, $\hat H_{N+1}(c)$ is at least the same average of
$\hat H_N(c - e_j)$. The identity
$\sum_c c_j\, g(c)\, P_{N+1}(c) = (N + 1)\, p_j \sum_d g(d + e_j)\, P_N(d)$ turns the mean of this
average into $\sum_j p_j\, \mathbb E \hat H_N = \mathbb E \hat H_N$. The collision fraction has
the mean $\sum_i \mathbb E[c_i(c_i - 1)]/(N(N - 1)) = \sum_i p_i^2$, by the second factorial
moments of the multinomial law.

## Conventions

Natural logarithms; $0 \log 0 = 0$; the plug-in entropy of no sample is $0$. The samples are
independent with law $p$, which may have zero weights.

## References

* L. Paninski, *Estimation of Entropy and Mutual Information*, Neural Computation 15 (2003),
  1191–1253 (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August
  16, 2024 (not read; unverified).
-/

@[expose] public section

namespace InformationTheory.EmpiricalEntropyGrowth

open Finset Real ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The plug-in entropy of sample counts.** Let $Y$ be a finite set, $N$ a natural number and $c :
Y \to \mathbb{N}$ counts. The plug-in entropy is $\hat H_N(c) = -\sum_{i \in Y} \frac{c_i}{N} \log
\frac{c_i}{N}$, with natural logarithms and $0 \log 0 = 0$; for $N = 0$ every quotient is read as
$0$, so that $\hat H_0(c) = 0$.

Source: the plug-in, or maximum likelihood, estimate of entropy, whose bias is studied in L.
Paninski, *Estimation of Entropy and Mutual Information*, Neural Computation 15, 2003 (not read;
unverified). -/
noncomputable def plugin (N : ℕ) (x : ι → ℕ) : ℝ := ∑ k, negMulLog ((x k : ℝ) / N)

/-- **The expectation of a function of multinomial counts.** Let $Y$ be a finite set, $N$ a natural
number, $p : Y \to \mathbb{R}$ and $g$ a real function of $c : Y \to \mathbb{N}$. Then $\mathbb{E}_N
g = \sum_c \frac{N!}{\prod_i c_i!} \prod_i p_i^{c_i}\, g(c)$, the sum over the $c$ with $\sum_i
c_i = N$; for a probability vector $p$ this is the expectation of $g$ at the counts of $N$
independent samples of $p$.

Source: introduced here as notation. -/
noncomputable def expectation (N : ℕ) (p : ι → ℝ) (f : (ι → ℕ) → ℝ) : ℝ :=
  ∑ x ∈ piAntidiag univ N, multinomialReal N p x * f x

/-- **The fraction of pairs of samples that agree.** Let $Y$ be a finite set, $N$ a natural number
and $c : Y \to \mathbb{N}$ counts. The collision fraction is $\hat C_N(c) = \sum_{i \in Y} c_i
(c_i - 1) / (N (N - 1))$, read as $0$ when $N \le 1$; for counts of $N \ge 2$ samples it is the
fraction of ordered pairs of distinct samples that agree.

Source: introduced here as notation. -/
noncomputable def collisions (N : ℕ) (x : ι → ℕ) : ℝ :=
  (∑ k, (x k : ℝ) * ((x k : ℝ) - 1)) / (N * (N - 1))

/-! ### The cap `log N` -/

-- From `N` samples the plug-in entropy is at most `log N`.
private lemma plugin_le_log (N : ℕ) (x : ι → ℕ) (hx : x ∈ piAntidiag univ N) :
    plugin N x ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [plugin]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum : ∑ i, (x i : ℝ) = N := by exact_mod_cast (mem_piAntidiag.1 hx).1
  have hterm : ∀ i, negMulLog ((x i : ℝ) / N) ≤ (x i : ℝ) / N * Real.log N := by
    intro i
    rcases Nat.eq_zero_or_pos (x i) with h0 | hpos
    · simp [h0]
    · have hxi : (1 : ℝ) ≤ x i := by exact_mod_cast hpos
      have hu : 0 < (x i : ℝ) / N := div_pos (by linarith) hNr
      rw [negMulLog, neg_mul, ← mul_neg, ← Real.log_inv, inv_div]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hNr (by linarith)) ?_) hu.le
      exact div_le_self hNr.le hxi
  calc plugin N x ≤ ∑ i, (x i : ℝ) / N * Real.log N := sum_le_sum fun i _ => hterm i
    _ = Real.log N := by rw [← sum_mul, ← sum_div, hsum, div_self hNr.ne', one_mul]

/-! ### Collisions -/

-- The collision fraction is an unbiased estimate of `∑ i, p i ^ 2`.
private lemma expect_collisions {p : ι → ℝ} (hp1 : ∑ i, p i = 1) {N : ℕ} (hN : 2 ≤ N) :
    expectation N p (collisions N) = ∑ i, p i ^ 2 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd : (N : ℝ) * (N - 1) ≠ 0 := by
    have : (0 : ℝ) < N * (N - 1) := by nlinarith
    exact this.ne'
  simp only [expectation, collisions, mul_div_assoc', ← sum_div, mul_sum]
  rw [sum_comm]
  have h := fun i => sum_mul_sub_one_multinomialReal (N := N) hp1 i
  simp_rw [show ∀ i (x : ι → ℕ), multinomialReal N p x * ((x i : ℝ) * ((x i : ℝ) - 1)) =
    (x i : ℝ) * ((x i : ℝ) - 1) * multinomialReal N p x from fun i x => by ring, h, ← mul_sum]
  have h1 : (N : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-! ### More samples, more entropy -/

section Growth

omit [Fintype ι] in
-- `x j * (x - e_j) i = x j * x i - [j = i] x i`, as real numbers.
private lemma mul_sub_single (x : ι → ℕ) (i j : ι) :
    (x j : ℝ) * (((x - Pi.single j 1 : ι → ℕ) i : ℕ) : ℝ) =
      x j * x i - if j = i then (x i : ℝ) else 0 := by
  by_cases hji : j = i
  · subst hji
    simp only [Pi.sub_apply, Pi.single_eq_same, ite_true]
    rcases Nat.eq_zero_or_pos (x j) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_sub hpos]
      push_cast
      ring
  · simp [hji]

-- The plug-in entropy of `N + 1` samples is at least the average plug-in entropy of the `N`
-- samples left when one sample is removed (concavity).
private lemma plugin_succ_ge {N : ℕ} (hN : 1 ≤ N) (x : ι → ℕ) (hx : x ∈ piAntidiag univ (N + 1)) :
    ∑ j, (x j : ℝ) / (N + 1) * plugin N (x - Pi.single j 1) ≤ plugin (N + 1) x := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum : ∑ j, (x j : ℝ) = N + 1 := by exact_mod_cast (mem_piAntidiag.1 hx).1
  simp only [plugin, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  have hw0 : ∀ j ∈ univ, 0 ≤ (x j : ℝ) / (N + 1) := fun j _ => by positivity
  have hw1 : ∑ j, (x j : ℝ) / (N + 1) = 1 := by
    rw [← sum_div, hsum, div_self (by positivity)]
  have hmem : ∀ j ∈ univ, (((x - Pi.single j 1 : ι → ℕ) i : ℕ) : ℝ) / N ∈ Set.Ici (0 : ℝ) :=
    fun j _ => Set.mem_Ici.2 (by positivity)
  have h := concaveOn_negMulLog.le_map_sum hw0 hw1 hmem
  simp only [smul_eq_mul] at h
  have hmean : ∑ j, (x j : ℝ) / (N + 1) * ((((x - Pi.single j 1 : ι → ℕ) i : ℕ) : ℝ) / N) =
      ((x i : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
    have e : ∀ j, (x j : ℝ) / (N + 1) * ((((x - Pi.single j 1 : ι → ℕ) i : ℕ) : ℝ) / N) =
        ((x j : ℝ) * x i - if j = i then (x i : ℝ) else 0) / ((N + 1) * N) := fun j => by
      rw [← mul_sub_single]
      field_simp
    simp only [e, ← sum_div, sum_sub_distrib, ← sum_mul, hsum, sum_ite_eq', mem_univ, ite_true]
    push_cast
    field_simp
    ring
  rw [hmean] at h
  push_cast at h ⊢
  exact h

-- The expected plug-in entropy does not decrease with the number of samples.
private lemma expect_plugin_mono {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) (N : ℕ) :
    expectation N p (plugin N) ≤ expectation (N + 1) p (plugin (N + 1)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · -- No sample, and one sample: both plug-in entropies vanish.
    have h0 : expectation 0 p (plugin 0) = 0 := by simp [expectation, plugin]
    have h1 : expectation 1 p (plugin 1) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hxi : ∀ i, x i = 0 ∨ x i = 1 := fun i => by
        have h1 : univ.sum x = 0 + 1 := (mem_piAntidiag.1 hx).1
        have hle : x i ≤ univ.sum x :=
          single_le_sum (f := x) (fun j _ => Nat.zero_le _) (mem_univ i)
        omega
      have : plugin 1 x = 0 := sum_eq_zero fun i _ => by
        rcases hxi i with h | h <;> simp [h]
      rw [this, mul_zero]
    rw [h0, h1]
  have hNr : (0 : ℝ) < N + 1 := by positivity
  -- Average the leave-one-out bound over the `N + 1` samples.
  have hstep : ∀ j, ∑ x ∈ piAntidiag univ (N + 1),
      multinomialReal (N + 1) p x * ((x j : ℝ) / (N + 1) * plugin N (x - Pi.single j 1)) =
        p j * expectation N p (plugin N) := by
    intro j
    have h := sum_mul_multinomialReal_succ N p j (fun x => plugin N (x - Pi.single j 1))
    have hc : ∀ y : ι → ℕ, (y + Pi.single j 1 - Pi.single j 1 : ι → ℕ) = y := fun y => by
      funext k
      simp
    simp only [hc] at h
    have e : ∀ x : ι → ℕ, multinomialReal (N + 1) p x * ((x j : ℝ) / (N + 1) *
        plugin N (x - Pi.single j 1)) = (x j : ℝ) * plugin N (x - Pi.single j 1) *
          multinomialReal (N + 1) p x / (N + 1) := fun x => by ring
    simp only [e, ← sum_div, h, expectation]
    field_simp
    exact congrArg _ (sum_congr rfl fun y _ => by ring)
  calc expectation N p (plugin N) = ∑ j, p j * expectation N p (plugin N) := by
        rw [← sum_mul, hp1, one_mul]
    _ = ∑ x ∈ piAntidiag univ (N + 1), multinomialReal (N + 1) p x *
          ∑ j, (x j : ℝ) / (N + 1) * plugin N (x - Pi.single j 1) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (hstep j).symm
    _ ≤ expectation (N + 1) p (plugin (N + 1)) :=
        sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (plugin_succ_ge hN x hx)
          (multinomialReal_nonneg hp x)

end Growth

/-! ### Laws with zero weights -/

section Support

omit [DecidableEq ι] in
-- A sum over all cells of a function that vanishes off the support of `p` is a sum over the
-- support.
private lemma sum_support {M : Type*} [AddCommMonoid M] {p : ι → ℝ} (g : ι → M)
    (hg : ∀ i, ¬ 0 < p i → g i = 0) : ∑ i, g i = ∑ t : {i // 0 < p i}, g t.1 := by
  rw [← sum_filter_of_ne (p := fun i => 0 < p i) fun i _ h => by
    by_contra hc
    exact h (hg i hc)]
  exact sum_subtype _ (fun i => by simp) g

omit [DecidableEq ι] in
-- The same for products of functions equal to `1` off the support.
private lemma prod_support {M : Type*} [CommMonoid M] {p : ι → ℝ} (g : ι → M)
    (hg : ∀ i, ¬ 0 < p i → g i = 1) : ∏ i, g i = ∏ t : {i // 0 < p i}, g t.1 := by
  rw [← prod_filter_of_ne (p := fun i => 0 < p i) fun i _ h => by
    by_contra hc
    exact h (hg i hc)]
  exact prod_subtype _ (fun i => by simp) g

-- The counts on the support, extended by `0` to all cells.
private noncomputable def extend (p : ι → ℝ) (y : {i // 0 < p i} → ℕ) (i : ι) : ℕ :=
  if h : 0 < p i then y ⟨i, h⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
-- At a cell of the support, the extended counts are the counts.
private lemma extend_val (p : ι → ℝ) (y : {i // 0 < p i} → ℕ) (t : {i // 0 < p i}) :
    extend p y t.1 = y t := by
  simp [extend, t.2]

omit [Fintype ι] [DecidableEq ι] in
-- Off the support, the extended counts vanish.
private lemma extend_of_not (p : ι → ℝ) (y : {i // 0 < p i} → ℕ) {i : ι} (h : ¬ 0 < p i) :
    extend p y i = 0 := by
  simp [extend, h]

-- The expected plug-in entropy only sees the support of `p`.
private lemma expect_plugin_support {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (N : ℕ) :
    expectation N p (plugin N) = ∑ y ∈ piAntidiag univ N, multinomialReal N (fun t => p t.1) y *
      -(∑ t : {i // 0 < p i}, (y t : ℝ) / N * Real.log ((y t : ℝ) / N)) := by
  have hzero : ∀ i, ¬ 0 < p i → p i = 0 := fun i h => le_antisymm (not_lt.1 h) (hp i)
  -- The value of a term at the extended counts.
  have hval : ∀ y : {i // 0 < p i} → ℕ, multinomialReal N p (extend p y) * plugin N (extend p y) =
      multinomialReal N (fun t => p t.1) y *
        -(∑ t : {i // 0 < p i}, (y t : ℝ) / N * Real.log ((y t : ℝ) / N)) := by
    intro y
    have hsum : ∑ i, extend p y i = ∑ t, y t := by
      rw [sum_support (p := p) _ fun i h => extend_of_not p y h]
      simp only [extend_val]
    have hfact : ∏ i, (extend p y i).factorial = ∏ t, (y t).factorial := by
      rw [prod_support (p := p) _ fun i h => by simp [extend_of_not p y h]]
      simp only [extend_val]
    have hmult : Nat.multinomial univ (extend p y) = Nat.multinomial univ y := by
      simp only [Nat.multinomial, hsum, hfact]
    have hpow : ∏ i, p i ^ extend p y i = ∏ t : {i // 0 < p i}, p t.1 ^ y t := by
      rw [prod_support (p := p) _ fun i h => by simp [extend_of_not p y h]]
      simp only [extend_val]
    have hplug : plugin N (extend p y) =
        -(∑ t : {i // 0 < p i}, (y t : ℝ) / N * Real.log ((y t : ℝ) / N)) := by
      rw [plugin, sum_support (p := p) _ fun i h => by simp [extend_of_not p y h],
        ← sum_neg_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [extend_val, negMulLog, neg_mul]
    rw [hplug, multinomialReal, multinomialReal, hsum, hmult, hpow]
  symm
  refine sum_bij_ne_zero (fun y _ _ => extend p y) ?_ ?_ ?_ ?_
  · intro y hy _
    simp only [mem_piAntidiag] at hy ⊢
    refine ⟨?_, fun i _ => mem_univ i⟩
    rw [sum_support (p := p) _ fun i h => extend_of_not p y h]
    simp only [extend_val]
    exact hy.1
  · intro y _ _ z _ _ h
    funext t
    have := congrFun h t.1
    rwa [extend_val, extend_val] at this
  · intro x hx hne
    -- A term that does not vanish has no count off the support.
    have hoff : ∀ i, ¬ 0 < p i → x i = 0 := by
      intro i hi
      by_contra hxi
      apply hne
      have : ∏ j, p j ^ x j = 0 :=
        prod_eq_zero (mem_univ i) (by rw [hzero i hi]; exact zero_pow hxi)
      simp [multinomialReal, this]
    set y : {i // 0 < p i} → ℕ := fun t => x t.1 with hy
    have hext : extend p y = x := by
      funext i
      by_cases hi : 0 < p i
      · simp [extend, hi, y]
      · rw [extend_of_not p y hi, hoff i hi]
    have hyN : y ∈ piAntidiag univ N := by
      simp only [mem_piAntidiag] at hx ⊢
      refine ⟨?_, fun t _ => mem_univ t⟩
      rw [← hx.1, sum_support (p := p) _ hoff]
    refine ⟨y, hyN, ?_, hext⟩
    rw [← hval y, hext]
    exact hne
  · intro y _ _
    exact (hval y).symm

-- The bounds on the expected plug-in entropy, with `K` the size of the support of `p`.
private lemma expect_plugin_bounds {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) {N : ℕ}
    (hN : 1 ≤ N) :
    ∑ i, negMulLog (p i) - Real.log (1 + ((#{i | 0 < p i} : ℕ) - 1 : ℝ) / N) ≤
      expectation N p (plugin N) ∧ expectation N p (plugin N) ≤ ∑ i, negMulLog (p i) := by
  have hzero : ∀ i, ¬ 0 < p i → p i = 0 := fun i h => le_antisymm (not_lt.1 h) (hp i)
  set q : {i // 0 < p i} → ℝ := fun t => p t.1 with hq
  have hqpos : ∀ t, 0 < q t := fun t => t.2
  have hq1 : ∑ t, q t = 1 := by
    rw [← hp1, sum_support (p := p) _ hzero]
  have hne : Nonempty {i // 0 < p i} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ∑ t, q t = 0 := Fintype.sum_empty _
    linarith
  have hbias := InformationTheory.empirical_entropy_bias q hqpos hq1 (n := N) (by omega)
  dsimp only at hbias
  obtain ⟨-, h0, h1⟩ := hbias
  have hH : ∑ i, negMulLog (p i) = -∑ t, q t * Real.log (q t) := by
    rw [sum_support (p := p) _ fun i h => by rw [hzero i h, negMulLog_zero], ← sum_neg_distrib]
    exact sum_congr rfl fun t _ => by rw [negMulLog, neg_mul]
  have hE := expect_plugin_support hp N
  have hK : (Fintype.card {i // 0 < p i} : ℝ) = ((#{i | 0 < p i} : ℕ) : ℝ) := by
    rw [Fintype.card_subtype]
  rw [hK] at h1
  rw [hH, hE]
  constructor <;> linarith

end Support

/-- **For a probability vector $p$ with $K$ positive weights on a finite set, the plug-in entropy of
$N$ independent samples is at most $\log N$, its mean does not decrease with $N$, for $N \ge 1$ it
underestimates $H(p)$ on average by at most $\log(1 + (K - 1)/N)$, and for $N \ge 2$ the fraction of
agreeing pairs estimates $\sum_i p_i^2$ without bias.** Let $Y$ be a finite set and $p$ a
probability vector on $Y$ ($p_i \ge 0$, $\sum_i p_i = 1$), possibly with zero weights; let $K$ be
the number of $i$ with $p_i > 0$ and $H(p) = -\sum_i p_i \log p_i$, with $0 \log 0 = 0$. For $N \ge
0$, let the counts $c = (c_i)_{i \in Y}$ of $N$ independent samples of $p$ have the multinomial law
$P_N(c) = \frac{N!}{\prod_i c_i!} \prod_i p_i^{c_i}$ on the vectors of natural numbers with $\sum_i
c_i = N$, and write $\mathbb E_N$ for the expectation under it. Let $\hat H_N(c) = -\sum_i
\frac{c_i}{N} \log \frac{c_i}{N}$ be the plug-in entropy, with $\hat H_0 = 0$, and $\hat C_N(c) =
\sum_i c_i (c_i - 1) / (N(N - 1))$ the fraction of ordered pairs of distinct samples that agree.
Then:

1. $\hat H_N(c) \le \log N$ for every $N \ge 0$ and every $c$ with $\sum_i c_i = N$ (with
   $\log 0 = 0$);
2. $\mathbb E_N \hat H_N \le \mathbb E_{N+1} \hat H_{N+1}$ for every $N \ge 0$;
3. $H(p) - \log\bigl(1 + \frac{K - 1}{N}\bigr) \le \mathbb E_N \hat H_N \le H(p)$ for every
   $N \ge 1$;
4. $\mathbb E_N \hat C_N = \sum_i p_i^2$ for every $N \ge 2$.

Source: item 3 is known, zero weights included: L. Paninski, *Estimation of Entropy and Mutual
Information*, Neural Computation 15 (2003), 1191–1253, eq. (4.2), pp. 1202–1203, for the upper
bound, and Proposition 1, p. 1203, derived from eqs. (4.2) to (4.4), where (4.4) gives the mean
chi-squared divergence $(K - 1)/N$ of the empirical law, with $K$ the size of the support, for the
lower bound (not read; unverified); for a law on its support of size $K$, item 3 is also in Y.
Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16,
2024, §7.9, Corollary 7.18, (7.58), and discussion after Remark 7.9, pp. 137–138 (not read;
unverified). That $0 \le \hat H_N \le \log N$ (item 1) is remarked in the same work of Paninski, p.
1209 (not read; unverified). Item 4 is the classical unbiased estimate of the collision probability
by the agreeing pairs. Derived here: item 2, with its proof. -/
theorem empirical_entropy_growth {p : ι → ℝ} (hp : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    (∀ (N : ℕ) (x : ι → ℕ), x ∈ piAntidiag univ N → plugin N x ≤ Real.log N) ∧
    (∀ N : ℕ, expectation N p (plugin N) ≤ expectation (N + 1) p (plugin (N + 1))) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∑ k, negMulLog (p k) - Real.log (1 + ((#{k | 0 < p k} : ℕ) - 1 : ℝ) / N) ≤
        expectation N p (plugin N) ∧ expectation N p (plugin N) ≤ ∑ k, negMulLog (p k)) ∧
    (∀ N : ℕ, 2 ≤ N → expectation N p (collisions N) = ∑ k, p k ^ 2) :=
  ⟨plugin_le_log, expect_plugin_mono hp hp1, fun _ hN => expect_plugin_bounds hp hp1 hN,
    fun _ hN => expect_collisions hp1 hN⟩

end InformationTheory.EmpiricalEntropyGrowth
