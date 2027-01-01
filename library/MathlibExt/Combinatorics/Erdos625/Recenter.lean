/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.FiniteGibbs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Real Polynomial DiscreteGaussian Filter Set Topology

private noncomputable abbrev center (a : ℕ) := log a + ((a : ℝ) - 1 / 2) * log 2
private noncomputable abbrev ell (u : ℕ) (v : ℝ) := v * u - log u.factorial - u.choose 2 * log 2

private theorem cast_choose_two (u : ℕ) : (u.choose 2 : ℝ) = (u : ℝ) * (u - 1 : ℝ) / 2 := by
  induction u with
  | zero => norm_num
  | succ u ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, show Nat.succ 1 = 2 from rfl, ih]
    push_cast
    ring

private theorem evaluate (t : ℕ) (v : ℝ) : (blockPolynomial t).eval (exp v) =
    ∑ u ∈ Finset.Icc 1 t, exp (ell u v) := by
  rw [blockPolynomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eval_monomial, ell, exp_sub, exp_sub, mul_comm v (u : ℝ), exp_nat_mul, exp_nat_mul,
    exp_log (by positivity), exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

private theorem reflected_weight {a i : ℕ} (ha : 0 < a) (hi : i ≤ a) (v : ℝ) :
    exp (ell (a - i) v) = exp (ell a v) * ((a.descFactorial i / (a : ℝ) ^ i) *
      exp ((center a - v) * i - log 2 / 2 * (i : ℝ) ^ 2)) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hd : (0 : ℝ) < a.descFactorial i := by exact_mod_cast Nat.descFactorial_pos.mpr hi
  have hf : ((a - i).factorial : ℝ) * a.descFactorial i = a.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hi
  have hl := congrArg log hf
  rw [log_mul (by positivity) hd.ne'] at hl
  let q : ℝ := a.descFactorial i / (a : ℝ) ^ i
  have hq : exp (log q) = q := exp_log (div_pos hd (pow_pos ha' _))
  change _ = exp (ell a v) * (q * _)
  rw [← hq, ← exp_add, ← exp_add]
  dsimp only [q]
  rw [log_div hd.ne' (pow_ne_zero _ ha'.ne'), log_pow]
  apply congrArg exp
  simp only [ell, center, cast_choose_two, Nat.cast_sub hi]
  linear_combination -hl

/-- **Exact reflected Gibbs weights for bounded colorings.** For integers $0\le j<a$ and every
real $v$, put $b_a=\log a+(a-1/2)\log 2$. Then
$F_{a-j}(e^v)=\exp(av-\log(a!)-\binom a2\log2) Z_{a,j}(b_a-v)$, where
$F_t(z)=\sum_{u=1}^t z^u/(u!2^{\binom u2})$ and
$Z_{a,j}(w)=\sum_{j\le i<a}((a)_i/a^i)\exp(wi-(\log2)i^2/2)$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem eval_block_recentered {a j : ℕ} (hj : j < a) (v : ℝ) :
    (blockPolynomial (a - j)).eval (exp v) =
      exp (v * a - log a.factorial - a.choose 2 * log 2) *
        finitePartition a j (log a + ((a : ℝ) - 1 / 2) * log 2 - v) := by
  rw [evaluate, finitePartition, Finset.mul_sum]
  apply Finset.sum_bij' (fun u _ => a - u) (fun i _ => a - i)
  · intro u hu
    obtain ⟨hu0, hu1⟩ := Finset.mem_Icc.mp hu
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro i hi
    obtain ⟨hi0, hi1⟩ := Finset.mem_Ico.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro u hu; have hk := (Finset.mem_Icc.mp hu).2; omega
  · intro i hi; have hk := (Finset.mem_Ico.mp hi).2; omega
  · intro u hu
    have hk := (Finset.mem_Icc.mp hu).2
    have he := reflected_weight (a := a) (i := a - u) (by omega) (by omega) v
    rwa [show a - (a - u) = u by omega] at he

private noncomputable abbrev target (n k a : ℕ) : ℝ := a - n / (k : ℝ)
/-- **Profile-independent term of the centered saddle objective.** For nonnegative integers
$n,k,a$ put $b_a=\log a+(a-1/2)\log2$. This term is
$\log(n!)-\log(k!)-k(\log(a!)+\binom a2\log2)+(ka-n)b_a$, with $\log0=0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The formula above defines the version used here. -/
@[expose] public noncomputable def saddleBase (n k a : ℕ) : ℝ :=
  log n.factorial - log k.factorial - k * (log a.factorial + a.choose 2 * log 2) +
    ((k : ℝ) * a - n) * (log a + ((a : ℝ) - 1 / 2) * log 2)
private noncomputable abbrev base := saddleBase
private noncomputable abbrev value (n k t : ℕ) (v : ℝ) : ℝ :=
  log ((n.factorial / (k.factorial : ℝ)) * (blockPolynomial t).eval (exp v) ^ k / exp v ^ n)

private theorem finite_pos {j a : ℕ} (hj : j < a) (u : ℝ) : 0 < finitePartition a j u := by
  unfold finitePartition
  apply Finset.sum_pos _ ⟨j, Finset.mem_Ico.mpr ⟨le_rfl, hj⟩⟩
  intro i hi
  have hd : (0 : ℝ) < a.descFactorial i := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Finset.mem_Ico.mp hi).2.le
  have ha : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  positivity

private theorem value_center {a j k : ℕ} (n : ℕ) (hj : j < a) (hk : 0 < k) (v : ℝ) :
    value n k (a - j) v = base n k a + k * (log (finitePartition a j (center a - v)) -
      (center a - v) * target n k a) := by
  have hZ := finite_pos hj (center a - v)
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hf : 0 < (blockPolynomial (a - j)).eval (exp v) := by
    rw [eval_block_recentered hj]; exact mul_pos (exp_pos _) hZ
  unfold value
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_pow, log_pow, log_exp, eval_block_recentered hj,
    log_mul (exp_pos _).ne' hZ.ne', log_exp]
  dsimp only [base, saddleBase, target, center]
  field_simp
  ring

private theorem at_center_min {n k a j : ℕ} (hk : 0 < k) (hj : j < a) {u : ℝ}
    (he : finiteEntropy a j (target n k a) = log (finitePartition a j u) - u * target n k a)
    (hm : ∀ v, log (finitePartition a j u) - u * target n k a ≤
      log (finitePartition a j v) - v * target n k a) :
    saddleLog n k (a - j) = base n k a + k * finiteEntropy a j (target n k a) ∧
      value n k (a - j) (center a - u) = saddleLog n k (a - j) ∧
      ∀ v, saddleLog n k (a - j) ≤ value n k (a - j) v := by
  have low (v : ℝ) : base n k a + k * finiteEntropy a j (target n k a) ≤ value n k (a - j) v := by
    rw [value_center n hj hk, he]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm _) (Nat.cast_nonneg k))
  have eqv : value n k (a - j) (center a - u) =
      base n k a + k * finiteEntropy a j (target n k a) := by
    rw [value_center n hj hk, sub_sub_cancel, he]
  have infEq : saddleLog n k (a - j) = base n k a + k * finiteEntropy a j (target n k a) :=
    le_antisymm ((ciInf_le (f := value n k (a - j)) ⟨_, forall_mem_range.mpr low⟩ _).trans_eq eqv)
      (le_ciInf low)
  exact ⟨infEq, eqv.trans infEq.symm, fun v => infEq.trans_le (low v)⟩

/-- **Exact change in the saddle value when the cutoff falls.** For $j=0,1$ and all sufficiently
large $a$, the following holds for every $n$ and positive $k$ whose mean deficit
$T=a-n/k$ belongs to $[5/2,5]$:
$L(n,k,a-j)-L(n,k,a-j-1)=k(J_{a,j}(T)-J_{a,j+1}(T))$. Here $L$ is the optimized logarithmic
first-moment expression and $J_{a,j}$ uses the finite factorially corrected Gaussian weights.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem eventually_cutoff_difference {j : ℕ} (hj : j ≤ 1) :
    ∀ᶠ a : ℕ in atTop, ∀ n k : ℕ, 0 < k → ∀ T : ℝ, T = a - n / (k : ℝ) → T ∈ Icc (5 / 2 : ℝ) 5 →
      saddleLog n k (a - j) - saddleLog n k (a - (j + 1)) =
        k * (finiteEntropy a j T - finiteEntropy a (j + 1) T) := by
  obtain ⟨_, _, hjmin⟩ := finiteEntropy_minimizers (show j ≤ 2 by omega)
  obtain ⟨_, _, hsucc⟩ := finiteEntropy_minimizers (show j + 1 ≤ 2 by omega)
  filter_upwards [hjmin, hsucc, eventually_gt_atTop (j + 1)] with a h1 h2 ha
  rintro n k hk _ rfl hT
  obtain ⟨_, _, he1, hm1⟩ := h1 _ hT
  obtain ⟨_, _, he2, hm2⟩ := h2 _ hT
  rw [(at_center_min hk (show j < a by omega) he1 hm1).1, (at_center_min hk ha he2 hm2).1]
  ring

/-- **Uniform Gibbs limit for the one-step cutoff cost.** For $j=0,1$ and every $\varepsilon>0$,
for all sufficiently large $a$ and every pair of integers $n\ge0,k>0$ with
$T=a-n/k\in[5/2,5]$, the difference between $(L(n,k,a-j)-L(n,k,a-j-1))/k$ and
$J_j(T)-J_{j+1}(T)$ has absolute value less than $\varepsilon$. Here $J_j$ uses the infinite
Gaussian partition sum on the integers $i\ge j$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem cutoff_difference_uniform {j : ℕ} (hj : j ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ n k : ℕ, 0 < k → ∀ T : ℝ, T = a - n / (k : ℝ) → T ∈ Icc (5 / 2 : ℝ) 5 →
      |(saddleLog n k (a - j) - saddleLog n k (a - (j + 1))) / k -
        (entropy j T - entropy (j + 1) T)| < ε := by
  have approx (i : ℕ) (hi : i ≤ 2) := Metric.tendstoUniformlyOn_iff.mp
    (finiteEntropy_tendstoUniformlyOn hi) (ε / 2) (half_pos hε)
  filter_upwards [eventually_cutoff_difference hj, approx j (by omega), approx (j + 1) (by omega)]
    with a he h1 h2
  intro n k hk T ht hT
  rw [he n k hk T ht hT, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
  have h3 := abs_lt.mp (show |entropy j T - finiteEntropy a j T| < ε / 2 from h1 T hT)
  have h4 := abs_lt.mp (show |entropy (j + 1) T - finiteEntropy a (j + 1) T| < ε / 2 from h2 T hT)
  rw [abs_lt]; constructor <;> linarith

private theorem value_succ (n k t : ℕ) (v : ℝ) (hf : 0 < (blockPolynomial t).eval (exp v)) :
    value n (k + 1) t v - value n k t v =
      log ((blockPolynomial t).eval (exp v)) - log (k + 1 : ℕ) := by
  have hfpos (k : ℕ) :
      0 < (n.factorial / (k.factorial : ℝ)) * (blockPolynomial t).eval (exp v) ^ k := by positivity
  dsimp only [value]
  rw [log_div (hfpos _).ne' (by positivity), log_div (hfpos _).ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_pow, log_pow, Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity),
    Nat.cast_add_one]
  simp only [log_pow]
  ring

private theorem logZ_bdd (j : ℕ) (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ a : ℕ in atTop,
    ∀ u ∈ Icc (-R) R, |log (finitePartition a j u)| ≤ B := by
  have hp (v : ℝ) : 0 < partition j v := by
    have h := hasSum_partition j v
    rw [← h.tsum_eq]
    exact (exp_pos _).trans_le (h.summable.le_tsum 0 fun i _ => (exp_pos _).le)
  have hlim (v : ℝ) := ((finitePartition_tendstoUniformlyOn j v).tendsto_at
    (show v ∈ Iic v from le_rfl)).log (hp v).ne'
  let B := |log (partition j R)| + |log (partition j (-R))| + 1
  have hl : -B < log (partition j (-R)) := by
    dsimp [B]; linarith [neg_abs_le (log (partition j (-R))), abs_nonneg (log (partition j R))]
  have hr : log (partition j R) < B := by
    dsimp [B]; linarith [le_abs_self (log (partition j R)), abs_nonneg (log (partition j (-R)))]
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [(hlim R).eventually_le_const hr, (hlim (-R)).eventually_const_le hl,
    eventually_gt_atTop j] with a ha hb haj
  have hm : Monotone (finitePartition a j) := by
    intro v w hvw
    unfold finitePartition
    gcongr
  intro u hu
  exact abs_le.mpr ⟨hb.trans (log_le_log (finite_pos haj _) (hm hu.1)),
    (log_le_log (finite_pos haj _) (hm hu.2)).trans ha⟩

private theorem log_eval_error {j a : ℕ} (hj : j < a) {u R B : ℝ} (hu : u ∈ Icc (-R) R)
    (hZ : |log (finitePartition a j u)| ≤ B) :
    |log ((blockPolynomial (a - j)).eval (exp (center a - u))) - log 2 / 2 * (a : ℝ) ^ 2| ≤
      (1 + R) * a + B := by
  have ha : 0 < a := by omega
  have hap : 0 < (a : ℝ) := by exact_mod_cast ha
  have hfl : log a.factorial ≤ (a : ℝ) * log a := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow a)
  have hfh := Stirling.le_log_factorial_stirling ha.ne'
  have hpi : 0 ≤ log (2 * Real.pi) := log_nonneg (by linarith [Real.pi_gt_three])
  rw [eval_block_recentered hj, show log a + ((a : ℝ) - 1 / 2) * log 2 - (center a - u) = u by
    unfold center; ring, log_mul (exp_pos _).ne' (finite_pos hj _).ne', log_exp, cast_choose_two]
  unfold center
  rw [abs_le] at hZ ⊢
  constructor <;> nlinarith only [hfl, hfh, hpi, Real.log_natCast_nonneg a,
    mul_le_mul_of_nonneg_left hu.1 hap.le, mul_le_mul_of_nonneg_left hu.2 hap.le, hZ.1, hZ.2]

/-- **One-color difference with a uniform linear error in the cutoff.** For each integer
$0\le j\le2$ there exists a constant $C>0$ such that, for all sufficiently large $a$ and all
integers $n\ge0,k>0$ for which both $a-n/k$ and $a-n/(k+1)$ are in $[5/2,5]$,

$$
\left|L(n,k+1,a-j)-L(n,k,a-j)+\log(k+1)-\tfrac12(\log2)a^2\right|\le C(a+1).
$$

Here $L$ is the optimized logarithmic first-moment expression, retaining both factorials exactly.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem one_color_difference {j : ℕ} (hj : j ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : ℕ in atTop, ∀ n k : ℕ, 0 < k →
      (a - n / (k : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
      (a - n / ((k + 1 : ℕ) : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
      |saddleLog n (k + 1) (a - j) - saddleLog n k (a - j) + log (k + 1 : ℕ) -
        log 2 / 2 * (a : ℝ) ^ 2| ≤ C * (a + 1) := by
  obtain ⟨R, hR, hmin⟩ := finiteEntropy_minimizers hj
  obtain ⟨B, hB, hZ⟩ := logZ_bdd j R
  refine ⟨1 + R + B, by positivity, ?_⟩
  filter_upwards [hmin, hZ, eventually_gt_atTop j] with a hm hz ha
  intro n k hk hT hT'
  obtain ⟨u, hu, he, hl⟩ := hm _ hT
  obtain ⟨v, hv, he', hl'⟩ := hm _ hT'
  obtain ⟨_, heq, hbound⟩ := at_center_min hk ha he hl
  obtain ⟨_, heq', hbound'⟩ := at_center_min (Nat.succ_pos k) ha he' hl'
  have pos (w : ℝ) : 0 < (blockPolynomial (a - j)).eval (exp w) := by
    rw [eval_block_recentered ha]; exact mul_pos (exp_pos _) (finite_pos ha _)
  have hlo := value_succ n k (a - j) (center a - v) (pos _)
  have hhi := value_succ n k (a - j) (center a - u) (pos _)
  rw [heq'] at hlo; rw [heq] at hhi
  have hvv := abs_le.mp (log_eval_error ha hv (hz _ hv))
  have huu := abs_le.mp (log_eval_error ha hu (hz _ hu))
  rw [abs_le]; constructor <;> nlinarith only [hlo, hhi, hvv.1, huu.2, hbound (center a - v),
    hbound' (center a - u), hR, hB, mul_nonneg (Nat.cast_nonneg (α := ℝ) a) hB.le]

/-- **First-moment tests using the profile-independent term.** For each $j\in\{0,1,2\}$ there is
$B>0$ such that, for all sufficiently large $a$, all $n\ge0$ and all positive $k$, a first moment
of at least one at cutoff $a-j$ implies $-Bk\le H(n,k,a)$. If $a-n/k\in[5/2,5]$, then also
$H(n,k,a)-Bk\le L(n,k,a-j)$. Here $H$ is the profile-independent term of the centered saddle
objective. The first implication does not require the mean deficit to lie in this interval.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The centered weights and finite-cutoff identities are developed here. -/
public theorem first_moment_tests {j : ℕ} (hj : j ≤ 2) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a : ℕ in atTop, ∀ n k : ℕ, 0 < k →
      (1 ≤ expected n k (a - j) → -B * k ≤ saddleBase n k a) ∧
      ((a - n / (k : ℝ) : ℝ) ∈ Icc (5 / 2 : ℝ) 5 →
        saddleBase n k a - B * k ≤ saddleLog n k (a - j)) := by
  obtain ⟨R, hR, hm⟩ := finiteEntropy_minimizers hj
  obtain ⟨B, hB, hz⟩ := logZ_bdd j R
  refine ⟨B + 5 * R, by positivity, ?_⟩
  filter_upwards [hm, hz, eventually_gt_atTop j] with a hmin hZ ha
  intro n k hk
  constructor
  · intro he
    have h := he.trans (expected_le_tilt n k (a - j) (exp_pos (center a)))
    have htest : 0 ≤ value n k (a - j) (center a) := log_nonneg h
    rw [value_center n ha hk, sub_self, zero_mul, sub_zero] at htest
    have h0 := (abs_le.mp (hZ 0 ⟨by linarith, hR.le⟩)).2
    change 0 ≤ saddleBase n k a + k * log (finitePartition a j 0) at htest
    nlinarith only [htest, mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg k),
      mul_nonneg hR.le (Nat.cast_nonneg (α := ℝ) k)]
  · intro hT
    obtain ⟨u, hu, he, hl⟩ := hmin _ hT
    rw [(at_center_min hk ha he hl).1, he]
    have hlog := (abs_le.mp (hZ u hu)).1
    have hprod : u * target n k a ≤ R * 5 :=
      mul_le_mul hu.2 hT.2 (by linarith [hT.1]) hR.le
    change saddleBase n k a - _ ≤ saddleBase n k a + _
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg k)]

/-- **Centered saddle value at its minimizing tilt.** For each $j\in\{0,1,2\}$, for all large
$a$ and all integers $n\ge0,k>0$ with $T=a-n/k\in[5/2,5]$, the saddle value is
$H(n,k,a)+kJ_{a,j}(T)$, where $H$ is the profile-independent term and $J_{a,j}$ the finite
factorially corrected entropy.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem saddleBase_add_entropy {j : ℕ} (hj : j ≤ 2) : ∀ᶠ a : ℕ in atTop, ∀ n k : ℕ,
    0 < k → ∀ T : ℝ, T = a - n / (k : ℝ) → T ∈ Icc (5 / 2 : ℝ) 5 →
    saddleLog n k (a - j) = saddleBase n k a + k * finiteEntropy a j T := by
  obtain ⟨_, _, h⟩ := finiteEntropy_minimizers hj
  filter_upwards [h, eventually_gt_atTop j] with a hp ha
  rintro n k hk _ rfl hT
  obtain ⟨_, _, he, hm⟩ := hp _ hT
  exact (at_center_min hk ha he hm).1

/-- **Logarithmic finite Gibbs probability of one deficit.** For $j\le i<a$ and any real tilt
$u$, put $v=\log a+(a-1/2)\log2-u$, $s=a-i$ and $e(s)=vs-\log(s!)-\binom s2\log2$.
Then $\log p_i=e(s)-e(a)-\log Z_{a,j}(u)$ for the normalized finite Gibbs weight $p_i$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.2, discussion after Definition 2.3)][heckelPanagiotou2024],
for the deficit tails of ordinary profiles.
The centered weights and finite-cutoff identities are developed here. -/
public theorem log_finiteProbability {a j i : ℕ} (hi : i ∈ Finset.Ico j a) (u : ℝ) :
    let v := log a + ((a : ℝ) - 1 / 2) * log 2 - u
    let e (s : ℕ) := v * s - log s.factorial - s.choose 2 * log 2
    log (finiteProbability a j u i) = e (a - i) - e a - log (finitePartition a j u) := by
  intro v e
  obtain ⟨hji, hia⟩ := Finset.mem_Ico.mp hi
  have ha : 0 < a := by omega
  have h := congrArg log (reflected_weight ha hia.le v)
  have he : center a - v = u := sub_sub_cancel ..
  rw [he, log_exp, log_mul (exp_pos _).ne' (by
    have hh := Nat.descFactorial_pos.mpr hia.le; positivity), log_exp] at h
  rw [finiteProbability, ite_eq_left hi, log_div (by
    have hh := Nat.descFactorial_pos.mpr hia.le; positivity) (finite_pos (by omega) _).ne']
  change _ = ell (a - i) v - ell a v - _
  linarith only [h]

end SimpleGraph.BoundedColoring
