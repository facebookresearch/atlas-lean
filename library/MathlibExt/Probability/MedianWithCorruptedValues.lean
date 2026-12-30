/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.MedianOfMeans
public import MathlibExt.Probability.Median
public import MathlibExt.Probability.FiniteProbability

/-!
# Medians of finitely many values resist corrupted values, the mean does not

Several values estimate one quantity, but some of them may be corrupted: arbitrary, chosen by an
adversary who may see the other values, while the others are independent and noisy. A typical
reading is the score of an answer combined from several judges, some of which are fooled. This
page compares the medians and the mean of the values.

For values $s_k \in \mathbb{R}$ indexed by a nonempty finite set, a median is a number $m$ such
that at least half of the values are at most $m$ and at least half are at least $m$; equivalently,
$m$ is a median of the law of a value drawn uniformly at random. Without values there is no such
law, and no median.

* `isMedian_valueLaw_iff`: $m$ is a median of the law of a uniformly drawn value if and only if the
  family is nonempty and at least half of the values lie on each side of $m$.
* `mem_Icc_of_isMedian`: if more than half of the values lie in an interval $[a, b]$, every median
  lies in $[a, b]$, whatever the other values are.
* `isMedian_sampleMedian`: for $N \ge 1$ values, the sample median (the least value such that more
  than half of the values are at most it) is a median.
* `measureReal_exists_isMedian_notMem_Icc_le`: let $n$ values be measurable random variables,
  mutually independent, each outside an interval $[a, b]$ with probability at most $q$, and let $c$
  corrupted values be arbitrary functions of the outcome. If $2 (n q + c) \le n + c$, the
  probability that some median of the $n + c$ values lies outside $[a, b]$ is at most
  $\exp(-2 ((n + c)/2 - c - n q)^2 / n)$; when this event is not measurable, the probability is
  its outer probability. The bound is trivial when the margin $(n + c)/2 - c - n q$ is $0$.
* `sampleMean_corrupted`: with $n$ values and $c \ge 1$ corrupted values, the corrupted values can
  give the mean any value; with corrupted values in $[0, 1]$, changing them moves the mean by at
  most $c / (n + c)$, and this is attained.

The median pays for its robustness with a condition on the clean values: it suffices that a
majority of all the values lie in the interval. Nothing is assumed about the corrupted values.

## Implementation notes

The law of a uniformly drawn value is the average of the point masses at the values, and a median
is a median of this law. The probability bound follows from the second statement and Hoeffding's
inequality for the indicators of the independent values that lie outside the interval: some median
lies outside only if at least half of all the values do, so at least $(n + c)/2 - c$ of the
independent ones.

## References

* N. Alon, Y. Matias and M. Szegedy, *The space complexity of approximating the frequency
  moments*, J. Comput. System Sci. 58 (1999) 137–147, proofs of Theorems 2.1 and 2.2 (not read;
  unverified).
* Jerrum, Valiant and Vazirani (1986); Alon, Matias and Szegedy (1996) (not read; unverified).
* P. J. Huber, *Robust Estimation of a Location Parameter*, Annals of Mathematical Statistics 35,
  1964 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.MedianWithCorruptedValues

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.MedianOfMeans
open MathlibExt.Probability.FiniteProbability
open scoped ENNReal

-- The law of a value drawn uniformly at random: the average of the point masses at the values.
@[nolint docBlame]
noncomputable def valueLaw {ι : Type*} [Fintype ι] (s : ι → ℝ) : Measure ℝ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ k, Measure.dirac (s k)

section Deterministic

variable {ι : Type*} [Fintype ι]

-- The law of a uniformly drawn value gives a measurable set the proportion of the values in it.
private lemma valueLaw_real (s : ι → ℝ) {A : Set ℝ} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) :
    (valueLaw s).real A = ((univ.filter fun k => s k ∈ A).card : ℝ) / Fintype.card ι := by
  have h1 : valueLaw s A =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ((univ.filter fun k => s k ∈ A).card : ℝ≥0∞) := by
    rw [valueLaw, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 1
    simp only [Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]
    rw [sum_boole]
  rw [measureReal_def, h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, div_eq_inv_mul]

/-- **A number is a median of the law of a uniformly drawn value exactly when the family is nonempty
and at least half of the values lie on each side of it.** Let $K$ be a finite set, $s_k \in
\mathbb{R}$ for $k \in K$, and let $P_s$ be the law of $s_k$ for $k$ drawn uniformly from $K$, the
average of the point masses at the values (the zero measure when $K$ is empty). Then a number $m$ is
a median of $P_s$, that is, $P_s((-\infty, m]) \ge 1/2$ and $P_s([m, \infty)) \ge 1/2$, if and only
if $K$ is nonempty, $|K| \le 2\, |\{k : s_k \le m\}|$ and $|K| \le 2\, |\{k : m \le s_k\}|$.

Source: derived here. Background: P. J. Huber, *Robust Estimation of a Location Parameter*, Annals
of Mathematical Statistics 35, 1964 (not read; unverified). -/
theorem isMedian_valueLaw_iff {s : ι → ℝ} {m : ℝ} :
    IsMedian (valueLaw s) m ↔ 0 < Fintype.card ι ∧
      Fintype.card ι ≤ 2 * (univ.filter fun k => s k ≤ m).card ∧
      Fintype.card ι ≤ 2 * (univ.filter fun k => m ≤ s k).card := by
  unfold IsMedian
  rw [valueLaw_real s measurableSet_Iic, valueLaw_real s measurableSet_Ici]
  simp only [Set.mem_Iic, Set.mem_Ici]
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0]
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hpos
  rw [le_div_iff₀ hN, le_div_iff₀ hN]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨hpos, ?_, ?_⟩
    · have : (Fintype.card ι : ℝ) ≤ 2 * ((univ.filter fun k => s k ≤ m).card : ℝ) := by
        linarith
      exact_mod_cast this
    · have : (Fintype.card ι : ℝ) ≤ 2 * ((univ.filter fun k => m ≤ s k).card : ℝ) := by
        linarith
      exact_mod_cast this
  · rintro ⟨-, h1, h2⟩
    have e1 : (Fintype.card ι : ℝ) ≤ 2 * ((univ.filter fun k => s k ≤ m).card : ℝ) := by
      exact_mod_cast h1
    have e2 : (Fintype.card ι : ℝ) ≤ 2 * ((univ.filter fun k => m ≤ s k).card : ℝ) := by
      exact_mod_cast h2
    constructor <;> linarith

/-- **Every median lies in every interval that holds more than half of the values.** For values $s_k
\in \mathbb{R}$ indexed by a nonempty finite set $K$, call $m \in \mathbb{R}$ a median of the values
when at least half of the values are at most $m$ and at least half are at least $m$, that is, when
$m$ is a median of the law of a uniformly drawn value: this law gives both $(-\infty, m]$ and $[m,
\infty)$ probability at least $1/2$. Without values there is no median. Let $a, b \in \mathbb{R}$
and assume that fewer than half of the values lie outside $[a, b]$, that is, $2\, |\{k : s_k \notin
[a, b]\}| < |K|$. Then every median $m$ of the values satisfies $a \le m \le b$.

Source: derived here, except that for the sample median, the least value such that more than half of
the values are at most it, this is the deterministic step of the median trick of N. Alon, Y. Matias
and M. Szegedy, J. Comput. System Sci. 58 (1999), proof of Theorem 2.1 (not read; unverified).
Background: P. J. Huber, *Robust Estimation of a Location Parameter*, Annals of Mathematical
Statistics 35, 1964 (not read; unverified). -/
theorem mem_Icc_of_isMedian {s : ι → ℝ} {m a b : ℝ} (hm : IsMedian (valueLaw s) m)
    (h : 2 * (univ.filter fun k => s k ∉ Set.Icc a b).card < Fintype.card ι) :
    m ∈ Set.Icc a b := by
  obtain ⟨-, h1, h2⟩ := isMedian_valueLaw_iff.1 hm
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (univ.filter fun k => s k ≤ m) ⊆ univ.filter fun k => s k ∉ Set.Icc a b := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, Set.mem_Icc, not_and, not_le] at hk ⊢
      intro hak
      linarith
    have := card_le_card hsub
    omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : (univ.filter fun k => m ≤ s k) ⊆ univ.filter fun k => s k ∉ Set.Icc a b := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and, Set.mem_Icc, not_and, not_le] at hk ⊢
      intro _
      linarith
    have := card_le_card hsub
    omega

/-- **The sample median is a median.** For values $s_k \in \mathbb{R}$ indexed by a nonempty finite
set $K$, call $m \in \mathbb{R}$ a median of the values when at least half of the values are at most
$m$ and at least half are at least $m$, that is, when $m$ is a median of the law of a uniformly
drawn value: this law gives both $(-\infty, m]$ and $[m, \infty)$ probability at least $1/2$.
Without values there is no median. Let $N \ge 1$ and $s_0, \dots, s_{N-1} \in \mathbb{R}$, and let
the sample median be the least value $s_j$ such that more than half of the values are at most $s_j$.
Then the sample median is a median of the values.

Source: derived here. Background: P. J. Huber, *Robust Estimation of a Location Parameter*, Annals
of Mathematical Statistics 35, 1964 (not read; unverified). -/
theorem isMedian_sampleMedian {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    IsMedian (valueLaw s) (sampleMedian s) := by
  set T : Set ℝ := {t | t ∈ Set.range s ∧ N < 2 * (univ.filter fun k => s k ≤ t).card}
    with hT
  have hfin : T.Finite := (Set.finite_range s).subset fun t ht => ht.1
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hne : T.Nonempty := by
    obtain ⟨j, -, hj⟩ := exists_max_image univ s univ_nonempty
    refine ⟨s j, ⟨j, rfl⟩, ?_⟩
    have : (univ.filter fun k => s k ≤ s j) = univ :=
      filter_true_of_mem fun k _ => hj k (mem_univ k)
    rw [this, card_univ, Fintype.card_fin]
    omega
  have hmed : sampleMedian s = sInf T := rfl
  obtain ⟨-, hcnt⟩ := Set.Nonempty.csInf_mem hne hfin
  rw [← hmed] at hcnt
  refine isMedian_valueLaw_iff.2 ⟨by rw [Fintype.card_fin]; exact hN, by
    rw [Fintype.card_fin]; omega, ?_⟩
  rw [Fintype.card_fin]
  -- At most half of the values lie strictly below the median.
  by_contra hlt
  rw [not_le] at hlt
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun k => sampleMedian s ≤ s k)
  rw [card_univ, Fintype.card_fin] at hcard
  set L := univ.filter fun k => ¬ sampleMedian s ≤ s k with hL
  have hLne : L.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨j, hjL, hj⟩ := exists_max_image L s hLne
  have hjlt : s j < sampleMedian s := by
    simpa [hL] using hjL
  -- The values at most `s j` include those below the median.
  have hsub : L ⊆ univ.filter fun k => s k ≤ s j := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and]
    exact hj k hk
  have hjT : s j ∈ T := by
    refine ⟨⟨j, rfl⟩, ?_⟩
    have := card_le_card hsub
    omega
  have := csInf_le hfin.bddBelow hjT
  rw [← hmed] at this
  linarith

end Deterministic

/-! ### Independent values and corrupted values -/

-- The values outside an interval are at most the independent ones outside it, plus the corrupted
-- ones.
private lemma card_notMem_le {n c : ℕ} (x : Fin n → ℝ) (z : Fin c → ℝ) (a b : ℝ) :
    ((univ.filter fun k => Sum.elim x z k ∉ Set.Icc a b).card : ℝ) ≤
      ∑ k, (Set.Icc a b)ᶜ.indicator 1 (x k) + c := by
  classical
  rw [card_filter, Nat.cast_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  gcongr with k _ k _
  · by_cases hk : x k ∈ Set.Icc a b
    · simp [hk]
    · simp [hk]
  · calc ∑ k : Fin c, ((if z k ∉ Set.Icc a b then 1 else 0 : ℕ) : ℝ)
        ≤ ∑ _k : Fin c, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> simp
      _ = c := by simp

/-- **When the corrupted values and $nq$, a bound on the mean number of independent values outside
an interval, make up at most half of all the values, the probability that some median lies outside
the interval is at most $\exp(-2 t^2/n)$, with $n$ the number of independent values and $t \ge 0$
the margin $(n + c)/2 - c - nq$.** For values $s_k \in \mathbb{R}$ indexed by a nonempty finite set
$K$, call $m \in \mathbb{R}$ a median of the values when at least half of the values are at most $m$
and at least half are at least $m$, that is, when $m$ is a median of the law of a uniformly drawn
value: this law gives both $(-\infty, m]$ and $[m, \infty)$ probability at least $1/2$. Without
values there is no median. Let $P$ be a probability measure on a measurable space $\Omega$, let $n,
c \in \mathbb{N}$ and let $X_0, \dots, X_{n-1}$ be measurable real random variables on $\Omega$,
mutually independent under $P$. Let $Z$ be any map from $\Omega$ to $\mathbb{R}^c$ (the corrupted
values, which may depend on the independent ones). Let $a, b, q \in \mathbb{R}$ with $P(X_k \notin
[a, b]) \le q$ for every $k$, and assume $2 (n q + c) \le n + c$. Then the probability that some
median of the $n + c$ values $X_0, \dots, X_{n-1}, Z_0, \dots, Z_{c-1}$ lies outside $[a, b]$ is at
most
$$\exp\left(-\frac{2 \left(\frac{n + c}{2} - c - n q\right)^2}{n}\right),$$
read as $1$ when $n = 0$. When this event is not measurable, its probability is its outer
probability.

Source: derived here, except the following cases without corrupted values ($c = 0$). For $q = 1/8$
and the sample median, the bound is $\exp(-9n/32)$: the amplification step of N. Alon, Y. Matias
and M. Szegedy, *The space complexity of approximating the frequency moments*, J. Comput. System
Sci. 58 (1999) 137–147, proofs of Theorems 2.1 and 2.2 (not read; unverified). For $q = 1/4$, an
odd number of values and the middle one, the bound is $\exp(-n/8)$: the median trick of Jerrum,
Valiant and Vazirani (1986); Alon, Matias and Szegedy (1996) (not read; unverified). Background: P.
J. Huber, *Robust Estimation of a Location Parameter*, Annals of Mathematical Statistics 35, 1964
(not read; unverified). -/
theorem measureReal_exists_isMedian_notMem_Icc_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n c : ℕ} {X : Fin n → Ω → ℝ} (hind : iIndepFun X μ)
    (hX : ∀ k, Measurable (X k)) (Z : Ω → Fin c → ℝ) {a b q : ℝ}
    (hq : ∀ k, μ.real {ω | X k ω ∉ Set.Icc a b} ≤ q) (hc : 2 * (n * q + c) ≤ n + c) :
    μ.real {ω | ∃ m, IsMedian (valueLaw (Sum.elim (fun k => X k ω) (Z ω))) m ∧
      m ∉ Set.Icc a b} ≤ Real.exp (-2 * ((n + c) / 2 - c - n * q) ^ 2 / n) := by
  have := hind.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [CharP.cast_eq_zero, div_zero, Real.exp_zero]
    exact measureReal_le_one
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set B : Set ℝ := (Set.Icc a b)ᶜ with hB
  have hBm : MeasurableSet B := measurableSet_Icc.compl
  set Y : Fin n → Ω → ℝ := fun k ω => B.indicator 1 (X k ω) with hY
  have hYind : iIndepFun Y μ :=
    hind.comp (fun _ => B.indicator 1) fun _ => measurable_one.indicator hBm
  have hYmeas : ∀ k, AEMeasurable (Y k) μ := fun k =>
    ((measurable_one.indicator hBm).comp (hX k)).aemeasurable
  have hYrange : ∀ k, ∀ᵐ ω ∂μ, Y k ω ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    Filter.Eventually.of_forall fun ω => by
      simp only [hY, Set.indicator, Pi.one_apply]
      split_ifs <;> norm_num
  set t : ℝ := ((n + c) / 2 - c) / n - q with ht
  have ht0 : 0 ≤ t := by
    rw [ht, sub_nonneg, le_div_iff₀ hnR]
    linarith
  have hhoef := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_ge_le hYind hYmeas
    hYrange ht0
  have hexp : Real.exp (-2 * n * t ^ 2 / (1 - 0) ^ 2) =
      Real.exp (-2 * ((n + c) / 2 - c - n * q) ^ 2 / n) := by
    congr 1
    rw [ht]
    field_simp
    ring
  rw [hexp] at hhoef
  refine le_trans (measureReal_mono fun ω hω => ?_) hhoef
  obtain ⟨m, hm, hout⟩ := hω
  simp only [Set.mem_ofPred_eq]
  -- At least half of all the values lie outside the interval.
  have hmaj : n + c ≤ 2 * (univ.filter fun k =>
      Sum.elim (fun k => X k ω) (Z ω) k ∉ Set.Icc a b).card := by
    by_contra hlt
    rw [not_le] at hlt
    exact hout (mem_Icc_of_isMedian hm (by simpa using hlt))
  have hmajR : ((n : ℝ) + c) ≤ 2 * (∑ k, Y k ω + c) := by
    have h1 := card_notMem_le (fun k => X k ω) (Z ω) a b
    have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * ((univ.filter fun k =>
        Sum.elim (fun k => X k ω) (Z ω) k ∉ Set.Icc a b).card : ℝ) := by
      exact_mod_cast hmaj
    push_cast at h2
    linarith
  -- Each independent value lies outside the interval with probability at most `q`.
  have hmean : ∀ k, μ[Y k] ≤ q := by
    intro k
    have : μ[Y k] = μ.real {ω | X k ω ∉ Set.Icc a b} := by
      simp only [hY]
      rw [show (fun ω => B.indicator 1 (X k ω)) = (X k ⁻¹' B).indicator (1 : Ω → ℝ) from by
        funext ω; simp [Set.indicator]]
      rw [integral_indicator_one ((hX k) hBm)]
      rfl
    rw [this]
    exact hq k
  have hmeansum : (1 / n : ℝ) * ∑ k, μ[Y k] ≤ q := by
    calc (1 / n : ℝ) * ∑ k, μ[Y k] ≤ (1 / n : ℝ) * ∑ _k : Fin n, q :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => hmean k) (by positivity)
      _ = q := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  have havg : ((n + c) / 2 - c) / n ≤ (1 / n : ℝ) * ∑ k, Y k ω := by
    rw [div_le_iff₀ hnR]
    field_simp
    linarith
  linarith

/-! ### The mean -/

-- The mean of independent and corrupted values.
private lemma sampleMean_sum_elim {n c : ℕ} (h : Fin n → ℝ) (z : Fin c → ℝ) :
    sampleMean (Sum.elim h z) = ((∑ k, h k) + ∑ j, z j) / (n + c) := by
  simp only [sampleMean_eq_sum_div, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add]

/-- **Corrupted values can give the mean any value; with corrupted values in $[0, 1]$, $c$ of them
among $n + c$ values move it by at most $c/(n + c)$, and this is attained.** For $n$ values $h_0,
\dots, h_{n-1} \in \mathbb{R}$ and $c$ corrupted values $z_0, \dots, z_{c-1} \in \mathbb{R}$, let
$\bar s(z) = (\sum_k h_k + \sum_j z_j) / (n + c)$ be the mean of the $n + c$ values, with $t / 0 =
0$. Then:

1. if $c \ge 1$, for every $x \in \mathbb{R}$ there are corrupted values $z$ with
   $\bar s(z) = x$;
2. for all corrupted values $z, z'$ in $[0, 1]$, $|\bar s(z) - \bar s(z')| \le c / (n + c)$;
3. the corrupted values all equal to $1$ and all equal to $0$ give means that differ by exactly
   $c / (n + c)$.

Source: derived here. Background: P. J. Huber, *Robust Estimation of a Location Parameter*, Annals
of Mathematical Statistics 35, 1964 (not read; unverified). -/
theorem sampleMean_corrupted {n c : ℕ} (h : Fin n → ℝ) :
    (1 ≤ c → ∀ x : ℝ, ∃ z : Fin c → ℝ, sampleMean (Sum.elim h z) = x) ∧
    (∀ z z' : Fin c → ℝ, (∀ j, z j ∈ Set.Icc (0 : ℝ) 1) → (∀ j, z' j ∈ Set.Icc (0 : ℝ) 1) →
      |sampleMean (Sum.elim h z) - sampleMean (Sum.elim h z')| ≤ c / (n + c)) ∧
    sampleMean (Sum.elim h (fun _ : Fin c => (1 : ℝ))) -
      sampleMean (Sum.elim h (fun _ : Fin c => (0 : ℝ))) = c / (n + c) := by
  refine ⟨fun hc x => ?_, fun z z' hz hz' => ?_, ?_⟩
  · have hcR : (0 : ℝ) < c := by exact_mod_cast hc
    refine ⟨fun _ => ((n + c) * x - ∑ k, h k) / c, ?_⟩
    rw [sampleMean_sum_elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · rw [sampleMean_sum_elim, sampleMean_sum_elim, ← sub_div, abs_div]
    have hnc : (0 : ℝ) ≤ n + c := by positivity
    rw [abs_of_nonneg hnc]
    refine div_le_div_of_nonneg_right ?_ hnc
    have : (∑ k, h k + ∑ j, z j) - (∑ k, h k + ∑ j, z' j) = ∑ j, (z j - z' j) := by
      rw [sum_sub_distrib]
      ring
    rw [this]
    calc |∑ j, (z j - z' j)| ≤ ∑ j, |z j - z' j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin c, (1 : ℝ) := sum_le_sum fun j _ => by
          rw [abs_le]
          constructor <;> linarith [(hz j).1, (hz j).2, (hz' j).1, (hz' j).2]
      _ = c := by simp
  · rw [sampleMean_sum_elim, sampleMean_sum_elim, ← sub_div]
    simp

end MathlibExt.Probability.MedianWithCorruptedValues
