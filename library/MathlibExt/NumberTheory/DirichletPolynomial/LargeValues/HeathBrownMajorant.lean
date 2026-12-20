/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.Statements
import MathlibExt.NumberTheory.DirichletPolynomial.LargeValues.MeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Double sums over difference sets: the majorant principle

For a finite set $\mathcal T$ of reals, a finite set $s$ of positive integers and complex
coefficients $c_n$, consider the double sum
$$\Sigma_s(c) = \sum_{t_1, t_2 \in \mathcal T}
\Bigl|\sum_{n \in s} c_n n^{i(t_1 - t_2)}\Bigr|^2
= \sum_{n, m \in s} c_n \overline{c_m}\, |R_{\mathcal T}(n/m)|^2,$$
where $R_{\mathcal T}(v) = \sum_{t \in \mathcal T} v^{it}$. The second form shows that
$\Sigma_s(c)$ only grows when the coefficients are replaced by larger non-negative ones and
the support by a larger set (the majorant principle). We also record the splitting of the
support into disjoint pieces, the dyadic decomposition of $[1, M]$, and the bound for blocks
$[L, 2L]$ given by the mean value theorem. These are the elementary inputs of the proof given
here of Heath-Brown's large values estimate for Dirichlet polynomials over difference sets
([Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
(not read; unverified)).

## References

* [Guth and Maynard, *New large value estimates for Dirichlet polynomials*
  (Theorem 1.6)][guth2024largevalues], who credit the theorem to Heath-Brown
* [Heath-Brown, *A large values estimate for Dirichlet polynomials*][heathbrown1979largevalues]
  (not read; unverified)
-/

noncomputable section

namespace MathlibExt.NumberTheory.DirichletPolynomial.LargeValues

open Complex Finset

/-- **Double sum over a difference set.** For a finite set $\mathcal T$ of reals, a finite set
$s$ of natural numbers and coefficients $c_n$, the sum
$\sum_{t_1, t_2 \in \mathcal T} |\sum_{n \in s} c_n n^{i(t_1 - t_2)}|^2$. -/
@[expose] public def diffSum (𝒯 : Finset ℝ) (s : Finset ℕ) (c : ℕ → ℂ) : ℝ :=
  ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ s, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2

/-- **Non-negativity of double sums.** Every double sum over a difference set is
non-negative. -/
public theorem diffSum_nonneg (𝒯 : Finset ℝ) (s : Finset ℕ) (c : ℕ → ℂ) :
    0 ≤ diffSum 𝒯 s c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-! ### The majorant principle -/

/-- **Double sums as sums over pairs of frequencies.** For a finite set $\mathcal T$ of reals,
a finite set $s$ of positive integers and complex coefficients $c_n$,
$\sum_{t_1, t_2 \in \mathcal T} |\sum_{n \in s} c_n n^{i(t_1 - t_2)}|^2
= \sum_{n, m \in s} c_n \overline{c_m}\, |R_{\mathcal T}(n/m)|^2$. -/
public theorem diffSum_eq (𝒯 : Finset ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) (c : ℕ → ℂ) :
    (diffSum 𝒯 s c : ℂ) = ∑ n ∈ s, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) *
      ((‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 : ℝ) : ℂ) := by
  unfold diffSum
  simp only [Complex.ofReal_sum, ofReal_norm_sq]
  have hpos : ∀ n ∈ s, (0 : ℝ) < n := fun n hn => by exact_mod_cast hs n hn
  have hL : ∀ t₁ ∈ 𝒯, ∀ t₂ ∈ 𝒯, (∑ n ∈ s, c n * (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))) *
      (starRingEnd ℂ) (∑ n ∈ s, c n * (n : ℂ) ^ (I * ((t₁ : ℂ) - t₂))) =
      ∑ n ∈ s, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    intro t₁ _ t₂ _
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    have e : ∀ k : ℕ, (k : ℂ) ^ (I * ((t₁ : ℂ) - t₂)) =
        ((k : ℝ) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := fun k => by push_cast; rfl
    rw [e, e, map_mul, ← cpow_I_mul_conj_div (hpos n hn) (hpos m hm)]
    ring
  have hR : ∀ n ∈ s, ∀ m ∈ s, expSum 𝒯 ((n : ℝ) / m) *
      (starRingEnd ℂ) (expSum 𝒯 ((n : ℝ) / m)) =
      ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    intro n hn m hm
    have hq : (0 : ℝ) < (n : ℝ) / m := div_pos (hpos n hn) (hpos m hm)
    rw [expSum, map_sum, Finset.sum_mul_sum, abs_of_pos hq]
    refine Finset.sum_congr rfl fun t₁ _ => Finset.sum_congr rfl fun t₂ _ => ?_
    rw [cpow_I_mul_conj_same hq]
    push_cast
    ring_nf
  have hR' : ∀ n ∈ s, ∀ m ∈ s, c n * (starRingEnd ℂ) (c m) * (expSum 𝒯 ((n : ℝ) / m) *
      (starRingEnd ℂ) (expSum 𝒯 ((n : ℝ) / m))) =
      ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := by
    intro n hn m hm
    rw [hR n hn m hm, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun t₁ h₁ => Finset.sum_congr rfl fun t₂ h₂ => hL t₁ h₁ t₂ h₂,
    Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => hR' n hn m hm]
  calc ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ∑ n ∈ s, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ))
      = ∑ t₁ ∈ 𝒯, ∑ n ∈ s, ∑ t₂ ∈ 𝒯, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ s, ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ∑ m ∈ s, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) := Finset.sum_comm
    _ = ∑ n ∈ s, ∑ t₁ ∈ 𝒯, ∑ m ∈ s, ∑ t₂ ∈ 𝒯, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ s, ∑ m ∈ s, ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, c n * (starRingEnd ℂ) (c m) *
        ((((n : ℝ) / m : ℝ)) : ℂ) ^ (I * ((t₁ - t₂ : ℝ) : ℂ)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **Double sums bounded through the moduli of the coefficients.** For a finite set $s$ of
positive integers,
$\sum_{t_1, t_2} |\sum_{n \in s} c_n n^{i(t_1 - t_2)}|^2
\le \sum_{n, m \in s} |c_n| |c_m| |R_{\mathcal T}(n/m)|^2$. -/
public theorem diffSum_le_sum_norm_mul (𝒯 : Finset ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (c : ℕ → ℂ) :
    diffSum 𝒯 s c ≤ ∑ n ∈ s, ∑ m ∈ s, ‖c n‖ * ‖c m‖ * ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
  have h := diffSum_eq 𝒯 s hs c
  calc diffSum 𝒯 s c ≤ ‖(diffSum 𝒯 s c : ℂ)‖ := by
        rw [Complex.norm_real]
        exact Real.le_norm_self _
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, ‖c n * (starRingEnd ℂ) (c m) *
        ((‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 : ℝ) : ℂ)‖ := by
        rw [h]
        exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => norm_sum_le _ _)
    _ = _ := by
        refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _)]

/-- **Double sums with real coefficients.** For a finite set $s$ of positive integers and real
coefficients $c_n$,
$\sum_{t_1, t_2} |\sum_{n \in s} c_n n^{i(t_1 - t_2)}|^2
= \sum_{n, m \in s} c_n c_m |R_{\mathcal T}(n/m)|^2$. -/
public theorem diffSum_ofReal_eq (𝒯 : Finset ℝ) (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n)
    (c : ℕ → ℝ) :
    diffSum 𝒯 s (fun n => (c n : ℂ)) =
      ∑ n ∈ s, ∑ m ∈ s, c n * c m * ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [diffSum_eq 𝒯 s hs]
  push_cast
  simp only [conj_ofReal]

/-- **Majorant principle.** Let $s \subseteq s'$ be finite sets of positive integers, $a_n$
complex and $c_n \ge 0$ real with $|a_n| \le c_n$ on $s$. Then
$\sum_{t_1, t_2} |\sum_{n \in s} a_n n^{i(t_1 - t_2)}|^2
\le \sum_{t_1, t_2} |\sum_{n \in s'} c_n n^{i(t_1 - t_2)}|^2$. -/
public theorem diffSum_le_of_norm_le {𝒯 : Finset ℝ} {s s' : Finset ℕ} (hss : s ⊆ s')
    (hs : ∀ n ∈ s', 0 < n) {a : ℕ → ℂ} {c : ℕ → ℝ} (hac : ∀ n ∈ s, ‖a n‖ ≤ c n)
    (hc : ∀ n ∈ s', 0 ≤ c n) :
    diffSum 𝒯 s a ≤ diffSum 𝒯 s' (fun n => (c n : ℂ)) := by
  rw [diffSum_ofReal_eq 𝒯 s' hs c]
  calc diffSum 𝒯 s a
      ≤ ∑ n ∈ s, ∑ m ∈ s, ‖a n‖ * ‖a m‖ * ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 :=
        diffSum_le_sum_norm_mul 𝒯 s (fun n hn => hs n (hss hn)) a
    _ ≤ ∑ n ∈ s, ∑ m ∈ s, c n * c m * ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
        refine sum_le_sum fun n hn => sum_le_sum fun m hm => ?_
        have := hc m (hss hm)
        gcongr
        · exact (norm_nonneg _).trans (hac n hn)
        · exact hac n hn
        · exact hac m hm
    _ ≤ ∑ n ∈ s', ∑ m ∈ s', c n * c m * ‖expSum 𝒯 ((n : ℝ) / m)‖ ^ 2 := by
        refine (sum_le_sum fun n hn => sum_le_sum_of_subset_of_nonneg hss fun m hm _ => ?_).trans
          (sum_le_sum_of_subset_of_nonneg hss fun n hn _ => ?_)
        · exact mul_nonneg (mul_nonneg (hc n (hss hn)) (hc m hm)) (sq_nonneg _)
        · exact sum_nonneg fun m hm => mul_nonneg (mul_nonneg (hc n hn) (hc m hm)) (sq_nonneg _)

/-- **Majorant principle with a constant majorant.** Let $s \subseteq s'$ be finite sets of
positive integers and $|a_n| \le A$ on $s$. Then
$\sum_{t_1, t_2} |\sum_{n \in s} a_n n^{i(t_1 - t_2)}|^2
\le A^2 \sum_{t_1, t_2} |\sum_{n \in s'} n^{i(t_1 - t_2)}|^2$. -/
public theorem diffSum_le_of_norm_le_const {𝒯 : Finset ℝ} {s s' : Finset ℕ} (hss : s ⊆ s')
    (hs : ∀ n ∈ s', 0 < n) {a : ℕ → ℂ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ n ∈ s, ‖a n‖ ≤ A) :
    diffSum 𝒯 s a ≤ A ^ 2 * diffSum 𝒯 s' (fun _ => 1) := by
  have h := diffSum_le_of_norm_le (𝒯 := 𝒯) (c := fun _ => A) hss hs ha (fun _ _ => hA)
  have h1 := diffSum_ofReal_eq 𝒯 s' hs (fun _ => A)
  have h2 := diffSum_ofReal_eq 𝒯 s' hs (fun _ => 1)
  simp only [Complex.ofReal_one, one_mul] at h2
  rw [h2, mul_sum]
  refine h.trans (le_of_eq ?_)
  rw [h1]
  refine sum_congr rfl fun n _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

-- Monotonicity in the support, for coefficients `1`.
private theorem diffSum_one_mono {𝒯 : Finset ℝ} {s s' : Finset ℕ} (hss : s ⊆ s')
    (hs : ∀ n ∈ s', 0 < n) : diffSum 𝒯 s (fun _ => 1) ≤ diffSum 𝒯 s' (fun _ => 1) := by
  have h := diffSum_le_of_norm_le_const (𝒯 := 𝒯) (a := fun _ => 1) hss hs zero_le_one
    (fun _ _ => by simp)
  simpa using h

/-! ### Splitting the support -/

private lemma norm_add_sq_le (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [norm_add_le x y, norm_nonneg (x + y), norm_nonneg x, norm_nonneg y,
    sq_nonneg (‖x‖ - ‖y‖)]

/-- **Disjoint union of supports.** For disjoint finite sets $s, s'$ of natural numbers, the
double sum over $s \cup s'$ is at most twice the sum of the double sums over $s$ and $s'$. -/
public theorem diffSum_union_le (𝒯 : Finset ℝ) {s s' : Finset ℕ} (h : Disjoint s s')
    (c : ℕ → ℂ) :
    diffSum 𝒯 (s ∪ s') c ≤ 2 * diffSum 𝒯 s c + 2 * diffSum 𝒯 s' c := by
  unfold diffSum
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t₁ _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun t₂ _ => ?_
  rw [sum_union h]
  exact norm_add_sq_le _ _

/-- **Union of pairwise disjoint supports.** For a finite index set $\iota$ and pairwise disjoint
finite sets $B_i$ of natural numbers, the double sum over $\bigcup_{i \in \iota} B_i$ is at most
$|\iota|$ times the sum of the double sums over the $B_i$. -/
public theorem diffSum_biUnion_le (𝒯 : Finset ℝ) (ι : Finset ℕ) (B : ℕ → Finset ℕ)
    (hd : (ι : Set ℕ).PairwiseDisjoint B) (c : ℕ → ℂ) :
    diffSum 𝒯 (ι.biUnion B) c ≤ ι.card * ∑ i ∈ ι, diffSum 𝒯 (B i) c := by
  unfold diffSum
  have h : ∀ t₁ t₂ : ℝ, ‖∑ n ∈ ι.biUnion B, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤
      ι.card * ∑ i ∈ ι, ‖∑ n ∈ B i, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 := by
    intro t₁ t₂
    rw [sum_biUnion hd]
    calc ‖∑ i ∈ ι, ∑ n ∈ B i, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
        ≤ (∑ i ∈ ι, ‖∑ n ∈ B i, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  calc ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯, ‖∑ n ∈ ι.biUnion B, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
      ≤ ∑ t₁ ∈ 𝒯, ∑ t₂ ∈ 𝒯,
        ι.card * ∑ i ∈ ι, ‖∑ n ∈ B i, c n * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 :=
        sum_le_sum fun t₁ _ => sum_le_sum fun t₂ _ => h t₁ t₂
    _ = _ := by
        simp_rw [← mul_sum]
        congr 1
        rw [Finset.sum_congr rfl fun t₁ _ => Finset.sum_comm]
        exact Finset.sum_comm

private lemma pairwiseDisjoint_dyadic (J : ℕ) :
    ((range J : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => Ico (2 ^ i) (2 ^ (i + 1)) := by
  intro i _ j _ hij
  simp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro n hn hn'
  rw [Finset.mem_Ico] at hn hn'
  rcases lt_or_gt_of_ne hij with h | h
  · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
    omega
  · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
    omega

private lemma Icc_one_subset_dyadic (M : ℕ) :
    Icc 1 M ⊆ (range (Nat.log 2 M + 1)).biUnion fun i => Ico (2 ^ i) (2 ^ (i + 1)) := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [Finset.mem_biUnion]
  refine ⟨Nat.log 2 n, ?_, ?_⟩
  · rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.log_mono_right hn.2)
  · rw [Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩

/-- **Dyadic decomposition of $[1, M]$.** For natural $M$ and $J = \lfloor \log_2 M \rfloor + 1$,
the double sum of $\sum_{1 \le n \le M} n^{i(t_1 - t_2)}$ is at most $J$ times the sum over
$i < J$ of the double sums of the blocks $\sum_{2^i \le n \le 2^{i+1}} n^{i(t_1 - t_2)}$. -/
public theorem diffSum_Icc_one_le (𝒯 : Finset ℝ) (M : ℕ) :
    diffSum 𝒯 (Icc 1 M) (fun _ => 1) ≤ (Nat.log 2 M + 1) *
      ∑ i ∈ range (Nat.log 2 M + 1), diffSum 𝒯 (Icc (2 ^ i) (2 * 2 ^ i)) (fun _ => 1) := by
  have hpos : ∀ n ∈ (range (Nat.log 2 M + 1)).biUnion fun i => Ico (2 ^ i) (2 ^ (i + 1)),
      0 < n := by
    intro n hn
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hn
    exact lt_of_lt_of_le (Nat.two_pow_pos i) (Finset.mem_Ico.mp hi).1
  refine (diffSum_one_mono (Icc_one_subset_dyadic M) hpos).trans ?_
  refine (diffSum_biUnion_le 𝒯 _ _ (pairwiseDisjoint_dyadic (Nat.log 2 M + 1)) _).trans ?_
  rw [card_range]
  push_cast
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_)
    (by positivity : (0 : ℝ) ≤ (Nat.log 2 M : ℝ) + 1)
  refine diffSum_one_mono (fun n hn => ?_) (fun n hn => ?_)
  · rw [Finset.mem_Ico] at hn
    rw [Finset.mem_Icc]
    rw [pow_succ] at hn
    omega
  · exact lt_of_lt_of_le (Nat.two_pow_pos i) (Finset.mem_Icc.mp hn).1

/-! ### The mean value bound for blocks -/

/-- **Mean value bound for blocks.** There is an absolute constant $C \ge 0$ such that for
natural $L \ge 1$, real $T \ge 1$ and every $1$-separated finite set $\mathcal T$ contained in an
interval of length $T$,
$\sum_{t_1, t_2 \in \mathcal T} |\sum_{L \le n \le 2L} n^{i(t_1 - t_2)}|^2
\le C |\mathcal T| (T + L)(L + 1)$. -/
public theorem exists_diffSum_Icc_le_meanValue :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (T T₀ : ℝ) (𝒯 : Finset ℝ), 1 ≤ L → 1 ≤ T →
      (∀ t ∈ 𝒯, t ∈ Set.Icc T₀ (T₀ + T)) → Separated 𝒯 1 →
      diffSum 𝒯 (Icc L (2 * L)) (fun _ => 1) ≤ C * 𝒯.card * (T + L) * (L + 1) := by
  obtain ⟨C, hC⟩ := meanValueBound
  refine ⟨max C 0, le_max_right _ _, fun L T T₀ 𝒯 hL hT h𝒯 hsep => ?_⟩
  unfold diffSum
  rw [sum_comm]
  have hcard : ((Icc L (2 * L)).card : ℝ) = L + 1 := by
    rw [Nat.card_Icc]
    have : 2 * L + 1 - L = L + 1 := by omega
    rw [this]
    push_cast
    ring
  have key : ∀ t₂ ∈ 𝒯, ∑ t₁ ∈ 𝒯, ‖∑ n ∈ Icc L (2 * L), 1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2 ≤
      max C 0 * (T + L) * (L + 1) := by
    intro t₂ _
    set b : ℕ → ℂ := fun n => (n : ℂ) ^ (-(I * t₂))
    have hb : ∀ n ∈ Icc L (2 * L), ∀ t₁ : ℝ,
        1 * (n : ℂ) ^ (I * (t₁ - t₂)) = b n * (n : ℂ) ^ (I * t₁) := by
      intro n hn t₁
      have hn0 : (n : ℂ) ≠ 0 := by
        have := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (show n ≠ 0 by omega)
      rw [one_mul, show I * ((t₁ : ℂ) - t₂) = -(I * t₂) + I * t₁ by ring, cpow_add _ _ hn0]
    have hbn : ∀ n ∈ Icc L (2 * L), ‖b n‖ ^ 2 = 1 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := by
        have := (Finset.mem_Icc.mp hn).1
        exact_mod_cast (show 0 < n by omega)
      simp only [b]
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hn0]
      simp
    have h1 := hC L b T₀ T 𝒯 hL hT h𝒯 hsep
    rw [sum_congr rfl fun n hn => hbn n hn, sum_const, nsmul_eq_mul, mul_one, hcard] at h1
    calc ∑ t₁ ∈ 𝒯, ‖∑ n ∈ Icc L (2 * L), 1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
        = ∑ t₁ ∈ 𝒯, ‖∑ n ∈ Icc L (2 * L), b n * (n : ℂ) ^ (I * t₁)‖ ^ 2 :=
          sum_congr rfl fun t₁ _ => by rw [sum_congr rfl fun n hn => hb n hn t₁]
      _ ≤ C * (T + L) * (L + 1) := h1
      _ ≤ max C 0 * (T + L) * (L + 1) := by
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by linarith)) (by linarith)
  calc ∑ t₂ ∈ 𝒯, ∑ t₁ ∈ 𝒯, ‖∑ n ∈ Icc L (2 * L), 1 * (n : ℂ) ^ (I * (t₁ - t₂))‖ ^ 2
      ≤ ∑ t₂ ∈ 𝒯, max C 0 * (T + L) * (L + 1) := sum_le_sum key
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end MathlibExt.NumberTheory.DirichletPolynomial.LargeValues
