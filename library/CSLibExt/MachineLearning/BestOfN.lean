/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# The best-of-n policy

Given a reference distribution $\pi$ on a finite set $Y$ of responses, a reward $r$ on $Y$ and
$n \ge 1$, the best-of-$n$ policy draws $n$ independent responses from $\pi$ and returns the one of
largest reward. Responses are ranked by reward, ties broken by a fixed total order on $Y$: among
draws of largest reward, the policy returns the largest in that order.

## Main results

* The best-of-$n$ choice is one of the draws, has the largest reward among them, and is the largest
  in the order of $Y$ among draws of that reward.
* The best-of-$n$ policy puts probability $F(y)^n - F^-(y)^n$ on $y$, where $F(y)$ is the
  $\pi$-probability of the responses ranked at most $y$ and $F^-(y)$ of those ranked below $y$.
* Its Kullback–Leibler divergence from $\pi$ is at most $\log n - (n - 1)/n$.

## References

* [N. Stiennon, L. Ouyang, J. Wu, D. M. Ziegler, R. Lowe, C. Voss, A. Radford, D. Amodei and
  P. Christiano, *Learning to Summarize from Human Feedback*][stiennon2020learning] (not read;
  unverified), as background for best-of-$n$ sampling.
-/

@[expose] public section

namespace Cslib.MachineLearning.BestOfN

open Finset Real MeasureTheory InformationTheory
open scoped ENNReal

variable {Y : Type*} [LinearOrder Y]

/-! ### The ranking and the best draw -/

-- The rank of a response: its reward, ties broken by the order of `Y` (lexicographic order).
@[nolint docBlame]
def rank (r : Y → ℝ) (y : Y) : ℝ ×ₗ Y :=
  toLex (r y, y)

omit [LinearOrder Y] in
theorem rank_injective (r : Y → ℝ) : Function.Injective (rank r) := fun a b h => by
  simpa [rank] using congrArg (fun p => (ofLex p).2) h

-- The response that best-of-`n` returns from the draws `ω`: the draw of largest rank.
@[nolint docBlame]
noncomputable def best (r : Y → ℝ) {n : ℕ} [NeZero n] (ω : Fin n → Y) : Y :=
  (ofLex (univ.sup' univ_nonempty fun i => rank r (ω i))).2

theorem exists_eq_best (r : Y → ℝ) {n : ℕ} [NeZero n] (ω : Fin n → Y) :
    ∃ i, ω i = best r ω ∧ rank r (ω i) = univ.sup' univ_nonempty fun i => rank r (ω i) := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty fun i => rank r (ω i)
  refine ⟨i, ?_, hi.symm⟩
  unfold best
  rw [hi]
  rfl

theorem rank_le_rank_best (r : Y → ℝ) {n : ℕ} [NeZero n] (ω : Fin n → Y) (i : Fin n) :
    rank r (ω i) ≤ rank r (best r ω) := by
  obtain ⟨j, hj, hjs⟩ := exists_eq_best r ω
  rw [← hj, hjs]
  exact le_sup' (fun i => rank r (ω i)) (mem_univ i)

theorem best_eq_iff (r : Y → ℝ) {n : ℕ} [NeZero n] (ω : Fin n → Y) (y : Y) :
    best r ω = y ↔ (∀ i, rank r (ω i) ≤ rank r y) ∧ ∃ i, ω i = y := by
  constructor
  · rintro rfl
    obtain ⟨j, hj, -⟩ := exists_eq_best r ω
    exact ⟨rank_le_rank_best r ω, j, hj⟩
  · rintro ⟨hle, i, rfl⟩
    obtain ⟨j, hj, -⟩ := exists_eq_best r ω
    refine rank_injective r (le_antisymm ?_ (rank_le_rank_best r ω i))
    rw [← hj]
    exact hle j

/-- **The best-of-n choice.** Let $Y$ be a set with a total order $\le$, $r$ a real reward on
$Y$, $n \ge 1$ and $y_1, \dots, y_n \in Y$. Rank responses by reward, ties broken by $\le$: $y$
is ranked below $y'$ when $r(y) < r(y')$, or $r(y) = r(y')$ and $y < y'$. Let $y^*$ be the draw of
highest rank. Then $y^*$ is one of $y_1, \dots, y_n$, $r(y_i) \le r(y^*)$ for every $i$, and
$y_i \le y^*$ for every $i$ with $r(y_i) = r(y^*)$.

Source: derived here. -/
theorem best_spec (r : Y → ℝ) {n : ℕ} [NeZero n] (ω : Fin n → Y) :
    (∃ i, ω i = best r ω) ∧ (∀ i, r (ω i) ≤ r (best r ω)) ∧
      ∀ i, r (ω i) = r (best r ω) → ω i ≤ best r ω := by
  have key : ∀ i, r (ω i) < r (best r ω) ∨ r (ω i) = r (best r ω) ∧ ω i ≤ best r ω :=
    fun i => Prod.Lex.toLex_le_toLex.1 (rank_le_rank_best r ω i)
  refine ⟨(exists_eq_best r ω).imp fun i h => h.1, fun i => ?_, fun i hi => ?_⟩
  · rcases key i with h | h
    · exact h.le
    · exact h.1.le
  · rcases key i with h | h
    · exact absurd hi h.ne
    · exact h.2

/-! ### The law of the best draw -/

variable [Fintype Y]

-- The `π`-probability `F(y)` of the responses ranked at most `y`.
@[nolint docBlame]
noncomputable def cdf (μ : PMF Y) (r : Y → ℝ) (y : Y) : ℝ :=
  ∑ y' with rank r y' ≤ rank r y, (μ y').toReal

-- The `π`-probability `F⁻(y)` of the responses ranked below `y`.
@[nolint docBlame]
noncomputable def cdfBelow (μ : PMF Y) (r : Y → ℝ) (y : Y) : ℝ :=
  ∑ y' with rank r y' < rank r y, (μ y').toReal

theorem cdf_eq_cdfBelow_add (μ : PMF Y) (r : Y → ℝ) (y : Y) :
    cdf μ r y = cdfBelow μ r y + (μ y).toReal := by
  have h : (univ.filter fun y' => rank r y' ≤ rank r y) =
      insert y (univ.filter fun y' => rank r y' < rank r y) := by
    ext y'
    simp only [mem_filter, mem_univ, true_and, mem_insert, le_iff_lt_or_eq,
      (rank_injective r).eq_iff]
    exact or_comm
  rw [cdf, cdfBelow, h, sum_insert (by simp), add_comm]

theorem cdfBelow_nonneg (μ : PMF Y) (r : Y → ℝ) (y : Y) : 0 ≤ cdfBelow μ r y :=
  sum_nonneg fun _ _ => ENNReal.toReal_nonneg

-- Under `n` independent draws from weights `p`, all draws lie in `S` with weight `(∑ S p) ^ n`.
private theorem sum_prod_forall_mem (p : Y → ℝ) (n : ℕ) (S : Finset Y) :
    ∑ ω : Fin n → Y with ∀ i, ω i ∈ S, ∏ i, p (ω i) = (∑ y ∈ S, p y) ^ n := by
  have h : (univ.filter fun ω : Fin n → Y => ∀ i, ω i ∈ S) = Fintype.piFinset fun _ => S := by
    ext ω
    simp [Fintype.mem_piFinset]
  rw [h, sum_prod_piFinset S (fun _ => p), prod_const, card_univ, Fintype.card_fin]

private theorem sum_prod_best_eq (r : Y → ℝ) (p : Y → ℝ) {n : ℕ} [NeZero n] (y : Y) :
    ∑ ω : Fin n → Y with best r ω = y, ∏ i, p (ω i) =
      (∑ y' with rank r y' ≤ rank r y, p y') ^ n - (∑ y' with rank r y' < rank r y, p y') ^ n := by
  rw [← sum_prod_forall_mem p n (univ.filter fun y' => rank r y' ≤ rank r y),
    ← sum_prod_forall_mem p n (univ.filter fun y' => rank r y' < rank r y), sum_filter,
    sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  simp only [mem_filter, mem_univ, true_and]
  have hiff : best r ω = y ↔
      (∀ i, rank r (ω i) ≤ rank r y) ∧ ¬ ∀ i, rank r (ω i) < rank r y := by
    rw [best_eq_iff]
    refine and_congr_right fun hle => ⟨?_, fun h => ?_⟩
    · rintro ⟨i, rfl⟩ h
      exact lt_irrefl _ (h i)
    · obtain ⟨i, hi⟩ := not_forall.1 h
      exact ⟨i, rank_injective r (le_antisymm (hle i) (not_lt.1 hi))⟩
  by_cases hA : ∀ i, rank r (ω i) ≤ rank r y
  · by_cases hB : ∀ i, rank r (ω i) < rank r y
    · have hC : ¬ best r ω = y := fun h => (hiff.1 h).2 hB
      rw [ite_eq_right hC, ite_eq_left hA, ite_eq_left hB, sub_self]
    · have hC : best r ω = y := hiff.2 ⟨hA, hB⟩
      rw [ite_eq_left hC, ite_eq_left hA, ite_eq_right hB, sub_zero]
  · have hB : ¬ ∀ i, rank r (ω i) < rank r y := fun h => hA fun i => (h i).le
    have hC : ¬ best r ω = y := fun h => hA (hiff.1 h).1
    rw [ite_eq_right hC, ite_eq_right hA, ite_eq_right hB, sub_zero]

/-- **Best-of-n policy.** Let $Y$ be a finite set with a total order $\le$, $\pi$ a probability
mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Rank responses by reward, ties broken
by $\le$: $y$ is ranked below $y'$ when $r(y) < r(y')$, or $r(y) = r(y')$ and $y < y'$. The
best-of-$n$ policy is the law of the highest-ranked of $n$ independent draws from $\pi$: it puts on
$y$ the probability

$$\sum_{(y_1, \dots, y_n)} \pi(y_1) \cdots \pi(y_n),$$

the sum over the tuples in $Y^n$ whose highest-ranked entry is $y$.

Source: derived here, with the tie rule chosen here. Background for best-of-$n$ sampling:
[N. Stiennon, L. Ouyang, J. Wu, D. M. Ziegler, R. Lowe, C. Voss, A. Radford, D. Amodei and
P. Christiano, *Learning to Summarize from Human Feedback*][stiennon2020learning] (not read;
unverified). -/
noncomputable def bestOfN (μ : PMF Y) (r : Y → ℝ) (n : ℕ) [NeZero n] : PMF Y :=
  PMF.ofFintype (fun y => ∑ ω : Fin n → Y with best r ω = y, ∏ i, μ (ω i)) (by
    rw [sum_fiberwise univ (best r) fun ω : Fin n → Y => ∏ i, μ (ω i),
      ← Fintype.prod_sum fun (_ : Fin n) (y : Y) => μ y]
    have h1 : ∑ y, μ y = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [h1, prod_const_one])

/-- **Law of the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$, $\pi$ a
probability mass function on $Y$, $r$ a real reward on $Y$ and $n \ge 1$. Rank responses by reward,
ties broken by $\le$: $y$ is ranked below $y'$ when $r(y) < r(y')$, or $r(y) = r(y')$ and $y < y'$.
For $y \in Y$ let $F(y)$ be the $\pi$-probability of the responses ranked at most $y$ (that is,
below $y$ or equal to $y$) and $F^-(y)$ the $\pi$-probability of those ranked below $y$. The
best-of-$n$ policy, the law of the highest-ranked of $n$ independent draws from $\pi$, puts on $y$
the probability

$$F(y)^n - F^-(y)^n.$$

Source: derived here. -/
theorem toReal_bestOfN (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] (y : Y) :
    (bestOfN μ r n y).toReal = cdf μ r y ^ n - cdfBelow μ r y ^ n := by
  rw [bestOfN, PMF.ofFintype_apply,
    ENNReal.toReal_sum fun ω _ => ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top μ (ω i)]
  simp_rw [ENNReal.toReal_prod]
  exact sum_prod_best_eq r (fun y => (μ y).toReal) y

theorem bestOfN_eq_zero (μ : PMF Y) (r : Y → ℝ) {n : ℕ} [NeZero n] {y : Y} (hy : μ y = 0) :
    bestOfN μ r n y = 0 := by
  have h : (bestOfN μ r n y).toReal = 0 := by
    rw [toReal_bestOfN, cdf_eq_cdfBelow_add, hy, ENNReal.toReal_zero, add_zero, sub_self]
  exact ((ENNReal.toReal_eq_zero_iff _).1 h).resolve_right (PMF.apply_ne_top _ _)

/-! ### The divergence bound -/

-- An antiderivative of `u ↦ n u^(n-1) log (n u^(n-1))` on `(0, ∞)`, continuous at `0`.
private noncomputable def potential (n : ℕ) (u : ℝ) : ℝ :=
  u ^ n * (log n - (n - 1) / n) + (n - 1) * (u ^ n * log u)

private theorem continuous_pow_succ_mul_log (k : ℕ) :
    Continuous fun u : ℝ => u ^ (k + 1) * log u := by
  have h : (fun u : ℝ => u ^ (k + 1) * log u) = fun u => u ^ k * (u * log u) := by
    funext u
    ring
  rw [h]
  exact (continuous_pow k).mul continuous_mul_log

-- The tangent-line inequality for `x log x` at `m`.
private theorem tangent_le {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    0 ≤ x * log x - (log m + 1) * x + m := by
  have h := one_sub_inv_le_log_of_pos (div_pos hx hm)
  rw [log_div hx.ne' hm.ne', inv_div] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have h3 : x * (1 - m / x) = x - m := by field_simp
  rw [h3] at h2
  nlinarith

-- One atom of the divergence bound: Jensen's inequality for `x log x` on `[a, b]` against the
-- density `n u^(n-1)`, in the form of a monotone difference.
private theorem atom_le (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b ^ (k + 1) - a ^ (k + 1)) * log ((b ^ (k + 1) - a ^ (k + 1)) / (b - a)) ≤
      potential (k + 1) b - potential (k + 1) a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpow : a ^ (k + 1) < b ^ (k + 1) := pow_lt_pow_left₀ hlt ha (Nat.succ_ne_zero k)
  have hba : 0 < b - a := sub_pos.2 hlt
  set m := (b ^ (k + 1) - a ^ (k + 1)) / (b - a) with hm_def
  have hm : 0 < m := div_pos (sub_pos.2 hpow) hba
  have hmba : m * (b - a) = b ^ (k + 1) - a ^ (k + 1) := div_mul_cancel₀ _ hba.ne'
  set K : ℝ → ℝ := fun u => potential (k + 1) u - (log m + 1) * u ^ (k + 1) + m * u with hK
  have hcont : Continuous K := by
    simp only [hK, potential]
    have := continuous_pow_succ_mul_log k
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt K
      ((k + 1) * x ^ k * (log ((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) +
        (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1) * x ^ k * log x + x ^ (k + 1) * x⁻¹) -
        (log m + 1) * ((k + 1) * x ^ k) + m) x := by
    intro x hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hp : HasDerivAt (fun u : ℝ => u ^ (k + 1)) ((k + 1) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hl := hp.mul (hasDerivAt_log hx0.ne')
    have := (((hp.mul_const (log ((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) /
      ((k + 1 : ℕ) : ℝ))).add (hl.const_mul (((k + 1 : ℕ) : ℝ) - 1))).sub
      (hp.const_mul (log m + 1))).add ((hasDerivAt_id x).const_mul m)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [hK, potential, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id]
  have hnonneg : ∀ x ∈ Set.Ioo a b,
      0 ≤ (k + 1) * x ^ k * (log ((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) +
        (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1) * x ^ k * log x + x ^ (k + 1) * x⁻¹) -
        (log m + 1) * ((k + 1) * x ^ k) + m := by
    intro x hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hk : (0 : ℝ) < k + 1 := by positivity
    set t := (k + 1 : ℝ) * x ^ k with ht
    have htpos : 0 < t := by positivity
    have hlogt : log t = log (k + 1) + k * log x := by
      rw [ht, log_mul hk.ne' (pow_pos hx0 k).ne', log_pow]
    have hxk : x ^ (k + 1) * x⁻¹ = x ^ k := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    have hdiv : t * ((k : ℝ) / (k + 1)) = k * x ^ k := by
      rw [ht]
      field_simp
    have e : (k + 1) * x ^ k *
          (log ((k + 1 : ℕ) : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ)) +
        (((k + 1 : ℕ) : ℝ) - 1) * ((k + 1) * x ^ k * log x + x ^ (k + 1) * x⁻¹) -
        (log m + 1) * ((k + 1) * x ^ k) + m = t * log t - (log m + 1) * t + m := by
      push_cast
      rw [hxk, hlogt, ← ht, add_sub_cancel_right, mul_sub, hdiv]
      ring
    rw [e]
    exact tangent_le htpos hm
  have hmono : MonotoneOn K (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont.continuousOn
      (fun x hx => (hderiv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
      (fun x hx => hnonneg x (by rwa [interior_Icc] at hx))
  have hKab := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [hK] at hKab
  nlinarith [hKab, hmba]

-- Summing a difference over the atoms of `π`, ordered by rank, telescopes.
omit [Fintype Y] in
private theorem sum_sub_telescope (r : Y → ℝ) (p : Y → ℝ) (H : ℝ → ℝ) (s : Finset Y) :
    ∑ y ∈ s, (H (∑ y' ∈ s with rank r y' ≤ rank r y, p y') -
        H (∑ y' ∈ s with rank r y' < rank r y, p y')) = H (∑ y ∈ s, p y) - H 0 := by
  induction s using Finset.induction_on_max_value (rank r) with
  | empty => simp
  | insert a s has hmax ih =>
    have hlt : ∀ x ∈ s, rank r x < rank r a := fun x hx =>
      lt_of_le_of_ne (hmax x hx) fun h => has (rank_injective r h ▸ hx)
    have e1 : ∀ y ∈ s, ∑ y' ∈ insert a s with rank r y' ≤ rank r y, p y' =
        ∑ y' ∈ s with rank r y' ≤ rank r y, p y' := fun y hy => by
      rw [filter_insert, ite_eq_right (not_le.2 (hlt y hy))]
    have e2 : ∀ y ∈ s, ∑ y' ∈ insert a s with rank r y' < rank r y, p y' =
        ∑ y' ∈ s with rank r y' < rank r y, p y' := fun y hy => by
      rw [filter_insert, ite_eq_right (not_lt.2 (hlt y hy).le)]
    have e3 : ∑ y' ∈ insert a s with rank r y' ≤ rank r a, p y' = p a + ∑ y ∈ s, p y := by
      rw [filter_insert, ite_eq_left le_rfl, sum_insert (by simp [has]),
        filter_true_of_mem fun x hx => hmax x hx]
    have e4 : ∑ y' ∈ insert a s with rank r y' < rank r a, p y' = ∑ y ∈ s, p y := by
      rw [filter_insert, ite_eq_right (lt_irrefl _), filter_true_of_mem fun x hx => hlt x hx]
    have hs : ∑ y ∈ s, (H (∑ y' ∈ insert a s with rank r y' ≤ rank r y, p y') -
        H (∑ y' ∈ insert a s with rank r y' < rank r y, p y')) =
        ∑ y ∈ s, (H (∑ y' ∈ s with rank r y' ≤ rank r y, p y') -
          H (∑ y' ∈ s with rank r y' < rank r y, p y')) :=
      sum_congr rfl fun y hy => by rw [e1 y hy, e2 y hy]
    rw [sum_insert has, hs, ih, e3, e4, sum_insert has]
    ring

private theorem sum_mul_log_le (μ : PMF Y) (r : Y → ℝ) (k : ℕ) :
    ∑ y, (bestOfN μ r (k + 1) y).toReal * log ((bestOfN μ r (k + 1) y).toReal / (μ y).toReal) ≤
      potential (k + 1) 1 - potential (k + 1) 0 := by
  have hsum : ∑ y, (μ y).toReal = 1 := by
    have h1 : ∑ y, μ y = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
    rw [← ENNReal.toReal_sum fun y _ => PMF.apply_ne_top μ y, h1, ENNReal.toReal_one]
  calc ∑ y, (bestOfN μ r (k + 1) y).toReal *
          log ((bestOfN μ r (k + 1) y).toReal / (μ y).toReal)
      = ∑ y, (cdf μ r y ^ (k + 1) - cdfBelow μ r y ^ (k + 1)) *
          log ((cdf μ r y ^ (k + 1) - cdfBelow μ r y ^ (k + 1)) /
            (cdf μ r y - cdfBelow μ r y)) := by
        refine sum_congr rfl fun y _ => ?_
        rw [toReal_bestOfN, cdf_eq_cdfBelow_add μ r y, add_sub_cancel_left]
    _ ≤ ∑ y, (potential (k + 1) (cdf μ r y) - potential (k + 1) (cdfBelow μ r y)) :=
        sum_le_sum fun y _ => atom_le k (cdfBelow_nonneg μ r y)
          (by rw [cdf_eq_cdfBelow_add]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg)
    _ = potential (k + 1) 1 - potential (k + 1) 0 := by
        rw [← hsum]
        exact sum_sub_telescope r (fun y => (μ y).toReal) (potential (k + 1)) univ

/-- **KL bound for the best-of-n policy.** Let $Y$ be a finite set with a total order $\le$ and a
σ-algebra in which every singleton is measurable, $\pi$ a probability mass function on $Y$, $r$ a
real reward on $Y$ and $n \ge 1$. Rank responses by reward, ties broken by $\le$: $y$ is ranked
below $y'$ when $r(y) < r(y')$, or $r(y) = r(y')$ and $y < y'$. Let $\pi_n$ be the best-of-$n$
policy, the law of the highest-ranked of $n$ independent draws from $\pi$. Then the
Kullback–Leibler divergence of $\pi_n$ from $\pi$ satisfies

$$\mathrm{KL}(\pi_n \,\|\, \pi) \le \log n - \frac{n - 1}{n},$$

where $\log$ is the natural logarithm; in particular it is finite.

Source: derived here. Background for best-of-$n$ sampling: [N. Stiennon, L. Ouyang, J. Wu,
D. M. Ziegler, R. Lowe, C. Voss, A. Radford, D. Amodei and P. Christiano, *Learning to Summarize
from Human Feedback*][stiennon2020learning] (not read; unverified). -/
theorem klDiv_bestOfN_le [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : PMF Y)
    (r : Y → ℝ) {n : ℕ} [NeZero n] :
    klDiv (bestOfN μ r n).toMeasure μ.toMeasure ≤ ENNReal.ofReal (log n - (n - 1) / n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have hpq : ∀ y, μ y = 0 → bestOfN μ r (k + 1) y = 0 := fun y hy => bestOfN_eq_zero μ r hy
  have hne : klDiv (bestOfN μ r (k + 1)).toMeasure μ.toMeasure ≠ ∞ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hpq) Integrable.of_finite
  rw [← ENNReal.ofReal_toReal hne]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [toReal_klDiv_toMeasure hpq]
  refine (sum_mul_log_le μ r k).trans (le_of_eq ?_)
  simp [potential]

end Cslib.MachineLearning.BestOfN
