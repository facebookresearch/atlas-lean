/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# Mean counts of kept partial solutions in checked tree search

A solution has $H$ steps with $b$ choices at each step, and at each step one choice is right: the
choices of a fixed solution $g$. A checker looks at nonempty partial solutions. It accepts a right
one, a prefix of $g$, with probability $s$ and a wrong one with probability $q$, independently. The
search keeps a partial solution when all its nonempty prefixes are accepted, and extends each kept
partial solution of length less than $H$ in all $b$ ways. Let $N_d$ be the number of kept partial
solutions with $d$ steps ($N_0 = 1$) and $N = \sum_{d \le H} N_d$.

The verdicts are measurable random variables indexed by the nonempty partial solutions with at
most $H$ steps, mutually independent under a probability measure, accepted with probability $s$
for a right partial solution and $q$ for a wrong one. Under these conditions:

* `mean_keptCount`: for $d \le H$,
  $\mathbb{E} N_d = s^d + \sum_{k < d} s^k (b - 1) q (bq)^{d - k - 1}$; when $s = 1$,
  $\mathbb{E} N_d = 1 + (b - 1) q \sum_{j < d} (bq)^j$.
* `mean_count_le_of_lt`: if $b \ge 1$, $q \ge 0$ and $bq < 1$, then
  $\mathbb{E} N_d \le 1 + (b - 1) q / (1 - bq)$ for every $d \le H$ and
  $\mathbb{E} N \le (H + 1)(1 + (b - 1) q / (1 - bq))$: linear in the number of steps.
* `mean_count_eq_of_eq`: if $s = 1$ and $bq = 1$, then $\mathbb{E} N_d = 1 + (b - 1) d / b$ and
  $\mathbb{E} N = (H + 1) + \frac{b - 1}{b} \cdot \frac{H (H + 1)}{2}$: quadratic in $H$ when
  $b \ge 2$.
* `le_mean_count`: if $H \ge 1$, then $(b - 1) q (bq)^{H - 1} \le \mathbb{E} N_H \le \mathbb{E} N$:
  exponential in $H$ when $b \ge 2$ and $bq > 1$.
* `right_solution_kept`: the solution $g$ is kept with probability $s^H \ge 1 - H (1 - s)$.

For $b \ge 2$, the threshold between the linear upper bound and the exponential lower bound is $q =
1/b$. For example, with $b = 10$, a checker that accepts wrong partial solutions with probability
$1/20$ keeps at most $19/10$ partial solutions with each number of steps in the mean, while with
probability $1/5$ and $s = 1$ it keeps $(9/5)\, 2^d - 4/5$ with $d$ steps in the mean. Checkers
whose errors are correlated are not treated.

## Implementation notes

A nonempty partial solution with at most $H$ steps is a pair of a number $j < H$ and a word of
$j + 1$ choices; the verdicts are any family of Boolean random variables indexed by these pairs. The
probability that a partial solution is kept is the product of the acceptance probabilities of its
prefixes, by independence. Splitting a partial solution into its first steps and its last choice
gives a recursion for the sum of these products over the partial solutions with $d$ steps, and the
closed form follows by induction.

## References

* J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem Solving*,
  Addison-Wesley, 1984 (not read; unverified), on the cost of search under probabilistic models of
  the errors of a heuristic.
-/

@[expose] public section

namespace Cslib.MachineLearning.VerifiableRewards.CheckedTreeSearch

open Finset MeasureTheory ProbabilityTheory

variable {H b : ℕ}

/-- **Nonempty partial solutions with at most H steps.** For $H, b \in \mathbb{N}$, a nonempty
partial solution with at most $H$ steps is a pair of a number $j < H$ and a word of $j + 1$ choices
among $b$; it has $j + 1$ steps. For $H = 0$ there is none.

Source: introduced here. -/
abbrev Prefix (H b : ℕ) : Type := Σ j : Fin H, (Fin (j.val + 1) → Fin b)

/-- **Nonempty prefix of a partial solution.** For $d \le H$, a word $p$ of $d$ choices among $b$
and $j < d$, it is the nonempty partial solution with at most $H$ steps made of the first $j + 1$
choices of $p$.

Source: introduced here. -/
def prefixOf {d : ℕ} (hd : d ≤ H) (p : Fin d → Fin b) (j : Fin d) : Prefix H b :=
  ⟨⟨j.val, lt_of_lt_of_le j.isLt hd⟩, fun q => p (Fin.castLE j.isLt q)⟩

/-- **Right partial solution.** For a word $g$ of $H$ choices among $b$, the solution, a nonempty
partial solution with $j + 1 \le H$ steps is right when its choices are the first $j + 1$ choices of
$g$.

Source: introduced here. -/
abbrev IsRight (g : Fin H → Fin b) (x : Prefix H b) : Prop :=
  ∀ q, x.2 q = g (Fin.castLE x.1.isLt q)

/-- **Number of kept partial solutions with d steps.** Let $H, b \in \mathbb{N}$, and let
$V_x(\omega)$ say whether the nonempty partial solution $x$ with at most $H$ steps, a word of at
most $H$ choices among $b$, is accepted at the outcome $\omega$. For $d \le H$, $N_d(\omega)$ counts
the words of $d$ choices among $b$ whose nonempty prefixes are all accepted at $\omega$; the empty
word has no such prefixes, so $N_0 = 1$.

Source: introduced here. -/
def keptCount {Ω : Type*} (V : Prefix H b → Ω → Bool) {d : ℕ} (hd : d ≤ H) (ω : Ω) : ℕ :=
  (univ.filter fun p : Fin d → Fin b => ∀ j, V (prefixOf hd p j) ω = true).card

/-- **Number of kept partial solutions with at most H steps.** Let $H, b \in \mathbb{N}$, and let
$V_x(\omega)$ say whether the nonempty partial solution $x$ with at most $H$ steps, a word of at
most $H$ choices among $b$, is accepted at the outcome $\omega$. Then $N(\omega) = \sum_{d = 0}^{H}
N_d(\omega)$, where $N_d(\omega)$ counts the words of $d$ choices among $b$ whose nonempty prefixes
are all accepted at $\omega$, with $N_0 = 1$.

Source: introduced here. -/
def totalCount {Ω : Type*} (V : Prefix H b → Ω → Bool) (ω : Ω) : ℕ :=
  ∑ d : Fin (H + 1), keptCount V (Nat.lt_succ_iff.1 d.isLt) ω

/-! ### Prefixes -/

-- Distinct numbers of steps give distinct prefixes.
private lemma prefixOf_injective {d : ℕ} (hd : d ≤ H) (p : Fin d → Fin b) :
    Function.Injective (prefixOf hd p) := by
  intro j j' h
  exact Fin.ext (congrArg (fun x : Prefix H b => x.1.val) h)

-- An appended choice does not change the earlier prefixes.
private lemma prefixOf_snoc {d : ℕ} (hd : d ≤ H) (hd' : d + 1 ≤ H) (p : Fin d → Fin b)
    (c : Fin b) (j : Fin d) :
    prefixOf hd' (Fin.snoc p c : Fin (d + 1) → Fin b) (Fin.castSucc j) = prefixOf hd p j :=
  Sigma.ext rfl (heq_of_eq (funext fun q =>
    Fin.snoc_castSucc (α := fun _ => Fin b) c p ⟨q.val, Nat.lt_of_lt_of_le q.isLt j.isLt⟩))

-- A prefix is right exactly when the partial solution agrees with `g` up to its last step.
private lemma isRight_prefixOf_iff {g : Fin H → Fin b} {d : ℕ} (hd : d ≤ H) (p : Fin d → Fin b)
    (j : Fin d) : IsRight g (prefixOf hd p j) ↔ ∀ k : Fin d, k ≤ j → p k = g (Fin.castLE hd k) := by
  constructor
  · intro h k hk
    exact h ⟨k.val, Nat.lt_succ_of_le (show k.val ≤ j.val from hk)⟩
  · intro h q
    exact h ⟨q.val, Nat.lt_of_lt_of_le q.isLt j.isLt⟩ (Nat.le_of_lt_succ q.isLt)

-- The longest prefix of an extended partial solution is right exactly when the partial solution
-- is the start of `g` and the appended choice is that of `g`.
private lemma isRight_prefixOf_last {g : Fin H → Fin b} {d : ℕ} (hd : d ≤ H) (hd' : d + 1 ≤ H)
    (p : Fin d → Fin b) (c : Fin b) :
    IsRight g (prefixOf hd' (Fin.snoc p c : Fin (d + 1) → Fin b) (Fin.last d)) ↔
      p = (fun q => g (Fin.castLE hd q)) ∧ c = g ⟨d, hd'⟩ := by
  rw [isRight_prefixOf_iff, funext_iff]
  constructor
  · intro h
    refine ⟨fun k => ?_, ?_⟩
    · have := h (Fin.castSucc k) (Fin.le_last _)
      rwa [Fin.snoc_castSucc] at this
    · have := h (Fin.last d) le_rfl
      rwa [Fin.snoc_last] at this
  · rintro ⟨hp, hc⟩ k _
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [Fin.snoc_last, hc]
      rfl
    · rw [Fin.snoc_castSucc, hp k]
      rfl

-- Every prefix of the start of `g` is right.
private lemma isRight_prefixOf_start {g : Fin H → Fin b} {d : ℕ} (hd : d ≤ H) (j : Fin d) :
    IsRight g (prefixOf hd (fun q => g (Fin.castLE hd q)) j) :=
  (isRight_prefixOf_iff hd _ j).2 fun _ _ => rfl

/-! ### The probability that a partial solution is kept -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Prefix H b → Ω → Bool}

-- The event that the partial solution `p` is kept is measurable.
private lemma measurableSet_kept (hV : ∀ x, Measurable (V x)) {d : ℕ} (hd : d ≤ H)
    (p : Fin d → Fin b) : MeasurableSet {ω | ∀ j, V (prefixOf hd p j) ω = true} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => hV _ (measurableSet_singleton true)

-- The probability that `p` is kept is the product of the acceptance probabilities of its
-- prefixes.
private lemma measureReal_kept (hind : iIndepFun V μ) {d : ℕ} (hd : d ≤ H) (p : Fin d → Fin b) :
    μ.real {ω | ∀ j, V (prefixOf hd p j) ω = true} =
      ∏ j, μ.real {ω | V (prefixOf hd p j) ω = true} := by
  have hset : {ω | ∀ j, V (prefixOf hd p j) ω = true} =
      ⋂ x ∈ univ.image (prefixOf hd p), {ω | V x ω = true} := by
    ext ω
    simp
  have h := hind.meas_biInter (S := univ.image (prefixOf hd p))
    (s := fun x => {ω | V x ω = true}) fun x _ => ⟨{true}, measurableSet_singleton _, rfl⟩
  rw [hset, measureReal_def, h, ENNReal.toReal_prod,
    prod_image fun j _ j' _ hjj' => prefixOf_injective hd p hjj']
  rfl

omit [MeasurableSpace Ω] in
-- The number of kept partial solutions is the sum of the indicators of the events that they are
-- kept.
private lemma keptCount_eq_sum {d : ℕ} (hd : d ≤ H) (ω : Ω) :
    (keptCount V hd ω : ℝ) =
      ∑ p : Fin d → Fin b, {ω | ∀ j, V (prefixOf hd p j) ω = true}.indicator 1 ω := by
  rw [keptCount, card_filter]
  push_cast
  refine sum_congr rfl fun p _ => ?_
  by_cases h : ∀ j, V (prefixOf hd p j) ω = true
  · simp [h]
  · simp [h]

-- The number of kept partial solutions is integrable, and its mean is the sum of the
-- probabilities that they are kept.
private lemma integral_keptCount [IsFiniteMeasure μ] (hV : ∀ x, Measurable (V x)) {d : ℕ}
    (hd : d ≤ H) :
    Integrable (fun ω => (keptCount V hd ω : ℝ)) μ ∧
      ∫ ω, (keptCount V hd ω : ℝ) ∂μ =
        ∑ p : Fin d → Fin b, μ.real {ω | ∀ j, V (prefixOf hd p j) ω = true} := by
  simp only [keptCount_eq_sum hd]
  refine ⟨integrable_finsetSum _ fun p _ => (integrable_const 1).indicator
    (measurableSet_kept hV hd p), ?_⟩
  rw [integral_finsetSum univ
    (f := fun p ω => {ω | ∀ j, V (prefixOf hd p j) ω = true}.indicator 1 ω)
    fun p _ => (integrable_const 1).indicator (measurableSet_kept hV hd p)]
  exact sum_congr rfl fun p _ => integral_indicator_one (measurableSet_kept hV hd p)

end Probability

/-! ### The exact mean -/

-- The sum, over the partial solutions with `d` steps, of the product over their prefixes of `s`
-- for a right prefix and `q` for a wrong one.
private lemma sum_prod_eq (g : Fin H → Fin b) (s q : ℝ) : ∀ (d : ℕ) (hd : d ≤ H),
    ∑ p : Fin d → Fin b, ∏ j, (if IsRight g (prefixOf hd p j) then s else q) =
      s ^ d + ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1))
  | 0, _ => by simp
  | d + 1, hd' => by
    have hd : d ≤ H := by omega
    have ih := sum_prod_eq g s q d hd
    set T : (Fin d → Fin b) → ℝ := fun p => ∏ j, (if IsRight g (prefixOf hd p j) then s else q)
      with hTdef
    set gd : Fin d → Fin b := fun k => g (Fin.castLE hd k) with hgd
    rw [← (Fin.snocEquiv fun _ => Fin b).sum_comp, Fintype.sum_prod_type, sum_comm]
    -- The product for an extended partial solution.
    have step : ∀ (p : Fin d → Fin b) (c : Fin b),
        ∏ j, (if IsRight g (prefixOf hd' (Fin.snocEquiv (fun _ => Fin b) (c, p)) j) then s
          else q) = T p * (if p = gd ∧ c = g ⟨d, hd'⟩ then s else q) := by
      intro p c
      simp only [Fin.snocEquiv_apply]
      rw [Fin.prod_univ_castSucc]
      congr 1
      · exact prod_congr rfl fun j _ =>
          congrArg (fun x => if IsRight g x then s else q) (prefixOf_snoc hd hd' p c j)
      · exact if_congr (isRight_prefixOf_last hd hd' p c) rfl rfl
    simp only [step]
    -- The sum over the appended choice.
    have hc : ∀ p : Fin d → Fin b,
        ∑ c : Fin b, T p * (if p = gd ∧ c = g ⟨d, hd'⟩ then s else q) =
          T p * (if p = gd then s + ((b : ℝ) - 1) * q else b * q) := by
      intro p
      rw [← mul_sum]
      congr 1
      by_cases hp : p = gd
      · have e : ∀ c : Fin b, (if p = gd ∧ c = g ⟨d, hd'⟩ then s else q) =
            q + (if g ⟨d, hd'⟩ = c then s - q else 0) := fun c => by
          by_cases hc : c = g ⟨d, hd'⟩
          · simp [hp, hc]
          · simp [hp, hc, Ne.symm hc]
        rw [sum_congr rfl fun c _ => e c, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          sum_ite_eq]
        simp only [hp, mem_univ, ↓reduceIte, nsmul_eq_mul]
        ring
      · simp [hp]
    simp only [hc]
    -- The sum over the partial solution.
    have hT : T gd = s ^ d := by
      have e : ∀ j : Fin d, (if IsRight g (prefixOf hd gd j) then s else q) = s := fun j =>
        ite_eq_left (isRight_prefixOf_start hd j)
      simp only [hTdef, e, prod_const, card_univ, Fintype.card_fin]
    have hsplit : ∑ p : Fin d → Fin b, T p * (if p = gd then s + ((b : ℝ) - 1) * q else b * q) =
        (s + ((b : ℝ) - 1) * q) * T gd + b * q * (∑ p, T p - T gd) := by
      have e : ∀ p, T p * (if p = gd then s + ((b : ℝ) - 1) * q else b * q) =
          b * q * T p + (if gd = p then (s + ((b : ℝ) - 1) * q - b * q) * T p else 0) := fun p => by
        by_cases hp : p = gd
        · simp only [hp, ↓reduceIte]
          ring
        · simp only [hp, Ne.symm hp, ↓reduceIte]
          ring
      rw [sum_congr rfl fun p _ => e p, sum_add_distrib, ← mul_sum, sum_ite_eq]
      simp only [mem_univ, ↓reduceIte]
      ring
    rw [hsplit, ih, hT]
    have hsum : ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d + 1 - k - 1)) =
        b * q * ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun k hk => ?_
      have hk' : d + 1 - k - 1 = (d - k - 1) + 1 := by
        have := mem_range.1 hk
        omega
      rw [hk', pow_succ]
      ring
    rw [sum_range_succ, hsum, show d + 1 - d - 1 = 0 by omega, pow_zero]
    ring

/-! ### Statements -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Prefix H b → Ω → Bool}

/-- **The mean number of kept partial solutions with $d$ steps.** Let $H, b \in \mathbb{N}$ and let
$g$ be a word of $H$ choices among $b$ (the solution). A nonempty partial solution with at most $H$
steps is a word of $j + 1 \le H$ choices; it is right when it is a prefix of $g$. Let $P$ be a
probability measure on a measurable space $\Omega$ and, for every nonempty partial solution $x$, let
$V_x$ be a measurable map from $\Omega$ to $\{\text{accepted}, \text{rejected}\}$; assume that the
$V_x$ are mutually independent under $P$ and that $P(V_x = \text{accepted})$ is $s$ when $x$ is
right and $q$ otherwise. A partial solution with $d \le H$ steps is kept when all its nonempty
prefixes are accepted; let $N_d$ count these solutions, with $N_0 = 1$. Then for every $d \le H$:

1. $\mathbb{E} N_d = s^d + \sum_{k = 0}^{d - 1} s^k (b - 1)\, q\, (bq)^{d - k - 1}$;
2. if $s = 1$, then $\mathbb{E} N_d = 1 + (b - 1)\, q \sum_{j = 0}^{d - 1} (bq)^j$.

Source: derived here. The cost of tree search under probabilistic models of the errors of a
heuristic is a subject of J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem
Solving*, Addison-Wesley, 1984 (not read; unverified). -/
theorem mean_keptCount (hV : ∀ x, Measurable (V x)) (hind : iIndepFun V μ) {g : Fin H → Fin b}
    {s q : ℝ} (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then s else q) {d : ℕ}
    (hd : d ≤ H) :
    ∫ ω, (keptCount V hd ω : ℝ) ∂μ =
        s ^ d + ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1)) ∧
      (s = 1 → ∫ ω, (keptCount V hd ω : ℝ) ∂μ =
        1 + ((b : ℝ) - 1) * q * ∑ j ∈ range d, ((b : ℝ) * q) ^ j) := by
  have := hind.isProbabilityMeasure
  have hmean : ∫ ω, (keptCount V hd ω : ℝ) ∂μ =
      s ^ d + ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1)) := by
    rw [(integral_keptCount hV hd).2]
    simp only [measureReal_kept hind hd, hmarg]
    exact sum_prod_eq g s q d hd
  refine ⟨hmean, fun hs => ?_⟩
  rw [hmean, hs]
  simp only [one_pow, one_mul]
  congr 1
  rw [← sum_range_reflect (fun j => ((b : ℝ) * q) ^ j) d, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [show d - k - 1 = d - 1 - k by omega]

-- With at least one step, `0 ≤ s ≤ 1`; with at least two choices, also `0 ≤ q ≤ 1`.
private lemma marg_bounds [IsProbabilityMeasure μ] {g : Fin H → Fin b} {s q : ℝ}
    (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then s else q) (hH : 1 ≤ H) :
    (0 ≤ s ∧ s ≤ 1) ∧ (2 ≤ b → 0 ≤ q ∧ q ≤ 1) := by
  have h01 : ∀ x : Prefix H b,
      0 ≤ μ.real {ω | V x ω = true} ∧ μ.real {ω | V x ω = true} ≤ 1 :=
    fun x => ⟨measureReal_nonneg, measureReal_le_one⟩
  refine ⟨?_, fun hb => ?_⟩
  · have hx : IsRight g ⟨⟨0, hH⟩, fun _ => g ⟨0, hH⟩⟩ := fun r =>
      congrArg g (Fin.ext (Nat.lt_one_iff.1 r.isLt).symm)
    have := h01 ⟨⟨0, hH⟩, fun _ => g ⟨0, hH⟩⟩
    rwa [hmarg, ite_eq_left hx] at this
  · obtain ⟨c, hc⟩ : ∃ c : Fin b, c ≠ g ⟨0, hH⟩ := by
      by_cases h : (g ⟨0, hH⟩).val = 0
      · exact ⟨⟨1, hb⟩, fun e => by rw [← e] at h; exact one_ne_zero h⟩
      · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
    have hx : ¬ IsRight g ⟨⟨0, hH⟩, fun _ => c⟩ := fun h => hc (h 0)
    have := h01 ⟨⟨0, hH⟩, fun _ => c⟩
    rwa [hmarg, ite_eq_right hx] at this

-- The total number of kept partial solutions is integrable, and its mean is the sum of the means
-- of the numbers of kept partial solutions with each number of steps.
private lemma integral_totalCount [IsFiniteMeasure μ] (hV : ∀ x, Measurable (V x)) :
    Integrable (fun ω => (totalCount V ω : ℝ)) μ ∧
      ∫ ω, (totalCount V ω : ℝ) ∂μ =
        ∑ d : Fin (H + 1), ∫ ω, (keptCount V (Nat.lt_succ_iff.1 d.isLt) ω : ℝ) ∂μ := by
  simp only [totalCount, Nat.cast_sum]
  exact ⟨integrable_finsetSum univ fun d _ => (integral_keptCount hV _).1,
    integral_finsetSum univ fun d _ => (integral_keptCount hV _).1⟩

/-- **With independent measurable verdicts, $b \ge 1$, $q \ge 0$ and $bq < 1$, the mean number of
kept partial solutions is at most $(H + 1)(1 + (b - 1) q / (1 - bq))$, linear in the number of
steps.** Let $H, b \in \mathbb{N}$ and let $g$ be a word of $H$ choices among $b$ (the solution). A
nonempty partial solution with at most $H$ steps is a word of $j + 1 \le H$ choices; it is right
when it is a prefix of $g$. Let $P$ be a probability measure on a measurable space $\Omega$ and, for
every nonempty partial solution $x$, let $V_x$ be a measurable map from $\Omega$ to
$\{\text{accepted}, \text{rejected}\}$; assume that the $V_x$ are mutually independent under $P$ and
that $P(V_x = \text{accepted})$ is $s$ when $x$ is right and $q$ otherwise. A partial solution is
kept when all its nonempty prefixes are accepted. Let $N_d$ count those kept at depth $d$, with
$N_0 = 1$, and $N = \sum_{d = 0}^{H} N_d$. Assume $b \ge 1$, $q \ge 0$ and $bq < 1$. Then:

1. $\mathbb{E} N_d \le 1 + (b - 1)\, q / (1 - bq)$ for every $d \le H$;
2. $\mathbb{E} N \le (H + 1)\,(1 + (b - 1)\, q / (1 - bq))$.

Source: derived here. The cost of tree search under probabilistic models of the errors of a
heuristic is a subject of J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem
Solving*, Addison-Wesley, 1984 (not read; unverified). -/
theorem mean_count_le_of_lt (hV : ∀ x, Measurable (V x)) (hind : iIndepFun V μ)
    {g : Fin H → Fin b} {s q : ℝ}
    (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then s else q) (hb : 1 ≤ b)
    (hq : 0 ≤ q) (hbq : b * q < 1) :
    (∀ (d : ℕ) (hd : d ≤ H),
      ∫ ω, (keptCount V hd ω : ℝ) ∂μ ≤ 1 + ((b : ℝ) - 1) * q / (1 - b * q)) ∧
    ∫ ω, (totalCount V ω : ℝ) ∂μ ≤ (H + 1) * (1 + ((b : ℝ) - 1) * q / (1 - b * q)) := by
  have := hind.isProbabilityMeasure
  have hb1 : (0 : ℝ) ≤ b - 1 := by
    have : (1 : ℝ) ≤ b := by exact_mod_cast hb
    linarith
  have hbq0 : 0 ≤ (b : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
  have hden : 0 < 1 - (b : ℝ) * q := by linarith
  have hlevel : ∀ (d : ℕ) (hd : d ≤ H),
      ∫ ω, (keptCount V hd ω : ℝ) ∂μ ≤ 1 + ((b : ℝ) - 1) * q / (1 - b * q) := by
    intro d hd
    have hfrac : 0 ≤ ((b : ℝ) - 1) * q / (1 - b * q) := div_nonneg (mul_nonneg hb1 hq) hden.le
    rw [(mean_keptCount hV hind hmarg hd).1]
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · simp only [pow_zero, range_zero, sum_empty, add_zero]
      linarith
    · obtain ⟨⟨hs0, hs1⟩, -⟩ := marg_bounds hmarg (by omega : 1 ≤ H)
      have hX : ∀ k, 0 ≤ ((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1) := fun k =>
        mul_nonneg (mul_nonneg hb1 hq) (pow_nonneg hbq0 _)
      have h2 : ∑ k ∈ range d, s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1)) ≤
          ∑ k ∈ range d, ((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1) :=
        sum_le_sum fun k _ => by
          calc s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1))
              ≤ 1 * (((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1)) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hs0 hs1) (hX k)
            _ = ((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1) := one_mul _
      have h3 : ∑ k ∈ range d, ((b : ℝ) - 1) * q * (b * q) ^ (d - k - 1) =
          ((b : ℝ) - 1) * q * ∑ j ∈ range d, ((b : ℝ) * q) ^ j := by
        rw [← sum_range_reflect (fun j => ((b : ℝ) * q) ^ j) d, mul_sum]
        exact sum_congr rfl fun k hk => by rw [show d - k - 1 = d - 1 - k by omega]
      have h4 : ∑ j ∈ range d, ((b : ℝ) * q) ^ j ≤ 1 / (1 - b * q) := by
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := d) hbq0 hbq
        rwa [← range_eq_Ico, pow_zero] at this
      have h5 : ((b : ℝ) - 1) * q * ∑ j ∈ range d, ((b : ℝ) * q) ^ j ≤
          ((b : ℝ) - 1) * q / (1 - b * q) := by
        calc ((b : ℝ) - 1) * q * ∑ j ∈ range d, ((b : ℝ) * q) ^ j
            ≤ ((b : ℝ) - 1) * q * (1 / (1 - b * q)) :=
              mul_le_mul_of_nonneg_left h4 (mul_nonneg hb1 hq)
          _ = ((b : ℝ) - 1) * q / (1 - b * q) := by ring
      have h1 : s ^ d ≤ 1 := pow_le_one₀ hs0 hs1
      linarith
  refine ⟨hlevel, ?_⟩
  rw [(integral_totalCount hV).2]
  calc ∑ d : Fin (H + 1), ∫ ω, (keptCount V (Nat.lt_succ_iff.1 d.isLt) ω : ℝ) ∂μ
      ≤ ∑ _d : Fin (H + 1), (1 + ((b : ℝ) - 1) * q / (1 - b * q)) :=
        sum_le_sum fun d _ => hlevel _ _
    _ = (H + 1) * (1 + ((b : ℝ) - 1) * q / (1 - b * q)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **With independent measurable verdicts, right partial solutions accepted with probability $1$
and $bq = 1$, the mean number of kept partial solutions is $(H + 1) + \frac{b - 1}{b} \cdot \frac{H
(H + 1)}{2}$.** Let $H, b \in \mathbb{N}$ and let $g$ be a word of $H$ choices among $b$ (the
solution). A nonempty partial solution with at most $H$ steps is a word of $j + 1 \le H$ choices; it
is right when it is a prefix of $g$. Let $P$ be a probability measure on a measurable space $\Omega$
and, for every nonempty partial solution $x$, let $V_x$ be a measurable map from $\Omega$ to
$\{\text{accepted}, \text{rejected}\}$; assume that the $V_x$ are mutually independent under $P$ and
that $P(V_x = \text{accepted})$ is $1$ when $x$ is right and $q$ otherwise. A partial solution is
kept when all its nonempty prefixes are accepted. Let $N_d$ count those kept at depth $d$, with
$N_0 = 1$, and $N = \sum_{d = 0}^{H} N_d$. Assume $bq = 1$. Then:

1. $\mathbb{E} N_d = 1 + \frac{b - 1}{b}\, d$ for every $d \le H$;
2. $\mathbb{E} N = (H + 1) + \frac{b - 1}{b} \cdot \frac{H (H + 1)}{2}$.

Source: derived here. The cost of tree search under probabilistic models of the errors of a
heuristic is a subject of J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem
Solving*, Addison-Wesley, 1984 (not read; unverified). -/
theorem mean_count_eq_of_eq (hV : ∀ x, Measurable (V x)) (hind : iIndepFun V μ)
    {g : Fin H → Fin b} {q : ℝ}
    (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then 1 else q)
    (hbq : b * q = 1) :
    (∀ (d : ℕ) (hd : d ≤ H), ∫ ω, (keptCount V hd ω : ℝ) ∂μ = 1 + ((b : ℝ) - 1) / b * d) ∧
    ∫ ω, (totalCount V ω : ℝ) ∂μ = (H + 1) + ((b : ℝ) - 1) / b * (H * (H + 1) / 2) := by
  have := hind.isProbabilityMeasure
  have hb0 : (b : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hbq
    exact zero_ne_one hbq
  have hlevel : ∀ (d : ℕ) (hd : d ≤ H),
      ∫ ω, (keptCount V hd ω : ℝ) ∂μ = 1 + ((b : ℝ) - 1) / b * d := by
    intro d hd
    rw [(mean_keptCount hV hind hmarg hd).2 rfl, hbq]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hq : q = 1 / b := by
      field_simp
      linarith
    rw [hq]
    ring
  refine ⟨hlevel, ?_⟩
  rw [(integral_totalCount hV).2]
  simp only [hlevel]
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← mul_sum,
    Fin.sum_univ_eq_sum_range (fun d => (d : ℝ)) (H + 1)]
  have gauss : ∑ i ∈ range (H + 1), (i : ℝ) = H * (H + 1) / 2 := by
    have h := sum_range_id_mul_two (H + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  rw [gauss, nsmul_eq_mul]
  push_cast
  ring

/-- **With independent measurable verdicts and $H \ge 1$, the mean number of kept partial solutions
is at least $(b - 1)\, q\, (bq)^{H - 1}$.** Let $H, b \in \mathbb{N}$ and let $g$ be a word of $H$
choices among $b$ (the solution). A nonempty partial solution with at most $H$ steps is a word of
$j + 1 \le H$ choices; it is right when it is a prefix of $g$. Let $P$ be a probability measure on a
measurable space $\Omega$ and, for every nonempty partial solution $x$, let $V_x$ be a measurable
map from $\Omega$ to $\{\text{accepted}, \text{rejected}\}$; assume that the $V_x$ are mutually
independent under $P$ and that $P(V_x = \text{accepted})$ is $s$ when $x$ is right and $q$
otherwise. A partial solution is kept when all its nonempty prefixes are accepted. Let $N_d$ count
those kept at depth $d$, with $N_0 = 1$, and $N = \sum_{d = 0}^{H} N_d$. Assume $H \ge 1$. Then
$$(b - 1)\, q\, (bq)^{H - 1} \le \mathbb{E} N_H \le \mathbb{E} N.$$

Source: derived here. The cost of tree search under probabilistic models of the errors of a
heuristic is a subject of J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem
Solving*, Addison-Wesley, 1984 (not read; unverified). -/
theorem le_mean_count (hV : ∀ x, Measurable (V x)) (hind : iIndepFun V μ) {g : Fin H → Fin b}
    {s q : ℝ} (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then s else q)
    (hH : 1 ≤ H) :
    ((b : ℝ) - 1) * q * (b * q) ^ (H - 1) ≤ ∫ ω, (keptCount V le_rfl ω : ℝ) ∂μ ∧
      ∫ ω, (keptCount V le_rfl ω : ℝ) ∂μ ≤ ∫ ω, (totalCount V ω : ℝ) ∂μ := by
  have := hind.isProbabilityMeasure
  obtain ⟨⟨hs0, -⟩, hqb⟩ := marg_bounds hmarg hH
  have hterm : ∀ j : ℕ, 0 ≤ ((b : ℝ) - 1) * q * (b * q) ^ j := by
    intro j
    rcases Nat.lt_or_ge b 2 with hb | hb
    · have hb1 : b = 1 := by
        have : 0 < b := Fin.pos (g ⟨0, hH⟩)
        omega
      rw [hb1]
      simp
    · obtain ⟨hq0, -⟩ := hqb hb
      have : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
      exact mul_nonneg (mul_nonneg (by linarith) hq0) (pow_nonneg (by positivity) _)
  refine ⟨?_, ?_⟩
  · rw [(mean_keptCount hV hind hmarg le_rfl).1]
    have hmem : 0 ∈ range H := mem_range.2 (by omega)
    have := single_le_sum (f := fun k => s ^ k * (((b : ℝ) - 1) * q * (b * q) ^ (H - k - 1)))
      (fun k _ => mul_nonneg (pow_nonneg hs0 k) (hterm _)) hmem
    simp only [pow_zero, one_mul, Nat.sub_zero] at this
    linarith [pow_nonneg hs0 H]
  · refine integral_mono (integral_keptCount hV le_rfl).1 (integral_totalCount hV).1 fun ω => ?_
    simp only [totalCount]
    exact_mod_cast single_le_sum
      (f := fun d : Fin (H + 1) => keptCount V (Nat.lt_succ_iff.1 d.isLt) ω)
      (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last H))

/-- **With independent verdicts accepting each nonempty solution prefix with probability $s$, the
outer probability of keeping the solution is $s^H \ge 1 - H(1-s)$.** Let $H, b \in \mathbb{N}$ and
let $g$ be a word of $H$ choices among $b$ (the solution). A nonempty partial solution with at most
$H$ steps is a word of $j + 1 \le H$ choices; it is right when it is a prefix of $g$. Let $P$ be a
probability measure on a measurable space $\Omega$ and, for every nonempty partial solution $x$, let
$V_x$ be a map from $\Omega$ to $\{\text{accepted}, \text{rejected}\}$; assume that the $V_x$ are
mutually independent under $P$ and that $P(V_x = \text{accepted})$ is $s$ when $x$ is right and $q$
otherwise. A partial solution is kept when all its nonempty prefixes are accepted, so the empty word
is kept. Without a measurability assumption on the verdicts, read $P$ on arbitrary sets as outer
probability. Then the outer probability that $g$ is kept is $s^H$, and $s^H \ge 1 - H (1 - s)$.

Source: derived here. The cost of tree search under probabilistic models of the errors of a
heuristic is a subject of J. Pearl, *Heuristics: Intelligent Search Strategies for Computer Problem
Solving*, Addison-Wesley, 1984 (not read; unverified). -/
theorem right_solution_kept (hind : iIndepFun V μ) {g : Fin H → Fin b} {s q : ℝ}
    (hmarg : ∀ x, μ.real {ω | V x ω = true} = if IsRight g x then s else q) :
    μ.real {ω | ∀ j, V (prefixOf le_rfl g j) ω = true} = s ^ H ∧ 1 - H * (1 - s) ≤ s ^ H := by
  have := hind.isProbabilityMeasure
  have hval : μ.real {ω | ∀ j, V (prefixOf le_rfl g j) ω = true} = s ^ H := by
    rw [measureReal_kept hind le_rfl g]
    simp only [hmarg]
    have e : ∀ j : Fin H, (if IsRight g (prefixOf le_rfl g j) then s else q) = s := fun j =>
      ite_eq_left ((isRight_prefixOf_iff le_rfl g j).2 fun _ _ => rfl)
    simp only [e, prod_const, card_univ, Fintype.card_fin]
  refine ⟨hval, ?_⟩
  rcases Nat.eq_zero_or_pos H with h0 | hH
  · simp [h0]
  · obtain ⟨⟨hs0, -⟩, -⟩ := marg_bounds hmarg hH
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ s - 1 by linarith) H
    rw [add_sub_cancel] at this
    linarith

end Probability

end Cslib.MachineLearning.VerifiableRewards.CheckedTreeSearch
