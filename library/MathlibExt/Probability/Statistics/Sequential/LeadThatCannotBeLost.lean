/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.WaldEquation
import MathlibExt.Probability.WaldSecondEquation

/-!
# Stopping a comparison when the lead cannot be lost

Two models answer the same $N$ questions in turn. The comparison stops as soon as the model in the
lead cannot be overtaken in the remaining questions. How many questions does this save?

Write $x_i = 1$ if only the first model answers question $i$ correctly, $x_i = -1$ if only the
second does, and $x_i = 0$ otherwise, and let $S_n = x_0 + \dots + x_{n-1}$. The comparison stops at
$\tau$, the first $n$ with $|S_n| \ge N - n$. At a lead of exactly $N - n$ the other model can still
reach a tie, but it cannot win.

* `leadStop`: the first $n$ with $|S_n| \ge N - n$.
* `walk`: the sums $S_n$.
* `leadStop_spec`: the model in the lead at $\tau$ is not behind after all $N$ questions, and it is
  ahead when its lead at $\tau$ is more than $N - \tau$; $\tau \le N$ and
  $N - \tau \le |S_\tau| \le N - \tau + 1$; before $\tau$ either model can still finish strictly
  ahead; and $\tau = \lceil N/2 \rceil$ when the first model is always the only one right.
* `integral_leadStop_bounds`: if the $x_i$ are independent and identically distributed with
  $P(x_i = 1) = p$ and $P(x_i = -1) = q$, then
  $\frac{N - \sqrt{(p + q)N}}{1 + |p - q|} \le \mathbb E\tau \le \frac{N + 1}{1 + |p - q|}$.
* `tendsto_integral_leadStop_div`: for such $x_i$ the expected share of questions saved tends to
  $|p - q|/(1 + |p - q|)$, which is at most one half.

**Reading.** Before $\tau$ either model can still finish strictly ahead, so a rule that stops
earlier can give the wrong verdict. For independent and identically distributed questions, stopping
at $\tau$ saves little when the two models are close: in the limit, $\approx 23\%$ of the questions
for $|p - q| = 3/10$ and $\approx 4.8\%$ for $|p - q| = 1/20$, and never more than one half. Nothing
is claimed on dependent questions, more than two models, or rules that may err with a small
probability.

## References

* A. Wald, *Sequential tests of statistical hypotheses*, Annals of Mathematical Statistics 16(2)
  (1945), 117–186, §3 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace MathlibExt.Probability.Statistics.LeadStop

/-- **Partial sums of a sequence.** For real numbers $x_0, x_1, \dots$ and a natural number $n$, it
is $S_n = x_0 + \dots + x_{n-1}$, with $S_0 = 0$.

Source: introduced here as notation. -/
def walk (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, x i

-- Steps of size at most `1` move the walk by at most the number of steps.
private theorem abs_walk_sub_le {x : ℕ → ℝ} (hx : ∀ i, |x i| ≤ 1) {n m : ℕ} (h : n ≤ m) :
    |walk x m - walk x n| ≤ m - n := by
  rw [walk, walk, ← sum_range_add_sum_Ico _ h, add_sub_cancel_left]
  calc |∑ i ∈ Ico n m, x i| ≤ ∑ i ∈ Ico n m, |x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Ico n m, (1 : ℝ) := sum_le_sum fun i _ ↦ hx i
    _ = m - n := by simp [Nat.cast_sub h]

-- A walk with integer steps takes integer values.
private theorem walk_eq_intCast {x : ℕ → ℝ} (hx : ∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) (n : ℕ) :
    ∃ z : ℤ, walk x n = z := by
  induction n with
  | zero => exact ⟨0, by simp [walk]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    have hs : walk x (n + 1) = walk x n + x n := sum_range_succ _ _
    rcases hx n with h | h | h
    · exact ⟨z - 1, by rw [hs, hz, h]; push_cast; ring⟩
    · exact ⟨z, by rw [hs, hz, h, add_zero]⟩
    · exact ⟨z + 1, by rw [hs, hz, h]; push_cast; ring⟩

/-- **The first time a lead cannot be lost.** For a natural number $N$ and real numbers
$S_0, S_1, \dots$, the first $n \in \mathbb N$ with $|S_n| \ge N - n$; such an $n$ exists, since
$n = N$ qualifies.

Source: introduced here. -/
noncomputable def leadStop (N : ℕ) (S : ℕ → ℝ) : ℕ := sInf {n : ℕ | (N : ℝ) - n ≤ |S n|}

-- The time `N` always qualifies.
private theorem leadStop_mem (N : ℕ) (S : ℕ → ℝ) :
    (N : ℝ) - leadStop N S ≤ |S (leadStop N S)| :=
  Nat.sInf_mem (s := {n : ℕ | (N : ℝ) - n ≤ |S n|}) ⟨N, by simp⟩

-- The stopping time is at most `N`.
private theorem leadStop_le (N : ℕ) (S : ℕ → ℝ) : leadStop N S ≤ N :=
  Nat.sInf_le (by simp)

-- Before the stopping time the lead can still be lost.
private theorem abs_lt_of_lt_leadStop {N : ℕ} {S : ℕ → ℝ} {n : ℕ} (h : n < leadStop N S) :
    |S n| < (N : ℝ) - n := by
  have := Nat.notMem_of_lt_sInf h
  simp only [Set.mem_ofPred_eq, not_le] at this
  exact this

/-- **If a sum of $N$ terms of size at most $1$ is stopped at the first $n$ with $|S_n| \ge N - n$,
the full sum does not have the opposite sign, and before that time both signs are still possible.**
Let $x_0, x_1, \dots$ be real numbers, let $S_n = x_0 + \dots + x_{n-1}$, let $N \in \mathbb N$, and
let $\tau$ be the first $n$ with $|S_n| \ge N - n$. Then:

1. if $|x_i| \le 1$ for every $i$, then for every $n \le N$: if $S_n \ge N - n$ then
   $S_N \ge 0$, if $S_n > N - n$ then $S_N > 0$, if $S_n \le -(N - n)$ then $S_N \le 0$, and if
   $S_n < -(N - n)$ then $S_N < 0$;
2. $\tau \le N$ and $N - \tau \le |S_\tau|$, and if every $x_i$ is $-1$, $0$ or $1$, then
   $|S_\tau| \le N - \tau + 1$;
3. for every $n < \tau$, replacing $x_n, \dots, x_{N-1}$ by $1$ gives a positive sum of the
   first $N$ terms, and replacing them by $-1$ a negative one;
4. if $x_i = 1$ for every $i < N$, then $\tau = \lceil N/2 \rceil$.

Source: derived here. -/
theorem leadStop_spec (x : ℕ → ℝ) (N : ℕ) :
    ((∀ i, |x i| ≤ 1) → ∀ n ≤ N, ((N : ℝ) - n ≤ walk x n → 0 ≤ walk x N) ∧
      ((N : ℝ) - n < walk x n → 0 < walk x N) ∧
      (walk x n ≤ -((N : ℝ) - n) → walk x N ≤ 0) ∧ (walk x n < -((N : ℝ) - n) → walk x N < 0)) ∧
    (leadStop N (walk x) ≤ N ∧ (N : ℝ) - leadStop N (walk x) ≤ |walk x (leadStop N (walk x))| ∧
      ((∀ i, x i = -1 ∨ x i = 0 ∨ x i = 1) →
        |walk x (leadStop N (walk x))| ≤ (N : ℝ) - leadStop N (walk x) + 1)) ∧
    (∀ n < leadStop N (walk x), 0 < walk (fun i ↦ if i < n then x i else 1) N ∧
      walk (fun i ↦ if i < n then x i else -1) N < 0) ∧
    ((∀ i < N, x i = 1) → leadStop N (walk x) = (N + 1) / 2) := by
  set τ := leadStop N (walk x) with hτ
  refine ⟨fun hx n hn ↦ ?_, ⟨leadStop_le N _, leadStop_mem N _, fun hx ↦ ?_⟩, fun n hn ↦ ?_,
    fun h1 ↦ ?_⟩
  · have h := abs_walk_sub_le hx hn
    rw [abs_le] at h
    refine ⟨fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_, fun h' ↦ ?_⟩ <;> linarith [h.1, h.2]
  · -- One step before the stop the lead could still be lost, and the walk takes integer values.
    rcases Nat.eq_zero_or_pos τ with h0 | hpos
    · rw [h0]
      simp only [walk, range_zero, sum_empty, abs_zero, Nat.cast_zero, sub_zero]
      positivity
    · obtain ⟨k, hk⟩ : ∃ k, τ = k + 1 := ⟨τ - 1, by omega⟩
      have hlt := abs_lt_of_lt_leadStop (N := N) (S := walk x) (n := k) (by omega)
      have hstep : |walk x (k + 1) - walk x k| ≤ 1 := by
        have := abs_walk_sub_le (x := x) (fun i ↦ by rcases hx i with h | h | h <;> simp [h])
          (Nat.le_succ k)
        simpa using this
      obtain ⟨z, hz⟩ := walk_eq_intCast hx k
      have hkN : k + 1 ≤ N := hk ▸ leadStop_le N _
      have hint : |z| + 1 ≤ (N : ℤ) - k := by
        have : ((|z| : ℤ) : ℝ) < ((N - k : ℤ) : ℝ) := by
          push_cast
          rw [← hz]
          exact hlt
        have := Int.cast_lt.mp this
        omega
      have hint' : |walk x k| + 1 ≤ (N : ℝ) - k := by
        rw [hz]
        have : ((|z| + 1 : ℤ) : ℝ) ≤ ((N - k : ℤ) : ℝ) := Int.cast_le.mpr hint
        push_cast at this
        exact this
      rw [hk]
      push_cast
      have := abs_sub_abs_le_abs_sub (walk x (k + 1)) (walk x k)
      linarith
  · -- Before the stop, either model can still finish strictly ahead.
    have hlt := abs_lt_of_lt_leadStop hn
    have hnN : n ≤ N := (le_of_lt hn).trans (leadStop_le N _)
    have hsplit : ∀ c : ℝ, walk (fun i ↦ if i < n then x i else c) N = walk x n + (N - n) * c := by
      intro c
      rw [walk, ← sum_range_add_sum_Ico _ hnN]
      have h1 : ∑ i ∈ range n, (if i < n then x i else c) = walk x n :=
        sum_congr rfl fun i hi ↦ by rw [ite_eq_left (mem_range.mp hi)]
      have h2 : ∑ i ∈ Ico n N, (if i < n then x i else c) = (N - n) * c := by
        rw [sum_congr rfl fun i hi ↦ ite_eq_right (not_lt.mpr (mem_Ico.mp hi).1), sum_const,
          Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hnN]
      rw [h1, h2]
    rw [hsplit, hsplit]
    rw [abs_lt] at hlt
    constructor <;> nlinarith [hlt.1, hlt.2]
  · -- With only wins for the first model, the stop is at `⌈N/2⌉`.
    have hS : ∀ n ≤ N, walk x n = n := by
      intro n hn
      rw [walk, sum_congr rfl fun i hi ↦ h1 i (by have := mem_range.mp hi; omega)]
      simp
    have hmem : (N + 1) / 2 ∈ {n : ℕ | (N : ℝ) - n ≤ |walk x n|} := by
      simp only [Set.mem_ofPred_eq]
      rw [hS _ (by omega), abs_of_nonneg (Nat.cast_nonneg _)]
      have : N ≤ 2 * ((N + 1) / 2) := by omega
      have : (N : ℝ) ≤ 2 * (((N + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    refine le_antisymm (Nat.sInf_le hmem) ?_
    by_contra hlt
    push Not at hlt
    have h := leadStop_mem N (walk x)
    rw [← hτ, hS _ (leadStop_le N _), abs_of_nonneg (Nat.cast_nonneg _)] at h
    have : 2 * τ < N := by omega
    have : (2 * τ : ℝ) < N := by exact_mod_cast this
    linarith

-- The filtration of the first `k` steps.
private def pastFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} (X : ℕ → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) : Filtration ℕ mΩ where
  seq k := ⨆ i ∈ {i | i < k}, MeasurableSpace.comap (X i) inferInstance
  mono' k l hkl := biSup_mono fun i (hi : i < k) ↦ (show i < l by omega)
  le' k := iSup₂_le fun i _ ↦ (hX i).comap_le

-- A step taken before time `k` is measurable at time `k`.
private theorem measurable_pastFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) {i k : ℕ} (h : i < k) :
    Measurable[pastFiltration X hX k] (X i) :=
  (comap_measurable (X i)).mono
    (le_iSup₂ (f := fun j (_ : j ∈ {j | j < k}) ↦ MeasurableSpace.comap (X j) inferInstance) i h)
    le_rfl

-- The walk at time `n` is measurable at time `n`.
private theorem measurable_walk_pastFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable[pastFiltration X hX n] (fun ω ↦ walk (X · ω) n) := by
  simp only [walk]
  exact Finset.measurable_sum _ fun i hi ↦ measurable_pastFiltration hX (mem_range.mp hi)

-- The first time the lead cannot be lost is a stopping time.
private theorem isStoppingTime_leadStop {Ω : Type*} {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (N : ℕ) :
    IsStoppingTime (pastFiltration X hX) (fun ω ↦ (leadStop N (walk (X · ω)) : WithTop ℕ)) := by
  intro k
  have hset : {ω | ((leadStop N (walk (X · ω)) : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)} =
      ⋃ n ∈ range (k + 1), {ω | (N : ℝ) - n ≤ |walk (X · ω) n|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_range, exists_prop, Nat.cast_le]
    constructor
    · intro h
      exact ⟨_, by omega, leadStop_mem N _⟩
    · rintro ⟨n, hn, h⟩
      exact (Nat.sInf_le h).trans (by omega)
  change MeasurableSet[pastFiltration X hX k]
    {ω | ((leadStop N (walk (X · ω)) : ℕ) : WithTop ℕ) ≤ (k : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun n hn ↦ ?_
  have hmono : pastFiltration X hX n ≤ pastFiltration X hX k :=
    (pastFiltration X hX).mono (by have := mem_range.mp hn; omega)
  exact hmono _ (measurableSet_le measurable_const
    (continuous_abs.measurable.comp (measurable_walk_pastFiltration hX n)))

/-- **For independent, identically distributed steps in $\{-1, 0, 1\}$ with $P(X = 1) = p$ and
$P(X = -1) = q$, the expected time $\tau$ at which a lead can no longer be lost in $N$ steps lies
between $(N - \sqrt{(p + q)N})/(1 + |p - q|)$ and $(N + 1)/(1 + |p - q|)$.** Let $X_0, X_1, \dots$
be independent, identically distributed random variables on a measure space with values in
$\{-1, 0, 1\}$, $p = P(X_0 = 1)$ and $q = P(X_0 = -1)$, let $N \in \mathbb N$, let
$S_n = X_0 + \dots + X_{n-1}$, and let $\tau$ be the first $n$ with $|S_n| \ge N - n$. Then:

1. $\mathbb E[S_\tau] = (p - q)\,\mathbb E[\tau]$;
2. $\mathbb E[(S_\tau - (p - q)\tau)^2] = (p + q - (p - q)^2)\,\mathbb E[\tau]$;
3. $\mathbb E[\tau] \ge \dfrac{N - \sqrt{(p + q)N}}{1 + |p - q|}$;
4. $\mathbb E[\tau] \le \dfrac{N + 1}{1 + |p - q|}$.

Source: items 1 and 2 are Wald's equations for the time $\tau$; the first is in A. Wald, *Sequential
tests of statistical hypotheses*, Annals of Mathematical Statistics 16(2) (1945), 117–186, §3 (not
read; unverified). Derived here, with their proofs: items 3 and 4. -/
theorem integral_leadStop_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hval : ∀ i ω, X i ω = -1 ∨ X i ω = 0 ∨ X i ω = 1)
    {p q : ℝ} (hp : P.real {ω | X 0 ω = 1} = p) (hq : P.real {ω | X 0 ω = -1} = q) (N : ℕ) :
    ∫ ω, walk (X · ω) (leadStop N (walk (X · ω))) ∂P =
        (p - q) * ∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P ∧
    ∫ ω, (walk (X · ω) (leadStop N (walk (X · ω))) - (p - q) * leadStop N (walk (X · ω))) ^ 2 ∂P =
        (p + q - (p - q) ^ 2) * ∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P ∧
    ((N : ℝ) - √((p + q) * N)) / (1 + |p - q|) ≤ ∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P ∧
    ∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P ≤ ((N : ℝ) + 1) / (1 + |p - q|) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set ℱ := pastFiltration X hX with hℱ
  set τ : Ω → ℕ := fun ω ↦ leadStop N (walk (X · ω)) with hτdef
  have hT : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)) := isStoppingTime_leadStop hX N
  have hτm : Measurable τ := measurable_of_isStoppingTime hT
  have hτN : ∀ ω, τ ω ≤ N := fun ω ↦ leadStop_le N _
  have hτmR : Measurable (fun ω ↦ (τ ω : ℝ)) :=
    (Measurable.of_discrete (f := fun n : ℕ ↦ (n : ℝ))).comp hτm
  have hτint : Integrable (fun ω ↦ (τ ω : ℝ)) P := by
    refine (integrable_const (N : ℝ)).mono' hτmR.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hτN ω
  -- The hypotheses of Wald's equations.
  have hiid : ∀ i j, IdentDistrib (X i) (X j) P P := fun i j ↦ (hid i).trans (hid j).symm
  have hbound : ∀ i ω, |X i ω| ≤ 1 := fun i ω ↦ by rcases hval i ω with h | h | h <;> simp [h]
  have hXint : ∀ i, Integrable (X i) P := fun i ↦
    (integrable_const (1 : ℝ)).mono' (hX i).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hbound i ω)
  have hXf : ∀ k, Indep (MeasurableSpace.comap (X k) inferInstance) (ℱ k) P := by
    intro k
    have h := indep_iSup_of_disjoint (m := fun i ↦ MeasurableSpace.comap (X i) inferInstance)
      (fun i ↦ (hX i).comap_le) ((iIndepFun_iff_iIndep _ _ _).mp hind) (S := {k})
      (T := {i | i < k}) (Set.disjoint_singleton_left.mpr (lt_irrefl k))
    have hk : (⨆ i ∈ ({k} : Set ℕ), MeasurableSpace.comap (X i) inferInstance) =
        MeasurableSpace.comap (X k) inferInstance := by
      simp
    rw [hk] at h
    exact h
  have hadapt : ∀ k, Measurable[ℱ (k + 1)] (X k) := fun k ↦
    measurable_pastFiltration hX (Nat.lt_succ_self k)
  -- The mean and the second moment of a step.
  have hS1 : MeasurableSet {ω | X 0 ω = 1} := measurableSet_eq_fun (hX 0) measurable_const
  have hS2 : MeasurableSet {ω | X 0 ω = -1} := measurableSet_eq_fun (hX 0) measurable_const
  have hsplit : ∀ ω, X 0 ω = {ω | X 0 ω = 1}.indicator (fun _ ↦ (1 : ℝ)) ω -
      {ω | X 0 ω = -1}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rcases hval 0 ω with h | h | h <;> simp [Set.indicator_apply, h] <;> norm_num
  have hsplit2 : ∀ ω, X 0 ω ^ 2 = {ω | X 0 ω = 1}.indicator (fun _ ↦ (1 : ℝ)) ω +
      {ω | X 0 ω = -1}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rcases hval 0 ω with h | h | h <;> simp [Set.indicator_apply, h] <;> norm_num
  have hmean : ∫ ω, X 0 ω ∂P = p - q := by
    rw [integral_congr_ae (ae_of_all _ hsplit), integral_sub
      ((integrable_const (1 : ℝ)).indicator hS1) ((integrable_const (1 : ℝ)).indicator hS2),
      integral_indicator_const _ hS1, integral_indicator_const _ hS2, hp, hq, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
  have hsq : ∫ ω, X 0 ω ^ 2 ∂P = p + q := by
    rw [integral_congr_ae (ae_of_all _ hsplit2), integral_add
      ((integrable_const (1 : ℝ)).indicator hS1) ((integrable_const (1 : ℝ)).indicator hS2),
      integral_indicator_const _ hS1, integral_indicator_const _ hS2, hp, hq, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  have hq0 : 0 ≤ q := hq ▸ measureReal_nonneg
  -- Wald's equation.
  have hW1 := wald_equation hiid (hXint 0) hT hXf hτint
  rw [hmean] at hW1
  have hI1 : ∫ ω, walk (X · ω) (τ ω) ∂P = (p - q) * ∫ ω, (τ ω : ℝ) ∂P := hW1
  -- Wald's second equation for the centered steps.
  set c := p - q with hc
  set Y : ℕ → Ω → ℝ := fun i ω ↦ X i ω - c with hYdef
  have hYiid : ∀ i j, IdentDistrib (Y i) (Y j) P P := fun i j ↦
    (hiid i j).comp (measurable_id.sub_const c)
  have hYint : Integrable (Y 0) P := (hXint 0).sub (integrable_const c)
  have hYmean : ∫ ω, Y 0 ω ∂P = 0 := by
    simp only [hYdef]
    rw [integral_sub (hXint 0) (integrable_const c), hmean, integral_const, probReal_univ,
      one_smul, hc, sub_self]
  have hX2int : Integrable (fun ω ↦ X 0 ω ^ 2) P :=
    (integrable_const (1 : ℝ)).mono' ((hX 0).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hbound 0 ω))
  have hYsq_eq : ∀ ω, Y 0 ω ^ 2 = X 0 ω ^ 2 - 2 * c * X 0 ω + c ^ 2 := fun ω ↦ by
    simp only [hYdef]
    ring
  have hYsqint : Integrable (fun ω ↦ Y 0 ω ^ 2) P := by
    simp only [hYsq_eq]
    exact (hX2int.sub ((hXint 0).const_mul (2 * c))).add (integrable_const _)
  have hYf : ∀ k, Indep (MeasurableSpace.comap (Y k) inferInstance) (ℱ k) P := fun k ↦
    indep_of_indep_of_le_left (hXf k)
      ((measurable_id.sub_const c).comp (comap_measurable (X k))).comap_le
  have hYadapt : ∀ k, Measurable[ℱ (k + 1)] (Y k) := fun k ↦ (hadapt k).sub_const c
  have hW2 := wald_second_equation hYiid hYint hYmean hYsqint hT hYf hYadapt hτint
  have hYsqmean : ∫ ω, Y 0 ω ^ 2 ∂P = p + q - c ^ 2 := by
    have h1 : Integrable (fun ω ↦ X 0 ω ^ 2 - 2 * c * X 0 ω) P :=
      hX2int.sub ((hXint 0).const_mul (2 * c))
    rw [integral_congr_ae (ae_of_all _ hYsq_eq), integral_add h1 (integrable_const _),
      integral_sub hX2int
      ((hXint 0).const_mul (2 * c)), integral_const_mul, hsq, hmean, integral_const,
      probReal_univ, one_smul, hc]
    ring
  have hsumY : ∀ ω, ∑ i ∈ range (τ ω), Y i ω = walk (X · ω) (τ ω) - c * τ ω := by
    intro ω
    simp only [hYdef, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, walk]
    ring
  have hI2 : ∫ ω, (walk (X · ω) (τ ω) - c * τ ω) ^ 2 ∂P =
      (p + q - c ^ 2) * ∫ ω, (τ ω : ℝ) ∂P := by
    rw [← hYsqmean, ← hW2]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [hsumY])
  -- Pointwise facts from the deterministic statement.
  have hupper : ∀ ω, |walk (X · ω) (τ ω)| ≤ (N : ℝ) - τ ω + 1 := fun ω ↦
    (leadStop_spec (X · ω) N).2.1.2.2 fun i ↦ hval i ω
  have hlower : ∀ ω, (N : ℝ) - τ ω ≤ |walk (X · ω) (τ ω)| := fun ω ↦
    (leadStop_spec (X · ω) N).2.1.2.1
  have hwalkle : ∀ ω, |walk (X · ω) (τ ω)| ≤ N := by
    intro ω
    have h := abs_walk_sub_le (x := (X · ω)) (fun i ↦ hbound i ω) (Nat.zero_le (τ ω))
    simp only [walk, range_zero, sum_empty, sub_zero, Nat.cast_zero] at h
    exact h.trans (by exact_mod_cast hτN ω)
  have hWint : Integrable (fun ω ↦ walk (X · ω) (τ ω)) P :=
    wald_integrable_stopped_sum hiid (hXint 0) hT hXf hτint
  set E := ∫ ω, (τ ω : ℝ) ∂P with hE
  have hE0 : 0 ≤ E := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  have hEN : E ≤ N := by
    have := integral_mono hτint (integrable_const (N : ℝ)) fun ω ↦ (by exact_mod_cast hτN ω)
    rwa [integral_const, probReal_univ, one_smul] at this
  have hden : 0 < 1 + |c| := by positivity
  have hlinint : ∀ a b : ℝ, Integrable (fun ω ↦ a - (τ ω : ℝ) + b) P := fun a b ↦
    ((integrable_const a).sub hτint).add (integrable_const b)
  have hlin : ∀ a b : ℝ, ∫ ω, (a - τ ω + b) ∂P = a - E + b := by
    intro a b
    have h1 : Integrable (fun ω ↦ a - (τ ω : ℝ)) P := (integrable_const a).sub hτint
    rw [integral_add h1 (integrable_const b), integral_sub (integrable_const a) hτint,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
  refine ⟨hI1, hI2, ?_, ?_⟩
  · -- The lower bound: the walk at the stop is its drift plus a centered term.
    set Z : Ω → ℝ := fun ω ↦ walk (X · ω) (τ ω) - c * τ ω with hZ
    have hZint : Integrable Z P := hWint.sub (hτint.const_mul c)
    have hpt : ∀ ω, (N : ℝ) - τ ω + 0 ≤ |c| * τ ω + |Z ω| := by
      intro ω
      have h := abs_add_le (c * τ ω) (Z ω)
      have hz : c * τ ω + Z ω = walk (X · ω) (τ ω) := by simp only [hZ]; ring
      rw [hz, abs_mul, Nat.abs_cast] at h
      linarith [hlower ω]
    have hRint : Integrable (fun ω ↦ |c| * (τ ω : ℝ) + |Z ω|) P :=
      (hτint.const_mul |c|).add hZint.abs
    have hint1 := integral_mono (hlinint N 0) hRint hpt
    have hcτ : Integrable (fun ω ↦ |c| * (τ ω : ℝ)) P := hτint.const_mul |c|
    rw [hlin, integral_add hcτ hZint.abs, integral_const_mul] at hint1
    -- The mean of `|Z|` is at most the square root of the mean of `Z²`.
    have hZbound : ∀ ω, |Z ω| ≤ N + |c| * N := by
      intro ω
      have h := abs_sub (walk (X · ω) (τ ω)) (c * τ ω)
      rw [abs_mul, Nat.abs_cast] at h
      have : |c| * (τ ω : ℝ) ≤ |c| * N :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hτN ω) (abs_nonneg c)
      simp only [hZ]
      linarith [hwalkle ω]
    have hmem : MemLp (fun ω ↦ |Z ω|) 2 P :=
      MemLp.of_bound hZint.abs.aestronglyMeasurable (N + |c| * N)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_abs]; exact hZbound ω)
    have hvar := variance_nonneg (fun ω ↦ |Z ω|) P
    rw [variance_eq_sub hmem] at hvar
    have hsqZ : ∫ ω, ((fun ω ↦ |Z ω|) ^ 2) ω ∂P = (p + q - c ^ 2) * E := by
      simp only [Pi.pow_apply, sq_abs]
      exact hI2
    rw [hsqZ] at hvar
    have hpq : 0 ≤ (p + q) * N := by positivity
    have hle : (∫ ω, |Z ω| ∂P) ^ 2 ≤ (p + q) * N := by
      have h1 : (p + q - c ^ 2) * E ≤ (p + q) * E :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg c]) hE0
      have h2 : (p + q) * E ≤ (p + q) * N := mul_le_mul_of_nonneg_left hEN (by positivity)
      linarith
    have hsqrt : ∫ ω, |Z ω| ∂P ≤ √((p + q) * N) :=
      (Real.le_sqrt (integral_nonneg fun ω ↦ abs_nonneg _) hpq).mpr hle
    rw [div_le_iff₀ hden]
    nlinarith
  · -- The upper bound: the lead at the stop is at most one more than the questions left.
    have h1 := integral_mono hWint.abs (hlinint N 1) hupper
    rw [hlin] at h1
    have h3 : |∫ ω, walk (X · ω) (τ ω) ∂P| ≤ ∫ ω, |walk (X · ω) (τ ω)| ∂P :=
      abs_integral_le_integral_abs
    rw [hI1, abs_mul, abs_of_nonneg hE0] at h3
    rw [le_div_iff₀ hden]
    nlinarith

/-- **For independent, identically distributed steps in $\{-1, 0, 1\}$ with $P(X = 1) = p$ and
$P(X = -1) = q$, the expected share of the $N$ steps saved by stopping when the lead can no longer
be lost tends to $|p - q|/(1 + |p - q|)$, which is at most one half.** Let $X_0, X_1, \dots$ be
independent, identically distributed random variables on a measure space with values in
$\{-1, 0, 1\}$, $p = P(X_0 = 1)$ and $q = P(X_0 = -1)$, and for $N \in \mathbb N$ let $\tau_N$ be
the first $n$ with $|X_0 + \dots + X_{n-1}| \ge N - n$. Then, as $N \to \infty$:

1. $\mathbb E[\tau_N]/N \to 1/(1 + |p - q|)$;
2. $1 - \mathbb E[\tau_N]/N \to |p - q|/(1 + |p - q|)$;
3. $|p - q|/(1 + |p - q|) \le 1/2$.

Source: derived here. -/
theorem tendsto_integral_leadStop_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (hval : ∀ i ω, X i ω = -1 ∨ X i ω = 0 ∨ X i ω = 1)
    {p q : ℝ} (hp : P.real {ω | X 0 ω = 1} = p) (hq : P.real {ω | X 0 ω = -1} = q) :
    Tendsto (fun N : ℕ ↦ (∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P) / N) atTop
        (𝓝 (1 / (1 + |p - q|))) ∧
    Tendsto (fun N : ℕ ↦ 1 - (∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P) / N) atTop
        (𝓝 (|p - q| / (1 + |p - q|))) ∧
    |p - q| / (1 + |p - q|) ≤ 1 / 2 := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  set a := 1 + |p - q| with ha
  have ha0 : 0 < a := by positivity
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  have hq0 : 0 ≤ q := hq ▸ measureReal_nonneg
  have hp1 : p ≤ 1 := hp ▸ measureReal_le_one
  have hq1 : q ≤ 1 := hq ▸ measureReal_le_one
  have hb := fun N ↦ integral_leadStop_bounds hX hind hid hval hp hq N
  -- The two bounds divided by `N`.
  have hinvsqrt : Tendsto (fun N : ℕ ↦ (√(N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlow : Tendsto (fun N : ℕ ↦ (1 - √(p + q) * (√(N : ℝ))⁻¹) / a) atTop (𝓝 (1 / a)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := √(p + q))).mul hinvsqrt)).div_const a
    simpa using this
  have hup : Tendsto (fun N : ℕ ↦ (1 + 1 / (N : ℝ)) / a) atTop (𝓝 (1 / a)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_atTop_nhds_zero_nat).div_const a
    simpa using this
  have hbound : Tendsto (fun N : ℕ ↦ (∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P) / N) atTop
      (𝓝 (1 / a)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have hs : √((p + q) * N) = √(p + q) * √(N : ℝ) := Real.sqrt_mul (by positivity) _
      have hsN : √(N : ℝ) * √(N : ℝ) = N := Real.mul_self_sqrt hN'.le
      have hsN0 : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN'
      have h := (hb N).2.2.1
      rw [hs] at h
      rw [le_div_iff₀ hN']
      have key : ∀ s r : ℝ, 0 < s → (1 - r * s⁻¹) / a * (s * s) = (s * s - r * s) / a := by
        intro s r hs
        field_simp
      have hk := key (√(N : ℝ)) (√(p + q)) hsN0
      rw [hsN] at hk
      rw [hk]
      exact h
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h := (hb N).2.2.2
      rw [div_le_iff₀ hN']
      calc ∫ ω, (leadStop N (walk (X · ω)) : ℝ) ∂P ≤ ((N : ℝ) + 1) / a := h
        _ = (1 + 1 / (N : ℝ)) / a * N := by
            field_simp
  refine ⟨hbound, ?_, ?_⟩
  · have := (tendsto_const_nhds (x := (1 : ℝ))).sub hbound
    convert this using 2
    rw [ha]
    field_simp
    ring
  · rw [div_le_iff₀ ha0]
    have : |p - q| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    linarith

end MathlibExt.Probability.Statistics.LeadStop
