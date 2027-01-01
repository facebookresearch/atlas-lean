/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Distributions.Hypergeometric
import MathlibExt.Data.Nat.Choose.HockeyStickConvolution
import MathlibExt.Probability.Statistics.Experiment.Assignment
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grading a benchmark until the verdict is decided

How many questions of a benchmark must be graded before a pass-or-fail verdict is known? A model is
right on $c$ of $N$ questions, $c \le N$, and passes the bar $s$, $1 \le s \le N$, when it is right
on at least $s$ of them. The questions are graded in a uniformly random order, so the set of
positions of the right answers is uniform on the sets of $c$ positions, and the grading stops as
soon as the verdict is decided: after $s$ right answers or $N - s + 1$ wrong ones. The mean number
of questions graded is $s(N + 1)/(c + 1)$ for a model that passes and
$(N - s + 1)(N + 1)/(N - c + 1)$ for a model that fails.

* `IsDecided`: after the first $t$ questions, the verdict at the bar $s$ is decided.
* `decisionTime`: the number of questions graded when the verdict is decided, at most $N$.
* `integral_decisionTime_of_le`: for $c \le N$, $1 \le s \le c$ and a uniform order, the mean
  decision time is $s(N + 1)/(c + 1)$.
* `integral_decisionTime_of_lt`: for $c < s \le N$ and a uniform order, the mean decision time is
  $(N - s + 1)(N + 1)/(N - c + 1)$.
* `measureReal_decisionTime_le`: for $c \le N$, $t \le N$ and a uniform order, the chance that the
  verdict is decided after at most $t$ questions is a sum of hypergeometric chances.
* `integral_decisionTime_majority`: for $c \le N < 2c$ and a uniform order, the winner of $N$
  comparisons of two models without ties, with $c$ wins, is known after
  $(\lfloor N/2 \rfloor + 1)(N + 1)/(c + 1)$ comparisons on average.

**Reading.** For a uniform order and by the two formulas with $N = 1000$ and $s = 600$, a model
right on $650$ questions needs $600 \cdot 1001/651$ graded questions on average, about $923$ of the
$1000$, one right on $900$ needs $600 \cdot 1001/901$, about $667$, and one right on $300$ needs
$401 \cdot 1001/701$, about $573$.

## References

* N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005).
-/

@[expose] public section

namespace MathlibExt.Probability.CurtailedGrading

open MeasureTheory ProbabilityTheory Finset

/-- **Decided verdict.** For $N$ questions graded in the order of their positions $0, \dots, N - 1$,
the set $S$ of positions of the right answers, a bar $s$ and a number $t$ of graded questions, the
verdict at the bar $s$, pass when at least $s$ answers are right, is decided after the first $t$
questions when at least $s$ of them are right or when $N + 1 \le s + w$ for the number $w$ of wrong
answers among them. For $1 \le s \le N$, the latter condition says that at least $N - s + 1$ of them
are wrong. For $s = 0$ or $N < s$, the verdict is decided before any question is graded.

Source: introduced here as notation. -/
def IsDecided {N : ℕ} (s : ℕ) (S : Finset (Fin N)) (t : ℕ) : Prop :=
  s ≤ #{j ∈ S | j.val < t} ∨ N + 1 ≤ s + #{j ∈ Sᶜ | j.val < t}

/-- **Whether the verdict at a bar is decided after a number of questions is decidable.** It
compares two counts of positions with the bar.

Source: introduced here as notation. -/
instance {N : ℕ} (s : ℕ) (S : Finset (Fin N)) : DecidablePred (IsDecided s S) := fun _ => by
  unfold IsDecided; infer_instance

-- the verdict is decided once every question is graded
private lemma isDecided_last {N : ℕ} (s : ℕ) (S : Finset (Fin N)) : IsDecided s S N := by
  unfold IsDecided
  have h1 : #{j ∈ S | j.val < N} = #S := by
    congr 1
    exact filter_true_of_mem fun j _ => j.isLt
  have h2 : #{j ∈ Sᶜ | j.val < N} = N - #S := by
    rw [filter_true_of_mem fun j _ => j.isLt, card_compl, Fintype.card_fin]
  have h3 : #S ≤ N := by simpa using S.card_le_univ
  rw [h1, h2]
  omega

private lemma exists_isDecided {N : ℕ} (s : ℕ) (S : Finset (Fin N)) : ∃ t, IsDecided s S t :=
  ⟨N, isDecided_last s S⟩

/-- **Decision time.** For $N$ questions graded in the order of their positions, the set $S$ of
positions of the right answers and a bar $s$, where the verdict is pass when at least $s$ answers
are right, the least number $t$ of graded questions after which the verdict is decided. The verdict
is decided once all $N$ questions are graded, so the decision time is at most $N$.

Source: introduced here as notation. -/
noncomputable def decisionTime {N : ℕ} (s : ℕ) (S : Finset (Fin N)) : ℕ :=
  @Nat.find (IsDecided s S) _ (by exact exists_isDecided s S)

section Proofs

-- more questions graded keep the verdict decided
private lemma isDecided_mono {N s : ℕ} {S : Finset (Fin N)} {t u : ℕ} (htu : t ≤ u)
    (h : IsDecided s S t) : IsDecided s S u := by
  unfold IsDecided at *
  have h1 : #{j ∈ S | j.val < t} ≤ #{j ∈ S | j.val < u} :=
    card_le_card fun j hi => by
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
  have h2 : #{j ∈ Sᶜ | j.val < t} ≤ #{j ∈ Sᶜ | j.val < u} :=
    card_le_card fun j hi => by
      simp only [mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
  omega

private lemma decisionTime_le_iff {N s : ℕ} {S : Finset (Fin N)} {t : ℕ} :
    decisionTime s S ≤ t ↔ IsDecided s S t := by
  unfold decisionTime
  rw [Nat.find_le_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    exact isDecided_mono hu h
  · intro h
    exact ⟨t, le_rfl, h⟩

-- the decision time counts the questions graded before the verdict is decided
private lemma decisionTime_eq_card {N s : ℕ} (S : Finset (Fin N)) :
    decisionTime s S = #{t ∈ range N | ¬ IsDecided s S t} := by
  have hT : decisionTime s S ≤ N := decisionTime_le_iff.2 (isDecided_last s S)
  have : {t ∈ range N | ¬ IsDecided s S t} = range (decisionTime s S) := by
    ext t
    simp only [mem_filter, mem_range, ← decisionTime_le_iff, not_le]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [this, card_range]

-- the first `t` positions
private def first (N t : ℕ) : Finset (Fin N) := {j | j.val < t}

private lemma card_first {N t : ℕ} (htN : t ≤ N) : #(first N t) = t := by
  rw [first, Fin.card_filter_val_lt, min_eq_right htN]

-- the right and wrong answers among the first `t` questions
private lemma rights_eq {N : ℕ} (S : Finset (Fin N)) (t : ℕ) :
    #{j ∈ S | j.val < t} = #(S ∩ first N t) := by
  congr 1
  ext j
  simp [first]

private lemma wrongs_eq {N : ℕ} (S : Finset (Fin N)) {t : ℕ} (htN : t ≤ N) :
    #{j ∈ Sᶜ | j.val < t} = t - #(S ∩ first N t) := by
  have h : #{j ∈ first N t | j ∈ S} + #{j ∈ first N t | j ∉ S} = #(first N t) :=
    card_filter_add_card_filter_not _
  have e1 : #{j ∈ first N t | j ∈ S} = #(S ∩ first N t) := by
    congr 1
    ext j
    simp [first, and_comm]
  have e2 : #{j ∈ first N t | j ∉ S} = #{j ∈ Sᶜ | j.val < t} := by
    congr 1
    ext j
    simp [first, and_comm]
  rw [card_first htN] at h
  omega

-- the verdict is decided after `t` questions according to the number of right answers among them
private lemma isDecided_iff {N s : ℕ} (S : Finset (Fin N)) {t : ℕ} (htN : t ≤ N) :
    IsDecided s S t ↔ s ≤ #(S ∩ first N t) ∨ N + 1 + #(S ∩ first N t) ≤ s + t := by
  have hk : #(S ∩ first N t) ≤ t := (card_le_card inter_subset_right).trans (card_first htN).le
  unfold IsDecided
  rw [rights_eq, wrongs_eq S htN]
  omega

-- the uniform law on the sets of `c` positions
private noncomputable abbrev unif (N c : ℕ) : Measure (Finset (Fin N)) :=
  Measure.uniformOfFinset (univ.powersetCard c)

private lemma isProbabilityMeasure_unif {N c : ℕ} (hcN : c ≤ N) :
    IsProbabilityMeasure (unif N c) :=
  MathlibExt.Probability.Statistics.Experiment.isProbabilityMeasure_completeRandomization
    (by simpa using hcN)

-- events about the number of right answers among the first positions have hypergeometric chances
private lemma measureReal_card_inter_mem {N c : ℕ} (hcN : c ≤ N) (M : Finset (Fin N))
    (K : Finset ℕ) :
    (unif N c).real {A | #(A ∩ M) ∈ K} = ∑ k ∈ K, hypergeometricReal N #M c k := by
  have hlaw := HasLaw.card_inter_hypergeometric (HasLaw.id (μ := unif N c)) M
    (by simpa using hcN)
  have h := hlaw.measureReal_eq (p := fun k => k ∈ K) (Set.toFinite _).measurableSet
  simp only [id] at h
  rw [h, show {x : ℕ | x ∈ K} = (K : Set ℕ) from rfl, ← sum_measureReal_singleton]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k),
      hypergeometric_apply, ENNReal.toReal_ofReal (hypergeometricReal_nonneg _ _ _ _),
      Fintype.card_fin]

-- events about the number of right answers among the first `t` questions
private lemma measureReal_first {N c : ℕ} (hcN : c ≤ N) {t : ℕ} (htN : t ≤ N) (Q : ℕ → Prop)
    [DecidablePred Q] :
    (unif N c).real {A | Q #(A ∩ first N t)} =
      ∑ k ∈ range (t + 1), if Q k then hypergeometricReal N t c k else 0 := by
  have hset : {A : Finset (Fin N) | Q #(A ∩ first N t)} =
      {A | #(A ∩ first N t) ∈ (range (t + 1)).filter Q} := by
    ext A
    have hk : #(A ∩ first N t) ≤ t :=
      (card_le_card inter_subset_right).trans (card_first htN).le
    simp only [Set.mem_ofPred_eq, mem_filter, mem_range]
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  rw [hset, measureReal_card_inter_mem hcN, card_first htN, sum_filter]

-- the law of the decision time under the uniform law
private lemma unif_decisionTime_le {N c : ℕ} (hcN : c ≤ N) (s : ℕ) {t : ℕ} (htN : t ≤ N) :
    (unif N c).real {A | decisionTime s A ≤ t} =
      ∑ k ∈ range (t + 1), if s ≤ k ∨ N + 1 + k ≤ s + t then hypergeometricReal N t c k else 0 := by
  have hset : {A : Finset (Fin N) | decisionTime s A ≤ t} =
      {A | s ≤ #(A ∩ first N t) ∨ N + 1 + #(A ∩ first N t) ≤ s + t} := by
    ext A
    simp only [Set.mem_ofPred_eq, decisionTime_le_iff, isDecided_iff A htN]
  rw [hset]
  exact measureReal_first hcN htN (fun k => s ≤ k ∨ N + 1 + k ≤ s + t)

-- the mean of the time of the `s`-th right answer, as a double sum of hypergeometric chances
private lemma sum_sum_hypergeometricReal {N c s : ℕ} (hs : 1 ≤ s) (hsc : s ≤ c) (hcN : c ≤ N) :
    ∑ t ∈ range N, ∑ k ∈ range s, hypergeometricReal N t c k = s * (N + 1) / (c + 1) := by
  have hC : (0 : ℝ) < N.choose c := by exact_mod_cast Nat.choose_pos hcN
  have hterm : ∀ t k, k < s → hypergeometricReal N t c k =
      (t.choose k * (N - t).choose (c - k) : ℕ) / (N.choose c : ℝ) := by
    intro t k hk
    simp only [hypergeometricReal, show k ≤ c by omega, ↓reduceIte]
    push_cast
    ring
  have hinner : ∀ k ∈ range s,
      ∑ t ∈ range N, t.choose k * (N - t).choose (c - k) = (N + 1).choose (c + 1) := by
    intro k hk
    rw [mem_range] at hk
    have h := Nat.sum_range_choose_mul_choose_sub N k (c - k)
    rw [sum_range_succ, Nat.sub_self, Nat.choose_eq_zero_of_lt (show 0 < c - k by omega),
      mul_zero, add_zero, show k + (c - k) + 1 = c + 1 by omega] at h
    exact h
  calc ∑ t ∈ range N, ∑ k ∈ range s, hypergeometricReal N t c k
      = ∑ k ∈ range s, ∑ t ∈ range N,
          (t.choose k * (N - t).choose (c - k) : ℕ) / (N.choose c : ℝ) := by
        rw [sum_comm]
        exact sum_congr rfl fun k hk => sum_congr rfl fun t _ => hterm t k (mem_range.1 hk)
    _ = ∑ k ∈ range s, ((N + 1).choose (c + 1) : ℝ) / N.choose c := by
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_div, ← Nat.cast_sum, hinner k hk]
    _ = s * (N + 1) / (c + 1) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        have h := Nat.add_one_mul_choose_eq N c
        have h' : ((N + 1 : ℕ) : ℝ) * N.choose c = (N + 1).choose (c + 1) * (c + 1 : ℕ) := by
          exact_mod_cast h
        push_cast at h'
        field_simp
        linarith [h']

-- the mean decision time of a model that passes, under the uniform law
private lemma integral_unif_of_le {N c s : ℕ} (hcN : c ≤ N) (hs : 1 ≤ s) (hsc : s ≤ c) :
    ∫ A, (decisionTime s A : ℝ) ∂(unif N c) = s * (N + 1) / (c + 1) := by
  have := isProbabilityMeasure_unif hcN
  have hpt : ∀ A : Finset (Fin N), (decisionTime s A : ℝ) =
      ∑ t ∈ range N, {A' : Finset (Fin N) | ¬ IsDecided s A' t}.indicator 1 A := by
    intro A
    rw [decisionTime_eq_card, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases h : IsDecided s A t <;> simp [h, Set.indicator]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun t _ => Integrable.of_finite]
  simp_rw [integral_indicator_one (Set.toFinite _).measurableSet]
  rw [← sum_sum_hypergeometricReal hs hsc hcN]
  refine sum_congr rfl fun t ht => ?_
  have htN : t ≤ N := (mem_range.1 ht).le
  have hset : {A : Finset (Fin N) | ¬ IsDecided s A t} =
      {A | ¬ (s ≤ #(A ∩ first N t) ∨ N + 1 + #(A ∩ first N t) ≤ s + t)} := by
    ext A
    simp only [Set.mem_ofPred_eq, isDecided_iff A htN]
  rw [hset, measureReal_first hcN htN (fun k => ¬ (s ≤ k ∨ N + 1 + k ≤ s + t))]
  -- both sums are the sum over `k ≤ N` of the chances with `k < s`
  have hz : ∀ k, t < k → hypergeometricReal N t c k = 0 := fun k hk => by
    unfold hypergeometricReal
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt hk]
      simp
    · rfl
  have hz' : ∀ k, k < s → N + 1 + k ≤ s + t → hypergeometricReal N t c k = 0 := fun k hk h => by
    unfold hypergeometricReal
    split_ifs
    · rw [Nat.choose_eq_zero_of_lt (show N - t < c - k by omega)]
      simp
    · rfl
  rw [sum_subset (range_subset_range.2 (show t + 1 ≤ N + 1 by omega)) (fun k _ hkt => by
      rw [mem_range] at hkt
      rw [hz k (by omega)]
      simp)]
  have hfil : (range (N + 1)).filter (· < s) = range s := by
    ext k
    simp only [mem_filter, mem_range]
    omega
  rw [← hfil, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hks : k < s
  · by_cases hk2 : N + 1 + k ≤ s + t
    · simp [hks, hk2, hz' k hks hk2]
    · simp [hks, hk2]
  · simp [hks]

-- the verdict on the wrong answers with the complementary bar
private lemma isDecided_compl {N s : ℕ} (hsN : s ≤ N) (S : Finset (Fin N)) (t : ℕ) :
    IsDecided s S t ↔ IsDecided (N - s + 1) Sᶜ t := by
  unfold IsDecided
  rw [compl_compl]
  omega

private lemma decisionTime_compl {N s : ℕ} (hsN : s ≤ N) (S : Finset (Fin N)) :
    decisionTime s S = decisionTime (N - s + 1) Sᶜ := by
  refine le_antisymm ?_ ?_
  · rw [decisionTime_le_iff, isDecided_compl hsN]
    exact decisionTime_le_iff.1 le_rfl
  · rw [decisionTime_le_iff, ← isDecided_compl hsN]
    exact decisionTime_le_iff.1 le_rfl

-- the complement of a uniform set of `c` positions is a uniform set of `N - c` positions
private lemma map_compl_unif {N c : ℕ} (hcN : c ≤ N) :
    (unif N c).map (fun A => Aᶜ) = unif N (N - c) := by
  apply Measure.ext_of_singleton
  intro B
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton B)]
  have hpre : (fun A : Finset (Fin N) => Aᶜ) ⁻¹' {B} = {Bᶜ} := by
    ext A
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl
      rw [compl_compl]
    · rintro rfl
      rw [compl_compl]
  rw [hpre, Measure.uniformOfFinset_apply_singleton, Measure.uniformOfFinset_apply_singleton,
    card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, Nat.choose_symm hcN]
  have hB : #B ≤ N := by simpa using B.card_le_univ
  have hiff : Bᶜ ∈ univ.powersetCard c ↔ B ∈ univ.powersetCard (N - c) := by
    simp only [mem_powersetCard, subset_univ, true_and, card_compl, Fintype.card_fin]
    omega
  by_cases h : B ∈ univ.powersetCard (N - c)
  · simp only [hiff.2 h, h, ↓reduceIte]
  · have h' : Bᶜ ∉ univ.powersetCard c := fun h' => h (hiff.1 h')
    simp only [h', h, ↓reduceIte]

-- the mean decision time of a model that fails, under the uniform law
private lemma integral_unif_of_lt {N c s : ℕ} (hcN : c ≤ N) (hcs : c < s) (hsN : s ≤ N) :
    ∫ A, (decisionTime s A : ℝ) ∂(unif N c) =
      (N - s + 1 : ℕ) * (N + 1) / (N - c + 1 : ℕ) := by
  simp_rw [decisionTime_compl hsN]
  rw [← integral_map (φ := fun A : Finset (Fin N) => Aᶜ)
    (f := fun B => (decisionTime (N - s + 1) B : ℝ)) (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable, map_compl_unif hcN,
    integral_unif_of_le (by omega) (by omega) (by omega)]
  push_cast [show c ≤ N from hcN]
  ring

end Proofs

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N c : ℕ} {S : Ω → Finset (Fin N)}

/-- **For $c \le N$, a bar $1 \le s \le c$ and a uniform order of grading, a model right on $c$ of
$N$ questions, which passes, is known to pass after $s(N + 1)/(c + 1)$ graded questions on
average.** The wrong answers never reach $N - s + 1$, so the decision time is the number of
questions graded up to the $s$-th right answer, and its mean is a double sum of hypergeometric
chances, evaluated by
$\sum_{t \le N} \binom{t}{k} \binom{N - t}{m} = \binom{N + 1}{k + m + 1}$. Let $S$ be a random set
of positions in $\{0, \dots, N - 1\}$, uniform on the sets of $c$ positions under $P$, with
$c \le N$, and let $1 \le s \le c$. Then the mean of the decision time at the bar $s$ is
$s(N + 1)/(c + 1)$.

Source: the mean $s(N + 1)/(c + 1)$ of the number of draws without replacement up to the $s$-th
success among $c$ successes in $N$ items is that of the negative hypergeometric law in N. L.
Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005). Written
here for the decision time of the grading rule, with its proof. -/
theorem integral_decisionTime_of_le
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard c)) P)
    (hcN : c ≤ N) {s : ℕ} (hs : 1 ≤ s) (hsc : s ≤ c) :
    ∫ ω, (decisionTime s (S ω) : ℝ) ∂P = s * (N + 1) / (c + 1) := by
  rw [show (∫ ω, (decisionTime s (S ω) : ℝ) ∂P) =
      ∫ A, (decisionTime s A : ℝ) ∂(unif N c) from
    hS.integral_comp (f := fun A => (decisionTime s A : ℝ))
      (measurable_of_countable _).aestronglyMeasurable]
  exact integral_unif_of_le hcN hs hsc

/-- **For $c < s \le N$ and a uniform order of grading, a model right on $c$ of $N$ questions, which
fails the bar $s$, is known to fail after $(N - s + 1)(N + 1)/(N - c + 1)$ graded questions on
average.** The decision time at the bar $s$ for the right answers is the decision time at the bar
$N - s + 1$ for the wrong answers, which form a uniform set of $N - c$ positions. Let $S$ be a
random set of positions in $\{0, \dots, N - 1\}$, uniform on the sets of $c$ positions under $P$,
with $c < s \le N$. Then the mean of the decision time at the bar $s$ is
$(N - s + 1)(N + 1)/(N - c + 1)$.

Source: this mean is that of the negative hypergeometric law in N. L. Johnson, A. W. Kemp and S.
Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005), for the $(N - s + 1)$-th of the
$N - c$ wrong answers. Derived here: this form and its proof. -/
theorem integral_decisionTime_of_lt
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard c)) P)
    {s : ℕ} (hcs : c < s) (hsN : s ≤ N) :
    ∫ ω, (decisionTime s (S ω) : ℝ) ∂P = (N - s + 1 : ℕ) * (N + 1) / (N - c + 1 : ℕ) := by
  rw [show (∫ ω, (decisionTime s (S ω) : ℝ) ∂P) =
      ∫ A, (decisionTime s A : ℝ) ∂(unif N c) from
    hS.integral_comp (f := fun A => (decisionTime s A : ℝ))
      (measurable_of_countable _).aestronglyMeasurable]
  exact integral_unif_of_lt (hcs.le.trans hsN) hcs hsN

/-- **For $c \le N$, $t \le N$ and a uniform order of grading, the chance that the verdict at a bar
$s$ is decided after at most $t$ questions is the hypergeometric chance that the number $k$ of right
answers among the first $t$ satisfies $s \le k$ or $N + 1 + k \le s + t$.** Among the first $t$
questions, $k$ are right and $t - k$ are wrong, and $k$ has the hypergeometric law. Let $S$ be a
random set of positions in $\{0, \dots, N - 1\}$, uniform on the sets of $c$ positions under $P$,
with $c \le N$, let $s$ be a natural number and $t \le N$. Then the probability that the decision
time at the bar $s$ is at most $t$ is $\sum_{k \le t} h(k)$, where
$h(k) = \binom{t}{k}\binom{N - t}{c - k}/\binom{N}{c}$ when $s \le k$ or $N + 1 + k \le s + t$, and
$h(k) = 0$ otherwise.

Source: the hypergeometric law of the number of marked items in a uniform sample is in N. L.
Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005). Derived
here: this law of the decision time and its proof. -/
theorem measureReal_decisionTime_le
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard c)) P)
    (hcN : c ≤ N) (s : ℕ) {t : ℕ} (htN : t ≤ N) :
    P.real {ω | decisionTime s (S ω) ≤ t} =
      ∑ k ∈ range (t + 1), if s ≤ k ∨ N + 1 + k ≤ s + t then hypergeometricReal N t c k else 0 := by
  rw [hS.measureReal_eq (p := fun A => decisionTime s A ≤ t) (Set.toFinite _).measurableSet]
  exact unif_decisionTime_le hcN s htN

/-- **For $c \le N < 2c$ and a uniform order, the winner of $N$ comparisons of two models without
ties, with $c$ wins, is known after $(\lfloor N/2 \rfloor + 1)(N + 1)/(c + 1)$ comparisons on
average.** It is the mean decision time at the bar $\lfloor N/2 \rfloor + 1 \le c$. Let $S$ be a
random set of positions in $\{0, \dots, N - 1\}$, the comparisons won by the winner, uniform on the
sets of $c$ positions under $P$, with $c \le N < 2c$. Then the mean of the decision time at the bar
$\lfloor N/2 \rfloor + 1$ is $(\lfloor N/2 \rfloor + 1)(N + 1)/(c + 1)$.

Source: derived here, with its proof, from the mean decision time of a model that passes. -/
theorem integral_decisionTime_majority
    (hS : HasLaw S (Measure.uniformOfFinset (univ.powersetCard c)) P) (hcN : c ≤ N)
    (hmaj : N < 2 * c) :
    ∫ ω, (decisionTime (N / 2 + 1) (S ω) : ℝ) ∂P = (N / 2 + 1 : ℕ) * (N + 1) / (c + 1) := by
  exact_mod_cast integral_decisionTime_of_le hS hcN (by omega) (by omega)

end MathlibExt.Probability.CurtailedGrading
