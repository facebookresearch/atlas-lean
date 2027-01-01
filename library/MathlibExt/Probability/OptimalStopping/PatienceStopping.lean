/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.RecordTimes
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.OptimalStopping.Secretary

/-!
# Stop after k evaluations without a new best

A training run is evaluated again and again. It is stopped when $k$ evaluations in a row bring no
new best value ("patience $k$"), and the best evaluation is kept. If the run has in fact stopped
improving, and the evaluations only fluctuate, when does the rule stop, and what does it keep? What
changes when the run still improves? Here the evaluations are $x_0, x_1, \dots$, counted from $0$,
and the evaluation $x_t$ is a new best when it is larger than all earlier ones; a new best is a
record. The rule with patience $k$ stops after $m$ evaluations at the first $m \ge k + 1$ for which
none of the last $k$ evaluations is a new best, and it keeps the evaluation number $m - k$ (index
$m - k - 1$), the last new best.

* `IsNewBest`: the evaluation $x_t$ is larger than every earlier one.
* `setOf_isNewBest_eq_upperRecord`: the sequences in which $x_t$ is a new best form the upper record
  event at $t$.
* `StopsAfter`: after $m \ge k + 1$ evaluations, none of the last $k$ is a new best.
* `FirstStop`: the rule with patience $k$ stops after exactly $m$ evaluations.
* `IsExchangeableWithoutTies`: the law of the evaluations does not change when two of them are
  exchanged, and two of them are equal with probability $0$.
* `largest_equally_likely`: under such a law, the largest of the first $m$ evaluations is at each of
  the $m$ places with probability $1/m$.
* `first_stop_iff_largest`: for evaluations without ties, the rule stops after exactly $m$
  evaluations only if the largest of the first $m$ is the evaluation number $m - k$, and for
  $k + 1 \le m \le 2k + 1$ exactly then; so what is kept is the largest of all evaluations made.
* `first_stop_probability`: under such a law, the rule stops after exactly $m$ evaluations with
  probability $1/m$ for $k + 1 \le m \le 2k + 1$ and at most $1/m$ for every $m$, it stops within
  $2k + 1$ evaluations with probability $\sum_{m=k+1}^{2k+1} 1/m \ge \log 2$, and this sum tends to
  $\log 2$.
* `rising_curve_stops_later`: adding a curve that does not fall can only delay every stop, and
  adding one that does not rise can only bring it forward; so the probability of stopping within
  $2k + 1$ evaluations is at most the sum above in the first case and at least it in the second.
* `iid_exchangeable_without_ties`: independent evaluations with one law that gives probability $0$
  to every point satisfy the hypothesis on the law.

**Reading.** When nothing improves any more, in the sense that the law of the evaluations does not
change when two of them are exchanged and there are no ties, the rule stops within $2k + 1$
evaluations with probability $\sum_{m=k+1}^{2k+1} 1/m$: $5/6$ for $k = 1$, $47/60$ for $k = 2$, and
tending to $\log 2$. What is kept is the largest of all evaluations made. For evaluations of this
kind plus a curve that does not fall, the same number is an upper bound on the probability of
stopping within $2k + 1$ evaluations, and for a curve that does not rise a lower bound. Not claimed:
the best patience, the law of the stop after $2k + 1$ evaluations, ties, evaluations with memory, or
how much the kept value is above a typical one.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019, Example
  2.3.10, pp. 72–73 (not read; unverified), for the upper record event, the uniform relative order
  and the probability that an evaluation is a record.
* A. Rényi, *Théorie des éléments saillants d'une suite d'observations*, Ann. Fac. Sci. Univ.
  Clermont-Ferrand 8 (1962), 7–13 (not read; unverified).
-/

@[expose] public section

open MeasureTheory Filter Topology Finset

namespace MathlibExt.Probability.PatienceStopping

/-- **New best.** For real evaluations $x_0, x_1, \dots$ and an index $t$, the evaluation $x_t$ is a
new best when $x_s < x_t$ for every $s < t$; in particular $x_0$ is a new best.

Source: the upper record event of R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge
University Press, 2019, Example 2.3.10, p. 72 (not read; unverified), as in A. Rényi, *Théorie des
éléments saillants d'une suite d'observations*, Ann. Fac. Sci. Univ. Clermont-Ferrand 8 (1962), 7–13
(not read; unverified). -/
def IsNewBest (x : ℕ → ℝ) (t : ℕ) : Prop := ∀ s < t, x s < x t

/-- **The sequences in which evaluation $x_t$ is a new best are those whose coordinates have an
upper record at $t$.** For an index $t$, the set of real sequences $x = (x_0, x_1, \dots)$ in which
$x_s < x_t$ for every $s < t$ is the upper record event at $t$ of the coordinate process $j \mapsto
x_j$: the set of sequences whose observation number $t + 1$ strictly exceeds each of the first $t$
observations. For $t = 0$ both sets are all sequences.

Source: derived here. The upper record event is that of R. Durrett, *Probability: Theory and
Examples*, 5th ed., Cambridge University Press, 2019, Example 2.3.10, p. 72 (not read;
unverified). -/
theorem setOf_isNewBest_eq_upperRecord (t : ℕ) :
    {x : ℕ → ℝ | IsNewBest x t} = ProbabilityTheory.upperRecord (fun j x ↦ x j) t := rfl

/-- **The last $k$ of $m$ evaluations bring no new best.** For an integer $k \ge 0$, real
evaluations $x_0, x_1, \dots$ and an integer $m$, this holds when $m \ge k + 1$ and none of
$x_{m-k}, \dots, x_{m-1}$ is a new best.

Source: introduced here. -/
def StopsAfter (k : ℕ) (x : ℕ → ℝ) (m : ℕ) : Prop :=
  k + 1 ≤ m ∧ ∀ t, m - k ≤ t → t < m → ¬IsNewBest x t

/-- **The rule with patience $k$ stops after exactly $m$ evaluations.** For an integer $k \ge 0$ and
real evaluations $x_0, x_1, \dots$, this holds when $m$ is the first integer such that $m \ge k + 1$
and none of $x_{m-k}, \dots, x_{m-1}$ is a new best.

Source: introduced here. -/
def FirstStop (k : ℕ) (x : ℕ → ℝ) (m : ℕ) : Prop :=
  StopsAfter k x m ∧ ∀ m' < m, ¬StopsAfter k x m'

/-- **Exchangeable evaluations without ties.** A measure $P$ on sequences $(x_t)_{t \ge 0}$ of reals
has this property when exchanging two places $i$ and $j$ does not change $P$, and $P(x_i = x_j) = 0$
for all $i \ne j$.

Source: introduced here. -/
def IsExchangeableWithoutTies (P : Measure (ℕ → ℝ)) : Prop :=
  (∀ i j, P.map (fun x ↦ x ∘ Equiv.swap i j) = P) ∧ ∀ i j, i ≠ j → P {x | x i = x j} = 0

/-! ### When the rule stops -/

-- The strict largest of the first `m` evaluations is a new best.
private theorem isNewBest_of_largest {x : ℕ → ℝ} {m j : ℕ}
    (hj : ∀ i < m, i ≠ j → x i < x j) (hjm : j < m) : IsNewBest x j :=
  fun s hs ↦ hj s (hs.trans hjm) hs.ne

-- After the strict largest of the first `m`, no evaluation before `m` is a new best.
private theorem not_isNewBest_of_largest {x : ℕ → ℝ} {m j t : ℕ}
    (hj : ∀ i < m, i ≠ j → x i < x j) (hjt : j < t) (htm : t < m) : ¬IsNewBest x t :=
  fun h ↦ lt_asymm (h j hjt) (hj t htm hjt.ne')

-- Without ties among the first `m ≥ 1` evaluations, one of them is the strict largest.
private theorem exists_largest {x : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hx : ∀ i < m, ∀ j < m, i ≠ j → x i ≠ x j) : ∃ j < m, ∀ i < m, i ≠ j → x i < x j := by
  obtain ⟨j, hj, hmax⟩ := (range m).exists_max_image x ⟨0, mem_range.2 (by omega)⟩
  refine ⟨j, mem_range.1 hj, fun i hi hij ↦ ?_⟩
  exact lt_of_le_of_ne (hmax i (mem_range.2 hi)) (hx i hi j (mem_range.1 hj) hij)

/-- **For real evaluations without ties among the first $m$, the rule with patience $k$ stops after
exactly $m$ evaluations only if the largest of the first $m$ is the evaluation number $m - k$, and,
when $k + 1 \le m \le 2k + 1$, exactly then.** Evaluations are real numbers $x_0, x_1, x_2, \dots$,
counted from $0$; the evaluation $x_t$ is a new best when $x_s < x_t$ for every $s < t$, so $x_0$ is
one. For an integer $k \ge 0$, the rule with patience $k$ stops after $m$ evaluations, at the first
$m \ge k + 1$ such that none of $x_{m-k}, \dots, x_{m-1}$ is a new best. Let $m$ be an integer such
that $x_0, \dots, x_{m-1}$ are pairwise different. Then:

1. if the rule stops after exactly $m$ evaluations, then $m \ge k + 1$ and $x_{m-k-1}$ is the
   largest of $x_0, \dots, x_{m-1}$;
2. if $k + 1 \le m \le 2k + 1$, the rule stops after exactly $m$ evaluations if and only if
   $x_{m-k-1}$ is the largest of $x_0, \dots, x_{m-1}$.

Source: derived here. -/
theorem first_stop_iff_largest {k m : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i < m, ∀ j < m, i ≠ j → x i ≠ x j) :
    (FirstStop k x m → k + 1 ≤ m ∧ ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1)) ∧
    (k + 1 ≤ m → m ≤ 2 * k + 1 →
      (FirstStop k x m ↔ ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1))) := by
  have hfwd : FirstStop k x m → k + 1 ≤ m ∧ ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1) := by
    rintro ⟨⟨hkm, hwin⟩, hmin⟩
    refine ⟨hkm, ?_⟩
    obtain ⟨j, hjm, hj⟩ := exists_largest (by omega) hx
    have hjk : j < m - k := by
      by_contra h
      exact hwin j (by omega) hjm (isNewBest_of_largest hj hjm)
    have hjeq : j = m - k - 1 := by
      by_contra hne
      refine hmin (m - 1) (by omega) ⟨by omega, fun t ht1 ht2 ↦ ?_⟩
      exact not_isNewBest_of_largest hj (by omega) (by omega)
    rw [← hjeq]
    exact hj
  refine ⟨hfwd, fun hkm hm2 ↦ ⟨fun h ↦ (hfwd h).2, fun hj ↦ ?_⟩⟩
  refine ⟨⟨hkm, fun t ht1 ht2 ↦ not_isNewBest_of_largest hj (by omega) ht2⟩, ?_⟩
  rintro m' hm' ⟨hkm', hwin'⟩
  exact hwin' (m - k - 1) (by omega) (by omega) (isNewBest_of_largest hj (by omega))

/-! ### Measurability -/

-- The places where the first `m` evaluations are all below the one at `j`.
private theorem measurableSet_largest (m j : ℕ) :
    MeasurableSet {x : ℕ → ℝ | ∀ i < m, i ≠ j → x i < x j} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

-- The evaluations at `t` that are new bests.
private theorem measurableSet_isNewBest (t : ℕ) : MeasurableSet {x : ℕ → ℝ | IsNewBest x t} := by
  simp only [IsNewBest, Set.ofPred_forall]
  exact MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply s) (measurable_pi_apply t)

-- The sequences for which the rule may stop after `m` evaluations.
private theorem measurableSet_stopsAfter (k m : ℕ) :
    MeasurableSet {x : ℕ → ℝ | StopsAfter k x m} := by
  simp only [StopsAfter, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.iInter fun t ↦ MeasurableSet.iInter fun _ ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_isNewBest t).compl)
  by_cases h : k + 1 ≤ m <;> simp [h]

-- The sequences for which the rule stops after exactly `m` evaluations.
private theorem measurableSet_firstStop (k m : ℕ) :
    MeasurableSet {x : ℕ → ℝ | FirstStop k x m} := by
  simp only [FirstStop, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_stopsAfter k m).inter (MeasurableSet.iInter fun m' ↦
    MeasurableSet.iInter fun _ ↦ (measurableSet_stopsAfter k m').compl)

/-! ### The place of the largest -/

-- Without ties almost surely, all evaluations are pairwise different almost surely.
private theorem ae_pairwise_ne {P : Measure (ℕ → ℝ)} (hP : IsExchangeableWithoutTies P) :
    ∀ᵐ x ∂P, ∀ i j, i ≠ j → x i ≠ x j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
  · have h0 := hP.2 i j hij
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx _
    exact hx

-- Swapping two places below `m` moves the largest from one place to the other.
private theorem largest_swap {m j j' : ℕ} (hj : j < m) (hj' : j' < m) (x : ℕ → ℝ) :
    (∀ i < m, i ≠ j' → x i < x j') ↔
      (∀ i < m, i ≠ j → (x ∘ Equiv.swap j j') i < (x ∘ Equiv.swap j j') j) := by
  have hlt : ∀ i < m, Equiv.swap j j' i < m := by
    intro i hi
    rw [Equiv.swap_apply_def]
    split_ifs <;> assumption
  constructor
  · intro h i hi hij
    simp only [Function.comp, Equiv.swap_apply_left]
    refine h _ (hlt i hi) fun he ↦ hij ?_
    have := congrArg (Equiv.swap j j') he
    rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
  · intro h i hi hij
    have h1 := h (Equiv.swap j j' i) (hlt i hi) (fun he ↦ hij (by
      have := congrArg (Equiv.swap j j') he
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this))
    simpa only [Function.comp, Equiv.swap_apply_self, Equiv.swap_apply_left] using h1

/-- **Under a law of evaluations that does not change when two of them are exchanged and that has no
ties, the largest of the first $m$ evaluations is at each of the $m$ places with probability
$1/m$.** Let $P$ be a law of evaluations $(x_t)_{t \ge 0}$ that does not change when two of them are
exchanged, and under which any two of them are different with probability $1$ (for instance
independent evaluations with one law that gives probability $0$ to every point). Then for all
integers $j < m$, the probability that $x_j > x_i$ for every $i < m$ with $i \ne j$ is $1/m$.

Source: for independent evaluations with one law that gives probability $0$ to every point, the
statement for every $j < m$ also follows (not formalized) from the uniform law of the relative order
of the first $m$ evaluations, part (a) of R. Durrett, *Probability: Theory and Examples*, 5th ed.,
Cambridge University Press, 2019, Example 2.3.10, pp. 72–73 (not read; unverified), whose case $j =
m - 1$, the probability $1/m$ that evaluation number $m$ is a new best, is the record probability of
the same example. Derived here: the statement for every exchangeable law without ties, with its
proof. -/
theorem largest_equally_likely {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    (hP : IsExchangeableWithoutTies P) {m j : ℕ} (hj : j < m) :
    P.real {x | ∀ i < m, i ≠ j → x i < x j} = 1 / m := by
  set A : ℕ → Set (ℕ → ℝ) := fun j ↦ {x | ∀ i < m, i ≠ j → x i < x j} with hA
  -- all places below `m` have the same probability
  have hsame : ∀ j' < m, P.real (A j') = P.real (A j) := by
    intro j' hj'
    have hpre : A j' = (fun x ↦ x ∘ Equiv.swap j j') ⁻¹' A j := by
      ext x
      exact largest_swap hj hj' x
    have hmeas : Measurable fun x : ℕ → ℝ ↦ x ∘ Equiv.swap j j' :=
      Measurable.of_eval fun i ↦ measurable_pi_apply _
    rw [hpre, measureReal_def, measureReal_def, ← Measure.map_apply hmeas
      (measurableSet_largest m j), hP.1 j j']
  -- the events are disjoint and cover almost everything
  have hdisj : Set.PairwiseDisjoint (↑(range m)) A := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun x hxa hxb ↦ ?_
    exact lt_asymm (hxa b (mem_range.1 hb) hab.symm) (hxb a (mem_range.1 ha) hab)
  have hcover : P.real (⋃ j' ∈ range m, A j') = 1 := by
    have hfull : (⋃ j' ∈ range m, A j') =ᵐ[P] (Set.univ : Set (ℕ → ℝ)) := by
      rw [ae_eq_univ, measure_eq_zero_iff_ae_notMem]
      filter_upwards [ae_pairwise_ne hP] with x hxd
      simp only [Set.mem_compl_iff, not_not]
      obtain ⟨j', hj'm, hj'⟩ := exists_largest (m := m) (by omega) fun i _ j _ hij ↦ hxd i j hij
      exact Set.mem_biUnion (mem_range.2 hj'm) hj'
    rw [measureReal_congr hfull, probReal_univ]
  rw [measureReal_biUnion_finset hdisj (fun j' _ ↦ measurableSet_largest m j')] at hcover
  rw [sum_congr rfl fun j' hj' ↦ hsame j' (mem_range.1 hj'), sum_const, card_range,
    nsmul_eq_mul] at hcover
  have hm : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  field_simp
  linarith

/-! ### Stopping probabilities -/

-- A stop within `n` evaluations is a first stop at some `m` with `k + 1 ≤ m ≤ n`.
private theorem stopsWithin_eq (k n : ℕ) :
    {x : ℕ → ℝ | ∃ m ≤ n, StopsAfter k x m} = ⋃ m ∈ Icc (k + 1) n, {x | FirstStop k x m} := by
  classical
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc, exists_prop]
  constructor
  · rintro ⟨m, hmn, hm⟩
    have hex : ∃ m, StopsAfter k x m := ⟨m, hm⟩
    refine ⟨Nat.find hex, ⟨(Nat.find_spec hex).1, (Nat.find_min' hex hm).trans hmn⟩,
      Nat.find_spec hex, fun m' hm' ↦ Nat.find_min hex hm'⟩
  · rintro ⟨m, ⟨-, hmn⟩, hm⟩
    exact ⟨m, hmn, hm.1⟩

-- Two first stops are equal.
private theorem firstStop_disjoint (k : ℕ) :
    Set.PairwiseDisjoint (↑(Icc (k + 1) (2 * k + 1))) fun m ↦ {x : ℕ → ℝ | FirstStop k x m} := by
  intro a _ b _ hab
  refine Set.disjoint_left.2 fun x ha hb ↦ ?_
  rcases lt_or_gt_of_ne hab with h | h
  · exact hb.2 a h ha.1
  · exact ha.2 b h hb.1

-- `∑_{m=k+1}^{2k+1} 1/m` is the harmonic tail `∑_{j=k+1}^{2k+1} 1/j`.
private theorem window_sum_eq (k : ℕ) :
    ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m =
      MathlibExt.Probability.Secretary.harmonicTail (2 * k + 2) (k + 1) := by
  rw [MathlibExt.Probability.Secretary.harmonicTail, show 2 * k + 2 = (2 * k + 1) + 1 by ring,
    Finset.Ico_add_one_right_eq_Icc]

/-- **Under a law of evaluations that does not change when two of them are exchanged and that has no
ties, the rule with patience $k$ stops after exactly $m$ evaluations with probability $1/m$ for
$k + 1 \le m \le 2k + 1$ and at most $1/m$ for every $m$, and within $2k + 1$ evaluations with
probability $\sum_{m=k+1}^{2k+1} 1/m$, which is at least $\log 2$ and tends to $\log 2$.**
Evaluations are real numbers $x_0, x_1, x_2, \dots$, counted from $0$; the evaluation $x_t$ is a new
best when $x_s < x_t$ for every $s < t$, so $x_0$ is one. For an integer $k \ge 0$, the rule with
patience $k$ stops after $m$ evaluations, at the first $m \ge k + 1$ such that none of
$x_{m-k}, \dots, x_{m-1}$ is a new best. Let $P$ be a law of evaluations $(x_t)_{t \ge 0}$ that does
not change when two of them are exchanged, and under which any two of them are different with
probability $1$ (for instance independent evaluations with one law that gives probability $0$ to
every point). Then:

1. for $k + 1 \le m \le 2k + 1$, the rule stops after exactly $m$ evaluations with probability
   $1/m$;
2. for every $m$, it stops after exactly $m$ evaluations with probability at most $1/m$ (for $m = 0$
   both sides are $0$, with $1/0 = 0$);
3. it stops within $2k + 1$ evaluations with probability $\sum_{m=k+1}^{2k+1} 1/m$;
4. $\log 2 \le \sum_{m=k+1}^{2k+1} 1/m$ for every $k$, and the sum tends to $\log 2$ as
   $k \to \infty$.

Source: derived here. -/
theorem first_stop_probability {P : Measure (ℕ → ℝ)} [IsProbabilityMeasure P]
    (hP : IsExchangeableWithoutTies P) (k : ℕ) :
    (∀ m, k + 1 ≤ m → m ≤ 2 * k + 1 → P.real {x | FirstStop k x m} = 1 / m) ∧
    (∀ m, P.real {x | FirstStop k x m} ≤ 1 / m) ∧
    P.real {x | ∃ m ≤ 2 * k + 1, StopsAfter k x m} =
      ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m ∧
    Real.log 2 ≤ ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m ∧
    Tendsto (fun k : ℕ ↦ ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m) atTop
      (𝓝 (Real.log 2)) := by
  have hexact : ∀ m, k + 1 ≤ m → m ≤ 2 * k + 1 → P.real {x | FirstStop k x m} = 1 / m := by
    intro m hkm hm2
    have heq : {x : ℕ → ℝ | FirstStop k x m} =ᵐ[P]
        {x | ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1)} := by
      refine Filter.eventuallyEqSet_iff.2 ?_
      filter_upwards [ae_pairwise_ne hP] with x hxd
      exact (first_stop_iff_largest fun i _ j _ hij ↦ hxd i j hij).2 hkm hm2
    rw [measureReal_congr heq, largest_equally_likely hP (by omega)]
  -- the harmonic bounds
  have hlow : ∀ k : ℕ, Real.log 2 ≤ ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m := by
    intro k
    rw [window_sum_eq]
    have h := MathlibExt.Probability.Secretary.log_sub_log_le_harmonicTail
      (n := 2 * k + 2) (r := k + 1) (by omega) (by omega)
    have h2 : Real.log ((2 * k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) = Real.log 2 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1
      push_cast
      field_simp
    linarith
  refine ⟨hexact, fun m ↦ ?_, ?_, hlow k, ?_⟩
  · by_cases hkm : k + 1 ≤ m
    · have hle : {x : ℕ → ℝ | FirstStop k x m} ≤ᵐ[P]
          {x | ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1)} := by
        filter_upwards [ae_pairwise_ne hP] with x hxd hx
        exact ((first_stop_iff_largest fun i _ j _ hij ↦ hxd i j hij).1 hx).2
      calc P.real {x | FirstStop k x m}
          ≤ P.real {x | ∀ i < m, i ≠ m - k - 1 → x i < x (m - k - 1)} := by
            rw [measureReal_def, measureReal_def]
            exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hle)
        _ = 1 / m := largest_equally_likely hP (by omega)
    · have hempty : {x : ℕ → ℝ | FirstStop k x m} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h ↦ hkm h.1.1
      rw [hempty, measureReal_empty]
      positivity
  · rw [stopsWithin_eq, measureReal_biUnion_finset (firstStop_disjoint k)
      (fun m _ ↦ measurableSet_firstStop k m)]
    exact sum_congr rfl fun m hm ↦ hexact m (mem_Icc.1 hm).1 (mem_Icc.1 hm).2
  · -- squeeze between `log 2` and `log (2k+1) - log k = log (2 + 1/k)`
    have hup : ∀ k : ℕ, 1 ≤ k → ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m ≤
        Real.log (2 + 1 / (k : ℝ)) := by
      intro k hk
      rw [window_sum_eq]
      have h := MathlibExt.Probability.Secretary.harmonicTail_le_log_sub_log
        (n := 2 * k + 2) (r := k + 1) (by omega) (by omega)
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      have h2 : Real.log (((2 * k + 2 : ℕ) : ℝ) - 1) - Real.log (((k + 1 : ℕ) : ℝ) - 1) =
          Real.log (2 + 1 / (k : ℝ)) := by
        have e1 : ((2 * k + 2 : ℕ) : ℝ) - 1 = 2 * k + 1 := by push_cast; ring
        have e2 : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
        rw [e1, e2, ← Real.log_div (by positivity) hk'.ne']
        congr 1
        field_simp
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ Real.log (2 + 1 / (k : ℝ))) atTop (𝓝 (Real.log 2)) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 + 1 / (k : ℝ)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact (Real.continuousAt_log (by norm_num)).tendsto.comp h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall hlow) ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact hup k hk

/-! ### Curves that do not fall, or do not rise -/

/-- **Adding a curve that does not fall can only delay every stop of the rule with patience $k$, and
adding one that does not rise can only bring it forward; under a law of evaluations that does not
change when two of them are exchanged and that has no ties, the rule then stops within $2k + 1$
evaluations with probability at most, respectively at least, $\sum_{m=k+1}^{2k+1} 1/m$.**
Evaluations are real numbers $x_0, x_1, x_2, \dots$, counted from $0$; the evaluation $x_t$ is a new
best when $x_s < x_t$ for every $s < t$, so $x_0$ is one. For an integer $k \ge 0$, the rule with
patience $k$ stops after $m$ evaluations, at the first $m \ge k + 1$ such that none of
$x_{m-k}, \dots, x_{m-1}$ is a new best. Let $f$ be a real function on the indices and
$y_t = x_t + f(t)$. Then:

1. if $f$ is nondecreasing, whenever the last $k$ of $m \ge k + 1$ values of $y$ bring no new best,
   the same holds for $x$;
2. if $f$ is nonincreasing, whenever the last $k$ of $m \ge k + 1$ values of $x$ bring no new best,
   the same holds for $y$;
3. for every law $P$ of $(x_t)$ that does not change when two evaluations are exchanged and under
   which any two of them are different with probability $1$, the probability that the rule stops
   within $2k + 1$ evaluations of $y$ is at most $\sum_{m=k+1}^{2k+1} 1/m$ if $f$ is nondecreasing,
   and at least this sum if $f$ is nonincreasing.

Source: derived here. -/
theorem rising_curve_stops_later (k : ℕ) {f : ℕ → ℝ} :
    (Monotone f → ∀ x m, StopsAfter k (fun t ↦ x t + f t) m → StopsAfter k x m) ∧
    (Antitone f → ∀ x m, StopsAfter k x m → StopsAfter k (fun t ↦ x t + f t) m) ∧
    ∀ P : Measure (ℕ → ℝ), IsProbabilityMeasure P → IsExchangeableWithoutTies P →
      (Monotone f → P.real {x | ∃ m ≤ 2 * k + 1, StopsAfter k (fun t ↦ x t + f t) m} ≤
        ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m) ∧
      (Antitone f → ∑ m ∈ Icc (k + 1) (2 * k + 1), (1 : ℝ) / m ≤
        P.real {x | ∃ m ≤ 2 * k + 1, StopsAfter k (fun t ↦ x t + f t) m}) := by
  have hup : Monotone f → ∀ x m, StopsAfter k (fun t ↦ x t + f t) m → StopsAfter k x m := by
    intro hf x m ⟨hkm, hwin⟩
    refine ⟨hkm, fun t ht1 ht2 hnew ↦ hwin t ht1 ht2 fun s hs ↦ ?_⟩
    linarith [hnew s hs, hf hs.le]
  have hdown : Antitone f → ∀ x m, StopsAfter k x m → StopsAfter k (fun t ↦ x t + f t) m := by
    intro hf x m ⟨hkm, hwin⟩
    refine ⟨hkm, fun t ht1 ht2 hnew ↦ hwin t ht1 ht2 fun s hs ↦ ?_⟩
    linarith [hnew s hs, hf hs.le]
  refine ⟨hup, hdown, fun P _ hP ↦ ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩⟩
  · rw [← (first_stop_probability hP k).2.2.1]
    exact measureReal_mono fun x ⟨m, hmn, hm⟩ ↦ ⟨m, hmn, hup hf x m hm⟩
  · rw [← (first_stop_probability hP k).2.2.1]
    exact measureReal_mono fun x ⟨m, hmn, hm⟩ ↦ ⟨m, hmn, hdown hf x m hm⟩

/-! ### Independent evaluations with one law without atoms -/

/-- **Independent evaluations with one law that gives probability $0$ to every point form a law that
does not change when two of them are exchanged and that has no ties.** Let $\nu$ be a probability
law on $\mathbb{R}$ with $\nu(\{a\}) = 0$ for every real $a$, and let $P$ be the law of independent
evaluations $x_0, x_1, \dots$ with law $\nu$ each. Then exchanging two places $i$ and $j$ does not
change $P$, and $P(x_i = x_j) = 0$ for all $i \ne j$.

Source: derived here. -/
theorem iid_exchangeable_without_ties (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    IsExchangeableWithoutTies (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · have h := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν)
      (Equiv.swap i j).injective
    exact h
  · have h := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ ↦ ν) hij
    have hmeas : Measurable fun x : ℕ → ℝ ↦ (x i, x j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hpre : {x : ℕ → ℝ | x i = x j} = (fun x ↦ (x i, x j)) ⁻¹' Set.diagonal ℝ := by
      ext x; simp [Set.mem_diagonal_iff]
    rw [hpre, ← Measure.map_apply hmeas measurableSet_diagonal, h,
      Measure.prod_apply measurableSet_diagonal]
    have : ∀ a : ℝ, ν (Prod.mk a ⁻¹' Set.diagonal ℝ) = 0 := by
      intro a
      have : Prod.mk a ⁻¹' Set.diagonal ℝ = {a} := by ext b; simp [Set.mem_diagonal_iff, eq_comm]
      rw [this, measure_singleton]
    simp [this]

end MathlibExt.Probability.PatienceStopping
