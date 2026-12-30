/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# The probability that all steps are right

A checker gives every step of a solution a probability of being right. How likely is the whole
solution to be right: the product of the scores, the smallest score, or something else? Here step
$i$ is right on a measurable event $E_i$ of a probability space, with probability $p_i = P(E_i)$,
and the solution is right when all $n$ steps are right.

* `conjunction_bounds`: for $n \ge 1$ measurable events on a probability space,
  $\max(0, 1 - \sum_i (1 - p_i)) \le P(E_0 \cap \dots \cap E_{n-1}) \le \min_i p_i$.
* `every_value_possible`: for $n \ge 1$, numbers $p_i \le 1$ and every $v \ge 0$ with
  $1 - \sum_i (1 - p_i) \le v \le \min_i p_i$, there are measurable subsets $E_i$ of $\mathbb{R}$,
  under Lebesgue measure restricted to $[0, 1)$, of probabilities $p_i$, whose intersection has
  probability $v$.
* `independent_or_nested`: independent events give the product of their probabilities. For $n \ge 1$
  and $E_{i+1} \subseteq E_i$ the intersection is $E_{n-1}$ under any measure; under a probability
  measure its probability is the smallest of the $P(E_i)$.
* `either_order`: for $n \ge 1$, $0 \le p$ and $p^n < q < p$, on the product of $n$ copies of
  $[0, 1)$ with Lebesgue measure there are $n$ independent events of probability $p$ whose
  intersection is less likely than an event of probability $q$, and $n$ equal events of probability
  $p$ whose intersection is more likely.
* `chain_rule`: for measurable events on a probability space, $P(E_0 \cap \dots \cap E_{n-1})$ is
  the product of the conditional probabilities of each $E_i$ given all the events before it.

**Reading.** The marginal scores of the individual steps permit every value in the closed interval
from $\max(0, 1 - \sum_i (1 - p_i))$ to $\min_i p_i$ for the probability that all steps are right:
neither the product nor the smallest score is right in general. Two solutions can be ordered either
way: for $p = 9/10$, $n = 10$ and $q = 4/5$ one has $p^n < q < p$ ($p^n \approx 0.349$, computed,
not formalized). The two cases have identical lists of marginal scores but opposite strict rankings
by probability of success; hence no deterministic rule using only these scores can always rank the
two solutions correctly (this consequence is not separately formalized). The product is exact for
independent steps, and the smallest score for steps that are right or wrong together or nested. If
the checker is asked instead for the probability that a step is right given that all steps before it
are right, the product of these scores is exact for every dependence. For a fixed probability law
and fixed preceding events, appending another step cannot increase this product, since the new
factor belongs to $[0, 1]$ (not separately formalized). For three steps with $p_i = 1/2$ the
probability that all are right can be any number in $[0, 1/2]$, and it is $1/8$ for independent
steps. Not claimed: that a checker's scores are such probabilities, steps whose errors cancel, or
how to learn the scores.

## References

* The Mines Paris course CDIS (Boisgérault et al., CC BY-NC-SA 4.0), CDIS P.I, id 5 (elementary
  properties of a probability), items 1, 2 and 4 (not read; unverified).
* Karlin and Peres, [*Game Theory,
  Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016
  edition, Exercise 4.15, pp. 96–97 (not read; unverified): a response threshold when two firms are
  sampled independently. The library rewrites the Fréchet bounds for two events of common
  probability as bounds on savings and proves the range for arbitrary dependence.
* NIST/SEMATECH *e-Handbook of Statistical Methods*, §§8.1.8.2–3 (not read; unverified).
* M. Fréchet, *Généralisation du théorème des probabilités totales*, Fund. Math. 25 (1935), 379–387
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.ConjunctionOfSteps

open Finset MeasureTheory ProbabilityTheory

/-- **For measurable events $E_0, \dots, E_{n-1}$ on a probability space, with probabilities
$p_i = P(E_i)$, the probability that all of them happen is at least $\max(0, 1 - \sum_i (1 - p_i))$
and at most every $p_i$.** Let $P$ be a probability measure and $E_0, \dots, E_{n-1}$ measurable
events, $n \ge 0$.

1. $\max\bigl(0, 1 - \sum_{i < n} (1 - P(E_i))\bigr) \le P(E_0 \cap \dots \cap E_{n-1})$.
2. $P(E_0 \cap \dots \cap E_{n-1}) \le P(E_i)$ for every $i < n$.

For $n = 0$ the intersection is the whole space, of probability $1$.

Source: derived here, except that item 2 is a case of monotonicity, and item 1 follows from
nonnegativity, the complement formula and Boole's inequality in the Mines Paris course CDIS
(Boisgérault et al., CC BY-NC-SA 4.0), CDIS P.I, id 5 (elementary properties of a probability),
items 1, 2 and 4 (not read; unverified). For two events of common probability $p$, the corresponding
range of joint laws is already obtained in the library by rewriting the Fréchet bounds as bounds on
savings in a sampling problem motivated by Karlin and Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016
edition, Exercise 4.15, pp. 96–97 (not read; unverified). -/
theorem conjunction_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (E : ℕ → Set Ω) (n : ℕ) (hE : ∀ i < n, MeasurableSet (E i)) :
    max 0 (1 - ∑ i ∈ range n, (1 - P.real (E i))) ≤ P.real (⋂ i ∈ range n, E i) ∧
    ∀ i < n, P.real (⋂ j ∈ range n, E j) ≤ P.real (E i) := by
  refine ⟨max_le measureReal_nonneg ?_, fun i hi =>
    measureReal_mono (Set.biInter_subset_of_mem (mem_range.2 hi))⟩
  have hm : MeasurableSet (⋂ i ∈ range n, E i) :=
    Finset.measurableSet_biInter _ fun i hi => hE i (mem_range.1 hi)
  have hc : (⋂ i ∈ range n, E i)ᶜ = ⋃ i ∈ range n, (E i)ᶜ := by
    simp only [Set.compl_iInter]
  have h1 := probReal_compl_eq_one_sub (μ := P) hm
  have h2 := measureReal_biUnion_finset_le (μ := P) (range n) (fun i => (E i)ᶜ)
  rw [← hc, h1] at h2
  have h3 : ∑ i ∈ range n, P.real (E i)ᶜ = ∑ i ∈ range n, (1 - P.real (E i)) :=
    sum_congr rfl fun i hi => probReal_compl_eq_one_sub (hE i (mem_range.1 hi))
  linarith

/-- **For $n \ge 1$ numbers $p_0, \dots, p_{n-1} \le 1$ and every $v \ge 0$ with
$1 - \sum_i (1 - p_i) \le v \le p_i$ for every $i$, there are measurable subsets $E_i$ of
$\mathbb{R}$, under Lebesgue measure restricted to $[0, 1)$, of probabilities $p_i$, whose
intersection has probability $v$.** Let $U$ be Lebesgue measure restricted to $[0, 1)$.

1. $U$ is a probability measure.
2. There are measurable sets $E_0, \dots, E_{n-1}$ with $U(E_i) = p_i$ for every $i < n$ and
   $U(E_0 \cap \dots \cap E_{n-1}) = v$.

The conditions on $v$ imply $p_i \ge 0$. So the probabilities of the single events allow every value
between $\max(0, 1 - \sum_i (1 - p_i))$ and $\min_i p_i$ for the probability that all happen, and
nothing more can be said.

Source: derived here. For two events of common probability $p$, the corresponding range of joint
laws is already obtained in the library by rewriting the Fréchet bounds as bounds on savings in a
sampling problem motivated by Karlin and Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016
edition, Exercise 4.15, pp. 96–97 (not read; unverified). The construction under Lebesgue measure
restricted to the unit interval is given here. Background: M. Fréchet, *Généralisation du théorème
des probabilités totales*, Fund. Math. 25 (1935), 379–387 (not read; unverified). -/
theorem every_value_possible {n : ℕ} (hn : 1 ≤ n) {p : ℕ → ℝ} (hp : ∀ i < n, p i ≤ 1) {v : ℝ}
    (hv0 : 0 ≤ v) (hvL : 1 - ∑ i ∈ range n, (1 - p i) ≤ v) (hvU : ∀ i < n, v ≤ p i) :
    IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) ∧
    ∃ E : ℕ → Set ℝ, (∀ i, MeasurableSet (E i)) ∧
      (∀ i < n, (volume.restrict (Set.Ico (0 : ℝ) 1)).real (E i) = p i) ∧
      (volume.restrict (Set.Ico (0 : ℝ) 1)).real (⋂ i ∈ range n, E i) = v := by
  have hU : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  refine ⟨hU, ?_⟩
  have hv1 : v ≤ 1 := (hvU 0 (by omega)).trans (hp 0 (by omega))
  set r := 1 - v with hr
  set q : ℕ → ℝ := fun j => if j < n then 1 - p j else 0 with hq
  have hq0 : ∀ j, 0 ≤ q j := fun j => by
    simp only [hq]
    split_ifs with h
    · linarith [hp j h]
    · exact le_rfl
  have hqr : ∀ j, q j ≤ r := fun j => by
    simp only [hq, hr]
    split_ifs with h
    · linarith [hvU j h]
    · linarith
  set Q : ℕ → ℝ := fun i => ∑ j ∈ range i, q j with hQ
  have hQ0 : ∀ i, 0 ≤ Q i := fun i => sum_nonneg fun j _ => hq0 j
  set a : ℕ → ℝ := fun j => min (Q j) (r - q j) with ha
  set F : ℕ → Set ℝ := fun j => Set.Ico (a j) (a j + q j) with hF
  have ha0 : ∀ j, 0 ≤ a j := fun j => le_min (hQ0 j) (by linarith [hqr j])
  have hab : ∀ j, a j + q j = min (Q (j + 1)) r := fun j => by
    simp only [ha, hQ, sum_range_succ]
    rw [← min_add_add_right, sub_add_cancel]
  have hunion : ∀ i, ⋃ j ∈ range i, F j = Set.Ico 0 (min (Q i) r) := by
    intro i
    induction i with
    | zero => simp [hQ, show (0 : ℝ) ≤ r by linarith]
    | succ i ih =>
      rw [range_add_one, Finset.set_biUnion_insert, Set.union_comm, ih, hF]
      simp only
      rw [hab i, Set.Ico_union_Ico' (min_le_min le_rfl (by linarith [hq0 i]))
        (le_min (hQ0 _) (by linarith))]
      congr 1
      · exact min_eq_left (ha0 i)
      · refine max_eq_right (min_le_min ?_ le_rfl)
        simp only [hQ, sum_range_succ]
        linarith [hq0 i]
  have hQn : r ≤ Q n := by
    have : Q n = ∑ i ∈ range n, (1 - p i) :=
      sum_congr rfl fun j hj => by simp [hq, mem_range.1 hj]
    rw [this]
    linarith
  have hFsub : ∀ j, F j ⊆ Set.Ico 0 1 := fun j => by
    refine Set.Ico_subset_Ico (ha0 j) ?_
    rw [hab j]
    exact (min_le_right _ _).trans (by linarith)
  have hFmeas : ∀ j, (volume.restrict (Set.Ico (0 : ℝ) 1)).real (F j) = q j := fun j => by
    rw [measureReal_restrict_apply measurableSet_Ico, Set.inter_eq_left.2 (hFsub j),
      Real.volume_real_Ico_of_le (by linarith [hq0 j])]
    ring
  refine ⟨fun j => (F j)ᶜ, fun j => measurableSet_Ico.compl, fun i hi => ?_, ?_⟩
  · simp only
    rw [probReal_compl_eq_one_sub measurableSet_Ico, hFmeas i]
    simp [hq, hi]
  · have hc : (⋂ i ∈ range n, (F i)ᶜ) = (⋃ i ∈ range n, F i)ᶜ := by
      simp only [Set.compl_iUnion]
    simp only
    rw [hc, hunion n, min_eq_right hQn, probReal_compl_eq_one_sub measurableSet_Ico,
      measureReal_restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 (Set.Ico_subset_Ico le_rfl (by linarith)),
      Real.volume_real_Ico_of_le (by linarith)]
    ring

/-- **For a measure $P$, the real-valued measure of the intersection of independent sets is the
product of their real-valued measures, and for $n \ge 1$ decreasing sets it is the real-valued
measure of the last set.** Let $P$ be a measure on a measurable space and $E_0, E_1, \dots$ sets.
Write $P(E)$ for the real-valued measure of $E$, with the value $0$ for infinite measure.

1. If $E_0, \dots, E_{n-1}$ are independent under $P$, then
   $P(E_0 \cap \dots \cap E_{n-1}) = \prod_{i<n} P(E_i)$.
2. If $n \ge 1$ and $E_{i+1} \subseteq E_i$ whenever $i + 1 < n$, then
   $P(E_0 \cap \dots \cap E_{n-1}) = P(E_{n-1})$.

The independence hypothesis implies that $P$ is a probability measure, since it includes the empty
intersection; item 2 requires no such assumption. In item 2, for a probability measure, $P(E_{n-1})$
is the smallest of the $P(E_i)$. Equal events are decreasing.

Source: derived here, except that for measurable events on a probability space item 1 is the series
reliability formula for mutually independent components, with lifetime $1$ on the event of success
and $0$ otherwise, at time $1/2$: NIST/SEMATECH *e-Handbook of Statistical Methods*, §§8.1.8.2–3
(not read; unverified). -/
theorem independent_or_nested {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → Set Ω) (n : ℕ) :
    (iIndepSet (fun i : Fin n => E i) P →
      P.real (⋂ i ∈ range n, E i) = ∏ i ∈ range n, P.real (E i)) ∧
    (1 ≤ n → (∀ i, i + 1 < n → E (i + 1) ⊆ E i) →
      P.real (⋂ i ∈ range n, E i) = P.real (E (n - 1))) := by
  refine ⟨fun hind => ?_, fun hn hdec => ?_⟩
  · have h1 : (⋂ i ∈ range n, E i) = ⋂ i ∈ (univ : Finset (Fin n)), E i := by
      ext x
      simp only [Set.mem_iInter, mem_range, mem_univ, true_implies]
      exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [h1, measureReal_def, hind.meas_biInter, ENNReal.toReal_prod]
    exact Fin.prod_univ_eq_prod_range (fun i => P.real (E i)) n
  · have hsub : ∀ i k, i + k < n → E (i + k) ⊆ E i := by
      intro i k
      induction k with
      | zero => intro _; exact le_rfl
      | succ k ih =>
        intro h
        exact (hdec (i + k) (by omega)).trans (ih (by omega))
    congr 1
    apply Set.Subset.antisymm (Set.biInter_subset_of_mem (mem_range.2 (by omega)))
    refine Set.subset_iInter₂ fun i hi => ?_
    have hi' := mem_range.1 hi
    have := hsub i (n - 1 - i) (by omega)
    rwa [show i + (n - 1 - i) = n - 1 by omega] at this

-- Under the product of uniform laws, `k` coordinates fall in a set `A` with probability `U(A)^k`.
private theorem pi_biInter_eval {n : ℕ} (A : Set ℝ) (s : Finset (Fin n)) :
    (Measure.pi fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1))
        (⋂ i ∈ s, (fun ω => ω i) ⁻¹' A) =
      (volume.restrict (Set.Ico (0 : ℝ) 1)) A ^ s.card := by
  have hU : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have h : (⋂ i ∈ s, (fun ω : Fin n → ℝ => ω i) ⁻¹' A) =
      Set.univ.pi fun j => if j ∈ s then A else Set.univ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hω j
      split_ifs with hj
      · exact hω j hj
      · trivial
    · intro hω j hj
      simpa [hj] using hω j
  rw [h, Measure.pi_pi]
  simp only [apply_ite (fun t => (volume.restrict (Set.Ico (0 : ℝ) 1)) t), measure_univ]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **For $n \ge 1$ and $0 \le p$ with $p^n < q < p$, on the product of $n$ copies of $[0, 1)$ with
Lebesgue measure there are $n$ independent events of probability $p$ whose intersection has
probability $p^n < q$, $n$ equal events of probability $p$ whose intersection has probability
$p > q$, and an event of probability $q$.** Let $P$ be the product of $n$ copies of Lebesgue measure
restricted to $[0, 1)$, on functions from $\{0, \dots, n-1\}$ to $\mathbb{R}$.

1. $P$ is a probability measure.
2. There are measurable events $E_0, \dots, E_{n-1}$, independent under $P$, and equal measurable
   events $E'_0 = \dots = E'_{n-1}$, with $P(E_i) = P(E'_i) = p$ for every $i < n$,
   $P(E_0 \cap \dots \cap E_{n-1}) = p^n$ and $P(E'_0 \cap \dots \cap E'_{n-1}) = p$.
3. The event that the first coordinate lies in $[0, q)$ has probability $q$.

The hypotheses imply $p < 1$ and $n \ge 2$. A solution of $n$ steps with scores $p$ is thus less
likely to be right than a solution of one step with score $q$ in the first case, and more likely in
the second.

Source: derived here. -/
theorem either_order {n : ℕ} (hn : 1 ≤ n) {p q : ℝ} (hp : 0 ≤ p) (hlow : p ^ n < q)
    (hhigh : q < p) :
    let P := Measure.pi fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)
    IsProbabilityMeasure P ∧
    ∃ E₁ E₂ : ℕ → Set (Fin n → ℝ), (∀ i, MeasurableSet (E₁ i) ∧ MeasurableSet (E₂ i)) ∧
      iIndepSet (fun i : Fin n => E₁ i) P ∧ (∀ i, E₂ i = E₂ 0) ∧
      (∀ i < n, P.real (E₁ i) = p ∧ P.real (E₂ i) = p) ∧
      P.real (⋂ i ∈ range n, E₁ i) = p ^ n ∧ P.real (⋂ i ∈ range n, E₂ i) = p ∧
      P.real {ω | ω ⟨0, hn⟩ ∈ Set.Ico 0 q} = q := by
  intro P
  have hp1 : p < 1 := by
    by_contra h
    have := le_self_pow₀ (not_lt.1 h) (show n ≠ 0 by omega)
    linarith
  have hU : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ico]⟩
  have hUx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (volume.restrict (Set.Ico (0 : ℝ) 1)) (Set.Ico 0 x) = ENNReal.ofReal x := fun x hx0 hx1 => by
    rw [Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.2 (Set.Ico_subset_Ico le_rfl hx1), Real.volume_Ico, sub_zero]
  have hPp : IsProbabilityMeasure P := by
    simp only [P]
    infer_instance
  set A := Set.Ico (0 : ℝ) p with hA
  set E₁ : ℕ → Set (Fin n → ℝ) := fun i =>
    if h : i < n then (fun ω => ω ⟨i, h⟩) ⁻¹' A else Set.univ with hE₁
  set E₂ : ℕ → Set (Fin n → ℝ) := fun _ => (fun ω => ω ⟨0, hn⟩) ⁻¹' A with hE₂
  have hm : ∀ (j : Fin n) (B : Set ℝ), MeasurableSet B →
      MeasurableSet ((fun ω : Fin n → ℝ => ω j) ⁻¹' B) := fun j B hB =>
    measurable_pi_apply j hB
  have hE₁m : ∀ i, MeasurableSet (E₁ i) := fun i => by
    simp only [hE₁]
    split_ifs
    · exact hm _ _ measurableSet_Ico
    · exact MeasurableSet.univ
  have hone : ∀ (j : Fin n) (x : ℝ), 0 ≤ x → x ≤ 1 →
      P.real ((fun ω : Fin n → ℝ => ω j) ⁻¹' Set.Ico 0 x) = x := fun j x hx0 hx1 => by
    have := pi_biInter_eval (Set.Ico 0 x) {j}
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.card_singleton,
      pow_one] at this
    rw [measureReal_def]
    simp only [P]
    rw [this, hUx x hx0 hx1, ENNReal.toReal_ofReal hx0]
  have hE₁fin : ∀ s : Finset (Fin n), (⋂ i ∈ s, E₁ i) = ⋂ i ∈ s, (fun ω => ω i) ⁻¹' A := by
    intro s
    refine Set.iInter₂_congr fun i _ => ?_
    simp [hE₁, i.2]
  refine ⟨hPp, E₁, E₂, fun i => ⟨hE₁m i, hm _ _ measurableSet_Ico⟩, ?_, fun _ => rfl,
    fun i hi => ⟨?_, hone _ p hp hp1.le⟩, ?_, ?_, hone _ q (by linarith [pow_nonneg hp n])
    (by linarith)⟩
  · rw [iIndepSet_iff_meas_biInter (f := fun i : Fin n => E₁ i) fun i => hE₁m i]
    intro s
    have hs : ∀ i : Fin n, P (E₁ i) = (volume.restrict (Set.Ico (0 : ℝ) 1)) A := fun i => by
      have := pi_biInter_eval A {i}
      simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.card_singleton,
        pow_one] at this
      simp only [hE₁, i.2, dite_true, P]
      exact this
    rw [hE₁fin s]
    simp only [P]
    rw [pi_biInter_eval, Finset.prod_congr rfl fun i _ => hs i, Finset.prod_const]
  · simp only [hE₁, hi, dite_true]
    exact hone _ p hp hp1.le
  · have h1 : (⋂ i ∈ range n, E₁ i) = ⋂ i ∈ (univ : Finset (Fin n)), (fun ω => ω i) ⁻¹' A := by
      rw [← hE₁fin]
      ext x
      simp only [Set.mem_iInter, mem_range, mem_univ, true_implies]
      exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i, hi⟩⟩
    rw [h1, measureReal_def]
    simp only [P]
    rw [pi_biInter_eval, Finset.card_univ, Fintype.card_fin, hUx p hp hp1.le,
      ← ENNReal.ofReal_pow hp, ENNReal.toReal_ofReal (pow_nonneg hp n)]
  · have : (⋂ i ∈ range n, E₂ i) = (fun ω : Fin n → ℝ => ω ⟨0, hn⟩) ⁻¹' A := by
      ext x
      simp only [hE₂, Set.mem_iInter, mem_range]
      exact ⟨fun h => h 0 (by omega), fun h _ _ => h⟩
    rw [this]
    exact hone _ p hp hp1.le

/-- **For measurable events $E_0, \dots, E_{n-1}$ on a probability space, the probability that all
happen is the product over $i$ of the conditional probability of $E_i$ given
$E_0 \cap \dots \cap E_{i-1}$, whatever the dependence between the events.** Let $P$ be a
probability measure and $E_0, \dots, E_{n-1}$ measurable events. Then

$$P(E_0 \cap \dots \cap E_{n-1}) = \prod_{i < n} P(E_i \mid E_0 \cap \dots \cap E_{i-1}).$$

The $i$-th factor is the conditional probability that step $i$ is right given that all steps before
it are right; for $i = 0$ the condition is the whole space. The conditional probability of $E$ given
$A$ is $P(A \cap E)/P(A)$ when $P(A) > 0$; when $P(A) = 0$ it is $0$ by convention, and both sides
of the identity are then $0$.

Source: derived here. -/
theorem chain_rule {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ℕ → Set Ω) (n : ℕ) (hE : ∀ i < n, MeasurableSet (E i)) :
    P.real (⋂ i ∈ range n, E i) = ∏ i ∈ range n, (P[|⋂ j ∈ range i, E j]).real (E i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : MeasurableSet (⋂ j ∈ range n, E j) :=
      Finset.measurableSet_biInter _ fun j hj => hE j (by have := mem_range.1 hj; omega)
    have hsplit : (⋂ i ∈ range (n + 1), E i) = (⋂ j ∈ range n, E j) ∩ E n := by
      rw [range_add_one, Finset.set_biInter_insert, Set.inter_comm]
    rw [hsplit, prod_range_succ, ← ih fun i hi => hE i (by omega), measureReal_def,
      ← cond_mul_eq_inter hS (E n) P, ENNReal.toReal_mul, mul_comm]
    rfl

end MathlibExt.Probability.ConjunctionOfSteps
