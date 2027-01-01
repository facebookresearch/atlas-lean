/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.GetD
import MathlibExt.Algebra.Order.BigOperators.LargestTerms
import MathlibExt.Probability.FiniteProbability

/-!
# Searching together without talking

An object is hidden at one of finitely many places, at the place $y$ with probability $p(y)$, and
$k$ workers each open one place. If they can agree beforehand, they can cover the $\min(k, |Y|)$
most likely places and find the object with probability $M$, the sum of the $k$ largest values of
$p$ (of all of them when there are fewer than $k$ places). In the model without coordination
studied here, each worker draws a place at random, independently of the others and of the place of
the object, and all use the same law $q$; the object is found with probability
$S(q) = \sum_y p(y)\,(1 - (1 - q(y))^k)$. How much is lost, and which common law keeps a fixed
fraction of $M$?

* `findProb`, `topSum`: the probability that $k$ independent draws, each from its own law, find the
  object, and the largest total probability $M$ of at most $k$ places.
* `findProb_le_topSum`: whatever laws the workers draw from, the probability of finding the object
  is at most $M$, and workers who agree to cover a set of $\min(k, |Y|)$ most likely places attain
  $M$.
* `findProb_uniform_top`: for $k \ge 1$ workers, the uniform law on $\min(k, |Y|)$ places of
  largest probability finds the object with probability $(1 - (1 - 1/m)^k)\, M$, where $m$ is the
  number of these places, so with probability at least $(1 - (1 - 1/k)^k)\, M \ge (1 - 1/e)\, M$.
  This law need not be the best common law: for two workers and places of probabilities $3/4$ and
  $1/4$ it gives $3/4$, while the common law $(3/4, 1/4)$ gives $13/16$.
* `findProb_uniform_places`: when $p$ is uniform on $k \ge 1$ places, no common law does better
  than $1 - (1 - 1/k)^k$, which the uniform law on these places attains, while $M = 1$; and all
  workers opening the same one of these places find the object with probability $1/k$.
* `findProb_copy`: if $k \ge 1$ workers all open a most likely place, they find the object with its
  probability, which is at least $M / k$.

**Reading.** Independent copies of the same randomized procedure are such workers without
coordination. With $k \ge 1$ copies and the uniform law on the $\min(k, |Y|)$ most likely places
they keep at least the fraction $1 - 1/e$ of the probability that a perfect division of the work
would give. If they all take a most likely place, they keep at least the fraction $1/k$, and in
some cases no more. Nothing is claimed on which common law is best for a given $p$, on several
rounds, or on workers who learn from failures. Workers who cannot talk but were given different
roles beforehand are coordinated in this sense.

## References

* Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, Problem 6.7(1), p. 206 (not
  read; unverified)
* P. Fraigniaud, A. Korman and Y. Rodeh, *Parallel Exhaustive Search without Coordination*, ACM
  Symposium on Theory of Computing, 2016 (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Probability.SearchWithoutCoordination

variable {Y : Type*} [Fintype Y]

open MathlibExt.Probability.FiniteProbability

/-- **Probability of finding the object.** Let $Y$ be a finite set of places, $p$ a probability law
on $Y$, the law of the place of a hidden object, and $q_0, \dots, q_{k-1}$ probability laws on $Y$.
The $k$ workers draw their places independently of each other and of the place of the object: the
worker $i$ opens a place drawn from $q_i$. The probability that some worker opens the place of the
object is $\sum_{y \in Y} p(y) (1 - \prod_{i < k} (1 - q_i(y)))$, the sum over the places $y$ and
over the places $x_0, \dots, x_{k-1}$ opened of $p(y) \prod_i q_i(x_i)$, taken when some $x_i$ is
$y$. With no workers it is $0$.

Source: introduced here. -/
noncomputable def findProb {k : ℕ} (p : PMF Y) (q : Fin k → PMF Y) : ℝ :=
  ∑ y, (p y).toReal * (1 - ∏ i, (1 - (q i y).toReal))

/-- **Largest total probability of $k$ places.** Let $Y$ be a finite set of places, $p$ a
probability law on $Y$ and $k$ a natural number. The value is the largest total probability
$\sum_{y \in s} p(y)$ of a set $s$ of at most $k$ places, which is the sum of the $k$ largest
probabilities (of all of them when there are fewer than $k$ places).

Source: introduced here. -/
noncomputable def topSum (p : PMF Y) (k : ℕ) : ℝ :=
  ({s : Finset Y | s.card ≤ k} : Finset (Finset Y)).sup' ⟨∅, by simp⟩
    fun s => ∑ y ∈ s, (p y).toReal

-- The probability of finding the object with each worker at its prescribed place.
private theorem findProb_pure [DecidableEq Y] {k : ℕ} (p : PMF Y) (f : Fin k → Y) :
    findProb p (fun i => PMF.pure (f i)) = ∑ y ∈ Finset.univ.image f, (p y).toReal := by
  rw [findProb, ← Finset.univ_inter (Finset.univ.image f), ← Finset.filter_mem_eq_inter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ Finset.univ.image f
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hy
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi]), ite_eq_left hy]
    ring
  · rw [Finset.prod_eq_one fun i _ => ?_, ite_eq_right hy]
    · ring
    have hne : y ≠ f i := fun h => hy (Finset.mem_image.2 ⟨i, Finset.mem_univ i, h.symm⟩)
    simp [PMF.pure_apply, hne]

omit [Fintype Y] in
-- A probability is at most `1`.
private theorem toReal_le_one (q : PMF Y) (y : Y) : (q y).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact PMF.coe_le_one q y)

-- The largest total probability of at most `k` places is that of a set of `min k |Y|` places
-- of largest probability.
private theorem topSum_eq (p : PMF Y) (k : ℕ) (s : Finset Y)
    (hs : s.card = min k (Fintype.card Y)) (htop : ∀ y ∈ s, ∀ z ∉ s, p z ≤ p y) :
    topSum p k = ∑ y ∈ s, (p y).toReal := by
  have htop' : ∀ y ∈ s, ∀ z ∉ s, (p z).toReal ≤ (p y).toReal := fun y hy z hz =>
    ENNReal.toReal_mono (PMF.apply_ne_top _ _) (htop y hy z hz)
  refine le_antisymm (Finset.sup'_le _ _ fun t ht => ?_) (Finset.le_sup' (f := fun s =>
    ∑ y ∈ s, (p y).toReal) (by simp [hs]))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  obtain ⟨u, htu, hu⟩ := Finset.exists_superset_card_eq (s := t) (n := s.card)
    (hs ▸ le_min ht (Finset.card_le_univ t)) (Finset.card_le_univ s)
  exact (Finset.sum_le_sum_of_subset_of_nonneg htu fun _ _ _ => ENNReal.toReal_nonneg).trans
    (Finset.sum_le_sum_of_forall_le_of_card_eq htop' hu)

/-- **Whatever laws $k$ workers draw their places from, independently of each other and of the
place of the object, the probability that one of them finds the object is at most the largest total
probability $M$ of at most $k$ places, and workers who agree to cover suitable places attain $M$.**
Let $Y$ be a finite set of places and $p$ a probability law on $Y$, the law of the place of a
hidden object. Let $k$ workers draw their places independently of each other and of the place of
the object, the worker $i$ from a probability law $q_i$ on $Y$, and let
$S = \sum_y p(y) (1 - \prod_i (1 - q_i(y)))$. Let $M$ be the largest total probability of at most
$k$ places. Then:

1. $S$ is the probability that some worker opens the place of the object: the sum over the places
   $y$ and over the places $x_0, \dots, x_{k-1}$ opened of $p(y) \prod_i q_i(x_i)$, taken when some
   $x_i$ is $y$;
2. $S \le M$ for all laws $q_0, \dots, q_{k-1}$;
3. there is a set of $\min(k, |Y|)$ places, each at least as likely as every place outside it, and
   every such set has the total probability $M$;
4. there are places $f(0), \dots, f(k-1)$ such that the workers who open them, the worker $i$ the
   place $f(i)$, find the object with probability $M$.

Source: derived here, except that items 2 and 4 are a case of optimal guessing with $k$ guesses and
private randomization, which extends a question on one guess: Salil P. Vadhan, *Pseudorandomness*,
published December 2012 version, Problem 6.7(1), p. 206 (not read; unverified). Background: P.
Fraigniaud, A. Korman and Y. Rodeh, *Parallel Exhaustive Search without Coordination*, ACM
Symposium on Theory of Computing, 2016 (not read; unverified). -/
theorem findProb_le_topSum [DecidableEq Y] (p : PMF Y) (k : ℕ) :
    (∀ q : Fin k → PMF Y, findProb p q = ∑ y, ∑ x : Fin k → Y,
      (p y).toReal * (∏ i, (q i (x i)).toReal) * if ∃ i, x i = y then 1 else 0) ∧
    (∀ q : Fin k → PMF Y, findProb p q ≤ topSum p k) ∧
    (∃ s : Finset Y, s.card = min k (Fintype.card Y) ∧ ∀ y ∈ s, ∀ z ∉ s, p z ≤ p y) ∧
    (∀ s : Finset Y, s.card = min k (Fintype.card Y) → (∀ y ∈ s, ∀ z ∉ s, p z ≤ p y) →
      ∑ y ∈ s, (p y).toReal = topSum p k) ∧
    ∃ f : Fin k → Y, findProb p (fun i => PMF.pure (f i)) = topSum p k := by
  obtain ⟨s, hs, htop⟩ := Finset.exists_card_eq_forall_le p (min_le_right k (Fintype.card Y))
  have hsum := topSum_eq p k s hs htop
  have hall : ∀ q : Fin k → PMF Y, ∑ x : Fin k → Y, ∏ i, (q i (x i)).toReal = 1 := fun q => by
    rw [← Fintype.prod_sum (fun i z => (q i z).toReal)]
    simp [sum_toReal_eq_one]
  have hform : ∀ q : Fin k → PMF Y, findProb p q = ∑ y, ∑ x : Fin k → Y,
      (p y).toReal * (∏ i, (q i (x i)).toReal) * if ∃ i, x i = y then 1 else 0 := by
    -- the probability that no draw is at `y` is the product of the probabilities of missing it
    intro q
    rw [findProb]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hnone : ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) *
        (if ∀ i, x i ≠ y then 1 else 0) = ∏ i, (1 - (q i y).toReal) := by
      have h1 : ∀ i, 1 - (q i y).toReal = ∑ z ∈ Finset.univ.erase y, (q i z).toReal := fun i => by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ y), sum_toReal_eq_one]
      simp_rw [h1, Finset.prod_univ_sum, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simp [Fintype.mem_piFinset]
    have hsome : ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) * (if ∃ i, x i = y then 1 else 0) =
        ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) -
          ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) * (if ∀ i, x i ≠ y then 1 else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : ∃ i, x i = y
      · have : ¬ ∀ i, x i ≠ y := fun h => (h hx.choose) hx.choose_spec
        rw [ite_eq_left hx, ite_eq_right this]
        ring
      · have : ∀ i, x i ≠ y := fun i h => hx ⟨i, h⟩
        rw [ite_eq_right hx, ite_eq_left this]
        ring
    rw [hall, hnone] at hsome
    rw [← hsome, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨hform, fun q => ?_, ⟨s, hs, htop⟩, fun t ht htt => (topSum_eq p k t ht htt).symm, ?_⟩
  · -- a mean over the draws of the total probability of the places opened, at most `k` places
    rw [hform, Finset.sum_comm]
    calc ∑ x : Fin k → Y, ∑ y, (p y).toReal * (∏ i, (q i (x i)).toReal) *
          (if ∃ i, x i = y then 1 else 0)
        = ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) *
            ∑ y ∈ Finset.univ.image x, (p y).toReal := Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum, ← Finset.univ_inter (Finset.univ.image x),
            ← Finset.filter_mem_eq_inter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          split_ifs <;> ring
      _ ≤ ∑ x : Fin k → Y, (∏ i, (q i (x i)).toReal) * topSum p k :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := fun s => ∑ y ∈ s, (p y).toReal) (by
              simpa using Finset.card_image_le.trans_eq (Finset.card_fin k)))
            (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
      _ = topSum p k := by rw [← Finset.sum_mul, hall, one_mul]
  · -- agreement: the workers open the places of `s`
    obtain ⟨f, hf⟩ : ∃ f : Fin k → Y, Finset.univ.image f = s := by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        refine ⟨fun i => i.elim0, ?_⟩
        rw [Finset.univ_eq_empty, Finset.image_empty, eq_comm, ← Finset.card_eq_zero, hs]
        simp
      · obtain ⟨y0, hy0⟩ : s.Nonempty := by
          rw [← Finset.card_pos, hs]
          obtain ⟨z, -⟩ := p.support_nonempty
          exact lt_min hk (Fintype.card_pos_iff.2 ⟨z⟩)
        refine ⟨fun i => s.toList.getD i y0, Finset.ext fun y => ?_⟩
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          rcases lt_or_ge (i : ℕ) s.toList.length with h | h
          · rw [List.getD_eq_getElem (hn := h)]
            exact Finset.mem_toList.1 (List.getElem_mem h)
          · rw [List.getD_eq_default (hn := h)]
            exact hy0
        · intro hy
          obtain ⟨n, hn, hny⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hy)
          have hnk : n < k := by
            rw [Finset.length_toList] at hn
            exact hn.trans_le (hs ▸ min_le_left _ _)
          exact ⟨⟨n, hnk⟩, (List.getD_eq_getElem _ y0 hn).trans hny⟩
    exact ⟨f, by rw [findProb_pure, hf, hsum]⟩

-- With every worker at the same place, the object is found with the probability of that place.
private theorem findProb_const (p : PMF Y) {k : ℕ} (hk : 1 ≤ k) (y : Y) :
    findProb p (fun _ : Fin k => PMF.pure y) = (p y).toReal := by
  classical
  rw [findProb_pure, Finset.image_const ⟨⟨0, hk⟩, Finset.mem_univ _⟩, Finset.sum_singleton]

-- With every worker drawing from the same law, the probability of finding the object.
private theorem findProb_common (p : PMF Y) (k : ℕ) (q : PMF Y) :
    findProb p (fun _ : Fin k => q) = ∑ y, (p y).toReal * (1 - (1 - (q y).toReal) ^ k) := by
  simp [findProb, Finset.prod_const]

/-- **For $k \ge 1$ workers, the uniform law on $\min(k, |Y|)$ places of largest probability finds
the object with probability $(1 - (1 - 1/m)^k)$ times the best coordinated probability $M$, where
$m$ is the number of these places, so with probability at least $(1 - (1 - 1/k)^k)\, M$, and
$1 - (1 - 1/k)^k \ge 1 - 1/e$.** Let $Y$ be a finite set of places and $p$ a probability law on
$Y$, the law of the place of a hidden object. Let $k \ge 1$, let $M$ be the largest total
probability of at most $k$ places, and let $s$ be a set of $m = \min(k, |Y|)$ places, each at least
as likely as every place outside $s$. Let $k$ workers draw their places independently of each other
and of the place of the object, all from the uniform law $q$ on $s$, and let
$S = \sum_y p(y) (1 - (1 - q(y))^k)$ be the probability that one of them finds the object. Then:

1. $S = (1 - (1 - 1/m)^k)\, M$;
2. $S \ge (1 - (1 - 1/k)^k)\, M$;
3. $1 - (1 - 1/k)^k \ge 1 - e^{-1}$.

Source: derived here. Background: P. Fraigniaud, A. Korman and Y. Rodeh, *Parallel Exhaustive
Search without Coordination*, ACM Symposium on Theory of Computing, 2016 (not read; unverified). -/
theorem findProb_uniform_top [DecidableEq Y] (p : PMF Y) {k : ℕ} (s : Finset Y)
    (hs : s.card = min k (Fintype.card Y)) (htop : ∀ y ∈ s, ∀ z ∉ s, p z ≤ p y) (q : PMF Y)
    (hq : ∀ y, (q y).toReal = if y ∈ s then (1 : ℝ) / s.card else 0) :
    findProb p (fun _ : Fin k => q) = (1 - (1 - (1 : ℝ) / s.card) ^ k) * topSum p k ∧
    (1 - (1 - 1 / k) ^ k) * topSum p k ≤ findProb p (fun _ : Fin k => q) ∧
    1 - Real.exp (-1) ≤ 1 - (1 - 1 / k) ^ k := by
  have hr : 1 ≤ s.card := by
    rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.nonempty_iff_ne_empty]
    rintro rfl
    simpa [hq] using sum_toReal_eq_one q
  have hk : 1 ≤ k := hr.trans (hs ▸ min_le_left _ _)
  have hrk : s.card ≤ k := hs ▸ min_le_left _ _
  have hr0 : (0 : ℝ) < s.card := by exact_mod_cast hr
  have hM := topSum_eq p k s hs htop
  have hM0 : 0 ≤ topSum p k := hM ▸ Finset.sum_nonneg fun y _ => ENNReal.toReal_nonneg
  have h1 : findProb p (fun _ : Fin k => q) = (1 - (1 - 1 / s.card) ^ k) * topSum p k := by
    rw [findProb_common, hM, Finset.mul_sum, ← Finset.sum_add_sum_compl s]
    have hc : ∑ y ∈ sᶜ, (p y).toReal * (1 - (1 - (q y).toReal) ^ k) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        rw [hq, ite_eq_right (Finset.mem_compl.1 hy)]
        simp
    rw [hc, add_zero]
    exact Finset.sum_congr rfl fun y hy => by rw [hq, ite_eq_left hy]; ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ hM0
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hle : 1 / (k : ℝ) ≤ 1 / s.card :=
      one_div_le_one_div_of_le hr0 (by exact_mod_cast hrk)
    have hr1 : 1 / (s.card : ℝ) ≤ 1 := by
      rw [div_le_one hr0]; exact_mod_cast hr
    have := pow_le_pow_left₀ (by linarith) (by linarith : 1 - 1 / (s.card : ℝ) ≤ 1 - 1 / k) k
    linarith
  · have := Real.one_sub_div_pow_le_exp_neg (n := k) (t := 1) (by exact_mod_cast hk)
    linarith

/-- **When the object is equally likely at each of $k \ge 1$ places, no common law of $k$
independent workers finds it with probability more than $1 - (1 - 1/k)^k$, the uniform law on these
places attains this bound, all workers at one of these places find it with probability $1/k$, and
the best coordinated probability is $1$.** Let $Y$ be a finite set of places, $K$ a set of $k$
places and $p$ the uniform law on $K$, the law of the place of a hidden object; $K$ is not empty
since $p$ is a probability law. Let $k$ workers draw their places independently of each other and
of the place of the object, all from the same law $q$ on $Y$, and let
$S(q) = \sum_y p(y) (1 - (1 - q(y))^k)$ be the probability that one of them finds the object. Then:

1. $S(q) \le 1 - (1 - 1/k)^k$ for every common law $q$;
2. $S(q) = 1 - (1 - 1/k)^k$ when $q$ is the uniform law on $K$;
3. when every worker opens the same place of $K$, they find the object with probability $1/k$;
4. the largest total probability of at most $k$ places is $1$.

Source: derived here. Background: P. Fraigniaud, A. Korman and Y. Rodeh, *Parallel Exhaustive
Search without Coordination*, ACM Symposium on Theory of Computing, 2016 (not read; unverified). -/
theorem findProb_uniform_places [DecidableEq Y] (p : PMF Y) (K : Finset Y)
    (hp : ∀ y, (p y).toReal = if y ∈ K then (1 : ℝ) / K.card else 0) :
    (∀ q : PMF Y, findProb p (fun _ : Fin K.card => q) ≤ 1 - (1 - (1 : ℝ) / K.card) ^ K.card) ∧
    (∀ q : PMF Y, (∀ y, (q y).toReal = if y ∈ K then (1 : ℝ) / K.card else 0) →
      findProb p (fun _ : Fin K.card => q) = 1 - (1 - (1 : ℝ) / K.card) ^ K.card) ∧
    (∀ y ∈ K, findProb p (fun _ : Fin K.card => PMF.pure y) = (1 : ℝ) / K.card) ∧
    topSum p K.card = 1 := by
  have hK : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have h := sum_toReal_eq_one p
    simp [hp] at h
  have hk : 1 ≤ K.card := Finset.card_pos.2 hK
  have hk0 : (0 : ℝ) < K.card := by exact_mod_cast hk
  -- the mass of `K` is one
  have hKsum : ∑ _y ∈ K, (1 : ℝ) / K.card = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
  -- the probability of finding the object for a common law
  have hcommon : ∀ q : PMF Y, findProb p (fun _ : Fin K.card => q) =
      1 - ∑ y ∈ K, (1 : ℝ) / K.card * (1 - (q y).toReal) ^ K.card := by
    intro q
    rw [findProb_common, ← Finset.sum_add_sum_compl K]
    have hc : ∑ y ∈ Kᶜ, (p y).toReal * (1 - (1 - (q y).toReal) ^ K.card) = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hp, ite_eq_right (Finset.mem_compl.1 hy), zero_mul]
    rw [hc, add_zero]
    calc ∑ y ∈ K, (p y).toReal * (1 - (1 - (q y).toReal) ^ K.card)
        = ∑ y ∈ K, ((1 : ℝ) / K.card - 1 / K.card * (1 - (q y).toReal) ^ K.card) :=
          Finset.sum_congr rfl fun y hy => by rw [hp, ite_eq_left hy]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, hKsum]
  refine ⟨fun q => ?_, fun q hq => ?_, fun y hy => ?_, ?_⟩
  · -- the mean of the powers is at least the power of the mean
    rw [hcommon]
    have hq0 : ∀ y, 0 ≤ 1 - (q y).toReal := fun y => by linarith [toReal_le_one q y]
    have hmean := Real.pow_arith_mean_le_arith_mean_pow K (fun _ => (1 : ℝ) / K.card)
      (fun y => 1 - (q y).toReal) (fun _ _ => by positivity) hKsum (fun y _ => hq0 y) K.card
    have hmass : ∑ y ∈ K, (q y).toReal ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K)
        fun _ _ _ => ENNReal.toReal_nonneg).trans_eq (sum_toReal_eq_one q)
    have hlow : 1 - (1 : ℝ) / K.card ≤ ∑ y ∈ K, (1 : ℝ) / K.card * (1 - (q y).toReal) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        mul_sub, one_div, inv_mul_cancel₀ hk0.ne']
      have : (K.card : ℝ)⁻¹ * ∑ y ∈ K, (q y).toReal ≤ (K.card : ℝ)⁻¹ :=
        mul_le_of_le_one_right (by positivity) hmass
      linarith
    have h1k : 0 ≤ 1 - (1 : ℝ) / K.card := by
      rw [sub_nonneg, div_le_one hk0]; exact_mod_cast hk
    have := pow_le_pow_left₀ h1k hlow K.card
    linarith
  · rw [hcommon]
    congr 1
    calc ∑ y ∈ K, (1 : ℝ) / K.card * (1 - (q y).toReal) ^ K.card
        = ∑ y ∈ K, (1 : ℝ) / K.card * (1 - 1 / K.card) ^ K.card :=
          Finset.sum_congr rfl fun y hy => by rw [hq, ite_eq_left hy]
      _ = (1 - 1 / K.card) ^ K.card := by rw [← Finset.sum_mul, hKsum, one_mul]
  · rw [findProb_const p hk y, hp, ite_eq_left hy]
  · rw [topSum_eq p K.card K (by rw [min_eq_left (Finset.card_le_univ K)]) (fun y hy z hz => ?_)]
    · exact (Finset.sum_congr rfl fun y hy => by rw [hp, ite_eq_left hy]).trans hKsum
    · rw [← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hp, hp,
        ite_eq_right hz, ite_eq_left hy]
      positivity

/-- **When $k \ge 1$ workers all open the place $y$, they find the object with the probability
$p(y)$, and if $y$ is a most likely place, $k\, p(y)$ is at least the best coordinated probability
$M$.** Let $Y$ be a finite set of places, $p$ a probability law on $Y$, the law of the place of a
hidden object, and $k \ge 1$. Let $M$ be the largest total probability of at most $k$ places. Then:

1. if every worker opens the place $y$, the probability that one of them finds the object is $p(y)$;
2. if $p(z) \le p(y)$ for every place $z$, then $M \le k\, p(y)$.

Source: derived here. Background: P. Fraigniaud, A. Korman and Y. Rodeh, *Parallel Exhaustive Search
without Coordination*, ACM Symposium on Theory of Computing, 2016 (not read; unverified). -/
theorem findProb_copy (p : PMF Y) {k : ℕ} (hk : 1 ≤ k) (y : Y) :
    findProb p (fun _ : Fin k => PMF.pure y) = (p y).toReal ∧
    ((∀ z, p z ≤ p y) → topSum p k ≤ k * (p y).toReal) := by
  classical
  refine ⟨findProb_const p hk y, fun hy => Finset.sup'_le _ _ fun t ht => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  calc ∑ z ∈ t, (p z).toReal ≤ ∑ _z ∈ t, (p y).toReal := Finset.sum_le_sum fun z _ =>
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) (hy z)
    _ = t.card * (p y).toReal := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ k * (p y).toReal := mul_le_mul_of_nonneg_right (by exact_mod_cast ht)
        ENNReal.toReal_nonneg

end MathlibExt.Probability.SearchWithoutCoordination
