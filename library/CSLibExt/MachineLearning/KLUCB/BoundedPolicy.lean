/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLUCB.Policy
public import CSLibExt.MachineLearning.Bandit.DeterministicPolicy
import CSLibExt.MachineLearning.Bandit.RewardStackRounds

/-!
# kl-UCB for rewards in $[0, 1]$

This file formalizes the kl-UCB algorithm of Cappé, Garivier, Maillard, Munos and Stoltz with the
Bernoulli divergence $d$, for rewards in $[0, 1]$ and a real schedule $f$. It pulls each of the $k$
arms once; after each later history of $t$ rounds it pulls an arm of largest index
$\sup\{q \in [0, 1] : N\, d(\hat\mu, q) \le \max(f(t), 0)\}$, where $N$ is the number of pulls of
the arm and $\hat\mu$ the mean of its rewards. The empirical mean is the mean of all the rewards of
the arm, not the fraction of its rewards equal to $1$, so the index does not require binary
rewards.

## Main definitions

* The index of an arm after a history, built from the mean of its rewards clipped to $[0, 1]$, its
  number of pulls and the level $f(t)$.
* The property that a policy follows kl-UCB: in each of the first $k$ rounds its law is carried by
  the arms not yet pulled, and after that by the arms of largest index, whatever the history; the
  order of the first pulls and the choice among tied arms are free and may be random.
* A deterministic instance: in each of the first $k$ rounds the least arm not yet pulled, and after
  that the least arm of largest index.

## Main statements

* Under every bandit and every policy that follows kl-UCB, almost surely each arm is pulled exactly
  once in the first $k$ rounds, and each later round pulls an arm of largest index after the earlier
  rounds.
* The deterministic instance follows kl-UCB and its choices are measurable. On reward stacks it
  pulls arm $t$ in round $t + 1$ for $t < k$, and the index of each arm is computed from the first
  entries of its stack.
* For a history whose rewards lie in $[0, 1]$ the clipping changes no mean, and an arm that has not
  been pulled has index $1$.

## References

* [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
  confidence bounds for optimal sequential allocation*][klucb2013cappe]
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Cslib.MachineLearning.Bandit
open MathlibExt.InformationTheory
open scoped ENNReal unitInterval

namespace Cslib.MachineLearning.KLUCB

variable {k : ℕ}

/-! ### The index -/

/-- **The kl-UCB index for rewards in $[0, 1]$.** Let $k \ge 0$, let $f : \mathbb{N} \to
\mathbb{R}$, let $h$ be a history of $t$ rounds of a $k$-armed bandit, with arms
$0, \dots, k - 1$ and real rewards, and let $a$ be an arm. Let $N_a(h)$ be the number of rounds of
$h$ in which $a$ is pulled, and let $\hat\mu_a(h) \in [0, 1]$ be the mean of the rewards of these
rounds clipped to $[0, 1]$, that is, replaced by $0$ when it is negative and by $1$ when it exceeds
$1$, with $\hat\mu_a(h) = 0$ when $N_a(h) = 0$. For $p, q \in [0, 1]$ let
$d(p, q) = p \log \frac{p}{q} + (1 - p) \log \frac{1 - p}{1 - q}$ be the relative entropy of the
Bernoulli law of parameter $p$ with respect to that of parameter $q$, in nats, with
$0 \log \frac{0}{x} = 0$ and $d(p, q) = +\infty$ when $q = 0 < p$ or $p < q = 1$; so
$d(0, 0) = d(1, 1) = 0$ and $d(0, 1) = d(1, 0) = +\infty$. The index of $a$ after $h$ is
$$U_a(h) = \sup\bigl\{q \in [0, 1] : N_a(h)\, d\bigl(\hat\mu_a(h), q\bigr) \le
\max\bigl(f(t), 0\bigr)\bigr\},$$
with $0 \cdot \infty = 0$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12), p. 13; §6.1,
pp. 16–17)][klucb2013cappe], which defines $U_a(t)$ by the bound $f(t)/N_a(t)$ on
$d(\hat\mu_a(t), q)$ once $N_a(t) \ge 1$. The source extends $d$ to the boundary by continuity in
each argument separately and sets $d$ to $0$ at the two diagonal corners (§4, p. 12); it does not
cover $d(0, 1)$ and $d(1, 0)$. The clipping, the value for $N_a(h) = 0$ and the positive part of
$f(t)$ are introduced here. -/
noncomputable def boundedKLIndex (f : ℕ → ℝ) {t : ℕ} (h : History k t) (i : Fin k) : I :=
  klIndex (Set.projIcc (0 : ℝ) 1 zero_le_one (histMean h (pullCount i h) i)) (pullCount i h) (f t)

/-- **An arm never pulled has kl-UCB index $1$.** Let $f : \mathbb{N} \to \mathbb{R}$, let $h$ be
a history of $t$ rounds of a $k$-armed bandit and let $a$ be an arm that no round of $h$ pulls.
Then the kl-UCB index of $a$ after $h$, the supremum of the $q \in [0, 1]$ with
$N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)$, where $N_a(h)$ is the number of pulls of $a$ in
$h$, $\hat\mu_a(h)$ the mean of their rewards clipped to $[0, 1]$, $d$ the Bernoulli relative
entropy and $0 \cdot \infty = 0$, is $1$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe], which computes the index only once every arm has been pulled; the value
with no pull is derived here. -/
theorem boundedKLIndex_of_pullCount_eq_zero (f : ℕ → ℝ) {t : ℕ} {h : History k t} {i : Fin k}
    (hi : pullCount i h = 0) : boundedKLIndex f h i = 1 := by
  rw [boundedKLIndex, hi, klIndex_zero_samples]

/- The kl-UCB index is nondecreasing in the mean. -/
private theorem klIndex_mono_left (s : ℕ) (b : ℝ) : Monotone fun p : I ↦ klIndex p s b := by
  intro p p' hpp'
  refine klIndex_le_of_forall fun q hq ↦ ?_
  rcases le_total q p' with h | h
  · exact h.trans (le_klIndex p' s b)
  · have hd : binaryRelativeEntropy p' q ≤ binaryRelativeEntropy p q :=
      binaryRelativeEntropy_antitoneOn_left q (Set.mem_Iic.2 (hpp'.trans h))
        (Set.mem_Iic.2 h) hpp'
    exact (le_klIndex_iff h).2 (le_trans (by gcongr) hq)

/- The real value of the index of the clipping of `y` is monotone in `y`, so measurable. -/
private theorem measurable_klIndex_projIcc (s : ℕ) (b : ℝ) :
    Measurable fun y : ℝ ↦ (klIndex (Set.projIcc (0 : ℝ) 1 zero_le_one y) s b : ℝ) := by
  have hmono : Monotone fun y : ℝ ↦ (klIndex (Set.projIcc (0 : ℝ) 1 zero_le_one y) s b : ℝ) :=
    fun _ _ hy ↦ Subtype.coe_le_coe.2 (klIndex_mono_left s b (Set.monotone_projIcc _ hy))
  exact hmono.measurable

/-- **Measurability of the kl-UCB index for rewards in $[0, 1]$.** Let
$f : \mathbb{N} \to \mathbb{R}$, let $t \ge 0$ and let $a$ be an arm of a $k$-armed bandit. The map
that sends a history $h$ of $t$ rounds to the kl-UCB index of $a$ after $h$, the supremum of the
$q \in [0, 1]$ with $N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)$, where $N_a(h)$ is the number
of pulls of $a$ in $h$, $\hat\mu_a(h)$ the mean of their rewards clipped to $[0, 1]$ ($0$ with no
pull), $d$ the Bernoulli relative entropy and $0 \cdot \infty = 0$, is measurable as a real
function. Histories carry the product of the discrete $\sigma$-algebra on the arms and the Borel
$\sigma$-algebra on the rewards.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12), p. 13)][klucb2013cappe],
which defines the index; its measurability is derived here. -/
theorem measurable_boundedKLIndex (f : ℕ → ℝ) (t : ℕ) (i : Fin k) :
    Measurable fun h : History k t ↦ (boundedKLIndex f h i : ℝ) := by
  set G : History k t × ℕ → ℝ := fun p ↦
    (klIndex (Set.projIcc (0 : ℝ) 1 zero_le_one (histMean p.1 p.2 i)) p.2 (f t) : ℝ) with hG
  have hF : Measurable G :=
    measurable_from_prod_countable_left fun s ↦
      (measurable_klIndex_projIcc s (f t)).comp (measurable_histMean (k := k) (t := t) s i)
  have h2 : (fun h : History k t ↦ (boundedKLIndex f h i : ℝ)) = G ∘ fun h ↦ (h, pullCount i h) :=
    rfl
  rw [h2]
  exact hF.comp (measurable_id.prodMk (measurable_pullCount i))

/- In a history whose rewards of arm `i` lie in `[0, 1]`, so does each reward of `i` read off it
(a missing one being `0`): at most one round is the `(m + 1)`-th pull of `i`. -/
private theorem nthReward_mem_Icc {t : ℕ} {i : Fin k} {h : History k t}
    (hr : ∀ u, (h u).1 = i → (h u).2 ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    nthReward i h m ∈ Set.Icc (0 : ℝ) 1 := by
  have hcard : #{u | (h u).1 = i ∧ pullCount i (Fin.take u u.isLt.le h) = m} ≤ 1 := by
    refine Finset.card_le_one.2 fun u hu v hv ↦ ?_
    simp only [mem_filter, mem_univ, true_and] at hu hv
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (pullCount_take_lt_pullCount_take h hu.1 hlt).ne (hu.2.trans hv.2.symm)
    · exact (pullCount_take_lt_pullCount_take h hv.1 hlt).ne (hv.2.trans hu.2.symm)
  rw [nthReward, ← Finset.sum_filter]
  refine ⟨Finset.sum_nonneg fun u hu ↦ (hr u (mem_filter.1 hu).2.1).1, ?_⟩
  calc ∑ u ∈ {u | (h u).1 = i ∧ pullCount i (Fin.take u u.isLt.le h) = m}, (h u).2
      ≤ ∑ _u ∈ {u | (h u).1 = i ∧ pullCount i (Fin.take u u.isLt.le h) = m}, (1 : ℝ) :=
        Finset.sum_le_sum fun u hu ↦ (hr u (mem_filter.1 hu).2.1).2
    _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hcard

/-- **Rewards in $[0, 1]$ need no clipping.** Let $h$ be a history of $t$ rounds of a $k$-armed
bandit and let $a$ be an arm such that every round of $h$ that pulls $a$ has a reward in
$[0, 1]$. For every $s \ge 0$, the mean $\hat\mu_{a,s}(h)$ of the first $s$ rewards of $a$ read
off $h$, a missing reward counting as $0$ and the mean being $0$ for $s = 0$, lies in $[0, 1]$,
so clipping it to $[0, 1]$ leaves it unchanged.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, p. 13; §6.1, p. 16)][klucb2013cappe],
which takes rewards in $[0, 1]$ and their empirical means; the statement is derived here. -/
theorem coe_projIcc_histMean {t : ℕ} {i : Fin k} {h : History k t}
    (hr : ∀ u, (h u).1 = i → (h u).2 ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
    (Set.projIcc (0 : ℝ) 1 zero_le_one (histMean h s i) : ℝ) = histMean h s i := by
  have hmem : histMean h s i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [histMean]
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    refine ⟨div_nonneg (sum_nonneg fun m _ ↦ (nthReward_mem_Icc hr m).1) hs'.le, ?_⟩
    rw [div_le_one hs']
    calc ∑ m ∈ range s, nthReward i h m ≤ ∑ _m ∈ range s, (1 : ℝ) :=
          sum_le_sum fun m _ ↦ (nthReward_mem_Icc hr m).2
      _ = s := by simp
  rw [Set.projIcc_of_mem _ hmem]

/-! ### Policies that follow kl-UCB -/

/-- **kl-UCB for rewards in $[0, 1]$.** Let $k \ge 0$ and let $f : \mathbb{N} \to \mathbb{R}$.
For a history $h$ of $t$ rounds of a $k$-armed bandit, with arms $0, \dots, k - 1$ and real
rewards, and an arm $a$, let $N_a(h)$ be the number of rounds of $h$ in which $a$ is pulled, let
$\hat\mu_a(h)$ be the mean of their rewards clipped to $[0, 1]$, with $\hat\mu_a(h) = 0$ when
$N_a(h) = 0$, and let
$$U_a(h) = \sup\bigl\{q \in [0, 1] : N_a(h)\, d\bigl(\hat\mu_a(h), q\bigr) \le
\max\bigl(f(t), 0\bigr)\bigr\},$$
where $d(p, q) = p \log \frac{p}{q} + (1 - p) \log \frac{1 - p}{1 - q}$ is the relative entropy of
the Bernoulli law of parameter $p$ with respect to that of parameter $q$, in nats, with
$0 \log \frac{0}{x} = 0$, $d(p, q) = +\infty$ when $q = 0 < p$ or $p < q = 1$, and
$0 \cdot \infty = 0$. A policy $\pi = (\pi_t)_{t \ge 0}$, whose law $\pi_t(h)$ on the arms after a
history $h$ of $t$ rounds is the law of the arm pulled in round $t + 1$, follows kl-UCB with the
schedule $f$ when, for every $t \ge 0$ and every history $h$ of $t$ rounds,
* if $t < k$, then $\pi_t(h)$ gives probability $1$ to the arms $a$ with $N_a(h) = 0$;
* if $t \ge k$, then $\pi_t(h)$ gives probability $1$ to the arms $a$ with
  $U_a(h) = \max_b U_b(h)$.

The order of the first $k$ pulls and the choice among arms of equal index are free: they may
depend on the history and be random.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§2, pp. 5–6; §4.1, Eq. (12) and
Algorithm 2, p. 13; §6.1, pp. 16–17)][klucb2013cappe]. The source takes $K \ge 2$ arms with
reward laws on $[0, 1]$, a horizon $T \ge K$ and a nondecreasing $f$; it pulls each arm once, then
for $t = K, \dots, T - 1$ pulls an arm $A_{t+1}$ of largest index, with no rule among ties, and
lets the strategy use auxiliary randomization. Here every $k$ and every real $f$ are allowed, a
negative $f(t)$ acting as $0$; the rounds go on without a horizon; and the conditions bind after
every history, rewards outside $[0, 1]$ included. -/
structure IsBoundedKLUCB (f : ℕ → ℝ) (π : Policy k) : Prop where
  /-- In each of the first $k$ rounds, the arm is almost surely one not pulled before. -/
  unplayed (t : ℕ) (h : History k t) (ht : t < k) : ∀ᵐ i ∂π.kernel t h, pullCount i h = 0
  /-- From round $k + 1$ on, the arm almost surely has the largest index. -/
  maximal (t : ℕ) (h : History k t) (ht : k ≤ t) :
    ∀ᵐ i ∂π.kernel t h, ∀ j, boundedKLIndex f h j ≤ boundedKLIndex f h i

/- Under the canonical law of `n` rounds, if after every history of `t` rounds the policy's law
gives probability `0` to the arms `a` with `(g, a) ∈ S`, then almost surely the history before round
`t` and the arm of round `t` avoid `S`. -/
private theorem ae_take_action_notMem (ν : StochasticBandit k) (π : Policy k) {n : ℕ} (t : Fin n)
    {S : Set (History k t × Fin k)} (hS : MeasurableSet S)
    (h0 : ∀ g : History k t, π.kernel t g (Prod.mk g ⁻¹' S) = 0) :
    ∀ᵐ h ∂canonicalLaw ν π n, ((Fin.take t t.isLt.le h : History k t), (h t).1) ∉ S := by
  have hzero :
      canonicalLaw ν π n
        ((fun h ↦ ((Fin.take t t.isLt.le h : History k t), (h t).1)) ⁻¹' S) = 0 := by
    rw [← Measure.map_apply (History.measurable_take_action t) hS,
      map_take_action_canonicalLaw ν π t, Measure.compProd_apply hS]
    simp [h0]
  exact measure_eq_zero_iff_ae_notMem.1 hzero

/- If every round of a history pulls an arm not pulled in the earlier rounds, every arm is
pulled at most once. -/
private theorem pullCount_le_one_of_forall {n : ℕ} {h : History k n}
    (h0 : ∀ t : Fin n, pullCount (h t).1 (Fin.take t t.isLt.le h) = 0) (i : Fin k) :
    pullCount i h ≤ 1 := by
  refine Finset.card_le_one.2 fun u hu v hv ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hu hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := pullCount_take_lt_pullCount_take h hu hlt
    rw [← hv, h0 v] at this
    exact Nat.not_lt_zero _ this
  · have := pullCount_take_lt_pullCount_take h hv hlt
    rw [← hu, h0 u] at this
    exact Nat.not_lt_zero _ this

/- If every one of `k` rounds pulls an arm of `k` not pulled before, every arm is pulled once. -/
private theorem pullCount_eq_one_of_forall {h : History k k}
    (h0 : ∀ t : Fin k, pullCount (h t).1 (Fin.take t t.isLt.le h) = 0) (i : Fin k) :
    pullCount i h = 1 := by
  have hle := pullCount_le_one_of_forall h0
  by_contra hne
  have hlt : ∑ j, pullCount j h < ∑ _j : Fin k, 1 :=
    Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, mem_univ _, lt_of_le_of_ne (hle i) hne⟩
  simp [sum_pullCount] at hlt

/-- **kl-UCB pulls each arm once in its first rounds.** Let $k \ge 0$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $\pi$ be a policy that follows kl-UCB for rewards in
$[0, 1]$ with the schedule $f$: after a history $h$ of $t < k$ rounds its law is carried by the
arms that $h$ does not pull, and after a history $h$ of $t \ge k$ rounds by the arms of largest
index $\sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)\}$, where $N_a(h)$ is the
number of pulls of $a$ in $h$, $\hat\mu_a(h)$ the mean of their rewards clipped to $[0, 1]$ and $d$
the Bernoulli relative entropy. Let $\nu$ be a stochastic $k$-armed bandit, with any reward laws on
$\mathbb{R}$, and let $n \ge k$. Under the law of the history of the first $n$ rounds of $\pi$ on
$\nu$, almost surely every arm is pulled exactly once in the first $k$ rounds.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (Algorithm 2, p. 13)][klucb2013cappe], whose
initialization pulls each arm once; the statement for every policy with this property is derived
here. -/
theorem IsBoundedKLUCB.ae_pullCount_take_eq_one {f : ℕ → ℝ} {π : Policy k}
    (hπ : IsBoundedKLUCB f π) (ν : StochasticBandit k) {n : ℕ} (hn : k ≤ n) :
    ∀ᵐ h ∂canonicalLaw ν π n, ∀ i, pullCount i (Fin.take k hn h) = 1 := by
  have hk : ∀ᵐ g ∂canonicalLaw ν π k, ∀ i, pullCount i g = 1 := by
    have hall : ∀ᵐ g ∂canonicalLaw ν π k,
        ∀ t : Fin k, pullCount (g t).1 (Fin.take t t.isLt.le g) = 0 := by
      rw [ae_all_iff]
      intro t
      have hS : MeasurableSet {p : History k t × Fin k | pullCount p.2 p.1 ≠ 0} :=
        (measurableSet_singleton 0).compl.preimage
          (measurable_from_prod_countable_left fun i ↦ measurable_pullCount i)
      filter_upwards [ae_take_action_notMem ν π t hS fun g ↦ ae_iff.1 (hπ.unplayed t g t.isLt)]
        with g hg
      simpa using hg
    filter_upwards [hall] with g hg using pullCount_eq_one_of_forall hg
  have hmeas : MeasurableSet {g : History k k | ∀ i, pullCount i g = 1} :=
    measurableSet_setOfPred.mpr (Measurable.forall fun i ↦ measurableSet_setOfPred.mp
      (measurableSet_eq_fun (measurable_pullCount i) measurable_const))
  rw [← map_take_canonicalLaw ν π hn,
    ae_map_iff (History.measurable_take k hn).aemeasurable hmeas] at hk
  exact hk

/-- **kl-UCB pulls an arm of largest index after its first rounds.** Let $k \ge 0$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $\pi$ be a policy that follows kl-UCB for rewards in
$[0, 1]$ with the schedule $f$: after a history $h$ of $t < k$ rounds its law is carried by the
arms that $h$ does not pull, and after a history $h$ of $t \ge k$ rounds by the arms $a$ of largest
index $U_a(h) = \sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)\}$, where
$N_a(h)$ is the number of pulls of $a$ in $h$, $\hat\mu_a(h)$ the mean of their rewards clipped to
$[0, 1]$ ($0$ with no pull), $d$ the Bernoulli relative entropy and $0 \cdot \infty = 0$. Let $\nu$
be a stochastic $k$-armed bandit, with any reward laws on $\mathbb{R}$, and let $n \ge 0$. Under
the law of the history $(A_1, Y_1, \dots, A_n, Y_n)$ of the first $n$ rounds of $\pi$ on $\nu$,
almost surely, for every $t$ with $k \le t < n$, the arm $A_{t+1}$ satisfies
$U_b(H_t) \le U_{A_{t+1}}(H_t)$ for every arm $b$, where $H_t$ is the history of the first $t$
rounds.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe], which picks $A_{t+1}$ among the arms of largest $U_a(t)$ for
$t = K, \dots, T - 1$; the almost sure statement for every policy with this property is derived
here. -/
theorem IsBoundedKLUCB.ae_boundedKLIndex_le_take {f : ℕ → ℝ} {π : Policy k}
    (hπ : IsBoundedKLUCB f π) (ν : StochasticBandit k) (n : ℕ) :
    ∀ᵐ h ∂canonicalLaw ν π n, ∀ t : Fin n, k ≤ (t : ℕ) → ∀ j,
      boundedKLIndex f (Fin.take t t.isLt.le h) j ≤
        boundedKLIndex f (Fin.take t t.isLt.le h) (h t).1 := by
  rw [ae_all_iff]
  intro t
  by_cases ht : k ≤ (t : ℕ)
  · have hval : Measurable fun p : History k t × Fin k ↦ (boundedKLIndex f p.1 p.2 : ℝ) :=
      measurable_from_prod_countable_left fun i ↦ measurable_boundedKLIndex f t i
    have hS : MeasurableSet {p : History k t × Fin k |
        ¬ ∀ j, (boundedKLIndex f p.1 j : ℝ) ≤ boundedKLIndex f p.1 p.2} :=
      measurableSet_setOfPred.mpr (Measurable.not (Measurable.forall fun j ↦
        measurableSet_setOfPred.mp (measurableSet_le
          ((measurable_boundedKLIndex f t j).comp measurable_fst) hval)))
    have h0 : ∀ g : History k t, π.kernel t g (Prod.mk g ⁻¹' {p : History k t × Fin k |
        ¬ ∀ j, (boundedKLIndex f p.1 j : ℝ) ≤ boundedKLIndex f p.1 p.2}) = 0 := fun g ↦
      measure_mono_null (fun a ha ↦ by simpa [Subtype.coe_le_coe] using ha)
        (ae_iff.1 (hπ.maximal t g ht))
    filter_upwards [ae_take_action_notMem ν π t hS h0] with h hh
    intro _ j
    have hh' : ∀ j, (boundedKLIndex f (Fin.take t t.isLt.le h) j : ℝ) ≤
        boundedKLIndex f (Fin.take t t.isLt.le h) (h t).1 := not_not.1 hh
    exact Subtype.coe_le_coe.1 (hh' j)
  · exact ae_of_all _ fun _ h' ↦ absurd h' ht

/-! ### A deterministic instance -/

/-- **An arm not yet pulled in the first rounds.** Let $h$ be a history of $t$ rounds of a
$k$-armed bandit with $t < k$. Some arm is pulled in no round of $h$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (Algorithm 2, p. 13)][klucb2013cappe], whose
initialization pulls each arm once; the statement is derived here. -/
theorem exists_pullCount_eq_zero_of_lt {t : ℕ} (h : History k t) (ht : t < k) :
    ∃ i, pullCount i h = 0 := by
  by_contra hne
  simp only [not_exists] at hne
  have hle : ∑ _i : Fin k, 1 ≤ ∑ i, pullCount i h :=
    sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.2 (hne i)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_pullCount] at hle
  omega

/-- **The arm of the least-index instance of kl-UCB for rewards in $[0, 1]$.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $h$ be a history of $t$ rounds of a $k$-armed bandit, with
arms $0, \dots, k - 1$. For an arm $a$ let $N_a(h)$ be the number of rounds of $h$ in which $a$ is
pulled and $U_a(h) = \sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)\}$ its
index, where $\hat\mu_a(h)$ is the mean of the rewards of $a$ in $h$ clipped to $[0, 1]$ ($0$ with
no pull), $d$ is the Bernoulli relative entropy and $0 \cdot \infty = 0$. The arm is the least
arm $a$ with $N_a(h) = 0$ if $t < k$, and the least arm $a$ with $U_a(h) = \max_b U_b(h)$ if
$t \ge k$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe], which fixes neither the order of the first pulls nor a rule among arms of
equal index; the least-index choices are introduced here. -/
noncomputable def boundedKLArm [NeZero k] (f : ℕ → ℝ) {t : ℕ} (h : History k t) : Fin k :=
  if ht : t < k then Fin.find (fun i ↦ pullCount i h = 0) (exists_pullCount_eq_zero_of_lt h ht)
  else ((List.finRange k).argmax fun i ↦ (boundedKLIndex f h i : ℝ)).getD 0

/-- **The least-index instance of kl-UCB first pulls arms not yet pulled.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $h$ be a history of $t < k$ rounds of a $k$-armed bandit.
The arm that the least-index instance of kl-UCB for rewards in $[0, 1]$ pulls after $h$, the least
arm that $h$ does not pull, is pulled in no round of $h$, and it is at most every arm that $h$ does
not pull.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (Algorithm 2, p. 13)][klucb2013cappe], whose
initialization pulls each arm once; the statement is derived here. -/
theorem boundedKLArm_spec_of_lt [NeZero k] (f : ℕ → ℝ) {t : ℕ} (h : History k t)
    (ht : t < k) :
    pullCount (boundedKLArm f h) h = 0 ∧ ∀ j, pullCount j h = 0 → boundedKLArm f h ≤ j := by
  rw [boundedKLArm, dite_eq_left ht]
  exact ⟨Fin.find_spec (p := fun i ↦ pullCount i h = 0) _,
    fun j hj ↦ not_lt.1 fun hlt ↦ Fin.find_min (p := fun i ↦ pullCount i h = 0) _ hlt hj⟩

private theorem argmax_some [NeZero k] (g : Fin k → ℝ) :
    ∃ m, (List.finRange k).argmax g = some m :=
  Option.ne_none_iff_exists'.mp fun h' ↦ by
    rw [List.argmax_eq_none, List.finRange_eq_nil_iff] at h'
    exact NeZero.ne k h'

/-- **The least-index instance of kl-UCB pulls an arm of largest index.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $h$ be a history of $t \ge k$ rounds of a $k$-armed bandit.
For an arm $a$ let $U_a(h) = \sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le
\max(f(t), 0)\}$ be its index, where $N_a(h)$ is the number of pulls of $a$ in $h$,
$\hat\mu_a(h)$ the mean of their rewards clipped to $[0, 1]$ ($0$ with no pull), $d$ the Bernoulli
relative entropy and $0 \cdot \infty = 0$. The arm $a^\ast$ that the least-index instance of kl-UCB
pulls after $h$ satisfies $U_b(h) \le U_{a^\ast}(h)$ for every arm $b$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe], which picks an arm of largest index; the statement for the least such arm
is derived here. -/
theorem boundedKLIndex_le_boundedKLArm [NeZero k] (f : ℕ → ℝ) {t : ℕ} (h : History k t)
    (ht : k ≤ t) (j : Fin k) : boundedKLIndex f h j ≤ boundedKLIndex f h (boundedKLArm f h) := by
  obtain ⟨m, hm⟩ := argmax_some fun i ↦ (boundedKLIndex f h i : ℝ)
  have harm : boundedKLArm f h = m := by
    rw [boundedKLArm, dite_eq_right (Nat.not_lt.2 ht), hm, Option.getD_some]
  rw [harm]
  exact Subtype.coe_le_coe.1
    (List.le_of_mem_argmax (f := fun i ↦ (boundedKLIndex f h i : ℝ)) (List.mem_finRange j) hm)

/-- **Measurability of the least-index instance of kl-UCB.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $t \ge 0$. The map that sends a history $h$ of $t$ rounds
of a $k$-armed bandit to the arm that the least-index instance of kl-UCB for rewards in $[0, 1]$
pulls after $h$ (the least arm that $h$ does not pull if $t < k$, the least arm of largest index
otherwise) is measurable. Histories carry the product of the discrete $\sigma$-algebra on the arms
and the Borel $\sigma$-algebra on the rewards.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§2, p. 5; Algorithm 2,
p. 13)][klucb2013cappe], where the choice of each round may use only the earlier observations; the
measurability is derived here. -/
theorem measurable_boundedKLArm [NeZero k] (f : ℕ → ℝ) (t : ℕ) :
    Measurable (boundedKLArm f : History k t → Fin k) := by
  by_cases ht : t < k
  · have hφ : (boundedKLArm f : History k t → Fin k) =
        (fun v : Fin k → ℕ ↦ if hv : ∃ i, v i = 0 then Fin.find (fun i ↦ v i = 0) hv else 0) ∘
          fun h i ↦ pullCount i h := by
      funext h
      simp only [boundedKLArm, dite_eq_left ht, Function.comp_apply,
        dite_eq_left (exists_pullCount_eq_zero_of_lt h ht)]
    rw [hφ]
    exact Measurable.comp (measurable_of_countable _)
      (measurable_pi_iff.2 fun i ↦ measurable_pullCount i)
  refine measurable_to_countable' fun m ↦ ?_
  have hset : (boundedKLArm f : History k t → Fin k) ⁻¹' {m} =
      {h | (∀ a : Fin k, (boundedKLIndex f h a : ℝ) ≤ boundedKLIndex f h m) ∧
        ∀ a : Fin k, (boundedKLIndex f h m : ℝ) ≤ boundedKLIndex f h a →
          (List.finRange k).idxOf m ≤ (List.finRange k).idxOf a} := by
    ext h
    obtain ⟨j, hj⟩ := argmax_some fun i ↦ (boundedKLIndex f h i : ℝ)
    rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, boundedKLArm, dite_eq_right ht,
      hj, Option.getD_some]
    constructor
    · rintro rfl
      obtain ⟨-, h1, h2⟩ := List.argmax_eq_some_iff.mp hj
      exact ⟨fun a ↦ h1 a (List.mem_finRange a), fun a ↦ h2 a (List.mem_finRange a)⟩
    · rintro ⟨h1, h2⟩
      have hm : (List.finRange k).argmax (fun i ↦ (boundedKLIndex f h i : ℝ)) = some m :=
        List.argmax_eq_some_iff.mpr ⟨List.mem_finRange m, fun a _ ↦ h1 a, fun a _ ha ↦ h2 a ha⟩
      rw [hj] at hm
      exact Option.some_injective _ hm
  rw [hset]
  refine measurableSet_setOfPred.mpr (Measurable.and (Measurable.forall fun a ↦ ?_)
    (Measurable.forall fun a ↦ Measurable.imp ?_ measurable_const))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_boundedKLIndex f t a) (measurable_boundedKLIndex f t m))
  · exact measurableSet_setOfPred.mp
      (measurableSet_le (measurable_boundedKLIndex f t m) (measurable_boundedKLIndex f t a))

/-- **The least-index instance of kl-UCB for rewards in $[0, 1]$.** Let $k \ge 1$ and let
$f : \mathbb{N} \to \mathbb{R}$. The policy is deterministic: after a history $h$ of $t$ rounds of
a $k$-armed bandit it pulls, with probability $1$, the least arm that $h$ does not pull if $t < k$,
and otherwise the least arm $a$ of largest index
$U_a(h) = \sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le \max(f(t), 0)\}$, where $N_a(h)$ is
the number of pulls of $a$ in $h$, $\hat\mu_a(h)$ the mean of their rewards clipped to $[0, 1]$
($0$ with no pull), $d$ the Bernoulli relative entropy and $0 \cdot \infty = 0$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe], which fixes neither the order of the first pulls nor a rule among arms of
equal index; the least-index choices are introduced here. -/
noncomputable def boundedKLUCB [NeZero k] (f : ℕ → ℝ) : Policy k where
  kernel t := Kernel.deterministic (boundedKLArm f) (measurable_boundedKLArm f t)
  isMarkovKernel_kernel t := Kernel.isMarkovKernel_deterministic (measurable_boundedKLArm f t)

/-- **The least-index instance follows kl-UCB.** Let $k \ge 1$ and let
$f : \mathbb{N} \to \mathbb{R}$. The deterministic policy that pulls, after a history $h$ of $t$
rounds of a $k$-armed bandit, the least arm that $h$ does not pull if $t < k$ and otherwise the
least arm of largest index $\sup\{q \in [0, 1] : N_a(h)\, d(\hat\mu_a(h), q) \le
\max(f(t), 0)\}$, where $N_a(h)$ is the number of pulls of $a$ in $h$, $\hat\mu_a(h)$ the mean of
their rewards clipped to $[0, 1]$ ($0$ with no pull), $d$ the Bernoulli relative entropy and
$0 \cdot \infty = 0$, follows kl-UCB for rewards in $[0, 1]$ with the schedule $f$: after every
history of $t < k$ rounds its law is carried by the arms not yet pulled, and after every history of
$t \ge k$ rounds by the arms of largest index.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§4.1, Eq. (12) and Algorithm 2,
p. 13)][klucb2013cappe]; the statement is derived here. -/
theorem isBoundedKLUCB_boundedKLUCB [NeZero k] (f : ℕ → ℝ) :
    IsBoundedKLUCB f (boundedKLUCB (k := k) f) where
  unplayed t h ht := by
    change ∀ᵐ i ∂Kernel.deterministic (boundedKLArm f) (measurable_boundedKLArm f t) h, _
    rw [Kernel.deterministic_apply, ae_dirac_iff (MeasurableSet.of_discrete)]
    exact (boundedKLArm_spec_of_lt f h ht).1
  maximal t h ht := by
    change ∀ᵐ i ∂Kernel.deterministic (boundedKLArm f) (measurable_boundedKLArm f t) h, _
    rw [Kernel.deterministic_apply, ae_dirac_iff (MeasurableSet.of_discrete)]
    exact boundedKLIndex_le_boundedKLArm f h ht

/-! ### The run on reward stacks -/

/- The least-index instance plays arm `t` after a history of `t < k` rounds that pulls each arm
below `t` once and no other arm. -/
private theorem boundedKLArm_eq_of_pullCount [NeZero k] (f : ℕ → ℝ) {t : ℕ} (h : History k t)
    (ht : t < k) (hc : ∀ i : Fin k, pullCount i h = if (i : ℕ) < t then 1 else 0) :
    boundedKLArm f h = ⟨t, ht⟩ := by
  obtain ⟨h1, h2⟩ := boundedKLArm_spec_of_lt f h ht
  refine le_antisymm (h2 _ (by rw [hc]; simp)) ?_
  rw [hc] at h1
  rw [Fin.le_def]
  by_contra hlt
  simp [not_le.1 hlt] at h1

/-- **The first pulls of the least-index instance on reward stacks.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$ and let $x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be real
reward stacks. Let $H_n$ be the history of $n$ rounds that the least-index instance of kl-UCB for
rewards in $[0, 1]$ with the schedule $f$ produces on $x$: round $t + 1$ pulls the arm $a$ that the
policy chooses after $H_t$ and receives the entry $x_{N_a(H_t), a}$ of the stack of $a$, where
$N_a(h)$ is the number of rounds of $h$ in which $a$ is pulled. For every $n \le k$ and every arm
$i$, $N_i(H_n) = 1$ if $i < n$ and $N_i(H_n) = 0$ otherwise.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (Algorithm 2, p. 13)][klucb2013cappe], whose
initialization pulls each arm once; the statement for the arms in increasing order is derived
here. -/
theorem pullCount_detRun_boundedKLArm_of_le [NeZero k] (f : ℕ → ℝ) (x : ℕ → Fin k → ℝ)
    (i : Fin k) {n : ℕ} (hn : n ≤ k) :
    pullCount i (detRun (fun _ h ↦ boundedKLArm f h) x n) = if (i : ℕ) < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [pullCount]
  | succ n ih =>
    have harm := boundedKLArm_eq_of_pullCount f (detRun (fun _ h ↦ boundedKLArm f h) x n)
      (Nat.lt_of_succ_le hn) fun j ↦ ih j (Nat.le_of_succ_le hn)
    rw [detRun_succ, pullCount_snoc, harm, ih i (Nat.le_of_succ_le hn)]
    by_cases hi : (i : ℕ) = n
    · have : (⟨n, Nat.lt_of_succ_le hn⟩ : Fin k) = i := Fin.ext hi.symm
      simp [this, hi]
    · have : (⟨n, Nat.lt_of_succ_le hn⟩ : Fin k) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
      simp only [this, ite_false, add_zero]
      by_cases hlt : (i : ℕ) < n
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have : ¬ (i : ℕ) < n + 1 := by omega
        simp [hlt, this]

/-- **The least-index instance pulls the arms in increasing order first.** Let $k \ge 1$, let
$f : \mathbb{N} \to \mathbb{R}$, let $x$ be real reward stacks and let $H_t$ be the history of $t$
rounds that the least-index instance of kl-UCB for rewards in $[0, 1]$ with the schedule $f$
produces on $x$, reading the reward of each pull from the next unused entry of the stack of the
pulled arm. For every $t < k$, the arm that the policy pulls after $H_t$, in round $t + 1$, is arm
$t$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (Algorithm 2, p. 13)][klucb2013cappe], whose
initialization pulls each arm once; the order is derived here. -/
theorem boundedKLArm_detRun_of_lt [NeZero k] (f : ℕ → ℝ) (x : ℕ → Fin k → ℝ) {t : ℕ}
    (ht : t < k) : boundedKLArm f (detRun (fun _ h ↦ boundedKLArm f h) x t) = ⟨t, ht⟩ :=
  boundedKLArm_eq_of_pullCount f _ ht fun j ↦ pullCount_detRun_boundedKLArm_of_le f x j ht.le

/-- **The kl-UCB index on reward stacks.** Let $f : \mathbb{N} \to \mathbb{R}$, let
$g = (g_t)_{t \ge 0}$ be a deterministic policy of a $k$-armed bandit, which pulls the arm
$g_t(h)$ after a history $h$ of $t$ rounds, let $x = (x_{s,j})_{s \ge 0,\ 0 \le j \le k - 1}$ be
real reward stacks and let $H_t$ be the history of $t$ rounds that $g$ produces on $x$, reading the
reward of each pull from the next unused entry of the stack of the pulled arm. For every arm $i$,
with $N = N_i(H_t)$ the number of pulls of $i$ in $H_t$, the kl-UCB index of $i$ after $H_t$ is
$$\sup\Bigl\{q \in [0, 1] : N\, d\Bigl(\Bigl[\frac{1}{N} \sum_{m=0}^{N-1} x_{m,i}\Bigr], q\Bigr)
\le \max\bigl(f(t), 0\bigr)\Bigr\},$$
where $[y]$ is $y$ clipped to $[0, 1]$, the mean is $0$ for $N = 0$, $d$ is the Bernoulli relative
entropy and $0 \cdot \infty = 0$: it is computed from the first $N$ entries of the stack of $i$.

Source: [O. Cappé, A. Garivier, O.-A. Maillard, R. Munos and G. Stoltz, *Kullback–Leibler upper
confidence bounds for optimal sequential allocation* (§2.2, p. 6; §4.1, p. 13)][klucb2013cappe],
which writes the empirical mean of an arm after $N_a(t)$ pulls from its first $N_a(t)$ rewards;
the statement on stacks is derived here. -/
theorem boundedKLIndex_detRun (f : ℕ → ℝ) (g : ∀ t, History k t → Fin k) (x : ℕ → Fin k → ℝ)
    (t : ℕ) (i : Fin k) :
    boundedKLIndex f (detRun g x t) i =
      klIndex (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((∑ m ∈ range (pullCount i (detRun g x t)), x m i) / pullCount i (detRun g x t)))
        (pullCount i (detRun g x t)) (f t) := by
  rw [boundedKLIndex, histMean_detRun g x le_rfl]

end Cslib.MachineLearning.KLUCB
