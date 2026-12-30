/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import CSLibExt.MachineLearning.Hedge
import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
import CSLibExt.MachineLearning.Bandit.ImplicitExploration

/-!
# Exp3 with implicit exploration

Exp3 with implicit exploration (Exp3-IX) plays exponential weights $p_t$ of estimated losses, as
Exp3 does, but divides each observed loss by the probability $o_t(i)$ of observing it plus a
constant $\gamma \ge 0$, instead of by $o_t(i)$ alone. For $\gamma = 0$ the estimates are unbiased
given the arms played before. For $\gamma > 0$ their conditional expectations are at most the
corresponding losses; this is not a bound on every path. With bandit feedback, $\gamma > 0$ and any
$\delta' > 0$, the probability that the sum of the estimates of an arm exceeds its cumulative loss
by more than $\log(1/\delta')/(2\gamma)$ is at most $\delta'$ (a step of the proof of the second
theorem, not stated separately).

Throughout: $k \ge 1$ arms, horizon $n$, $\eta > 0$, losses $y_t(i) \in [0,1]$ and directed feedback
graphs fixed in advance, with a loop at every arm. Thus $o_t(i) \ge p_t(i)>0$.

* `exp3ix_side_observations`: when playing an arm also reveals the losses of its neighbours in a
  directed graph $G_t$, the expected regret is at most
  $\log k / \eta + (\eta/2 + \gamma) \sum_t E[Q_t]$ with $Q_t = \sum_i p_t(i) / (o_t(i) + \gamma)$,
  and $Q_t \le m$ when the arms split into $m$ sets inside which every arm reveals every other; for
  $k \ge 2$, $m \ge 1$, $n \ge 1$ and $\eta = 2\gamma = \sqrt{\log k/(mn)}$ it is at most
  $2\sqrt{mn\log k}$. With full information one can take $m = 1$; with bandit feedback the partition
  into single arms gives $m = k$.
* `exp3ix_high_probability`: with bandit feedback, for $\gamma > 0$ and $\delta > 0$, with
  probability at least $1 - \delta$ the regret against every arm is at most an explicit bound, which
  is $2\sqrt{2kn\log k} + (\sqrt{kn/(2\log k)} + 1)\log(2/\delta)$ for $k \ge 2$, $n \ge 1$,
  $\gamma = \eta/2$ and $\eta = \sqrt{2\log k/(kn)}$.

## Implementation notes

The losses form a table $y_t(i) \in [0, 1]$ fixed in advance. The algorithm is described through
hypotheses: functions $L_t$ and $p_t$ of the arms played before round $t$, the cumulative
estimates and the exponential weights, satisfying the recursion of the algorithm, and a policy in
the sense of `Policy` that plays $p_t$ after the arms played before. The estimates read the table
only at the losses revealed by the arms played (a test checks this). The arms are then drawn from
`actionLaw`. The regret bounds go through the second-order bound of Hedge on the estimates along
every arm sequence, and through one-round computations of conditional expectations under
`actionLaw`.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006, Section 2.2, Theorem 2.2 (not read; unverified).
* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Section
  11.3 (Exp3, Eq. (11.7) and Algorithm 9) and Theorem 11.2 with its proof (not read; unverified).
* T. Kocák, G. Neu, M. Valko and R. Munos, *Efficient learning by implicit exploration in bandit
  problems with side observations*, Advances in Neural Information Processing Systems 27,
  2014.
* [G. Neu, *Explore no more: improved high-probability regret bounds for non-stochastic bandits*,
  Advances in Neural Information Processing Systems 28, 2015][neu2015explore].
-/

@[expose] public section

open Finset Cslib.MachineLearning.Hedge

namespace Cslib.MachineLearning.Bandit.Adversarial.Exp3ImplicitExploration

/-! ### Policies that play a given distribution after the past arms -/

variable {k : ℕ}

-- The expectation of a function of the next arm under a policy that plays `p t` after the past
-- arms.
private lemma expect_policy {π : Policy k} {p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hp0 : ∀ t a i, 0 ≤ p t a i)
    (hπ : ∀ t h i, π t h i = ENNReal.ofReal (p t (fun s => (h s).1) i)) (t : ℕ)
    (h : Fin t → Fin k × ℝ) (f : Fin k → ℝ) :
    (π t h).expect f = ∑ j, p t (fun s => (h s).1) j * f j := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hπ, ENNReal.toReal_ofReal (hp0 _ _ _)]

-- A one-step bound in expectation gives a bound over `n` rounds: if
-- `∑_j p_t(a)_j F_{t+1}(a, j) ≤ F_t(a) + G_t(a)`, then `E[F_n] ≤ C + ∑_{t < n} E[G_t]`.
private lemma expect_le_of_step {π : Policy k} {p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hp0 : ∀ t a i, 0 ≤ p t a i)
    (hπ : ∀ t h i, π t h i = ENNReal.ofReal (p t (fun s => (h s).1) i)) (y : ℕ → Fin k → ℝ)
    (F G : (t : ℕ) → (Fin t → Fin k) → ℝ) {C : ℝ} (hF0 : ∀ a, F 0 a ≤ C)
    (hstep : ∀ t a, ∑ j, p t a j * F (t + 1) (Fin.snoc a j) ≤ F t a + G t a) :
    ∀ n, (actionLaw π (fun s : Fin n => y s)).expect (F n) ≤
      C + ∑ t ∈ range n, (actionLaw π (fun s : Fin t => y s)).expect (G t) := by
  intro n
  induction n with
  | zero =>
    rw [actionLaw_zero, PMF.expect_eq_sum, Fintype.sum_unique, range_zero, sum_empty, add_zero]
    simp only [PMF.pure_apply, ite_true, ENNReal.toReal_one, one_mul]
    exact hF0 _
  | succ n ih =>
    rw [expect_actionLaw_succ]
    have hinit : (Fin.init fun s : Fin (n + 1) => y s) = fun s : Fin n => y s := rfl
    rw [hinit]
    have h1 : ∀ a : Fin n → Fin k, (π n (history (fun s : Fin n => y s) a)).expect
        (fun i => F (n + 1) (Fin.snoc a i)) ≤ F n a + G n a := fun a => by
      rw [expect_policy hp0 hπ]
      exact hstep n a
    refine (PMF.expect_le_expect h1).trans ?_
    have hsplit : (fun a => F n a + G n a) = F n + G n := rfl
    rw [hsplit, PMF.expect_add, sum_range_succ]
    linarith [ih]

-- Sums over the rounds of a sequence extended by one arm.
private lemma sum_snoc (y : ℕ → Fin k → ℝ) {n : ℕ} (a : Fin n → Fin k) (j : Fin k) :
    ∑ t : Fin (n + 1), y t ((Fin.snoc a j : Fin (n + 1) → Fin k) t) =
      ∑ t : Fin n, y t (a t) + y n j := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

-- The sum of the losses of one arm over `n + 1` rounds.
private lemma sum_succ (y : ℕ → Fin k → ℝ) (n : ℕ) (i : Fin k) :
    ∑ t : Fin (n + 1), y t i = ∑ t : Fin n, y t i + y n i := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]

/-! ### Hedge on the estimates -/

-- Along the arms `a`, the estimate vectors `L (t + 1) - L t` of the rounds, as a list for Hedge.
private noncomputable def ests (L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ) :
    {n : ℕ} → (Fin n → Fin k) → List (Fin k → ℝ)
  | 0, _ => []
  | n + 1, a => ests L (Fin.init a) ++ [fun i => L (n + 1) a i - L n (Fin.init a) i]

-- The total estimated loss of an arm along `a` is `L n a`.
private lemma expertLoss_ests {L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hL0 : ∀ a i, L 0 a i = 0) : ∀ {n : ℕ} (a : Fin n → Fin k) (i : Fin k),
    expertLoss i (ests L a) = L n a i
  | 0, a, i => by simp [ests, expertLoss, hL0]
  | n + 1, a, i => by
    have ih := expertLoss_ests hL0 (Fin.init a) i
    simp only [expertLoss] at ih ⊢
    rw [ests, List.map_append, List.sum_append, ih]
    simp

-- The Hedge weights after the estimates are the exponential weights of `L`.
private lemma weights_ests {L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hL0 : ∀ a i, L 0 a i = 0) (η : ℝ) {n : ℕ} (a : Fin n → Fin k) :
    weights η (ests L a) (fun _ => 1) = fun i => Real.exp (-η * L n a i) := by
  funext i
  rw [weights_apply, one_mul, expertLoss_ests hL0]

-- One round of Hedge from the exponential weights of `L` costs `∑_i p_i v_i`.
private lemma roundLoss_softmax {η : ℝ} {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    {n : ℕ} (a : Fin n → Fin k) (v : Fin k → ℝ) :
    roundLoss (fun i => Real.exp (-η * L n a i)) v = ∑ i, p n a i * v i := by
  simp only [roundLoss, total, hp, sum_div]
  exact sum_congr rfl fun i _ => by ring

-- Its second moment is `∑_i p_i v_i²`.
private lemma roundSq_softmax {η : ℝ} {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    {n : ℕ} (a : Fin n → Fin k) (v : Fin k → ℝ) :
    roundSq (fun i => Real.exp (-η * L n a i)) v = ∑ i, p n a i * v i ^ 2 := by
  simp only [roundSq, total, hp, sum_div]
  exact sum_congr rfl fun i _ => by ring

-- The loss of Hedge on the estimates, one round at a time.
private lemma algLoss_ests_succ {η : ℝ} {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hL0 : ∀ a i, L 0 a i = 0)
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    {n : ℕ} (a : Fin (n + 1) → Fin k) :
    algLoss η (ests L a) (fun _ => 1) = algLoss η (ests L (Fin.init a)) (fun _ => 1) +
      ∑ i, p n (Fin.init a) i * (L (n + 1) a i - L n (Fin.init a) i) := by
  rw [ests, algLoss_append, weights_ests hL0]
  simp only [algLoss, add_zero, roundLoss_softmax hp]

-- The second moments of Hedge on the estimates, one round at a time.
private lemma algSq_ests_succ {η : ℝ} {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hL0 : ∀ a i, L 0 a i = 0)
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    {n : ℕ} (a : Fin (n + 1) → Fin k) :
    algSq η (ests L a) (fun _ => 1) = algSq η (ests L (Fin.init a)) (fun _ => 1) +
      ∑ i, p n (Fin.init a) i * (L (n + 1) a i - L n (Fin.init a) i) ^ 2 := by
  rw [ests, algSq_append, weights_ests hL0]
  simp only [algSq, add_zero, roundSq_softmax hp]

-- The estimates are nonnegative when `L` does not decrease.
private lemma nonneg_ests {L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hinc : ∀ t (a : Fin (t + 1) → Fin k) i, L t (Fin.init a) i ≤ L (t + 1) a i) :
    ∀ {n : ℕ} (a : Fin n → Fin k), Hedge.Nonneg (ests L a)
  | 0, a => by simp [ests, Hedge.Nonneg]
  | n + 1, a => by
    intro ℓ hℓ i
    rw [ests, List.mem_append, List.mem_singleton] at hℓ
    rcases hℓ with hℓ | rfl
    · exact nonneg_ests hinc (Fin.init a) ℓ hℓ i
    · exact sub_nonneg.2 (hinc n a i)

-- The second-order bound of Hedge on the estimates along `a`.
private lemma hedge_ests {η : ℝ} (hη : 0 < η)
    {L : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ} (hL0 : ∀ a i, L 0 a i = 0)
    (hinc : ∀ t (a : Fin (t + 1) → Fin k) i, L t (Fin.init a) i ≤ L (t + 1) a i)
    {n : ℕ} (a : Fin n → Fin k) (i : Fin k) :
    algLoss η (ests L a) (fun _ => 1) ≤
      L n a i + η / 2 * algSq η (ests L a) (fun _ => 1) + Real.log k / η := by
  have h := algLoss_le_half_sq hη (ests L a) (nonneg_ests hinc a) i
  rwa [expertLoss_ests hL0] at h

-- The softmax distribution is positive and sums to one.
private lemma softmax_facts [NeZero k] {η : ℝ} {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ}
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j)) :
    (∀ t a i, 0 < p t a i) ∧ ∀ t a, ∑ i, p t a i = 1 := by
  refine ⟨fun t a i => ?_, fun t a => ?_⟩
  · rw [hp]
    exact div_pos (Real.exp_pos _) (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty)
  · simp only [hp, ← sum_div]
    exact div_self (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'

-- If the arms split into `m` sets inside which every arm reveals every other, then
-- `∑_i p_i / (o_i + γ) ≤ m`, where `o_i` is the probability of observing the loss of `i`.
private lemma sum_div_obs_le {G : Fin k → Fin k → Bool} {q : Fin k → ℝ}
    (hq : ∀ i, 0 < q i) {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ}
    (c : Fin k → Fin m) (hc : ∀ i j, c i = c j → G j i = true) :
    ∑ i, q i / ((∑ j, if G j i then q j else 0) + γ) ≤ m := by
  classical
  set P : Fin m → ℝ := fun r => ∑ j ∈ univ.filter (fun j => c j = r), q j with hP
  have hPi : ∀ i, q i ≤ P (c i) := fun i =>
    single_le_sum (f := q) (fun j _ => (hq j).le) (mem_filter.2 ⟨mem_univ i, rfl⟩)
  have hPo : ∀ i, P (c i) ≤ (∑ j, if G j i then q j else 0) + γ := fun i => by
    have h : P (c i) ≤ ∑ j, if G j i then q j else 0 := by
      simp only [hP]
      rw [sum_filter]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : c j = c i
      · simp only [hj, hc i j hj.symm, ↓reduceIte, le_refl]
      · simp only [hj, ↓reduceIte]
        split_ifs
        · exact (hq j).le
        · exact le_rfl
    linarith
  calc ∑ i, q i / ((∑ j, if G j i then q j else 0) + γ) ≤ ∑ i, q i / P (c i) :=
        sum_le_sum fun i _ => div_le_div_of_nonneg_left (hq i).le
          (lt_of_lt_of_le (hq i) (hPi i)) (hPo i)
    _ = ∑ r, ∑ i ∈ univ.filter (fun i => c i = r), q i / P (c i) :=
        (sum_fiberwise univ c _).symm
    _ = ∑ r, P r / P r := sum_congr rfl fun r _ => by
        rw [hP, sum_div]
        exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    _ ≤ ∑ _r : Fin m, (1 : ℝ) := sum_le_sum fun r _ => div_self_le_one _
    _ = m := by simp

/-- **Exp3 with implicit exploration and side observations: expected regret.** Let $k \ge 1$ be a
number of arms and $n$ a horizon, let $y_t(i) \in [0, 1]$ be the loss of arm $i$ in round $t$,
fixed in advance for every round $t \ge 0$, and let $\eta > 0$ and $\gamma \ge 0$. For every
round $t$ let $G_t$ be a directed graph on the arms with a loop at every arm: playing the arm $j$
in round $t$ reveals $y_t(i)$ for every arm $i$ with an edge $j \to i$. For every $t$ and every
sequence $b$ of $t$ arms let $L_t(b)$ and $p_t(b)$ be vectors indexed by the arms, with
$p_t(b)_i = e^{-\eta L_t(b)_i} / \sum_j e^{-\eta L_t(b)_j}$, $L_0 = 0$ and
$$L_{t+1}(b, j)_i = L_t(b)_i + \frac{y_t(i)\, \mathbb 1[j \to i]}{o_t(b)_i + \gamma}, \qquad
  o_t(b)_i = \sum_{j' \to i} p_t(b)_{j'},$$
where $(b, j)$ is $b$ followed by the arm $j$ and the edges are those of $G_t$. So the weights
depend on the losses only through those revealed by the arms played. Let a policy choose the arm $i$
in round $t$ with probability $p_t(b)_i$, where $b$ is the sequence of the arms it chose before. Let
$E$ be the expectation over the arms $a_0, \dots, a_{n-1}$ that it chooses in the first $n$ rounds,
$E_t$ the expectation over the arms of the first $t$ rounds, and
$Q_t(b) = \sum_i p_t(b)_i / (o_t(b)_i + \gamma)$.
Then:

1. for every arm $i$,
   $E[\sum_{t<n} y_t(a_t)] - \sum_{t<n} y_t(i) \le \log k / \eta +
   (\eta/2 + \gamma) \sum_{t<n} E_t[Q_t]$;
2. if for every $t$ the arms split into $m$ sets such that every arm of a set reveals every arm of
   the same set, then for every arm $i$ the same difference is at most
   $\log k / \eta + (\eta/2 + \gamma)\, n m$;
3. if moreover $\eta = \sqrt{\log k / (mn)}$ and $\gamma = \eta / 2$ (so that $k \ge 2$, $m \ge 1$
   and $n \ge 1$, because $\eta > 0$), then for every arm $i$ it is at most
   $2\sqrt{mn \log k}$.

A single group requires full information. With bandit feedback one can take $m=k$ singleton groups;
the group labels need not all be used.

Source: the algorithm and the one-round argument for item 1 are from T. Kocák, G. Neu, M. Valko and
R. Munos, *Efficient learning by implicit exploration in bandit problems with side observations*,
Advances in Neural Information Processing Systems 27, 2014, Sections 1 and 2, Theorem 1, which uses
adaptive rates. At $\gamma = 0$, item 1 and item 2 with $m=k$ for loops alone follow from Exp3: T.
Lattimore and Cs. Szepesvári, *Bandit Algorithms*, 2020, Section 11.3, Eq. (11.7), Algorithm 9 and
Theorem 11.2 with its proof (not read; unverified). For complete graphs at $\gamma=0$, item 1 and
item 2 with $m=1$ follow from N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*,
2006, Section 2.2, Theorem 2.2 (not read; unverified). Here item 1 uses fixed rates; the partition
argument and its tuning give items 2 and 3. -/
theorem exp3ix_side_observations [NeZero k] {η γ : ℝ} (hη : 0 < η) (hγ : 0 ≤ γ)
    {G : ℕ → Fin k → Fin k → Bool} (hG : ∀ t i, G t i i = true)
    {y : ℕ → Fin k → ℝ} (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1)
    {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ} {π : Policy k}
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    (hL0 : ∀ a i, L 0 a i = 0)
    (hL : ∀ t (a : Fin (t + 1) → Fin k) i, L (t + 1) a i = L t (Fin.init a) i +
      if G t (a (Fin.last t)) i then
        y t i / ((∑ j, if G t j i then p t (Fin.init a) j else 0) + γ) else 0)
    (hπ : ∀ t h i, π t h i = ENNReal.ofReal (p t (fun s => (h s).1) i)) (n : ℕ) :
    (∀ i, (actionLaw π (fun t : Fin n => y t)).expect (fun a => ∑ t : Fin n, y t (a t)) -
        ∑ t : Fin n, y t i ≤
      Real.log k / η + (η / 2 + γ) * ∑ t ∈ range n, (actionLaw π (fun s : Fin t => y s)).expect
        fun b => ∑ i, p t b i / ((∑ j, if G t j i then p t b j else 0) + γ)) ∧
    (∀ (m : ℕ) (c : ℕ → Fin k → Fin m), (∀ t i j, c t i = c t j → G t j i = true) →
      ∀ i, (actionLaw π (fun t : Fin n => y t)).expect (fun a => ∑ t : Fin n, y t (a t)) -
        ∑ t : Fin n, y t i ≤ Real.log k / η + (η / 2 + γ) * (n * m)) ∧
    (∀ (m : ℕ) (c : ℕ → Fin k → Fin m), (∀ t i j, c t i = c t j → G t j i = true) →
      η = √(Real.log k / (m * n)) → γ = η / 2 →
      ∀ i, (actionLaw π (fun t : Fin n => y t)).expect (fun a => ∑ t : Fin n, y t (a t)) -
        ∑ t : Fin n, y t i ≤ 2 * √(m * n * Real.log k)) := by
  obtain ⟨hp_pos, hp1⟩ := softmax_facts hp
  have hp0 : ∀ t a i, 0 ≤ p t a i := fun t a i => (hp_pos t a i).le
  -- The probability `o` of observing a loss, and the per-round quantity `Q`.
  set o : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ :=
    fun t b i => ∑ j, if G t j i then p t b j else 0 with ho_def
  set Q : (t : ℕ) → (Fin t → Fin k) → ℝ := fun t b => ∑ i, p t b i / (o t b i + γ) with hQ_def
  have hpo : ∀ t b i, p t b i ≤ o t b i := fun t b i => by
    have h := single_le_sum (f := fun j => if G t j i then p t b j else 0)
      (fun j _ => by split_ifs <;> simp [hp0]) (mem_univ i)
    simpa [hG] using h
  have ho_pos : ∀ t b i, 0 < o t b i + γ := fun t b i => by
    linarith [hp_pos t b i, hpo t b i]
  have hite : ∀ t b i (v : ℝ), ∑ j, p t b j * (if G t j i then v else 0) = v * o t b i := by
    intro t b i v
    simp only [ho_def, mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> ring
  -- The estimates after the arm `j`.
  set e : (t : ℕ) → (Fin t → Fin k) → Fin k → Fin k → ℝ :=
    fun t b j i => if G t j i then y t i / (o t b i + γ) else 0 with he_def
  have hLs : ∀ t (a : Fin t → Fin k) j i, L (t + 1) (Fin.snoc a j) i = L t a i + e t a j i := by
    intro t a j i
    rw [hL, Fin.init_snoc, Fin.snoc_last]
  have hinc : ∀ t (a : Fin (t + 1) → Fin k) i, L t (Fin.init a) i ≤ L (t + 1) a i := by
    intro t a i
    rw [hL]
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg (hy t i).1 (ho_pos t (Fin.init a) i).le)
    · rw [add_zero]
  -- The one-round bounds.
  have hround : ∀ t (a : Fin t → Fin k) (i : Fin k),
      ∑ j, p t a j * y t j - ∑ j, p t a j * ∑ i', p t a i' * e t a j i' +
        ∑ j, p t a j * e t a j i - y t i +
        η / 2 * ∑ j, p t a j * ∑ i', p t a i' * e t a j i' ^ 2 ≤ (η / 2 + γ) * Q t a := by
    intro t a i
    have hA1 : ∑ j, p t a j * ∑ i', p t a i' * e t a j i' =
        ∑ i', p t a i' * (y t i' / (o t a i' + γ) * o t a i') := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [← hite t a i' (y t i' / (o t a i' + γ)), mul_sum]
      exact sum_congr rfl fun j _ => by simp only [he_def]; ring
    have hA2 : ∑ j, p t a j * e t a j i = y t i / (o t a i + γ) * o t a i := hite t a i _
    have hA3 : ∑ j, p t a j * ∑ i', p t a i' * e t a j i' ^ 2 =
        ∑ i', p t a i' * ((y t i' / (o t a i' + γ)) ^ 2 * o t a i') := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i' _ => ?_
      rw [← hite t a i' ((y t i' / (o t a i' + γ)) ^ 2), mul_sum]
      exact sum_congr rfl fun j _ => by simp only [he_def]; split_ifs <;> ring
    rw [hA1, hA2, hA3]
    have hB1 : ∑ j, p t a j * y t j - ∑ i', p t a i' * (y t i' / (o t a i' + γ) * o t a i') ≤
        γ * Q t a := by
      rw [← sum_sub_distrib, hQ_def, mul_sum]
      refine sum_le_sum fun i' _ => ?_
      have hpos := ho_pos t a i'
      have hy1 := (hy t i').2
      have hy0 := (hy t i').1
      have e1 : p t a i' * y t i' - p t a i' * (y t i' / (o t a i' + γ) * o t a i') =
          γ * (p t a i' * y t i' / (o t a i' + γ)) := by
        field_simp
        ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hpos.le) hγ
      exact mul_le_of_le_one_right (hp0 t a i') hy1
    have hB2 : y t i / (o t a i + γ) * o t a i ≤ y t i := by
      have hpos := ho_pos t a i
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [(hy t i).1]
    have hB3 : ∑ i', p t a i' * ((y t i' / (o t a i' + γ)) ^ 2 * o t a i') ≤ Q t a := by
      rw [hQ_def]
      refine sum_le_sum fun i' _ => ?_
      have hpos := ho_pos t a i'
      have ho0 : 0 ≤ o t a i' := (hp0 t a i').trans (hpo t a i')
      have hy1 := (hy t i').2
      have hy0 := (hy t i').1
      rw [div_eq_mul_inv (p t a i')]
      refine mul_le_mul_of_nonneg_left ?_ (hp0 t a i')
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hy2 : y t i' ^ 2 ≤ 1 := by nlinarith
      have h1 : y t i' ^ 2 * o t a i' ≤ o t a i' + γ := by
        have := mul_le_of_le_one_left ho0 hy2
        linarith
      calc y t i' ^ 2 * o t a i' ≤ o t a i' + γ := h1
        _ = (o t a i' + γ)⁻¹ * (o t a i' + γ) ^ 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left hB3 (by linarith : (0 : ℝ) ≤ η / 2)]
  -- The potential of the induction, for a fixed arm `i`.
  have hmean : ∀ i, (actionLaw π (fun t : Fin n => y t)).expect (fun a => ∑ t : Fin n, y t (a t)) -
      ∑ t : Fin n, y t i ≤ Real.log k / η + (η / 2 + γ) *
        ∑ t ∈ range n, (actionLaw π (fun s : Fin t => y s)).expect (Q t) := by
    intro i
    set F : (t : ℕ) → (Fin t → Fin k) → ℝ := fun t a =>
      (∑ s : Fin t, y s (a s) - algLoss η (ests L a) (fun _ => 1)) +
        (L t a i - ∑ s : Fin t, y s i) + η / 2 * algSq η (ests L a) (fun _ => 1) with hF
    have hF0 : ∀ a, F 0 a ≤ 0 := fun a => by
      simp [hF, ests, algLoss, algSq, hL0]
    have hstep : ∀ t a, ∑ j, p t a j * F (t + 1) (Fin.snoc a j) ≤
        F t a + (η / 2 + γ) * Q t a := by
      intro t a
      have hFs : ∀ j, F (t + 1) (Fin.snoc a j) = F t a + (y t j -
          ∑ i', p t a i' * e t a j i' + e t a j i - y t i +
          η / 2 * ∑ i', p t a i' * e t a j i' ^ 2) := by
        intro j
        have h2 := algLoss_ests_succ hL0 hp (Fin.snoc a j : Fin (t + 1) → Fin k)
        have h3 := algSq_ests_succ hL0 hp (Fin.snoc a j : Fin (t + 1) → Fin k)
        rw [Fin.init_snoc] at h2 h3
        simp only [hF]
        rw [sum_snoc, sum_succ, h2, h3, hLs]
        simp only [hLs, add_sub_cancel_left]
        ring
      calc ∑ j, p t a j * F (t + 1) (Fin.snoc a j)
          = ∑ j, (p t a j * F t a + (p t a j * y t j -
              p t a j * ∑ i', p t a i' * e t a j i' + p t a j * e t a j i -
              p t a j * y t i + η / 2 * (p t a j * ∑ i', p t a i' * e t a j i' ^ 2))) :=
            sum_congr rfl fun j _ => by rw [hFs j]; ring
        _ = (∑ j, p t a j) * F t a + (∑ j, p t a j * y t j -
              ∑ j, p t a j * ∑ i', p t a i' * e t a j i' + ∑ j, p t a j * e t a j i -
              (∑ j, p t a j) * y t i +
              η / 2 * ∑ j, p t a j * ∑ i', p t a i' * e t a j i' ^ 2) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum]
        _ ≤ F t a + (η / 2 + γ) * Q t a := by
            rw [hp1]
            linarith [hround t a i]
    have hE := expect_le_of_step hp0 hπ y F (fun t b => (η / 2 + γ) * Q t b) hF0 hstep n
    simp only [PMF.expect_const_mul, ← mul_sum, zero_add] at hE
    -- Hedge along each arm sequence.
    have hpt : ∀ a : Fin n → Fin k, ∑ t : Fin n, y t (a t) ≤ (∑ t : Fin n, y t i +
        Real.log k / η) + F n a := fun a => by
      have h := hedge_ests hη hL0 hinc a i
      simp only [hF]
      linarith
    have h2 := PMF.expect_le_expect (p := actionLaw π (fun t : Fin n => y t)) hpt
    rw [PMF.expect_const_add] at h2
    linarith
  have hitem2 : ∀ (m : ℕ) (c : ℕ → Fin k → Fin m), (∀ t i j, c t i = c t j → G t j i = true) →
      ∀ i, (actionLaw π (fun t : Fin n => y t)).expect (fun a => ∑ t : Fin n, y t (a t)) -
        ∑ t : Fin n, y t i ≤ Real.log k / η + (η / 2 + γ) * (n * m) := by
    intro m c hc i
    refine (hmean i).trans ?_
    have hQm : ∀ t b, Q t b ≤ m := fun t b =>
      sum_div_obs_le (hp_pos t b) hγ (c t) (hc t)
    have hsum : ∑ t ∈ range n, (actionLaw π (fun s : Fin t => y s)).expect (Q t) ≤ n * m := by
      calc ∑ t ∈ range n, (actionLaw π (fun s : Fin t => y s)).expect (Q t)
          ≤ ∑ _t ∈ range n, (m : ℝ) := sum_le_sum fun t _ => by
            have := PMF.expect_le_expect (p := actionLaw π (fun s : Fin t => y s))
              (fun b => hQm t b)
            rwa [PMF.expect_const] at this
        _ = n * m := by simp
    have : 0 ≤ η / 2 + γ := by linarith
    nlinarith
  refine ⟨hmean, hitem2, fun m c hc hηm hγm i => (hitem2 m c hc i).trans (le_of_eq ?_)⟩
  have hX : 0 < Real.log k / (m * n) := by
    have h := hη
    rw [hηm] at h
    exact Real.sqrt_pos.1 h
  have hmn : 0 < (m : ℝ) * n := by
    rcases (mul_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) : (0 : ℝ) ≤ m * n).lt_or_eq
      with h | h
    · exact h
    · rw [← h, div_zero] at hX
      exact absurd hX (lt_irrefl 0)
  have hη2 : η ^ 2 = Real.log k / (m * n) := by
    rw [hηm]
    exact Real.sq_sqrt hX.le
  have hlog : Real.log k = η ^ 2 * (m * n) := by
    rw [hη2, div_mul_cancel₀ _ hmn.ne']
  have hsq : (m : ℝ) * n * Real.log k = (η * (m * n)) ^ 2 := by
    rw [hlog]
    ring
  rw [hsq, Real.sqrt_sq (by positivity), hγm, hlog]
  field_simp
  ring

/-! ### High probability with bandit feedback -/

-- The sum of the losses of the arms played over `n + 1` rounds.
private lemma sum_init (y : ℕ → Fin k → ℝ) {n : ℕ} (a : Fin (n + 1) → Fin k) :
    ∑ t : Fin (n + 1), y t (a t) = ∑ t : Fin n, y t (Fin.init a t) + y n (a (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init, Fin.val_castSucc, Fin.val_last]

-- Along the arms `a`, the total estimate `L m a i` of an arm is the sum over the rounds of the
-- implicit-exploration estimates `ixEstimate` of the arms played.
private lemma L_eq_sum_ixEstimate {γ : ℝ} {y : ℕ → Fin k → ℝ}
    {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ} {π : Policy k} (hp0 : ∀ t a i, 0 ≤ p t a i)
    (hL0 : ∀ a i, L 0 a i = 0)
    (hL : ∀ t (a : Fin (t + 1) → Fin k) i, L (t + 1) a i = L t (Fin.init a) i +
      if a (Fin.last t) = i then y t i / (p t (Fin.init a) i + γ) else 0)
    (hπ : ∀ t h i, π t h i = ENNReal.ofReal (p t (fun s => (h s).1) i)) :
    ∀ (m : ℕ) (a : Fin m → Fin k) (i : Fin k),
      L m a i = ∑ t : Fin m, ixEstimate π γ (fun t : Fin m => y t) a t i
  | 0, a, i => by simp [hL0]
  | m + 1, a, i => by
    rw [hL, L_eq_sum_ixEstimate hp0 hL0 hL hπ m (Fin.init a) i, Fin.sum_univ_castSucc]
    congr 1
    simp only [ixEstimate, Fin.val_last, hπ]
    rw [ENNReal.toReal_ofReal (hp0 _ _ _)]
    split_ifs
    · rfl
    · simp

/-- **Exp3 with implicit exploration: regret with high probability.** Let $k \ge 1$ be a number
of arms and $n$ a horizon, let $y_t(i) \in [0, 1]$ be the loss of arm $i$ in round $t$, fixed in
advance for every round $t \ge 0$, and let $\eta > 0$, $\gamma > 0$ and $\delta > 0$. For every
$t$ and every sequence $b$ of $t$ arms let $L_t(b)$ and $p_t(b)$ be vectors indexed by the arms,
with $p_t(b)_i = e^{-\eta L_t(b)_i} / \sum_j e^{-\eta L_t(b)_j}$, $L_0 = 0$ and
$$L_{t+1}(b, j)_i = L_t(b)_i + \frac{y_t(i)\, \mathbb 1[j = i]}{p_t(b)_i + \gamma},$$
where $(b, j)$ is $b$ followed by the arm $j$: only the loss of the arm played is used. Let a
policy choose the arm $i$ in round $t$ with probability $p_t(b)_i$, where $b$ is the sequence of
the arms it chose before, and let $a_0, \dots, a_{n-1}$ be the arms that it chooses in the first
$n$ rounds. Then:

1. the probability that some arm $i$ has
   $\sum_{t<n} y_t(a_t) - \sum_{t<n} y_t(i) > \log k / \eta + \log(2k/\delta)/(2\gamma) +
   (\eta/2 + \gamma)(kn + \log(2/\delta)/(2\gamma))$ is at most $\delta$;
2. if $\eta = \sqrt{2 \log k / (kn)}$ and $\gamma = \eta/2$ (so that $k \ge 2$ and $n \ge 1$,
   because $\eta > 0$), the probability that some arm $i$ has
   $\sum_{t<n} y_t(a_t) - \sum_{t<n} y_t(i) > 2\sqrt{2kn\log k} +
   (\sqrt{kn / (2\log k)} + 1) \log(2/\delta)$
   is at most $\delta$.

Source: [G. Neu, *Explore no more: improved high-probability regret bounds for non-stochastic
bandits*, 2015][neu2015explore], Lemma 1 and the proof of Theorem 1, give the concentration argument
and the tuned calculation in item 2. The stated Theorem 1 has $\sqrt{2kn/\log k}$ in place of
$\sqrt{kn/(2\log k)}$; the smaller coefficient follows from its proof. Derived here: item 1 without
the restriction $\eta \le 2\gamma$, for arbitrary positive $\eta$ and $\gamma$. -/
theorem exp3ix_high_probability [NeZero k] {η γ δ : ℝ} (hη : 0 < η) (hγ : 0 < γ) (hδ : 0 < δ)
    {y : ℕ → Fin k → ℝ} (hy : ∀ t i, y t i ∈ Set.Icc (0 : ℝ) 1)
    {L p : (t : ℕ) → (Fin t → Fin k) → Fin k → ℝ} {π : Policy k}
    (hp : ∀ t a i, p t a i = Real.exp (-η * L t a i) / ∑ j, Real.exp (-η * L t a j))
    (hL0 : ∀ a i, L 0 a i = 0)
    (hL : ∀ t (a : Fin (t + 1) → Fin k) i, L (t + 1) a i = L t (Fin.init a) i +
      if a (Fin.last t) = i then y t i / (p t (Fin.init a) i + γ) else 0)
    (hπ : ∀ t h i, π t h i = ENNReal.ofReal (p t (fun s => (h s).1) i)) (n : ℕ) :
    (actionLaw π (fun t : Fin n => y t)).toOuterMeasure
      {a | ∃ i, Real.log k / η + Real.log (2 * k / δ) / (2 * γ) +
          (η / 2 + γ) * (k * n + Real.log (2 / δ) / (2 * γ)) <
        ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i} ≤ ENNReal.ofReal δ ∧
    (η = √(2 * Real.log k / (k * n)) → γ = η / 2 →
      (actionLaw π (fun t : Fin n => y t)).toOuterMeasure
        {a | ∃ i, 2 * √(2 * k * n * Real.log k) +
            (√(k * n / (2 * Real.log k)) + 1) * Real.log (2 / δ) <
          ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i} ≤ ENNReal.ofReal δ) := by
  obtain ⟨hp_pos, hp1⟩ := softmax_facts hp
  have hp0 : ∀ t a i, 0 ≤ p t a i := fun t a i => (hp_pos t a i).le
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne k))
  have hinc : ∀ t (a : Fin (t + 1) → Fin k) i, L t (Fin.init a) i ≤ L (t + 1) a i := by
    intro t a i
    rw [hL]
    split_ifs
    · exact le_add_of_nonneg_right (div_nonneg (hy t i).1 (by linarith [hp_pos t (Fin.init a) i]))
    · rw [add_zero]
  -- Along every arm sequence, the loss is the loss of Hedge plus `γ` times the estimates, and
  -- the second moments are at most the estimates.
  have hP : ∀ {m : ℕ} (a : Fin m → Fin k), ∑ t : Fin m, y t (a t) =
      algLoss η (ests L a) (fun _ => 1) + γ * ∑ i, L m a i ∧
      algSq η (ests L a) (fun _ => 1) ≤ ∑ i, L m a i := by
    intro m
    induction m with
    | zero => intro a; simp [ests, algLoss, algSq, hL0]
    | succ m ih =>
      intro a
      obtain ⟨ih1, ih2⟩ := ih (Fin.init a)
      have hinc' : ∀ i, L (m + 1) a i - L m (Fin.init a) i =
          if a (Fin.last m) = i then y m i / (p m (Fin.init a) i + γ) else 0 := fun i => by
        rw [hL]
        ring
      have hpos := hp_pos m (Fin.init a) (a (Fin.last m))
      have hsplit : ∑ i, L (m + 1) a i = ∑ i, L m (Fin.init a) i +
          ∑ i, (L (m + 1) a i - L m (Fin.init a) i) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      refine ⟨?_, ?_⟩
      · rw [sum_init, ih1, algLoss_ests_succ hL0 hp, hsplit]
        simp only [hinc', mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
        field_simp
        ring
      · rw [algSq_ests_succ hL0 hp]
        rw [hsplit]
        refine add_le_add ih2 (sum_le_sum fun i _ => ?_)
        rw [hinc' i]
        split_ifs with hi
        · subst hi
          have hpg : 0 < p m (Fin.init a) (a (Fin.last m)) + γ := by linarith
          have hy0 := (hy m (a (Fin.last m))).1
          have hy1 := (hy m (a (Fin.last m))).2
          have h1 : p m (Fin.init a) (a (Fin.last m)) * y m (a (Fin.last m)) ≤
              p m (Fin.init a) (a (Fin.last m)) + γ := by
            nlinarith [hp0 m (Fin.init a) (a (Fin.last m))]
          rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hpg]
          nlinarith [mul_nonneg (mul_nonneg hy0 hpg.le) (sub_nonneg.2 h1)]
        · simp
  -- Along every arm sequence.
  have hpt : ∀ (a : Fin n → Fin k) (i : Fin k), ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i ≤
      (L n a i - ∑ t : Fin n, y t i) + (η / 2 + γ) * ∑ i', L n a i' + Real.log k / η := by
    intro a i
    obtain ⟨h1, h2⟩ := hP a
    have h3 := hedge_ests hη hL0 hinc a i
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ η / 2)
    linarith
  -- The events of the union bound, and their probabilities.
  set Z : Finset (Fin k) → (Fin n → Fin k) → ℝ :=
    fun K a => 2 * γ * ∑ i ∈ K, (L n a i - ∑ t : Fin n, y t i) with hZ
  -- The coefficients `2γ` on a set of arms `K` and `0` elsewhere: `Z K` is the weighted deviation
  -- of the implicit-exploration estimates with these coefficients.
  set α : Finset (Fin k) → (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ :=
    fun K _ _ i => if i ∈ K then 2 * γ else 0 with hα
  have hαK : ∀ K t h i, 0 ≤ α K t h i ∧ α K t h i ≤ 2 * γ := by
    intro K t h i
    simp only [hα]
    split_ifs <;> constructor <;> linarith
  have hZK : ∀ K a, Z K a = ∑ t : Fin n, ∑ i, α K t (Fin.take t t.isLt.le
      (history (fun t : Fin n => y t) a)) i *
        (ixEstimate π γ (fun t : Fin n => y t) a t i - y t i) := by
    intro K a
    simp only [hZ, hα, L_eq_sum_ixEstimate hp0 hL0 hL hπ n, ite_mul, zero_mul,
      ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum, ← sum_sub_distrib]
    exact sum_comm
  have hy' : ∀ (t : Fin n) i, 0 ≤ y t i ∧ y t i ≤ 1 := fun t i => hy t i
  -- Every arm at once, at the level `δ / 2`.
  have hA := toOuterMeasure_exists_le_sum_ixEstimate_sub_le π hγ (fun t : Fin n => y t) hy'
    (by positivity : (0 : ℝ) < δ / 2)
  have hB : (actionLaw π (fun t : Fin n => y t)).toOuterMeasure
      {a | Real.log (2 / δ) < Z univ a} ≤ ENNReal.ofReal (δ / 2) := by
    refine (MeasureTheory.measure_mono (Set.ofPred_subset_ofPred.2 fun a ha => ?_)).trans
      ((expect_exp_le_one_and_toOuterMeasure_le π hγ _ hy' (α univ) (hαK univ)).2 _
        (by positivity : (0 : ℝ) < δ / 2))
    rw [one_div_div, ← hZK]
    exact ha.le
  have hysum : ∑ i' : Fin k, ∑ t : Fin n, y t i' ≤ k * n := by
    calc ∑ i' : Fin k, ∑ t : Fin n, y t i' ≤ ∑ _i' : Fin k, ∑ _t : Fin n, (1 : ℝ) :=
          sum_le_sum fun i' _ => sum_le_sum fun t _ => (hy t i').2
      _ = k * n := by simp
  have item1 : (actionLaw π (fun t : Fin n => y t)).toOuterMeasure
      {a | ∃ i, Real.log k / η + Real.log (2 * k / δ) / (2 * γ) +
          (η / 2 + γ) * (k * n + Real.log (2 / δ) / (2 * γ)) <
        ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i} ≤ ENNReal.ofReal δ := by
    have hsub : {a | ∃ i, Real.log k / η + Real.log (2 * k / δ) / (2 * γ) +
          (η / 2 + γ) * (k * n + Real.log (2 / δ) / (2 * γ)) <
          ∑ t : Fin n, y t (a t) - ∑ t : Fin n, y t i} ⊆
        {a | ∃ i, Real.log (k / (δ / 2)) / (2 * γ) ≤
          ∑ t : Fin n, (ixEstimate π γ (fun t : Fin n => y t) a t i - y t i)} ∪
        {a | Real.log (2 / δ) < Z univ a} := by
      intro a ha
      obtain ⟨i, hi⟩ := ha
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le, not_lt] at hnot
      obtain ⟨h1, h2⟩ := hnot
      simp only [hZ] at h2
      rw [sum_sub_distrib] at h2
      have e1 : L n a i - ∑ t : Fin n, y t i ≤ Real.log (2 * k / δ) / (2 * γ) := by
        have := (h1 i).le
        rwa [sum_sub_distrib, ← L_eq_sum_ixEstimate hp0 hL0 hL hπ n,
          show (k : ℝ) / (δ / 2) = 2 * k / δ by field_simp] at this
      have e2 : ∑ i', L n a i' ≤ k * n + Real.log (2 / δ) / (2 * γ) := by
        have : ∑ i', L n a i' - ∑ i' : Fin k, ∑ t : Fin n, y t i' ≤
            Real.log (2 / δ) / (2 * γ) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        linarith
      have e3 := mul_le_mul_of_nonneg_left e2 (by linarith : (0 : ℝ) ≤ η / 2 + γ)
      linarith [hpt a i]
    refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_union_le _ _).trans
      ((add_le_add hA hB).trans_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  refine ⟨item1, fun hηe hγe => ?_⟩
  have hX : 0 < 2 * Real.log k / (k * n) := by
    have h := hη
    rw [hηe] at h
    exact Real.sqrt_pos.1 h
  have hkn : 0 < (k : ℝ) * n := by
    rcases (mul_nonneg hk.le (Nat.cast_nonneg n) : (0 : ℝ) ≤ k * n).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hX
      exact absurd hX (lt_irrefl 0)
  have hη2 : η ^ 2 = 2 * Real.log k / (k * n) := by
    rw [hηe]
    exact Real.sq_sqrt hX.le
  have hlog : 2 * Real.log k = η ^ 2 * (k * n) := by
    rw [hη2, div_mul_cancel₀ _ hkn.ne']
  have h1 : √(2 * k * n * Real.log k) = η * (k * n) := by
    rw [show (2 : ℝ) * k * n * Real.log k = (η * (k * n)) ^ 2 by
      linear_combination ((k : ℝ) * n) * hlog]
    exact Real.sqrt_sq (by positivity)
  have h2 : √(k * n / (2 * Real.log k)) = 1 / η := by
    rw [hlog, show (k : ℝ) * n / (η ^ 2 * (k * n)) = (1 / η) ^ 2 by
      rw [div_pow, one_pow, mul_comm (η ^ 2), ← div_div, div_self hkn.ne']]
    exact Real.sqrt_sq (by positivity)
  have h3 : Real.log (2 * k / δ) = Real.log k + Real.log (2 / δ) := by
    rw [show (2 : ℝ) * k / δ = k * (2 / δ) by ring, Real.log_mul hk.ne' (by positivity)]
  have hBB : 2 * √(2 * k * n * Real.log k) + (√(k * n / (2 * Real.log k)) + 1) *
      Real.log (2 / δ) = Real.log k / η + Real.log (2 * k / δ) / (2 * γ) +
        (η / 2 + γ) * (k * n + Real.log (2 / δ) / (2 * γ)) := by
    have hlog' : Real.log k = η ^ 2 * (k * n) / 2 := by linarith
    rw [h1, h2, h3, hγe, hlog']
    field_simp
    ring
  rw [hBB]
  exact item1

end Cslib.MachineLearning.Bandit.Adversarial.Exp3ImplicitExploration
