/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.CopiesOfAnswers
public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import MathlibExt.Probability.FiniteProbability
import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Answers that a von Neumann winner does not need

A policy over answers is chosen from preferences between answers. New answers that the policy beats
or ties are then added, or answers that it does not use are removed. Should the choice change? For
a von Neumann winner of the preference game it need not; for the answer with the best mean win
rate, it can.

Let $Y$ be a finite set of answers and $P(y, y')$ the probability that $y$ is preferred to $y'$.
For probabilities $\pi, \pi'$ on a set $T$ of answers,
$P(\pi \succ \pi') = \sum_{y, y' \in T} \pi(y)\, \pi'(y')\, P(y, y')$, and a von Neumann winner of
the game on $T$ is a probability $\pi$ on $T$ with $P(\pi \succ \pi') \ge 1/2$ for every $\pi'$. A
probability on a subset $S$ is seen as a probability on $Y$ that vanishes outside $S$. A
probability beats or ties an answer when it is preferred to it with probability at least $1/2$.

## Results

* `isVonNeumannWinner_map_val`: a probability $\sigma$ on $S$ is a von Neumann winner on $Y$
  exactly when it is one on $S$ and $P(\sigma \succ z) \ge 1/2$ for every answer $z$ outside $S$,
  with no condition on $P$. When $P(y, y') + P(y', y) = 1$, $\sigma$ is a winner on $S$ and
  $P(\sigma \succ z) > 1/2$ for every $z$ outside $S$, every von Neumann winner on $Y$ gives
  probability $0$ outside $S$, and if $\sigma$ is the only winner on $S$ it is the only one on $Y$.
* `meanWinRate`: the probability that an answer is preferred to an answer drawn uniformly, itself
  included.
* `meanWinRate_changes`: with $P(a, b) = P(a, c) = 3/5$, $P(b, c) = 1$ and
  $P(y, y') + P(y', y) = 1$, the answer $a$ has the best mean win rate in $\{a, b\}$, $11/20$
  against $9/20$, but $b$ has it in $\{a, b, c\}$, $19/30$ against $17/30$, although $c$ loses to
  both and the point mass at $a$ is the only von Neumann winner in both sets.

A probability on some of the answers is a von Neumann winner among all of them when it is one among
these and beats or ties every other answer: so answers that a winner does not use can be removed,
and answers that it beats or ties can be added, and it stays a winner. A ranking by mean win rates
depends on the whole pool of answers: adding an answer that loses to every other one can change
which answer is first. When a finite population Bradley–Terry fit exists and $P$ is complementary,
that is, $P(y, y') + P(y', y) = 1$, the Bradley–Terry model fitted to these preferences under a
policy $\pi$ gives every answer of the support of $\pi$ the probability of being preferred to $\pi$
that $P$ gives it: R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024
(arXiv:2312.00886v4), Appendix B, Proposition 2, p. 15 (not read; unverified). For the uniform law
$\pi$ it is the mean win rate, the score studied here. Nothing is claimed on the game with a penalty
of relative entropy to a reference: when $P(y, y') + P(y', y) = 1$, the penalty is positive and the
reference charges every answer, its equilibrium charges every answer.

## Implementation notes

A subset is a finite set `S` of answers, the game on `S` is the game on the subtype with the same
preferences, and a probability `σ` on `S` is seen on `Y` as `σ.map Subtype.val`. The von Neumann
winners are those of `Unregularized.IsVonNeumannWinner`, tested on point masses by
`Unregularized.isVonNeumannWinner_iff_forall_pure`.

## References

* R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (arXiv:2312.00886v4) (not read;
  unverified), for the preference game, the probability that an answer is preferred to a policy
  (Section 3, p. 3) and the Bradley–Terry model fitted under a policy (Appendix B, Proposition 2, p.
  15).
* W. S. Zwicker, *Introduction to the theory of voting*, chapter 2 of F. Brandt, V. Conitzer, U.
  Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge
  University Press, 2016 (not read; unverified), for an answer that beats every other one and is not
  first for the Borda count.
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame.OtherAnswers

open Unregularized
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {Y : Type*} [Fintype Y]

/-- **Mean win rate.** Let $Y$ be a finite set of answers and $P : Y \times Y \to \mathbb{R}$ a
preference, $P(y, y')$ being read as the probability that $y$ is preferred to $y'$. The mean win
rate of an answer $y$ is $\frac{1}{|Y|} \sum_{y' \in Y} P(y, y')$: the probability that $y$ is
preferred to an answer drawn uniformly from $Y$, the answer $y$ itself included, which counts as
$P(y, y)$, equal to $1/2$ when $P(y, y') + P(y', y) = 1$ for all $y, y'$. For empty $Y$ the division
is by $0$, with $u/0 = 0$.

Source: the probability $P(y \succ \pi') = \sum_{y'} \pi'(y')\, P(y, y')$ that an answer $y$ is
preferred to a policy $\pi'$, of R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024
(arXiv:2312.00886v4), Section 3, p. 3 (not read; unverified), at the uniform law $\pi'$ on $Y$. It
is the mean win rate of a text when every text is its own meaning. -/
noncomputable abbrev meanWinRate (P : Y → Y → ℝ) (y : Y) : ℝ :=
  CopiesOfAnswers.meanWinRate P id y

omit [Fintype Y] in
-- The law on `Y` of a law on a set of answers, at an answer of the set.
private theorem map_val_apply_coe {S : Finset Y} (σ : PMF S) (a : S) :
    (σ.map Subtype.val) a = σ a := by
  classical
  rw [PMF.map_apply, tsum_fintype (L := .unconditional _),
    Finset.sum_eq_single a (fun b _ hb => ite_eq_right_iff.2 fun e =>
      absurd (Subtype.ext e).symm hb) (by simp)]
  simp

omit [Fintype Y] in
-- The law on `Y` of a law on a set of answers, outside the set.
private theorem map_val_apply_of_notMem {S : Finset Y} (σ : PMF S) {y : Y} (hy : y ∉ S) :
    (σ.map Subtype.val) y = 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype (L := .unconditional _)]
  exact Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun e => absurd (e ▸ b.2) hy

-- Sums against the law on `Y` of a law on a set of answers.
private theorem sum_map_val {S : Finset Y} (σ : PMF S) (g : Y → ℝ) :
    ∑ y, ((σ.map Subtype.val) y).toReal * g y = ∑ a : S, (σ a).toReal * g a := by
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  simpa [PMF.expect_eq_sum] using PMF.expect_map (p := σ) Subtype.val g

-- The law on `Y` of `σ` is a winner exactly when `σ` is a winner of the game on `S` and is
-- preferred with probability at least `1/2` to every answer outside `S`.
private theorem map_val_iff (P : Y → Y → ℝ) (S : Finset Y) (σ : PMF S) :
    IsVonNeumannWinner P (σ.map Subtype.val) ↔
      IsVonNeumannWinner (fun a b : S => P a b) σ ∧
        ∀ z ∉ S, 1 / 2 ≤ ∑ a, (σ a).toReal * P a z := by
  rw [isVonNeumannWinner_iff_forall_pure, isVonNeumannWinner_iff_forall_pure]
  simp only [sum_map_val σ]
  constructor
  · exact fun h => ⟨fun y => h y, fun z _ => h z⟩
  · intro h y
    by_cases hy : y ∈ S
    · exact h.1 ⟨y, hy⟩
    · exact h.2 y hy

-- With strict preferences against the answers outside `S`, every winner charges only `S`.
private theorem eq_zero_of_strict {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {S : Finset Y} {σ : PMF S} (hσ : IsVonNeumannWinner (fun a b : S => P a b) σ)
    (hstrict : ∀ z ∉ S, 1 / 2 < ∑ a, (σ a).toReal * P a z) {ρ : PMF Y}
    (hρ : IsVonNeumannWinner P ρ) (z : Y) (hz : z ∉ S) : ρ z = 0 := by
  by_contra hρz
  have hc : ∀ y', 1 / 2 ≤ ∑ a : S, (σ a).toReal * P a y' := by
    intro y'
    by_cases hy : y' ∈ S
    · exact isVonNeumannWinner_iff_forall_pure.1 hσ ⟨y', hy⟩
    · exact (hstrict y' hy).le
  have hpref : Unregularized.preference P (σ.map Subtype.val) ρ =
      ∑ y', (ρ y').toReal * ∑ a : S, (σ a).toReal * P a y' := by
    unfold Unregularized.preference
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [sum_map_val σ (fun y => (ρ y').toReal * P y y')]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hgt : 1 / 2 < Unregularized.preference P (σ.map Subtype.val) ρ := by
    rw [hpref]
    calc (1 / 2 : ℝ) = ∑ y', (ρ y').toReal * (1 / 2) := by
          rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]
      _ < _ := Finset.sum_lt_sum
          (fun y' _ => mul_le_mul_of_nonneg_left (hc y') ENNReal.toReal_nonneg)
          ⟨z, Finset.mem_univ _, mul_lt_mul_of_pos_left (hstrict z hz)
            (ENNReal.toReal_pos hρz (ρ.apply_ne_top z))⟩
  have h1 := hρ (σ.map Subtype.val)
  have h2 := Unregularized.preference_add_preference_swap hP (σ.map Subtype.val) ρ
  linarith

omit [Fintype Y] in
-- A law on `Y` that charges only `S` is the law on `Y` of a law on `S`.
private theorem exists_map_val [Finite Y] {S : Finset Y} {ρ : PMF Y}
    (h0 : ∀ z ∉ S, ρ z = 0) : ∃ τ : PMF S, τ.map Subtype.val = ρ := by
  have := Fintype.ofFinite Y
  refine ⟨PMF.ofFintype (fun a => ρ a) ?_, ?_⟩
  · rw [Finset.sum_coe_sort S (fun y => ρ y),
      Finset.sum_subset (Finset.subset_univ S) (fun y _ hy => h0 y hy),
      ← tsum_fintype (L := .unconditional _)]
    exact ρ.tsum_coe
  · ext y
    by_cases h : y ∈ S
    · rw [show y = ((⟨y, h⟩ : S) : Y) from rfl, map_val_apply_coe, PMF.ofFintype_apply]
    · rw [map_val_apply_of_notMem _ h, h0 y h]

/-- **A law on a set $S$ of answers is a von Neumann winner among all the answers exactly when it
is one on $S$ and wins with probability at least $1/2$ against every other answer; when
$P(y, y') + P(y', y) = 1$, if it is one on $S$ and wins with probability above $1/2$ against every
other answer, no von Neumann winner uses an answer outside $S$, and if it is moreover the only one
on $S$, it is the only one.** Let $Y$ be a finite set of answers, $P : Y \times Y \to \mathbb{R}$ a
preference and $S$ a subset of $Y$. For probabilities $\pi$ and $\pi'$ on a finite set $T$ of
answers and a preference $Q$ on $T$, let
$Q(\pi \succ \pi') = \sum_{y, y' \in T} \pi(y)\, \pi'(y')\, Q(y, y')$; a von Neumann winner of the
game on $T$ is a probability $\pi$ on $T$ with $Q(\pi \succ \pi') \ge 1/2$ for every probability
$\pi'$ on $T$. The game on $S$ uses the restriction of $P$ to $S$. A probability $\sigma$ on $S$ is
seen as the probability on $Y$ that agrees with $\sigma$ on $S$ and vanishes outside $S$; the
probabilities on $Y$ that charge only $S$ are exactly these. For an answer $z$, let
$P(\sigma \succ z) = \sum_{a \in S} \sigma(a)\, P(a, z)$. Then:

1. $\sigma$ is a von Neumann winner of the game on $Y$ if and only if it is one of the game on $S$
   and $P(\sigma \succ z) \ge 1/2$ for every $z \in Y \setminus S$;
2. if $P(y, y') + P(y', y) = 1$ for all $y, y'$, $\sigma$ is a von Neumann winner of the game on $S$
   and $P(\sigma \succ z) > 1/2$ for every $z \in Y \setminus S$, then every von Neumann winner of
   the game on $Y$ gives probability $0$ to every $z \in Y \setminus S$;
3. if $P(y, y') + P(y', y) = 1$ for all $y, y'$, $\sigma$ is the only von Neumann winner of the game
   on $S$ and $P(\sigma \succ z) > 1/2$ for every $z \in Y \setminus S$, then $\sigma$ is the only
   von Neumann winner of the game on $Y$.

Source: derived here. The preference game between two policies, whose von Neumann winners are its
Nash equilibria, is that of R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (not
read; unverified). -/
theorem isVonNeumannWinner_map_val (P : Y → Y → ℝ) (S : Finset Y) (σ : PMF S) :
    (IsVonNeumannWinner P (σ.map Subtype.val) ↔
      IsVonNeumannWinner (fun a b : S => P a b) σ ∧
        ∀ z ∉ S, 1 / 2 ≤ ∑ a, (σ a).toReal * P a z) ∧
    ((∀ y y', P y y' + P y' y = 1) → IsVonNeumannWinner (fun a b : S => P a b) σ →
      (∀ z ∉ S, 1 / 2 < ∑ a, (σ a).toReal * P a z) →
      ∀ ρ, IsVonNeumannWinner P ρ → ∀ z ∉ S, ρ z = 0) ∧
    ((∀ y y', P y y' + P y' y = 1) →
      (∀ τ, IsVonNeumannWinner (fun a b : S => P a b) τ ↔ τ = σ) →
      (∀ z ∉ S, 1 / 2 < ∑ a, (σ a).toReal * P a z) →
      ∀ ρ, IsVonNeumannWinner P ρ ↔ ρ = σ.map Subtype.val) := by
  refine ⟨map_val_iff P S σ, fun hP hσ hstrict ρ hρ z hz => eq_zero_of_strict hP hσ hstrict hρ z hz,
    fun hP huniq hstrict ρ => ?_⟩
  have hσ : IsVonNeumannWinner (fun a b : S => P a b) σ := (huniq σ).2 rfl
  constructor
  · intro hρ
    obtain ⟨τ, hτ⟩ := exists_map_val fun z hz => eq_zero_of_strict hP hσ hstrict hρ z hz
    rw [← hτ] at hρ ⊢
    rw [(huniq τ).1 ((map_val_iff P S τ).1 hρ).1]
  · rintro rfl
    exact (map_val_iff P S σ).2 ⟨hσ, fun z hz => (hstrict z hz).le⟩

/-- **With $P(a, b) = P(a, c) = 3/5$, $P(b, c) = 1$ and $P(y, y') + P(y', y) = 1$, the answer $a$
has the best mean win rate among $a$ and $b$, but $b$ has it once $c$ is added, although $c$ loses
to both and $a$ is the only von Neumann winner in both cases.** Take three answers $a, b, c$ and a
preference $P$ with $P(y, y') + P(y', y) = 1$ for all $y, y'$, $P(a, b) = 3/5$, $P(a, c) = 3/5$ and
$P(b, c) = 1$. The mean win rate of an answer $y$ in a set $T$ of answers is
$\frac{1}{|T|} \sum_{y' \in T} P(y, y')$, the answer $y$ itself included. For probabilities $\pi$
and $\pi'$ on a finite set $T$ of answers and a preference $Q$ on $T$, let
$Q(\pi \succ \pi') = \sum_{y, y' \in T} \pi(y)\, \pi'(y')\, Q(y, y')$; a von Neumann winner of the
game on $T$ is a probability $\pi$ on $T$ with $Q(\pi \succ \pi') \ge 1/2$ for every probability
$\pi'$ on $T$. Then:

1. $P(c, a) = 2/5$ and $P(c, b) = 0$: $c$ loses to $a$ and to $b$;
2. in the set $\{a, b\}$ the mean win rates of $a$ and $b$ are $11/20$ and $9/20$;
3. in the set $\{a, b, c\}$ the mean win rates of $a$, $b$ and $c$ are $17/30$, $19/30$ and $3/10$;
4. the point mass at $a$ is the only von Neumann winner of the game on $\{a, b\}$;
5. the point mass at $a$ is the only von Neumann winner of the game on $\{a, b, c\}$.

Source: derived here, except that, on $\{a, b, c\}$, an answer that beats every other one and is
not first for the mean win rate is the known failure of the Condorcet criterion by the Borda count,
with the majorities of three ballots $a, b, c$ and two ballots $b, c, a$, best first: W. S.
Zwicker, *Introduction to the theory of voting*, chapter 2 of F. Brandt, V. Conitzer, U. Endriss,
J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University
Press, 2016, Borda fails the Condorcet criterion (not read; unverified). -/
theorem meanWinRate_changes {P : Fin 3 → Fin 3 → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    (hab : P 0 1 = 3 / 5) (hac : P 0 2 = 3 / 5) (hbc : P 1 2 = 1) :
    P 2 0 = 2 / 5 ∧ P 2 1 = 0 ∧
    meanWinRate (fun a b : ({0, 1} : Finset (Fin 3)) => P a b) ⟨0, by simp⟩ = 11 / 20 ∧
    meanWinRate (fun a b : ({0, 1} : Finset (Fin 3)) => P a b) ⟨1, by simp⟩ = 9 / 20 ∧
    meanWinRate P 0 = 17 / 30 ∧ meanWinRate P 1 = 19 / 30 ∧ meanWinRate P 2 = 3 / 10 ∧
    (∀ π, IsVonNeumannWinner (fun a b : ({0, 1} : Finset (Fin 3)) => P a b) π ↔
      π = PMF.pure ⟨0, by simp⟩) ∧
    ∀ π, IsVonNeumannWinner P π ↔ π = PMF.pure 0 := by
  have h20 : P 2 0 = 2 / 5 := by linarith [hP 0 2]
  have h21 : P 2 1 = 0 := by linarith [hP 1 2]
  have h10 : P 1 0 = 2 / 5 := by linarith [hP 0 1]
  have hd : ∀ y, P y y = 1 / 2 := fun y => by linarith [hP y y]
  have hS : ∀ y : Fin 3, ∑ a : ({0, 1} : Finset (Fin 3)), P y a = P y 0 + P y 1 := fun y => by
    rw [Finset.sum_coe_sort ({0, 1} : Finset (Fin 3)) (fun a => P y a),
      Finset.sum_pair (by decide)]
  have hcard : Fintype.card ({0, 1} : Finset (Fin 3)) = 2 := by
    rw [Fintype.card_coe]; rfl
  refine ⟨h20, h21, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [meanWinRate, CopiesOfAnswers.meanWinRate, id_eq, hS, hcard, hd, hab]; norm_num
  · simp only [meanWinRate, CopiesOfAnswers.meanWinRate, id_eq, hS, hcard, hd, h10]; norm_num
  · simp only [meanWinRate, CopiesOfAnswers.meanWinRate, id_eq, Fin.sum_univ_three,
      Fintype.card_fin, hd, hab, hac]; norm_num
  · simp only [meanWinRate, CopiesOfAnswers.meanWinRate, id_eq, Fin.sum_univ_three,
      Fintype.card_fin, hd, h10, hbc]; norm_num
  · simp only [meanWinRate, CopiesOfAnswers.meanWinRate, id_eq, Fin.sum_univ_three,
      Fintype.card_fin, hd, h20, h21]; norm_num
  · intro π
    refine isVonNeumannWinner_iff_eq_pure (P := fun a b : ({0, 1} : Finset (Fin 3)) => P a b)
      (fun a b => hP a b) fun y' hy' => ?_
    obtain ⟨v, hv⟩ := y'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact absurd rfl hy'
    · simp [hab]; norm_num
  · intro π
    refine isVonNeumannWinner_iff_eq_pure hP fun y' hy' => ?_
    fin_cases y'
    · exact absurd rfl hy'
    · simp [hab]; norm_num
    · simp [hac]; norm_num

end Cslib.MachineLearning.PreferenceGame.OtherAnswers
