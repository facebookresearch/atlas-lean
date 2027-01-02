/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PeerPrediction.Mechanism
public import MathlibExt.GameTheory.BrierLoss
import Mathlib.Tactic

/-!
# Peer prediction: payments that cover a cost, balanced payments and uninformative equilibria

In the peer-prediction method of Miller, Resnick and Zeckhauser, raters observe conditionally
independent signals of a common-prior model and each is paid the score of the peer posterior of the
own announcement at the announcement of a reference rater. With a scoring rule that is strictly
proper on full-support reports and a stochastically relevant model, truthful reporting is a strict
Bayes–Nash equilibrium. Can the payments also cover a cost and add up to zero, and is truthful
reporting the only equilibrium?

* `exists_affine_cover_cost`: with a scoring rule strictly proper on full-support reports, a
  stochastically relevant model and at least two signals, for every real cost $c$ some payment
  $\alpha R + \beta$ with $\alpha > 0$ keeps truthful reporting a strict Bayes–Nash equilibrium,
  pays at least $c$ in expectation at every signal under truthful reporting, and makes truthful
  reporting beat, by at least $c$ in expectation before the signal is seen, every announcement
  made without looking at the signal.
* `balancedGame`: the game in which rater $i$ is paid its score minus the score of another rater
  $k(i)$, with $k(i) \ne i$ and $i$ not the reference rater of $k(i)$; $k(i)$ may be the reference
  rater of $i$.
* `condInterim_balancedGame_update_sub`, `isBayesNash_balancedGame_iff`: for such $k$, a change of
  plan of rater $i$ changes its ex-interim payoff in the balanced game exactly as in the original
  game, so both games have the same Bayes–Nash equilibria.
* `isBayesNash_truthful_balancedGame`: for such $k$, a rule strictly proper on full-support reports
  and a stochastically relevant model, truthful reporting is a Bayes–Nash equilibrium of the
  balanced game, every false announcement is strictly worse, and when $k$ is a bijection the
  payments add up to $0$ at every signal profile and every announcement profile.
* `exists_balanced_assignment`: with at least $3$ raters, a reference assignment and a bijective
  $k$ with these properties exist (rater $j$ scored against $j + 1$, and $k(j) = j + 1$).
* `peerPosterior_le_self_of_card_eq_two`: with exactly two signals, the probability that a peer
  observes $s$ is largest when the own signal is $s$.
* `isBayesNash_constant_logRule_of_card_eq_two`: with exactly two signals and at least one rater,
  under the logarithmic rule every profile in which all raters announce one fixed signal,
  whatever they observe, is a Bayes–Nash equilibrium.

**Reading.** Positive scaling and shifting of the score keep the incentives and can pay for effort
and participation. Subtracting a score that the rater cannot influence keeps the incentives; when
the subtraction map is bijective, it also makes the mechanism pay nothing in total. Truthful
reporting is not the only equilibrium: with two signals, agreeing on a fixed announcement is an
equilibrium too, and it carries no information.

## References

* N. Miller, P. Resnick and R. Zeckhauser, *Eliciting informative feedback: the peer-prediction
  method*, Management Science 51 (2005).
* E. Friedman, P. Resnick and R. Sami, *Manipulation-resistant reputation systems*, in
  *Algorithmic Game Theory*, Cambridge University Press (2007).
* Y. Kong, K. Ligett and G. Schoenebeck, *Putting peer prediction under the micro(economic)scope
  and making truth-telling focal*, WINE 2016.
-/

@[expose] public section

namespace MathlibExt.GameTheory.PeerPrediction

open MathlibExt.GameTheory.ProperScoring (ScoringRule expectedScore expectedScore_affine logRule)

namespace SignalModel

variable {Ω S : Type*} [Fintype Ω] [Fintype S] (M : SignalModel Ω S)

/-! ### Scaled payments -/

-- A positive rescaling and a constant shift keep strict propriety on full-support reports.
private theorem isStrictlyProperOnPositive_affine {R : ScoringRule S}
    (hR : IsStrictlyProperOnPositive S R) {α : ℝ} (hα : 0 < α) (β : ℝ) :
    IsStrictlyProperOnPositive S (fun q s => α * R q s + β) := by
  intro p q hp hq hpos hne
  rw [expectedScore_affine R p q (fun _ => β) α, expectedScore_affine R p p (fun _ => β) α]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (hR p q hp hq hpos hne) hα) _

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S]

-- The ex-interim payoff of the scaled rule against truthful others, after a deviation to `a`.
private theorem condInterim_deviate_affine (ρ : PeerAssignment ι) (R : ScoringRule S)
    (α β : ℝ) (i : ι) (a c : S) :
    (M.game ρ (fun q s => α * R q s + β)).condInterim (Function.update truthful i (fun _ => a))
        i c = α * expectedScore S R (M.peerPosterior c) (M.peerPosterior a) + β := by
  rw [M.condInterim_deviate ρ, expectedScore_affine, ← Finset.sum_mul, M.sum_peerPosterior,
    one_mul]

-- The ex-interim payoff of the scaled rule under truthful reporting.
private theorem condInterim_truthful_affine (ρ : PeerAssignment ι) (R : ScoringRule S)
    (α β : ℝ) (i : ι) (c : S) :
    (M.game ρ (fun q s => α * R q s + β)).condInterim truthful i c =
      α * expectedScore S R (M.peerPosterior c) (M.peerPosterior c) + β := by
  rw [M.condInterim_truthful ρ, expectedScore_affine, ← Finset.sum_mul, M.sum_peerPosterior,
    one_mul]

/-- **In the peer-prediction game with a scoring rule $R$ strictly proper on full-support reports,
a stochastically relevant model and at least two signals, for every real cost $c$ there are
$\alpha > 0$ and $\beta$ such that the payment $\alpha R + \beta$ keeps truthful reporting a strict
Bayes–Nash equilibrium and covers $c$.** Under the payment $\alpha R + \beta$: truthful reporting is
a Bayes–Nash equilibrium; every false announcement at every signal is strictly worse than the
truth, against truthful others; under truthful reporting every rater's expected payment at every
signal is at least $c$; and for every rater and every announcement $a$, the expected payment of
truthful reporting, before the signal is seen, exceeds that of announcing $a$ whatever the signal
by at least $c$.

Source: in substance N. Miller, P. Resnick and R. Zeckhauser, *Eliciting informative feedback: the
peer-prediction method*, Management Science 51 (2005); the proof is derived here. -/
theorem exists_affine_cover_cost [Nontrivial S] (ρ : PeerAssignment ι) {R : ScoringRule S}
    (hR : IsStrictlyProperOnPositive S R) (hrel : M.StochasticallyRelevant) (cost : ℝ) :
    ∃ α β : ℝ, 0 < α ∧
      (M.game ρ (fun q s => α * R q s + β)).IsBayesNash truthful ∧
      (∀ (i : ι) (c a : S), a ≠ c →
        (M.game ρ (fun q s => α * R q s + β)).condInterim
            (Function.update truthful i (fun _ => a)) i c <
          (M.game ρ (fun q s => α * R q s + β)).condInterim truthful i c) ∧
      (∀ (i : ι) (c : S),
        cost ≤ (M.game ρ (fun q s => α * R q s + β)).condInterim truthful i c) ∧
      ∀ (i : ι) (a : S), cost ≤
        ∑ c, M.signalProb c * (M.game ρ (fun q s => α * R q s + β)).condInterim truthful i c -
          ∑ c, M.signalProb c * (M.game ρ (fun q s => α * R q s + β)).condInterim
            (Function.update truthful i (fun _ => a)) i c := by
  -- the ex-ante gain of truthful reporting over announcing `a` whatever the signal
  obtain ⟨D, hD⟩ : ∃ D : S → ℝ, ∀ a, D a = ∑ c, M.signalProb c *
      (expectedScore S R (M.peerPosterior c) (M.peerPosterior c) -
        expectedScore S R (M.peerPosterior c) (M.peerPosterior a)) := ⟨_, fun _ => rfl⟩
  have hterm : ∀ c a, 0 ≤ expectedScore S R (M.peerPosterior c) (M.peerPosterior c) -
      expectedScore S R (M.peerPosterior c) (M.peerPosterior a) := by
    intro c a
    by_cases hca : M.peerPosterior a = M.peerPosterior c
    · rw [hca, sub_self]
    · exact (sub_pos.2 (hR _ _ (M.isSimplex_peerPosterior c) (M.isSimplex_peerPosterior a)
        (M.peerPosterior_pos a) hca)).le
  have hDpos : ∀ a, 0 < D a := by
    intro a
    obtain ⟨c, hc⟩ := exists_ne a
    have hlt : 0 < expectedScore S R (M.peerPosterior c) (M.peerPosterior c) -
        expectedScore S R (M.peerPosterior c) (M.peerPosterior a) :=
      sub_pos.2 (hR _ _ (M.isSimplex_peerPosterior c) (M.isSimplex_peerPosterior a)
        (M.peerPosterior_pos a) (fun h => hc (hrel h).symm))
    refine lt_of_lt_of_le (mul_pos (M.signalProb_pos c) hlt) ?_
    rw [hD]
    exact Finset.single_le_sum (f := fun c => M.signalProb c *
      (expectedScore S R (M.peerPosterior c) (M.peerPosterior c) -
        expectedScore S R (M.peerPosterior c) (M.peerPosterior a)))
      (fun c _ => mul_nonneg (M.signalProb_pos c).le (hterm c a)) (Finset.mem_univ c)
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_min_image Finset.univ D Finset.univ_nonempty
  have hD0 : 0 < D a₀ := hDpos a₀
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = |cost| / D a₀ + 1 := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hα]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = ∑ c, |expectedScore S R (M.peerPosterior c) (M.peerPosterior c)| := ⟨_, rfl⟩
  refine ⟨α, |cost| + α * E, hαpos, M.isBayesNash_truthful ρ
    (isStrictlyProperOnPositive_affine hR hαpos _) hrel,
    fun i c a ha => M.condInterim_deviate_lt ρ (isStrictlyProperOnPositive_affine hR hαpos _)
      hrel i c _ ha, fun i c => ?_, fun i a => ?_⟩
  · rw [M.condInterim_truthful_affine ρ]
    have h1 : |expectedScore S R (M.peerPosterior c) (M.peerPosterior c)| ≤ E :=
      hE ▸ Finset.single_le_sum (f := fun c =>
        |expectedScore S R (M.peerPosterior c) (M.peerPosterior c)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h2 := neg_abs_le (expectedScore S R (M.peerPosterior c) (M.peerPosterior c))
    have h3 := le_abs_self cost
    nlinarith
  · simp only [M.condInterim_truthful_affine ρ, M.condInterim_deviate_affine ρ]
    rw [← Finset.sum_sub_distrib]
    have hsum : ∑ c, (M.signalProb c *
          (α * expectedScore S R (M.peerPosterior c) (M.peerPosterior c) + (|cost| + α * E)) -
        M.signalProb c *
          (α * expectedScore S R (M.peerPosterior c) (M.peerPosterior a) + (|cost| + α * E))) =
        α * D a := by
      rw [hD a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsum]
    have hle : D a₀ ≤ D a := ha₀ a (Finset.mem_univ a)
    have hαD : |cost| ≤ α * D a₀ := by
      rw [hα, add_mul, div_mul_cancel₀ _ hD0.ne']
      linarith
    have h3 := le_abs_self cost
    nlinarith

/-! ### Balanced payments -/

/-- **Balanced peer-prediction game.** For a reference assignment and a map $k$ from raters to
raters, rater $i$ is paid the score of its announcement against its reference rater minus the
score of rater $k(i)$ against the reference rater of $k(i)$.

Source: in substance N. Miller, P. Resnick and R. Zeckhauser, *Eliciting informative feedback: the
peer-prediction method*, Management Science 51 (2005). -/
noncomputable def balancedGame (ρ : PeerAssignment ι) (k : ι → ι) (R : ScoringRule S) :
    BayesianGame ι (fun _ => S) (fun _ => S) :=
  { M.game ρ R with
    utility := fun i _ a =>
      M.payment R (a i) (a (ρ.ref i)) - M.payment R (a (k i)) (a (ρ.ref (k i))) }

/-- **In the balanced peer-prediction game, if $k(i) \ne i$ and $i$ is not the reference rater of
$k(i)$ for every rater $i$, a change of plan of rater $i$ changes its ex-interim payoff exactly as
in the original game.** For every strategy profile $\sigma$, every rater $i$, every plan $d$ and
every signal $c$, the difference between the ex-interim payoffs of $i$ at $c$ after and before
$i$ switches to $d$ is the same in both games.

Source: derived here. -/
theorem condInterim_balancedGame_update_sub (ρ : PeerAssignment ι) {k : ι → ι}
    (hk : ∀ i, k i ≠ i) (hkr : ∀ i, ρ.ref (k i) ≠ i) (R : ScoringRule S) (σ : ι → S → S)
    (i : ι) (d : S → S) (c : S) :
    (M.balancedGame ρ k R).condInterim (Function.update σ i d) i c -
        (M.balancedGame ρ k R).condInterim σ i c =
      (M.game ρ R).condInterim (Function.update σ i d) i c - (M.game ρ R).condInterim σ i c := by
  simp only [BayesianGame.condInterim, BayesianGame.marginal, ← sub_div,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun θ _ => ?_
  simp only [balancedGame, game, Function.update_of_ne (hk i), Function.update_of_ne (hkr i)]
  ring

/-- **In the balanced peer-prediction game, if $k(i) \ne i$ and $i$ is not the reference rater of
$k(i)$ for every rater $i$, a strategy profile is a Bayes–Nash equilibrium exactly when it is one
of the original game.**

Source: derived here. -/
theorem isBayesNash_balancedGame_iff (ρ : PeerAssignment ι) {k : ι → ι} (hk : ∀ i, k i ≠ i)
    (hkr : ∀ i, ρ.ref (k i) ≠ i) (R : ScoringRule S) (σ : ι → S → S) :
    (M.balancedGame ρ k R).IsBayesNash σ ↔ (M.game ρ R).IsBayesNash σ := by
  simp only [BayesianGame.isBayesNash_iff]
  refine forall_congr' fun i => forall_congr' fun c => forall_congr' fun a => ?_
  have h := M.condInterim_balancedGame_update_sub ρ hk hkr R σ i (fun _ => a) c
  constructor <;> intro h' <;> linarith

/-- **In the balanced peer-prediction game with $k(i) \ne i$ and $i$ not the reference rater of
$k(i)$ for every rater $i$, a scoring rule strictly proper on full-support reports and a
stochastically relevant model, truthful reporting is a strict Bayes–Nash equilibrium, and the
payments add up to $0$ when $k$ is a bijection.** Truthful reporting is a Bayes–Nash equilibrium;
every false announcement at every signal is strictly worse than the truth, against truthful
others; and if $k$ is a bijection, the payments of all raters add up to $0$ at every signal
profile and every announcement profile.

Source: in substance N. Miller, P. Resnick and R. Zeckhauser, *Eliciting informative feedback: the
peer-prediction method*, Management Science 51 (2005); the proof is derived here. -/
theorem isBayesNash_truthful_balancedGame (ρ : PeerAssignment ι) {k : ι → ι}
    (hk : ∀ i, k i ≠ i) (hkr : ∀ i, ρ.ref (k i) ≠ i) {R : ScoringRule S}
    (hR : IsStrictlyProperOnPositive S R) (hrel : M.StochasticallyRelevant) :
    (M.balancedGame ρ k R).IsBayesNash truthful ∧
      (∀ (i : ι) (c a : S), a ≠ c →
        (M.balancedGame ρ k R).condInterim (Function.update truthful i (fun _ => a)) i c <
          (M.balancedGame ρ k R).condInterim truthful i c) ∧
      (Function.Bijective k → ∀ (θ a : ι → S), ∑ i, (M.balancedGame ρ k R).utility i θ a = 0) := by
  refine ⟨(M.isBayesNash_balancedGame_iff ρ hk hkr R truthful).2
    (M.isBayesNash_truthful ρ hR hrel), fun i c a ha => ?_, fun hb θ a => ?_⟩
  · have h := M.condInterim_balancedGame_update_sub ρ hk hkr R truthful i (fun _ => a) c
    have hlt := M.condInterim_deviate_lt ρ hR hrel i c (fun _ => a) ha
    linarith
  · change ∑ i, (M.payment R (a i) (a (ρ.ref i)) -
      M.payment R (a (k i)) (a (ρ.ref (k i)))) = 0
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.ofBijective k hb)
      (fun j => M.payment R (a j) (a (ρ.ref j)))).symm

end SignalModel

/-- **With $n + 3$ raters there are a reference assignment and a bijection $k$ such that
$k(j) \ne j$ and $j$ is not the reference rater of $k(j)$ for every rater $j$.** Rater $j$ is
scored against rater $j + 1$, and $k(j) = j + 1$, indices modulo $n + 3$.

Source: derived here. -/
theorem exists_balanced_assignment (n : ℕ) :
    ∃ (ρ : PeerAssignment (Fin (n + 3))) (k : Fin (n + 3) → Fin (n + 3)),
      Function.Bijective k ∧ (∀ i, k i ≠ i) ∧ ∀ i, ρ.ref (k i) ≠ i := by
  have h1 : ∀ i : Fin (n + 3), i + 1 ≠ i := fun i h => by
    have := congrArg Fin.val (add_eq_left.1 h)
    simp at this
  have h2 : ∀ i : Fin (n + 3), i + 1 + 1 ≠ i := fun i h => by
    rw [add_assoc] at h
    have hv : ((1 + 1 : Fin (n + 3)) : ℕ) = 2 := by
      rw [Fin.val_add, Fin.val_one]
      exact Nat.mod_eq_of_lt (by omega)
    have := congrArg Fin.val (add_eq_left.1 h)
    rw [hv, Fin.val_zero] at this
    omega
  refine ⟨⟨fun i => i + 1, h1⟩, fun i => i + 1, ⟨fun a b h => add_right_cancel h,
    fun b => ⟨b - 1, sub_add_cancel b 1⟩⟩, h1, h2⟩

namespace SignalModel

variable {Ω S : Type*} [Fintype Ω] [Fintype S] (M : SignalModel Ω S)

/-! ### Uninformative equilibria with two signals -/

/-- **In a common-prior signal model with exactly two signals, the probability that a peer
observes the signal $s$ is largest when the own signal is $s$.** For all signals $a$ and $s$,
$P(\text{peer observes } s \mid \text{own signal } a) \le P(\text{peer observes } s \mid
\text{own signal } s)$.

Source: derived here. -/
theorem peerPosterior_le_self_of_card_eq_two (hS : Fintype.card S = 2) (a k : S) :
    M.peerPosterior a k ≤ M.peerPosterior k k := by
  by_cases hak : a = k
  · rw [hak]
  -- with two signals, every signal is `a` or `k`
  have hall : ∀ x, x = a ∨ x = k := by
    intro x
    by_contra hx
    push Not at hx
    have := Fintype.two_lt_card_iff.2 ⟨a, k, x, hak, fun h => hx.1 h.symm, fun h => hx.2 h.symm⟩
    omega
  have hsum2 : ∀ f : S → ℝ, ∑ s, f s = f a + f k := fun f =>
    Fintype.sum_eq_add a k hak fun x hx => ((hall x).elim hx.1 hx.2).elim
  -- with two signals, the likelihood of `a` is one minus that of `k`
  have hlik : ∀ ω, M.lik ω a = 1 - M.lik ω k := fun ω => by
    have := M.lik_sum ω
    rw [hsum2] at this
    linarith
  obtain ⟨x, hx⟩ : ∃ x, x = M.signalProb k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = M.pairLaw k k := ⟨_, rfl⟩
  have hsa : M.signalProb a = 1 - x := by
    have := M.sum_signalProb
    rw [hsum2] at this
    linarith
  have hpa : M.pairLaw a k = x - Q := by
    rw [hx, hQ]
    simp only [pairLaw, signalProb, hlik, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have hvar : x ^ 2 ≤ Q := by
    have h0 : 0 ≤ ∑ ω, M.prior ω * (M.lik ω k - x) ^ 2 :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (M.prior_pos ω).le (sq_nonneg _)
    have hω : ∀ ω, M.prior ω * (M.lik ω k - x) ^ 2 =
        M.prior ω * M.lik ω k * M.lik ω k - 2 * x * (M.prior ω * M.lik ω k) +
          x ^ 2 * M.prior ω := fun ω => by ring
    simp only [hω, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      M.prior_sum] at h0
    rw [hQ, pairLaw]
    have hx' : ∑ ω, M.prior ω * M.lik ω k = x := hx.symm
    rw [hx'] at h0
    nlinarith
  have hxpos : 0 < x := hx ▸ M.signalProb_pos k
  have hx1 : 0 < 1 - x := hsa ▸ M.signalProb_pos a
  rw [peerPosterior, peerPosterior, hpa, hsa, ← hQ, ← hx, div_le_div_iff₀ hx1 hxpos]
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S]

/-- **In the peer-prediction game with the logarithmic rule, at least one rater and a common-prior
signal model with exactly two signals, every profile in which all raters announce one fixed
signal, whatever they observe, is a Bayes–Nash equilibrium.**

Source: in substance Y. Kong, K. Ligett and G. Schoenebeck, *Putting peer prediction under the
micro(economic)scope and making truth-telling focal*, WINE 2016, on uninformative equilibria of peer
prediction; written here for two signals and the logarithmic rule, and the proof is derived here. -/
theorem isBayesNash_constant_logRule_of_card_eq_two [Nonempty ι] (ρ : PeerAssignment ι)
    (hS : Fintype.card S = 2) (k : S) :
    (M.game ρ (logRule S)).IsBayesNash (constant k) := by
  rw [M.isBayesNash_constant_iff ρ]
  intro a
  exact Real.log_le_log (M.peerPosterior_pos a k) (M.peerPosterior_le_self_of_card_eq_two hS a k)

end SignalModel

end MathlibExt.GameTheory.PeerPrediction
