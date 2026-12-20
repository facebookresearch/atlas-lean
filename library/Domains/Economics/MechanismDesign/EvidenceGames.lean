/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.SinglePeaked
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import MathlibExt.Probability.FiniteDist
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Evidence games and truth-leaning equilibria

An agent knows his type `t`, drawn from a finite set `T` of types with a prior `p`, and sends a
message `s ∈ L t`: the messages available to a type are the types with less evidence, so that a
message is verifiable evidence the agent reveals. The principal then chooses a reward `x ∈ ℝ`. Every
type wants a higher reward, while the principal's payoff `h t x` from rewarding type `t` with `x` is
single-peaked in `x`, and so is every average `h_q = ∑ t, q t * h t` over a belief `q`, with peak
`v q`. Hart, Kremer and Perry compare the equilibria of the game without commitment, those in which
the whole truth gets a slight advantage (truth-leaning equilibria), with the optimal reward schemes
to which the principal commits in advance.

## Main definitions

* `EvidenceGame`: the evidence game, with conditions (L1), (L2) and (SP), single-peakedness being
  `IsSinglePeaked` of `MathlibExt.Analysis.Calculus.SinglePeaked`.
* `EvidenceGame.mixPayoff`, `EvidenceGame.value`, `EvidenceGame.typeValue`,
  `EvidenceGame.setValue`: the principal's payoff `h_q` under a belief `q`, its peak `v q`, the peak
  `v t` of a type, and the value `v R` of the prior conditioned on a set `R` of types.
* `EvidenceGame.IsStrategy`, `EvidenceGame.messageProb`, `EvidenceGame.posterior`: the agent's
  strategies, the weight `σ̄ s` of a message (its probability under a strategy) and the posterior
  `q (s)` after it.
* `EvidenceGame.outcome`: the reward `max_{s ∈ L t} ρ s` that each type gets from a reward scheme.
* `EvidenceGame.IsEquilibrium`: equilibria, by conditions (A) and (P).
* `Perturbation`, `EvidenceGame.IsPerturbedEquilibrium`, `EvidenceGame.IsTruthLeaning`: the
  perturbed games `Γ^ε`, their equilibria, and truth-leaning equilibria as limits of them.
* `EvidenceGame.SatisfiesA0`, `EvidenceGame.SatisfiesP0`: conditions (A0) and (P0).
* `EvidenceGame.expectedPayoff`, `EvidenceGame.IsOptimalMechanismOutcome`: the principal's expected
  payoff `H π` and optimal mechanism outcomes.

## Implementation notes

The messages of type `t` form a finite set `L t` of types. A strategy `σ` of the agent gives the
probability `σ t s` that type `t` sends message `s`, and a reward scheme `ρ` gives the reward of
each message, so that the outcome of an equilibrium is the outcome of its reward scheme.

The probability vectors are those of `IsDist`. The weight `σ̄ s` of a message and the posterior
`q (s)` are main's `finiteEvidence` and `finitePosterior` for the prior and the weights
`t ↦ σ t s`.

The value `v q` is `peak` of the function `h_q`, and is defined for every vector `q`, with the
value `0` when `h_q` is not single-peaked; (SP) makes `h_q` single-peaked for every probability
vector `q`. The peak of a single-peaked function is its only critical point
(`peak_eq_of_deriv_eq_zero`) and its only maximizer (`eq_peak_iff_forall_le`). So conditions (P)
and (P0), which the source states as `ρ s` maximizing `h_{q(s)}` and `h_s`, are here written
`ρ s = v (q s)` and `ρ s = v s`, as the source rewrites them by single-peakedness
(`EvidenceGame.eq_value_iff_forall_le`).

A single-peaked function is differentiable here, so (SP) at the belief concentrated on a type
makes each payoff `h t` differentiable (`EvidenceGame.differentiable_payoff`), which the source
assumes separately.

The perturbed games take `ε_{t|t} ≤ 1`, so that the constrained strategies exist. Truth-leaning
equilibria are limits in the product topology, that is entrywise.

A reward scheme's outcome is characterized by the incentive constraints (IC): `π` is the outcome of
some reward scheme exactly when `π s ≤ π t` whenever `s ∈ L t` (`exists_outcome_eq_iff`).

Public helpers: `EvidenceGame.isSinglePeaked_mixPayoff`, `EvidenceGame.differentiable_payoff`,
`EvidenceGame.eq_value_iff_forall_le`, `EvidenceGame.posterior_nonneg`,
`EvidenceGame.sum_posterior`, `EvidenceGame.isDist_posterior`, `EvidenceGame.le_outcome`,
`EvidenceGame.exists_mem_outcome_eq` and `EvidenceGame.exists_outcome_eq_iff`.

## References

* S. Hart, I. Kremer and M. Perry, *Evidence games: truth and commitment*, American Economic
  Review 107(3) (2017), 690–713, https://doi.org/10.1257/aer.20150913; numbering of the authors'
  accepted manuscript, on the University of Warwick's repository (the version read).
-/

@[expose] public section

open Finset Filter Topology MathlibExt.Probability.FiniteDist
  MathlibExt.Probability.Statistics.Bayesian MathlibExt.Analysis.Calculus.SinglePeaked

namespace Domains.Economics.MechanismDesign.EvidenceGames

/-! ### Evidence games -/

/-- **Evidence game.** An evidence game on a finite set `T` of types consists of:

* a prior `p` with `p t > 0` for every type `t` and `∑ t, p t = 1`;
* for each type `t`, a finite set `L t` of types, the messages available to type `t`, with (L1)
  `t ∈ L t` for every type `t` and (L2) `r ∈ L t` whenever `s ∈ L t` and `r ∈ L s`;
* for each type `t`, the principal's payoff `h t x` from rewarding type `t` with `x ∈ ℝ`, such that
  (SP) for every probability vector `q` on `T`, the function `x ↦ ∑ t, q t * h t x` is
  single-peaked (which includes being differentiable).

The agent's payoff is the reward.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2: the prior, condition (SP), and conditions (L1) and (L2) of Section 2.1. -/
structure EvidenceGame (T : Type*) [Fintype T] where
  /-- The prior probability of each type. -/
  prior : T → ℝ
  /-- Every type has positive prior probability. -/
  prior_pos : ∀ t, 0 < prior t
  /-- The prior probabilities sum to `1`. -/
  sum_prior : ∑ t, prior t = 1
  /-- The messages available to each type. -/
  messages : T → Finset T
  /-- (L1) Every type can reveal the whole truth. -/
  mem_messages_self : ∀ t, t ∈ messages t
  /-- (L2) A message available to an available message is available. -/
  mem_messages_trans : ∀ {t s r : T}, s ∈ messages t → r ∈ messages s → r ∈ messages t
  /-- The principal's payoff from rewarding each type with each reward. -/
  payoff : T → ℝ → ℝ
  /-- (SP) Every average of the principal's payoffs over a belief is single-peaked. -/
  isSinglePeaked_mix : ∀ q : T → ℝ, IsDist q → IsSinglePeaked fun x => ∑ t, q t * payoff t x

namespace EvidenceGame

variable {T : Type*} [Fintype T] (G : EvidenceGame T)

/-- **Principal's payoff under a belief.** For an evidence game with payoffs `h t` of the principal
and a vector `q` indexed by the types, the function `h_q x = ∑ t, q t * h t x` of the reward `x`,
the principal's expected payoff from the reward `x` when `q` is a belief on the types.

Source: introduced here, for the expected utility `h_q` of S. Hart, I. Kremer and M. Perry,
"Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713; numbering
of the authors' accepted manuscript (the version read): Section 2, which is stated there for
probability vectors `q`. -/
def mixPayoff (q : T → ℝ) (x : ℝ) : ℝ :=
  ∑ t, q t * G.payoff t x

/-- **Value of a belief in an evidence game.** Let $q$ be a vector of real weights on the types,
and let $h_q$ be the principal's payoff weighted by $q$. The value is the peak of $h_q$ if it is
single-peaked, and zero otherwise. When $q$ is a probability vector, the game's single-peakedness
assumption guarantees that the peak exists.

Source: introduced here, for the peak $v(q)$ of $h_q$ in S. Hart, I. Kremer and M. Perry, “Evidence
games: truth and commitment”, *American Economic Review* 107(3) (2017), 690–713. Section 2 of the
authors' accepted manuscript defines this value for probability vectors. -/
noncomputable def value (q : T → ℝ) : ℝ :=
  peak (G.mixPayoff q)

/-- **Value of a type in an evidence game.** For an evidence game and a type `t`, the value `v t`
of the belief that puts probability `1` on `t`, the peak of the principal's payoff `h t`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2, the peak `v(t)` of `h_t`. -/
noncomputable def typeValue [DecidableEq T] (t : T) : ℝ :=
  G.value (Pi.single t 1)

/-- **Value of a set of types in an evidence game.** For an evidence game and a set `R` of types,
the value `v R` of the vector with entries `p t / ∑ r ∈ R, p r` for `t ∈ R` and `0` for `t ∉ R`,
which for a nonempty set `R` is the prior conditioned on `R`.

Source: introduced here, for the value `v(R) = v(p | R)` of S. Hart, I. Kremer and M. Perry,
"Evidence games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713; numbering
of the authors' accepted manuscript (the version read): Section 2, which is stated there for
nonempty sets `R`. -/
noncomputable def setValue [DecidableEq T] (R : Finset T) : ℝ :=
  G.value fun t => if t ∈ R then G.prior t / ∑ r ∈ R, G.prior r else 0

/-- **Strategy of the agent in an evidence game.** A strategy `σ` assigns to each type `t` a
probability vector `σ t` on the messages, `σ t s` being the probability that type `t` sends the
message `s`, supported in the messages available to `t`: `σ t s ≥ 0` for every message `s`,
`∑ s, σ t s = 1`, and `σ t s = 0` for every message `s ∉ L t`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2, the agent's strategies. -/
def IsStrategy (σ : T → T → ℝ) : Prop :=
  ∀ t, IsDist (σ t) ∧ ∀ s ∉ G.messages t, σ t s = 0

/-- **Weight of a message in an evidence game.** For a function `σ` of a type and a message, and a
message `s`, the sum `σ̄ s = ∑ t, p t * σ t s`. When `σ` is a strategy of the agent, it is the
probability that the message `s` is sent.

Source: introduced here, for the probability `σ̄(s)` of S. Hart, I. Kremer and M. Perry, "Evidence
games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713; numbering of the
authors' accepted manuscript (the version read): Section 2.2, which is stated there for strategies
`σ`. -/
noncomputable def messageProb (σ : T → T → ℝ) (s : T) : ℝ :=
  finiteEvidence G.prior fun t => σ t s

/-- **Posterior after a message in an evidence game.** For a function `σ` of a type and a message,
and a message `s`, the vector `q (s)` with entries `q_t (s) = p t * σ t s / σ̄ s`, which is `0`
when `σ̄ s = 0`. When `σ` is a strategy of the agent and `σ̄ s > 0`, `q_t (s)` is the posterior
probability of each type `t` given the message `s`.

Source: introduced here, for the posterior `q(s)` of S. Hart, I. Kremer and M. Perry, "Evidence
games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713; numbering of the
authors' accepted manuscript (the version read): Section 2.2, which is stated there for strategies
`σ` and messages with `σ̄(s) > 0`. -/
noncomputable def posterior (σ : T → T → ℝ) (s : T) : T → ℝ :=
  finitePosterior G.prior fun t => σ t s

/-- **Outcome of a reward scheme in an evidence game.** For a reward scheme `ρ`, which gives the
reward `ρ s` of each message `s`, the vector `π` with `π t = max_{s ∈ L t} ρ s`, the reward that
type `t` obtains with a best available message.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2, the outcome `π` of an equilibrium, equation (2), and Section 2.3, the outcome of a
mechanism. -/
def outcome (ρ : T → ℝ) (t : T) : ℝ :=
  (G.messages t).sup' ⟨t, G.mem_messages_self t⟩ ρ

/-- **Equilibrium of an evidence game.** A pair `(σ, ρ)` of a strategy `σ` of the agent and a reward
scheme `ρ` of the principal is an equilibrium when:

* (A) for every type `t` and message `s` with `σ t s > 0`, `ρ s = max_{s' ∈ L t} ρ s'`;
* (P) for every message `s` with `σ̄ s > 0`, `ρ s = v (q (s))`, the peak of the principal's payoff
  under the posterior `q (s)`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2, conditions (A) and (P), with (P) in the form `ρ(s) = v(q(s))` that the source derives
from single-peakedness. -/
def IsEquilibrium (σ : T → T → ℝ) (ρ : T → ℝ) : Prop :=
  G.IsStrategy σ ∧ (∀ t s, 0 < σ t s → ρ s = G.outcome ρ t) ∧
    ∀ s, 0 < G.messageProb σ s → ρ s = G.value (G.posterior σ s)

end EvidenceGame

/-- **Perturbation of an evidence game.** A perturbation `ε` of an evidence game with types in `T`
consists of a number `ε_t > 0` and a number `ε_{t|t}` with `0 < ε_{t|t} ≤ 1` for every type
`t`.

Source: introduced here, for the collections `ε` of S. Hart, I. Kremer and M. Perry, "Evidence
games: truth and commitment", *American Economic Review* 107(3) (2017), 690–713; numbering of the
authors' accepted manuscript (the version read): Section 2.2.1, which are stated there with
`ε_{t|t} > 0` only. -/
structure Perturbation (T : Type*) where
  /-- The bonus `ε_t` of type `t` for revealing the whole truth. -/
  bonus : T → ℝ
  /-- The least probability `ε_{t|t}` with which type `t` reveals the whole truth. -/
  truthProb : T → ℝ
  /-- The bonuses are positive. -/
  bonus_pos : ∀ t, 0 < bonus t
  /-- The least probabilities are positive. -/
  truthProb_pos : ∀ t, 0 < truthProb t
  /-- The least probabilities are at most `1`. -/
  truthProb_le_one : ∀ t, truthProb t ≤ 1

namespace EvidenceGame

variable {T : Type*} [Fintype T] (G : EvidenceGame T)

/-- **Equilibrium of a perturbed evidence game.** For a perturbation `ε`, a pair `(σ, ρ)` is an
equilibrium of the perturbed game `Γ^ε` when:

* `σ` is a strategy of the agent with `σ t t ≥ ε_{t|t}` for every type `t`;
* for every type `t`, the probability vector `σ t` maximizes
  `∑ s, τ s * (ρ s + ε_t 1{s = t})` over the probability vectors `τ` on the messages with `τ s = 0`
  for every `s ∉ L t` and `τ t ≥ ε_{t|t}`;
* `ρ s = v (q (s))` for every message `s`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2.1, the Nash equilibria of the perturbed game `Γ^ε`. -/
def IsPerturbedEquilibrium [DecidableEq T] (ε : Perturbation T) (σ : T → T → ℝ) (ρ : T → ℝ) :
    Prop :=
  (G.IsStrategy σ ∧ ∀ t, ε.truthProb t ≤ σ t t) ∧
    (∀ (t : T) (τ : T → ℝ), IsDist τ → (∀ s ∉ G.messages t, τ s = 0) → ε.truthProb t ≤ τ t →
        ∑ s, τ s * (ρ s + if s = t then ε.bonus t else 0) ≤
          ∑ s, σ t s * (ρ s + if s = t then ε.bonus t else 0)) ∧
    ∀ s, ρ s = G.value (G.posterior σ s)

/-- **Truth-leaning equilibrium of an evidence game.** An equilibrium `(σ, ρ)` is truth-leaning when
there are perturbations `εⁿ` (`n ∈ ℕ`), whose numbers `εⁿ_t` and `εⁿ_{t|t}` tend to `0` for every
type `t`, and equilibria `(σⁿ, ρⁿ)` of the perturbed games `Γ^{εⁿ}` such that `σⁿ t s → σ t s` and
`ρⁿ s → ρ s` for all types `t` and messages `s`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2.1, truth-leaning equilibria. -/
def IsTruthLeaning [DecidableEq T] (σ : T → T → ℝ) (ρ : T → ℝ) : Prop :=
  G.IsEquilibrium σ ρ ∧
    ∃ (ε : ℕ → Perturbation T) (σn : ℕ → T → T → ℝ) (ρn : ℕ → T → ℝ),
      (∀ n, G.IsPerturbedEquilibrium (ε n) (σn n) (ρn n)) ∧
        (∀ t, Tendsto (fun n => (ε n).bonus t) atTop (𝓝 0)) ∧
        (∀ t, Tendsto (fun n => (ε n).truthProb t) atTop (𝓝 0)) ∧
        Tendsto σn atTop (𝓝 σ) ∧ Tendsto ρn atTop (𝓝 ρ)

/-- **Condition (A0) in an evidence game.** A pair `(σ, ρ)` satisfies (A0) when `σ t t = 1` for
every type `t` with `ρ t = max_{s ∈ L t} ρ s`: a type for which revealing the whole truth is a best
message reveals it for sure.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2.1, condition (A0). -/
def SatisfiesA0 (σ : T → T → ℝ) (ρ : T → ℝ) : Prop :=
  ∀ t, ρ t = G.outcome ρ t → σ t t = 1

/-- **Condition (P0) in an evidence game.** A pair `(σ, ρ)` satisfies (P0) when `ρ s = v s`, the
peak of the principal's payoff `h s`, for every message `s` with `σ̄ s = 0`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.2.1, condition (P0), in the form `ρ(s) = v(s)` that the source derives from
single-peakedness. -/
def SatisfiesP0 [DecidableEq T] (σ : T → T → ℝ) (ρ : T → ℝ) : Prop :=
  ∀ s, G.messageProb σ s = 0 → ρ s = G.typeValue s

/-- **Principal's expected payoff in an evidence game.** For a vector `π` of rewards to the types,
`H π = ∑ t, p t * h t (π t)`.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.3, equation (3). -/
def expectedPayoff (π : T → ℝ) : ℝ :=
  ∑ t, G.prior t * G.payoff t (π t)

/-- **Optimal mechanism outcome of an evidence game.** A vector `π` of rewards to the types is an
optimal mechanism outcome when it is the outcome `t ↦ max_{s ∈ L t} ρ s` of some reward scheme `ρ`
and `H π' ≤ H π` for the outcome `π'` of every reward scheme.

Source: S. Hart, I. Kremer and M. Perry, "Evidence games: truth and commitment", *American Economic
Review* 107(3) (2017), 690–713; numbering of the authors' accepted manuscript (the version read):
Section 2.3, optimal mechanisms and their outcomes. -/
def IsOptimalMechanismOutcome (π : T → ℝ) : Prop :=
  (∃ ρ, G.outcome ρ = π) ∧ ∀ ρ, G.expectedPayoff (G.outcome ρ) ≤ G.expectedPayoff π

/-! ### Helpers -/

-- The principal's payoff under a probability vector is single-peaked.
theorem isSinglePeaked_mixPayoff {q : T → ℝ} (hq : IsDist q) : IsSinglePeaked (G.mixPayoff q) :=
  G.isSinglePeaked_mix q hq

-- Each of the principal's payoffs is differentiable, by (SP) at the belief concentrated on its
-- type.
theorem differentiable_payoff (t : T) : Differentiable ℝ (G.payoff t) := by
  classical
  set q : T → ℝ := Pi.single t 1 with hq
  have h0 : ∀ s, 0 ≤ q s := fun s => by
    by_cases hs : s = t <;> simp [hq, hs]
  have h := (G.isSinglePeaked_mix q ⟨h0, by simp [hq]⟩).1
  have heq : (fun x => ∑ s, q s * G.payoff s x) = G.payoff t := by
    funext x
    simp [hq, Pi.single_apply]
  rwa [heq] at h

-- Under a probability vector, a reward is the value exactly when it maximizes the principal's
-- payoff, the source's form of conditions (P) and (P0).
theorem eq_value_iff_forall_le {q : T → ℝ} (hq : IsDist q) {x : ℝ} :
    x = G.value q ↔ ∀ y, G.mixPayoff q y ≤ G.mixPayoff q x :=
  eq_peak_iff_forall_le (G.isSinglePeaked_mixPayoff hq)

-- Posterior probabilities are nonnegative.
theorem posterior_nonneg {σ : T → T → ℝ} (hσ : G.IsStrategy σ) (s t : T) :
    0 ≤ G.posterior σ s t :=
  finitePosterior_nonneg (fun t' => (G.prior_pos t').le) (fun t' => (hσ t').1.1 s) t

-- After a message sent with positive probability, the posterior probabilities sum to `1`.
theorem sum_posterior (σ : T → T → ℝ) {s : T} (hs : 0 < G.messageProb σ s) :
    ∑ t, G.posterior σ s t = 1 :=
  sum_finitePosterior hs.ne'

-- After a message sent with positive probability, the posterior is a probability vector.
theorem isDist_posterior {σ : T → T → ℝ} (hσ : G.IsStrategy σ) {s : T}
    (hs : 0 < G.messageProb σ s) : IsDist (G.posterior σ s) :=
  ⟨G.posterior_nonneg hσ s, G.sum_posterior σ hs⟩

-- The reward of an available message is at most the outcome.
theorem le_outcome (ρ : T → ℝ) {t s : T} (hs : s ∈ G.messages t) : ρ s ≤ G.outcome ρ t :=
  le_sup' ρ hs

-- Some available message attains the outcome.
theorem exists_mem_outcome_eq (ρ : T → ℝ) (t : T) :
    ∃ s ∈ G.messages t, G.outcome ρ t = ρ s :=
  exists_mem_eq_sup' _ ρ

-- (IC) A vector is the outcome of some reward scheme exactly when no type gets less than a type
-- whose message is available to it.
theorem exists_outcome_eq_iff (π : T → ℝ) :
    (∃ ρ, G.outcome ρ = π) ↔ ∀ t s, s ∈ G.messages t → π s ≤ π t := by
  constructor
  · rintro ⟨ρ, rfl⟩ t s hs
    exact sup'_le _ _ fun r hr => G.le_outcome ρ (G.mem_messages_trans hs hr)
  · intro h
    refine ⟨π, funext fun t => le_antisymm (sup'_le _ _ fun s hs => h t s hs) ?_⟩
    exact G.le_outcome π (G.mem_messages_self t)

end EvidenceGame

end Domains.Economics.MechanismDesign.EvidenceGames
