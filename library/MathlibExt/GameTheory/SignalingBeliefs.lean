/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import MathlibExt.Probability.FiniteDist
public import MathlibExt.Probability.Statistics.Bayesian.FinitePosterior

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.SplitIfs

/-!
# Beliefs at information sets and on-path Bayes consistency in signaling games

A signaling game: chance draws the sender's type `t` from a normalized prior on finitely many
types, the sender observes `t` and sends a message `m`, and the receiver, who observes only
`m`, chooses a response `r`. The structure `SignalingGame` itself assumes only `[Fintype T]`;
messages and responses may be arbitrary types. Statements that sum over messages or form the
receiver's information sets assume `[Fintype M]` (and `[DecidableEq M]` for the information
sets); nothing assumes finitely many responses.

The receiver's decision histories are the pairs `(t, m)`; the information set after `m`
collects the histories `(t, m)` for all types `t`, which the receiver cannot tell
apart. A belief at that information set is a probability vector over its histories, indexed by
the type: a `FiniteDist.IsDist` on `T`. Sender rows are `IsDist` on `M` too (`IsSenderStrategy`).

`reach` and `cellReach` are real weights, `prior t * σ t m` and their sum over an information
set, defined for every real `σ`. They are guaranteed to be probabilities when the sender rows are
valid. For
signed rows the weights can cancel: an information set can have total weight zero while one of
its histories has nonzero weight, and then no assignment is Bayes consistent; and positive
evidence can give a normalized update with a negative entry. The tests check both. Normalization
of the update and existence of a consistent belief therefore assume valid rows, while the
algebraic uniqueness of a consistent assignment at nonzero evidence holds for every real `σ`.

Bayes consistency is stated as a division-free mass identity on the histories of the
information set: each history's belief times the weight of the set equals the history's own
weight. The weight of the set is `finiteEvidence prior (σ · m)` (`cellReach_eq_finiteEvidence`).
When it is nonzero, the normalized update `finitePosterior` is consistent and is the only
consistent assignment (`isBayesConsistentAt_iff_eq_finitePosterior`), for any real `σ`; with
valid sender rows and positive weight it is moreover a belief (`isBelief_finitePosterior`). With
valid sender rows and zero weight the identity is silent: every assignment is consistent
(`isBayesConsistentAt_of_cellReach_eq_zero`), so an off-path belief
may put full weight on any history (`exists_isBelief_isBayesConsistentAt_eq_one`), while the
totalized quotient `finitePosterior` is the zero function and is not a belief
(`not_isBelief_finitePosterior_of_cellReach_eq_zero`). No division is ever used to define a
belief. With valid sender rows the same update is the conditional law of the receiver's decision
history: for a message of positive probability, `historyLaw_filter_apply` identifies
`PMF.filter` of the history law on its information set with `finitePosterior`, and
`not_exists_mem_support_historyLaw` shows that `PMF.filter` cannot be applied to an information
set of zero probability.

`IsWeakPBE` packages valid sender rows, a pure strategy `ρ` of the receiver and a belief system
`μ`: every type's strategy is a best reply; at every message `m`, reached or not, the prescribed
action `ρ m` maximizes the receiver's expected payoff against `μ m`; and `μ m` satisfies Bayes'
mass equation. At a message of zero reach the mass equation imposes no further restriction, so
it admits any belief, including full weight on a type of zero prior; receiver optimality of
`ρ m` can still restrict `μ m` there. In this sense the weak concept imposes no off-path
consistency requirement. As a condition it is in general weaker than consistency as a limit of
completely mixed assessments, the requirement of sequential equilibrium, which this file
neither defines nor claims to exist in general. This is not a claim that the two always
separate. In the worked one-step game with a full-support prior, the tests construct completely
mixed sender strategies converging to the equilibrium strategy whose Bayes posteriors at the
unsent message converge to any prescribed off-path belief, boundary beliefs included (the
convergence of the on-path posteriors along them is not proved there). With a type of zero prior
the two differ: every completely mixed sender strategy gives that type posterior zero, while the
on-path condition admits full weight on it.

## References

* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994: §12.3.1 for
  signaling games; Definitions 222.1, 224.1, 224.2 and 225.1 (assessments, consistency and
  sequential equilibrium) are cited only to distinguish them from the weaker on-path concept
  formalized here.
-/

@[expose] public section

namespace MathlibExt.GameTheory

open MathlibExt.Probability.Statistics.Bayesian MathlibExt.Probability.FiniteDist

/-- A signaling game with finitely many sender types. Chance draws the sender's type `t : T`
with probability `prior t`; the sender observes `t` and sends a message `m : M`; the receiver
observes only `m` and chooses a response `r : R`. The terminal history `(t, m, r)` pays
`senderPayoff t m r` to the sender and `receiverPayoff t m r` to the receiver. Only `T` is
assumed finite here; results that sum over messages add `[Fintype M]`. -/
structure SignalingGame (T M R : Type*) [Fintype T] where
  /-- The chance law of the sender's type. -/
  prior : T → ℝ
  prior_nonneg : ∀ t, 0 ≤ prior t
  sum_prior : ∑ t, prior t = 1
  /-- The sender's payoff at the terminal history `(t, m, r)`. -/
  senderPayoff : T → M → R → ℝ
  /-- The receiver's payoff at the terminal history `(t, m, r)`. -/
  receiverPayoff : T → M → R → ℝ

namespace SignalingGame

variable {T M R : Type*} [Fintype T] [Fintype M] [DecidableEq M] (G : SignalingGame T M R)

/-- Valid sender rows: `σ t m` is the probability that type `t` sends `m`, so each type's row is
a probability vector. -/
def IsSenderStrategy (σ : T → M → ℝ) : Prop :=
  ∀ t, IsDist (σ t)

/-- The real weight `prior t * σ t m` of the receiver's decision history `h = (t, m)`. With valid
sender rows it is the probability that chance draws `t` and type `t` then sends `m`; for other
real `σ` it is a real weight that need not be a probability. -/
def reach (σ : T → M → ℝ) (h : T × M) : ℝ :=
  G.prior h.1 * σ h.1 h.2

/-- The receiver's information set after message `m`: its decision histories `(t, m)`, one for
each type. -/
def infoSet (m : M) : Finset (T × M) :=
  Finset.univ.filter fun h => h.2 = m

omit [Fintype T] in
theorem mem_infoSet {m : M} {h : T × M} [Fintype T] : h ∈ infoSet m ↔ h.2 = m := by
  simp [infoSet]

/-- The real weight of the information set after `m`, the sum of its histories' weights. With
valid sender rows it is the probability of reaching the set; with signed rows the weights can
cancel, so zero total weight need not mean that every history has zero weight. -/
def cellReach (σ : T → M → ℝ) (m : M) : ℝ :=
  ∑ h ∈ infoSet m, G.reach σ h

/-- The weight of an information set is the Bayes evidence of its message. -/
theorem cellReach_eq_finiteEvidence (σ : T → M → ℝ) (m : M) :
    G.cellReach σ m = finiteEvidence G.prior (fun t => σ t m) := by
  simp [cellReach, finiteEvidence, reach, infoSet, Finset.sum_filter, Fintype.sum_prod_type]

omit [DecidableEq M] in
theorem reach_nonneg {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) (h : T × M) :
    0 ≤ G.reach σ h :=
  mul_nonneg (G.prior_nonneg _) ((hσ _).1 _)

theorem cellReach_nonneg {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) (m : M) :
    0 ≤ G.cellReach σ m :=
  Finset.sum_nonneg fun h _ => G.reach_nonneg hσ h

/-- On-path Bayes consistency at the information set after `m`, as a division-free mass
identity on its histories: belief times the weight of the set equals the history's weight. With
valid sender rows it imposes nothing at an information set of zero weight; with signed rows a
zero total can hide a nonzero history weight, and then no assignment satisfies it. -/
def IsBayesConsistentAt (σ : T → M → ℝ) (m : M) (μ : T → ℝ) : Prop :=
  ∀ h ∈ infoSet m, μ h.1 * G.cellReach σ m = G.reach σ h

theorem isBayesConsistentAt_iff (σ : T → M → ℝ) (m : M) (μ : T → ℝ) :
    G.IsBayesConsistentAt σ m μ ↔
      ∀ t, μ t * finiteEvidence G.prior (fun t => σ t m) = G.prior t * σ t m := by
  rw [IsBayesConsistentAt, cellReach_eq_finiteEvidence]
  constructor
  · intro H t
    exact H (t, m) (mem_infoSet.2 rfl)
  · rintro H ⟨t, m'⟩ hm
    rw [mem_infoSet] at hm
    subst hm
    exact H t

/-- With valid sender rows, at an information set of positive weight the normalized Bayes update
is a belief. Positive evidence alone does not suffice: with signed rows the update can have a
negative entry. -/
theorem isBelief_finitePosterior {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) {m : M}
    (hpos : 0 < G.cellReach σ m) : IsDist (finitePosterior G.prior fun t => σ t m) := by
  rw [cellReach_eq_finiteEvidence] at hpos
  exact ⟨finitePosterior_nonneg G.prior_nonneg (fun t => (hσ t).1 m),
    sum_finitePosterior hpos.ne'⟩

/-- At an information set of nonzero weight the normalized Bayes update is consistent, for any
real `σ`. -/
theorem isBayesConsistentAt_finitePosterior (σ : T → M → ℝ) {m : M}
    (hne : G.cellReach σ m ≠ 0) :
    G.IsBayesConsistentAt σ m (finitePosterior G.prior fun t => σ t m) := by
  rw [cellReach_eq_finiteEvidence] at hne
  rw [isBayesConsistentAt_iff]
  intro t
  unfold finitePosterior
  exact div_mul_cancel₀ _ hne

/-- **Uniqueness**: at an information set of nonzero weight, a consistent assignment is the
normalized Bayes update. This is algebraic: it holds for any real `σ`, and no normalization of
`μ` is assumed. -/
theorem eq_finitePosterior_of_isBayesConsistentAt (σ : T → M → ℝ) {m : M} {μ : T → ℝ}
    (hne : G.cellReach σ m ≠ 0) (h : G.IsBayesConsistentAt σ m μ) :
    μ = finitePosterior G.prior fun t => σ t m := by
  rw [cellReach_eq_finiteEvidence] at hne
  rw [isBayesConsistentAt_iff] at h
  funext t
  unfold finitePosterior
  rw [eq_div_iff hne]
  exact h t

theorem isBayesConsistentAt_iff_eq_finitePosterior (σ : T → M → ℝ) {m : M} {μ : T → ℝ}
    (hne : G.cellReach σ m ≠ 0) :
    G.IsBayesConsistentAt σ m μ ↔ μ = finitePosterior G.prior fun t => σ t m :=
  ⟨G.eq_finitePosterior_of_isBayesConsistentAt σ hne,
    fun h => h ▸ G.isBayesConsistentAt_finitePosterior σ hne⟩

/-- **Silence off path**: with valid sender rows, at an information set of zero weight every
assignment is consistent. The row hypothesis is needed: signed rows can cancel to zero weight
while a history keeps nonzero weight. -/
theorem isBayesConsistentAt_of_cellReach_eq_zero {σ : T → M → ℝ} (hσ : IsSenderStrategy σ)
    {m : M} (h0 : G.cellReach σ m = 0) (μ : T → ℝ) : G.IsBayesConsistentAt σ m μ := by
  intro h hh
  rw [h0, mul_zero]
  exact ((Finset.sum_eq_zero_iff_of_nonneg fun h _ => G.reach_nonneg hσ h).1 h0 h hh).symm

/-- At an information set of zero weight the totalized quotient is the zero function, which is
not a belief: no Bayes posterior exists there. -/
theorem not_isBelief_finitePosterior_of_cellReach_eq_zero (σ : T → M → ℝ) {m : M}
    (h0 : G.cellReach σ m = 0) : ¬ IsDist (finitePosterior G.prior fun t => σ t m) := by
  rintro ⟨-, hsum⟩
  rw [cellReach_eq_finiteEvidence] at h0
  simp [finitePosterior_eq_zero_of_finiteEvidence_eq_zero h0] at hsum

omit [Fintype T] in
theorem isBelief_indicator [Fintype T] [DecidableEq T] (t₀ : T) :
    IsDist fun t => if t = t₀ then (1 : ℝ) else 0 :=
  ⟨fun t => by dsimp only; split_ifs <;> norm_num, by simp⟩

/-- With valid sender rows, at a message of zero reach Bayes consistency does not force any
history to have zero belief: a belief putting full weight on any chosen history is consistent.
The type `t₀` is arbitrary, including a type of zero prior. -/
theorem exists_isBelief_isBayesConsistentAt_eq_one {σ : T → M → ℝ}
    (hσ : IsSenderStrategy σ) {m : M} (h0 : G.cellReach σ m = 0) (t₀ : T) :
    ∃ μ, IsDist μ ∧ G.IsBayesConsistentAt σ m μ ∧ μ t₀ = 1 := by
  classical
  exact ⟨_, isBelief_indicator t₀, G.isBayesConsistentAt_of_cellReach_eq_zero hσ h0 _, by simp⟩

/-- With valid sender rows, every information set carries a consistent belief: the Bayes update
when it is reached, any belief otherwise. -/
theorem exists_isBelief_isBayesConsistentAt [Nonempty T] {σ : T → M → ℝ}
    (hσ : IsSenderStrategy σ) (m : M) : ∃ μ, IsDist μ ∧ G.IsBayesConsistentAt σ m μ := by
  classical
  rcases (G.cellReach_nonneg hσ m).eq_or_lt with h0 | hpos
  · obtain ⟨μ, hμ, hc, -⟩ :=
      G.exists_isBelief_isBayesConsistentAt_eq_one hσ h0.symm (Classical.arbitrary T)
    exact ⟨μ, hμ, hc⟩
  · exact ⟨_, G.isBelief_finitePosterior hσ hpos,
      G.isBayesConsistentAt_finitePosterior σ hpos.ne'⟩

omit [DecidableEq M] in
/-- With valid sender rows the weights of the receiver's decision histories sum to one. -/
theorem sum_reach {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) : ∑ h, G.reach σ h = 1 := by
  have h1 : ∀ t, ∑ m, σ t m = 1 := fun t => (hσ t).2
  simp only [reach, Fintype.sum_prod_type, ← Finset.mul_sum, h1, mul_one, G.sum_prior]

omit [DecidableEq M] in
/-- The law of the receiver's decision history `(t, m)` under the prior and the sender's
behavior strategy, as a probability mass function. -/
noncomputable def historyLaw {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) : PMF (T × M) :=
  PMF.ofFintype (fun h => ENNReal.ofReal (G.reach σ h)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun h _ => G.reach_nonneg hσ h), G.sum_reach hσ,
      ENNReal.ofReal_one])

omit [DecidableEq M] in
theorem historyLaw_apply {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) (h : T × M) :
    G.historyLaw hσ h = ENNReal.ofReal (G.reach σ h) :=
  PMF.ofFintype_apply _ _

/-- An information set of positive weight meets the support of the history law, so the law can be
conditioned on it with `PMF.filter`. -/
theorem exists_mem_support_historyLaw {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) {m : M}
    (hpos : 0 < G.cellReach σ m) :
    ∃ h ∈ (↑(infoSet (T := T) m) : Set (T × M)), h ∈ (G.historyLaw hσ).support := by
  have hlt : ∑ h ∈ infoSet (T := T) m, (0 : ℝ) < ∑ h ∈ infoSet m, G.reach σ h := by
    simpa [cellReach] using hpos
  obtain ⟨h, hh, hr⟩ := Finset.exists_lt_of_sum_lt hlt
  exact ⟨h, hh, (PMF.mem_support_iff _ _).2 (by
    rw [historyLaw_apply]; exact (ENNReal.ofReal_pos.2 hr).ne')⟩

/-- At an information set of zero weight no history of the set has positive probability, so
`PMF.filter` cannot condition on it. -/
theorem not_exists_mem_support_historyLaw {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) {m : M}
    (h0 : G.cellReach σ m = 0) :
    ¬ ∃ h ∈ (↑(infoSet (T := T) m) : Set (T × M)), h ∈ (G.historyLaw hσ).support := by
  rintro ⟨h, hh, hs⟩
  rw [PMF.mem_support_iff, historyLaw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun h _ => G.reach_nonneg hσ h).1 h0 h hh
  linarith

/-- **Conditioning the history law on an information set**: with valid sender rows and a message
`m` whose information set meets the support of the history law, as `PMF.filter` requires,
`PMF.filter` of the history law on the information set of `m` gives the normalized Bayes update at
each history `(t, m)` of the set. That condition says exactly that `m` has positive probability
(`exists_mem_support_historyLaw`, `not_exists_mem_support_historyLaw`). -/
theorem historyLaw_filter_apply {σ : T → M → ℝ} (hσ : IsSenderStrategy σ) {m : M}
    (hne : ∃ h ∈ (↑(infoSet (T := T) m) : Set (T × M)), h ∈ (G.historyLaw hσ).support) (t : T) :
    (G.historyLaw hσ).filter ↑(infoSet (T := T) m) hne (t, m) =
      ENNReal.ofReal (finitePosterior G.prior (fun t => σ t m) t) := by
  classical
  -- A zero-weight information set misses the support, so `hne` forces positive weight.
  have hpos : 0 < G.cellReach σ m := lt_of_le_of_ne (G.cellReach_nonneg hσ m)
    fun h0 => G.not_exists_mem_support_historyLaw hσ h0.symm hne
  have hmem : (t, m) ∈ (↑(infoSet (T := T) m) : Set (T × M)) := mem_infoSet.2 rfl
  have hsum : ∑' a, (↑(infoSet (T := T) m) : Set (T × M)).indicator (G.historyLaw hσ) a =
      ENNReal.ofReal (G.cellReach σ m) := by
    rw [tsum_fintype, cellReach, ENNReal.ofReal_sum_of_nonneg fun h _ => G.reach_nonneg hσ h]
    simp only [Set.indicator_apply, Finset.mem_coe, historyLaw_apply]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [PMF.filter_apply, hsum, Set.indicator_of_mem hmem, historyLaw_apply, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos hpos, cellReach_eq_finiteEvidence]
  rfl

/-- The expected payoff of type `t` from behavior strategy `σ` against receiver strategy `ρ`. -/
def senderValue (σ : T → M → ℝ) (ρ : M → R) (t : T) : ℝ :=
  ∑ m, σ t m * G.senderPayoff t m (ρ m)

/-- The receiver's expected payoff from response `r` at the information set after `m`, under the
belief `μ` over its histories. -/
def receiverValue (μ : T → ℝ) (m : M) (r : R) : ℝ :=
  ∑ t, μ t * G.receiverPayoff t m r

omit [DecidableEq M] in
/-- If no message beats `v` for type `t`, no behavior of type `t` beats `v` either. -/
theorem senderValue_le_of_forall {σ' : T → M → ℝ} {ρ : M → R} {t : T} {v : ℝ}
    (hσ' : (∀ m, 0 ≤ σ' t m) ∧ ∑ m, σ' t m = 1)
    (h : ∀ m, G.senderPayoff t m (ρ m) ≤ v) : G.senderValue σ' ρ t ≤ v := by
  unfold senderValue
  calc ∑ m, σ' t m * G.senderPayoff t m (ρ m) ≤ ∑ m, σ' t m * v :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (h m) (hσ'.1 m)
    _ = v := by rw [← Finset.sum_mul, hσ'.2, one_mul]

omit [DecidableEq M] in
/-- A message sent with positive probability by a best-replying type earns exactly that type's
value: a mixing type is indifferent among the messages it sends. -/
theorem senderPayoff_eq_senderValue_of_pos {σ : T → M → ℝ} (hσ : IsSenderStrategy σ)
    {ρ : M → R} {t : T} (hopt : ∀ m, G.senderPayoff t m (ρ m) ≤ G.senderValue σ ρ t) {m : M}
    (hm : 0 < σ t m) : G.senderPayoff t m (ρ m) = G.senderValue σ ρ t := by
  refine le_antisymm (hopt m) (not_lt.1 fun hlt => lt_irrefl (G.senderValue σ ρ t) ?_)
  calc G.senderValue σ ρ t = ∑ m', σ t m' * G.senderPayoff t m' (ρ m') := rfl
    _ < ∑ m', σ t m' * G.senderValue σ ρ t :=
        Finset.sum_lt_sum (fun m' _ => mul_le_mul_of_nonneg_left (hopt m') ((hσ t).1 m'))
          ⟨m, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hm⟩
    _ = G.senderValue σ ρ t := by rw [← Finset.sum_mul, (hσ t).2, one_mul]

/-- A weak perfect Bayesian equilibrium assessment of a signaling game with a pure receiver
strategy: valid sender rows `σ`, a pure strategy `ρ : M → R` of the receiver, and a belief
`μ m` at each information set, such that no type gains by sending any message instead; at every
message `m` the prescribed action `ρ m` maximizes the receiver's expected payoff against `μ m`;
and each `μ m` satisfies Bayes' mass equation. When `m` has zero reach the mass equation imposes
no further restriction on `μ m`, but optimality of `ρ m` can still restrict it. Messages are
assumed finite. -/
structure IsWeakPBE (σ : T → M → ℝ) (ρ : M → R) (μ : M → T → ℝ) : Prop where
  senderStrategy : IsSenderStrategy σ
  sender_optimal : ∀ t m, G.senderPayoff t m (ρ m) ≤ G.senderValue σ ρ t
  receiver_optimal : ∀ m r, G.receiverValue (μ m) m r ≤ G.receiverValue (μ m) m (ρ m)
  belief : ∀ m, IsDist (μ m)
  bayes : ∀ m, G.IsBayesConsistentAt σ m (μ m)

namespace IsWeakPBE

variable {G} {σ : T → M → ℝ} {ρ : M → R} {μ : M → T → ℝ}

/-- In a weak PBE no type gains from any behavior deviation, mixed or pure. -/
theorem senderValue_le (hE : G.IsWeakPBE σ ρ μ) {σ' : T → M → ℝ} (t : T)
    (hσ' : (∀ m, 0 ≤ σ' t m) ∧ ∑ m, σ' t m = 1) :
    G.senderValue σ' ρ t ≤ G.senderValue σ ρ t :=
  G.senderValue_le_of_forall hσ' (hE.sender_optimal t)

/-- In a weak PBE the belief at a reached information set is the normalized Bayes update. -/
theorem belief_eq_finitePosterior (hE : G.IsWeakPBE σ ρ μ) {m : M}
    (hpos : 0 < G.cellReach σ m) : μ m = finitePosterior G.prior fun t => σ t m :=
  G.eq_finitePosterior_of_isBayesConsistentAt σ hpos.ne' (hE.bayes m)

end IsWeakPBE

end SignalingGame

end MathlibExt.GameTheory
