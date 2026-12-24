/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Probabilistic.MarkovDecisionProcess
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Regular safety properties

A regular safety property over a finite alphabet is given by a complete deterministic finite
automaton accepting its bad prefixes. For a Markov decision process whose actions are read through
a projection onto the alphabet (`ActionProjection`), and a path law, a family of probability
measures on its infinite paths with the history probabilities on cylinders (`PathLaw`), this file
defines the infinite and finite words without a bad prefix, the probability of the paths whose
projected action trace has no bad prefix, the probabilistic safety property and the infimum of
these probabilities over all adversaries (`regularSafetyProperty`, `regular_safety_property`).

## References

* [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification techniques for
  probabilistic systems* (§7.1, Definitions 14, 15 and 16)][forejt2011automated] (not read;
  unverified).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Cslib.Probabilistic.RegularSafetyPropertyWanted

@[expose] def wordPrefix {α : Type*} (w : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n => w i

theorem wordPrefix_eq {α : Type*} (w : ℕ → α) (n : ℕ) :
    wordPrefix w n = List.ofFn fun i : Fin n => w i := by
  unfold wordPrefix
  rfl

@[expose] def safePaths {S A AP : Type*} [Fintype S] [Fintype A]
    {αP Q : Type*}
    (M : MarkovDecisionProcessWanted.MDP S A AP) (s : S)
    (err : DFA αP Q) (proj : A → Option αP) :
    Set (MarkovDecisionProcessWanted.InfinitePath M s) :=
  { π | ∀ n : ℕ, ∀ u : List αP,
    u <+: List.filterMap proj (wordPrefix π.actions n) → u ∉ err.accepts }

theorem mem_safePaths_iff {S A AP : Type*} [Fintype S] [Fintype A]
    {αP Q : Type*}
    {M : MarkovDecisionProcessWanted.MDP S A AP} {s : S}
    {err : DFA αP Q} {proj : A → Option αP} {π : MarkovDecisionProcessWanted.InfinitePath M s} :
    π ∈ safePaths M s err proj ↔ ∀ n : ℕ, ∀ u : List αP,
      u <+: List.filterMap proj (wordPrefix π.actions n) → u ∉ err.accepts := by
  simp only [safePaths, Set.mem_ofPred_eq]

structure RegularSafetyData {αP Q : Type*} [Fintype αP] [Fintype Q] (err : DFA αP Q)
    {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP) where
  langInf : Set (ℕ → αP)
  langFin : Set (List αP)
  prob : MarkovDecisionProcessWanted.Adversary M → S → ℝ≥0∞
  sat : S → ℝ≥0∞ → Prop
  minProb : S → ℝ≥0∞

/-- **Projection of actions onto an alphabet.** Let $\alpha_P$ and $A$ be types. A projection of
$A$ onto $\alpha_P$ is an injective map $\iota : \alpha_P \to A$ together with a partial map
$\mathrm{proj}$ from $A$ to $\alpha_P$ such that, for every $a \in A$ and $b \in \alpha_P$,
$\mathrm{proj}(a) = b$ exactly when $\iota(b) = a$, and $\mathrm{proj}(a)$ is undefined exactly
when $a$ is not in the image of $\iota$. Thus $\mathrm{proj}$ is the partial inverse of $\iota$: it
reads the letter of an action in the image of $\iota$. If $\alpha_P$ is empty, $\mathrm{proj}$ is
undefined on every action.

This packaging of an embedding of an alphabet into the actions with its partial inverse is
introduced here.

Source: as defined on the repository page [Regular safety properties](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/graph/roadmap/Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/regular-safety-properties.md),
which credits [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification
techniques for probabilistic systems* (Section 7.1, Definitions 14, 15 and
16)][forejt2011automated] (not read; unverified). -/
structure ActionProjection (αP A : Type*) where
  /-- The injective map $\iota$ from the alphabet into the actions. -/
  ι : αP → A
  /-- The letter of an action, undefined on the actions outside the image of $\iota$. -/
  proj : A → Option αP
  injective : Function.Injective ι
  proj_some : ∀ a b, proj a = some b ↔ ι b = a
  proj_none : ∀ a, proj a = none ↔ ∀ b, ι b ≠ a

/-- **Path law of a Markov decision process.** Let $M$ be a Markov decision process with a finite
set $S$ of states and a finite set $A$ of actions. An adversary $\sigma$ of $M$ chooses, after each
finite history (a start state followed by the actions taken and the states reached), a probability
distribution on the actions enabled at its last state; the probability of a history $\rho$ under
$\sigma$ is the product, over the steps of $\rho$, of the probability that $\sigma$ chooses the
step's action after the preceding part of $\rho$ and the transition probability of the step. A path
law of $M$ assigns to each adversary $\sigma$ and state $s$ a probability measure $\mu_{\sigma,s}$
on the infinite paths of $M$ from $s$, with the σ-algebra generated by the cylinders, such that for
every history $\rho$ starting at $s$ the cylinder of $\rho$, the set of infinite paths whose first
steps are those of $\rho$, has measure equal to the probability of $\rho$ under $\sigma$. The
history of length zero gives the whole space measure one.

This packaging of the path measures of $M$ with their cylinder values is introduced here.

Source: as defined on the repository page [Regular safety properties](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/graph/roadmap/Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/regular-safety-properties.md),
which credits [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification
techniques for probabilistic systems* (Section 7.1, Definitions 14, 15 and
16)][forejt2011automated] (not read; unverified). -/
structure PathLaw {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP) where
  /-- The measure $\mu_{\sigma,s}$ on the infinite paths from $s$ under the adversary
  $\sigma$. -/
  μ : MarkovDecisionProcessWanted.Adversary M → ∀ s : S,
    Measure (MarkovDecisionProcessWanted.InfinitePath M s)
  isProbabilityMeasure : ∀ σ s, IsProbabilityMeasure (μ σ s)
  measure_cylinder : ∀ σ s (ρ : MarkovDecisionProcessWanted.History M), ρ.origin = s →
    μ σ s (MarkovDecisionProcessWanted.cylinder s ρ) = ρ.probability σ

/-- **Regular safety data of an error automaton.** Let $\alpha_P$ be a finite alphabet and let
$\mathcal{A}$ be a complete deterministic finite automaton over $\alpha_P$ with finitely many
states, whose accepted words are the bad prefixes. Let $M$ be a Markov decision process with
finitely many states and actions, let $\iota$ be an injective map from $\alpha_P$ into its actions
with partial inverse $\mathrm{proj}$, undefined on the actions outside the image of $\iota$, and
let $\mu$ be a path law of $M$: for each adversary $\sigma$ and state $s$, a probability measure
$\mu_{\sigma,s}$ on the infinite paths of $M$ from $s$ that gives the cylinder of each history its
probability under $\sigma$. For an infinite path $\pi$ and $n \ge 0$, the projected trace of
length $n$ is the word obtained from the first $n$ actions of $\pi$ by applying $\mathrm{proj}$ and
dropping the actions where it is undefined. The data $\Phi$ consists of:

* the set $L(\Phi)$ of infinite words over $\alpha_P$ none of whose finite prefixes is accepted by
  $\mathcal{A}$;
* the set $L^{*}(\Phi)$ of finite words over $\alpha_P$ none of whose prefixes is accepted by
  $\mathcal{A}$;
* for each adversary $\sigma$ and state $s$, the value
  $\Pr^{\sigma}_{s}(\Phi) = \mu_{\sigma,s}(\Pi_s)$ in $[0, \infty]$, where $\Pi_s$ is the set of
  infinite paths from $s$ no prefix of any of whose projected traces is accepted by $\mathcal{A}$;
* the property that a state $s$ satisfies $\mathrm{P}_{\ge p}[\Phi]$ for $p \in [0, \infty]$:
  $0 < p \le 1$ and $p \le \Pr^{\sigma}_{s}(\Phi)$ for every adversary $\sigma$;
* the infimum $\Pr^{\min}_{s}(\Phi)$ of $\Pr^{\sigma}_{s}(\Phi)$ over all adversaries $\sigma$.

Then $s$ satisfies $\mathrm{P}_{\ge p}[\Phi]$ exactly when $0 < p \le 1$ and
$p \le \Pr^{\min}_{s}(\Phi)$. If $\mathcal{A}$ accepts the empty word, then $L(\Phi)$, $L^{*}(\Phi)$
and every $\Pi_s$ are empty, every $\Pr^{\sigma}_{s}(\Phi)$ is $0$, and no state satisfies
$\mathrm{P}_{\ge p}[\Phi]$.

This form of the data, for a projection of the actions and a path law, is introduced here.

Source: as defined on the repository page [Regular safety properties](https://github.com/facebookresearch/atlas-lean/blob/2e0d1005b84dbef0947ca462c95f91b20cc7a771/graph/roadmap/Logic/temporal-logic/model-checking-and-infinite-state-verification/probabilistic-model-checking/regular-safety-properties.md),
which credits [V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification
techniques for probabilistic systems* (Section 7.1, Definitions 14, 15 and
16)][forejt2011automated] (not read; unverified). -/
noncomputable def regularSafetyProperty {αP : Type*} [Fintype αP] {Q : Type*} [Fintype Q]
    (err : DFA αP Q)
    {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP)
    (P : ActionProjection αP A) (L : PathLaw M) :
    { Φ : RegularSafetyData err M //
      Φ.langInf = { w | ∀ n : ℕ, wordPrefix w n ∉ err.accepts } ∧
      Φ.langFin = { w | ∀ u : List αP, u <+: w → u ∉ err.accepts } ∧
      Φ.prob = (fun σ s => (L.μ σ s) (safePaths M s err P.proj)) ∧
      Φ.sat = (fun s p => 0 < p ∧ p ≤ 1 ∧ ∀ σ, p ≤ Φ.prob σ s) ∧
      Φ.minProb = (fun s => iInf fun σ => Φ.prob σ s) ∧
      ∀ s p, Φ.sat s p ↔ (0 < p ∧ p ≤ 1 ∧ p ≤ Φ.minProb s) } :=
  ⟨{ langInf := { w | ∀ n : ℕ, wordPrefix w n ∉ err.accepts }
     langFin := { w | ∀ u : List αP, u <+: w → u ∉ err.accepts }
     prob := fun σ s => (L.μ σ s) (safePaths M s err P.proj)
     sat := fun s p => 0 < p ∧ p ≤ 1 ∧ ∀ σ, p ≤ (L.μ σ s) (safePaths M s err P.proj)
     minProb := fun s => iInf fun σ => (L.μ σ s) (safePaths M s err P.proj) },
    rfl, rfl, rfl, rfl, rfl,
    fun _ _ => and_congr_right fun _ => and_congr_right fun _ => le_iInf_iff.symm⟩

-- `σ` is the frozen statement's binder; the type does not depend on it.
set_option linter.unusedVariables false in
/-- **Regular safety property.** A regular safety property `Φ_P` over a finite alphabet `αP`
is given by an error automaton `A ^err_P`, a complete DFA over `αP` accepting its bad
prefixes. Here `err : DFA αP Q` is that error automaton, with finite states `Q` (`Fintype Q`)
and finite alphabet `αP` (`Fintype αP`); a Mathlib `DFA` has a total transition function, so it
is complete by construction, and it accepts the finite words whose run from `err.start` ends
in `err.accept`. Write `Φ` for the returned data. Let `A` be the finite action alphabet of the
finite-state MDP `M`, `s` a state, `σ` an adversary, and `ρ` a finite history starting at `s`.
The property is the infinite-word language
`L(Φ_P) = {w ∈ αP ^ω | no prefix of w is in L(A ^err_P)}` (`Φ.langInf`) and the finite-word
language `L ^*(Φ_P) = {w ∈ αP ^* | no prefix of w is in L(A ^err_P)}` (`Φ.langFin`).
For an MDP `M` with `αP ⊆ α_M`, modelled by an injective embedding `ι : αP → A`, the
satisfaction probability `Pr ^σ _M,s (Φ_P)` (`Φ.prob σ s`) is the `μ σ s`-measure of the
infinite paths from `s` whose `proj`-projected trace has no bad prefix, where `proj` is the
partial inverse of `ι` (`hproj_some`, `hproj_none`) and `μ σ s` is the path measure `σ`
induces from `s`, characterized by `hμ` (a probability measure) and `hcyl` (cylinder values
`ρ.probability σ`, as in `adversary_induced_chain_exists`). A state satisfies the
probabilistic safety property `P _≥p [Φ_P]` (`Φ.sat s p`), for `p ∈ (0, 1]`, if every
adversary gives satisfaction probability at least `p`; equivalently (the final clause), if the
infimum `Pr ^min _M,s (Φ_P)` (`Φ.minProb s`) over all adversaries is at least `p`.

Source: V. Forejt, M. Kwiatkowska, G. Norman and D. Parker, *Automated verification
techniques for probabilistic systems*, SFM 2011, LNCS 6659, §7.1, Definitions 14, 15 and 16.
https://www.prismmodelchecker.org/papers/sfm11.pdf
-/
@[expose, nolint defsWithUnderscore]
public noncomputable def regular_safety_property (αP : Type*) [Fintype αP] {Q : Type*} [Fintype Q]
    (err : DFA αP Q)
    {S A AP : Type*} [Fintype S] [Fintype A]
    (M : MarkovDecisionProcessWanted.MDP S A AP)
    (ι : αP → A) (hι : Function.Injective ι)
    (proj : A → Option αP)
    (hproj_some : ∀ a b, proj a = some b ↔ ι b = a)
    (hproj_none : ∀ a, proj a = none ↔ ∀ b, ι b ≠ a)
    (μ : ∀ σ : MarkovDecisionProcessWanted.Adversary M, ∀ s : S,
      Measure (MarkovDecisionProcessWanted.InfinitePath M s))
    (hμ : ∀ (σ : MarkovDecisionProcessWanted.Adversary M) (s : S),
      IsProbabilityMeasure (μ σ s))
    (hcyl : ∀ (σ : MarkovDecisionProcessWanted.Adversary M) (s : S)
      (ρ : MarkovDecisionProcessWanted.History M), ρ.origin = s →
      (μ σ s) (MarkovDecisionProcessWanted.cylinder s ρ) = ρ.probability σ) :
    { Φ : RegularSafetyData err M //
      Φ.langInf = { w | ∀ n : ℕ, wordPrefix w n ∉ err.accepts } ∧
      Φ.langFin = { w | ∀ u : List αP, u <+: w → u ∉ err.accepts } ∧
      Φ.prob = (fun σ s => (μ σ s) (safePaths M s err proj)) ∧
      Φ.sat = (fun s p => 0 < p ∧ p ≤ 1 ∧ ∀ σ, p ≤ Φ.prob σ s) ∧
      Φ.minProb = (fun s => iInf fun σ => Φ.prob σ s) ∧
      ∀ s p, Φ.sat s p ↔ (0 < p ∧ p ≤ 1 ∧ p ≤ Φ.minProb s) } :=
  -- `ι` and `proj` with their hypotheses form the projection, `μ` with its hypotheses the path law.
  regularSafetyProperty err M ⟨ι, proj, hι, hproj_some, hproj_none⟩ ⟨μ, hμ, hcyl⟩

end Cslib.Probabilistic.RegularSafetyPropertyWanted
