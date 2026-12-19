/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.BayesCorrelatedEquilibrium
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bayes correlated equilibria and expansions of information structures

Bergemann and Morris characterize the Bayes correlated equilibria of a basic game $G$ and an
information structure $S$ as the behavior of the Bayes Nash equilibria of $G$ under the expansions
of $S$: the information structures whose signals are pairs of a signal of $S$ and an extra signal,
with the signals of $S$ distributed as in $S$. A Bayes Nash equilibrium of an expansion induces a
decision rule of $(G, S)$, the distribution of its actions given the signals of $S$ and the state,
and the decision rules induced in this way are exactly the Bayes correlated equilibria of
$(G, S)$.

## Main results

* `isBayesCorrelatedEquilibrium_iff_exists_expansion`: a decision rule is a Bayes correlated
  equilibrium if and only if a Bayes Nash equilibrium of some expansion induces it.

## Implementation notes

* Combinations, expansions, behavioral strategy profiles, Bayes Nash equilibria and induced
  decision rules are helpers (`IsCombination`, `IsExpansion`, `IsStrategyProfile`, `IsBayesNash`,
  `Induces`); the theorem's docstring defines them. A signal of a combination of `S₁` and `S₂` is
  a pair `(t₁ i, t₂ i)`, and its signal profiles are the dependent functions
  `fun i => (t₁ i, t₂ i)`.
* As in `IsObedient`, the sums over the other players' actions and signals in a Bayes Nash
  condition run over the action and signal profiles whose `i`-th entries are the given ones.
* The extra signal sets of an expansion range over the universe of the action sets, which the
  expansion by recommendations uses.
* The source's proof of the converse rewrites $\pi(t \mid \theta) \sigma(a \mid t, \theta)$ through
  the induced decision rule for every signal profile; when $\pi(t \mid \theta) = 0$ both sides are
  $0$, since the marginal condition and nonnegativity give $\pi^*(t, t^2 \mid \theta) = 0$ for
  every $t^2$.

## References

* D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of information
  structures in games*, Theoretical Economics 11(2) (2016) 487–522, Section 2 (pp. 492–497):
  Definitions 1–5, the induced decision rule and Theorem 1 with its proof. Read in the published
  version, open access under CC BY-NC 3.0.
-/

@[expose] public section

namespace MathlibExt.GameTheory.BayesCorrelatedEquilibrium

open Finset

universe u

variable {ι : Type*} {A : ι → Type u} {T T₂ : ι → Type*} {Θ : Type*}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (T₂ i)] [∀ i, DecidableEq (T₂ i)]
  [Fintype Θ]

/-! ### Combinations, strategy profiles and induced decision rules -/

omit [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)] [Fintype Θ] in
-- `S'` is a combination of `S₁` and `S₂`: the signal of player `i` in `S'` is a pair of her
-- signals in `S₁` and `S₂`, and the signal distribution of `S'` has those of `S₁` and `S₂` as
-- marginals.
@[nolint docBlame]
def IsCombination (S' : InformationStructure ι (fun i => T i × T₂ i) Θ)
    (S₁ : InformationStructure ι T Θ) (S₂ : InformationStructure ι T₂ Θ) : Prop :=
  (∀ θ (t₁ : ∀ i, T i), ∑ t₂ : ∀ i, T₂ i, S'.signal θ (fun i => (t₁ i, t₂ i)) = S₁.signal θ t₁) ∧
    ∀ θ (t₂ : ∀ i, T₂ i), ∑ t₁ : ∀ i, T i, S'.signal θ (fun i => (t₁ i, t₂ i)) = S₂.signal θ t₂

omit [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)] [Fintype Θ] in
-- `S'` is an expansion of `S₁`: a combination of `S₁` and some information structure.
@[nolint docBlame]
def IsExpansion (S' : InformationStructure ι (fun i => T i × T₂ i) Θ)
    (S₁ : InformationStructure ι T Θ) : Prop :=
  ∃ S₂ : InformationStructure ι T₂ Θ, IsCombination S' S₁ S₂

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (A i)] [∀ i, Fintype (T i)]
  [∀ i, DecidableEq (T i)] in
-- `β` is a behavioral strategy profile: `β i tᵢ` is a distribution on the actions of player `i`
-- for each of her signals `tᵢ`.
@[nolint docBlame]
def IsStrategyProfile (β : ∀ i, T i → A i → ℝ) : Prop :=
  ∀ i tᵢ, (∀ aᵢ, 0 ≤ β i tᵢ aᵢ) ∧ ∑ aᵢ, β i tᵢ aᵢ = 1

-- `β` is a Bayes Nash equilibrium of `(G, S)`: every action that player `i` plays with positive
-- probability at her signal `tᵢ` maximizes her expected utility against the others' strategies,
-- up to the probability of `tᵢ`. The sums over the others' actions run over the action profiles
-- whose `i`-th action is `aᵢ`, and `Function.update a i aᵢ'` replaces it by `aᵢ'`.
@[nolint docBlame]
def IsBayesNash (G : BasicGame ι A Θ) (S : InformationStructure ι T Θ)
    (β : ∀ i, T i → A i → ℝ) : Prop :=
  ∀ i (tᵢ : T i) (aᵢ aᵢ' : A i), 0 < β i tᵢ aᵢ →
    ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
        ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
          G.prior θ * S.signal θ t * (∏ j ∈ univ.erase i, β j (t j) (a j)) *
            G.utility i (Function.update a i aᵢ') θ ≤
      ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
        ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
          G.prior θ * S.signal θ t * (∏ j ∈ univ.erase i, β j (t j) (a j)) * G.utility i a θ

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)] [Fintype Θ] in
-- The strategy profile `β` of a combination `S'` of `S₁` and another structure induces the
-- decision rule `σ` of `S₁`: at every signal profile `t₁` of `S₁` of positive probability,
-- `σ` is the distribution of the actions given `t₁`.
@[nolint docBlame]
def Induces (S' : InformationStructure ι (fun i => T i × T₂ i) Θ)
    (S₁ : InformationStructure ι T Θ) (β : ∀ i, T i × T₂ i → A i → ℝ)
    (σ : DecisionRule ι A T Θ) : Prop :=
  ∀ t₁ θ a, 0 < S₁.signal θ t₁ →
    σ.prob t₁ θ a =
      (∑ t₂ : ∀ i, T₂ i, S'.signal θ (fun i => (t₁ i, t₂ i)) * ∏ j, β j (t₁ j, t₂ j) (a j)) /
        S₁.signal θ t₁

/-! ### Sums over pairs of signal profiles -/

omit [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)] in
-- Summing over the signal profiles of a combination is summing over pairs of signal profiles.
private theorem sum_pair (f : (∀ j, T j × T₂ j) → ℝ) :
    ∑ t, f t = ∑ t₁ : ∀ j, T j, ∑ t₂ : ∀ j, T₂ j, f (fun j => (t₁ j, t₂ j)) := by
  rw [← sum_product']
  refine sum_nbij' (fun t => ((fun j => (t j).1), (fun j => (t j).2)))
    (fun p => fun j => (p.1 j, p.2 j)) ?_ ?_ ?_ ?_ ?_
  · intro t _
    exact mem_product.2 ⟨mem_univ _, mem_univ _⟩
  · intro p _
    exact mem_univ _
  · intro t _
    rfl
  · intro p _
    rfl
  · intro t _
    rfl

-- The same with the `i`-th signal fixed.
private theorem sum_filter_pair (i : ι) (x : T i) (y : T₂ i) (f : (∀ j, T j × T₂ j) → ℝ) :
    ∑ t ∈ univ.filter (fun t : ∀ j, T j × T₂ j => t i = (x, y)), f t =
      ∑ t₁ ∈ univ.filter (fun t₁ : ∀ j, T j => t₁ i = x),
        ∑ t₂ ∈ univ.filter (fun t₂ : ∀ j, T₂ j => t₂ i = y), f (fun j => (t₁ j, t₂ j)) := by
  classical
  rw [← sum_product']
  refine sum_nbij' (fun t => ((fun j => (t j).1), (fun j => (t j).2)))
    (fun p => fun j => (p.1 j, p.2 j)) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    simp [mem_product, ht]
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp
    simp [hp.1, hp.2]
  · intro t _
    rfl
  · intro p _
    rfl
  · intro t _
    rfl

omit [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)]
  [Fintype Θ] in
-- A product of indicators of agreement in each coordinate is the indicator of equality.
private theorem prod_ite_eq_ite (a b : ∀ j, A j) :
    ∏ j, (if a j = b j then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
  classical
  rw [prod_boole]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right]
    intro hall
    exact h (funext fun j => hall j (mem_univ j))

/-! ### Bayes Nash equilibria of an expansion induce Bayes correlated equilibria -/

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)] [∀ i, DecidableEq (T₂ i)] [Fintype Θ] in
-- Under a combination, the signal probability times the induced decision rule is the joint
-- probability of the action profile and the signal profile of `S₁`, also where the signal
-- probability is `0`.
private theorem signal_mul_prob_eq {S' : InformationStructure ι (fun i => T i × T₂ i) Θ}
    {S₁ : InformationStructure ι T Θ} {S₂ : InformationStructure ι T₂ Θ}
    {β : ∀ i, T i × T₂ i → A i → ℝ} {σ : DecisionRule ι A T Θ}
    (hS : IsCombination S' S₁ S₂) (hσ : Induces S' S₁ β σ) (θ : Θ) (t₁ : ∀ i, T i)
    (a : ∀ i, A i) :
    S₁.signal θ t₁ * σ.prob t₁ θ a =
      ∑ t₂ : ∀ i, T₂ i, S'.signal θ (fun i => (t₁ i, t₂ i)) * ∏ j, β j (t₁ j, t₂ j) (a j) := by
  rcases ((S₁.isDistribution_signal θ).1 t₁).lt_or_eq with hpos | hzero
  · rw [hσ t₁ θ a hpos]
    field_simp
  · have h0 : ∀ t₂ : ∀ i, T₂ i, S'.signal θ (fun i => (t₁ i, t₂ i)) = 0 := by
      intro t₂
      have hle : S'.signal θ (fun i => (t₁ i, t₂ i)) ≤
          ∑ t₂' : ∀ i, T₂ i, S'.signal θ (fun i => (t₁ i, t₂' i)) :=
        single_le_sum (f := fun t₂' : ∀ i, T₂ i => S'.signal θ (fun i => (t₁ i, t₂' i)))
          (fun _ _ => (S'.isDistribution_signal θ).1 _) (mem_univ t₂)
      rw [hS.1 θ t₁, ← hzero] at hle
      exact le_antisymm hle ((S'.isDistribution_signal θ).1 _)
    rw [← hzero, zero_mul]
    simp [h0]

-- A Bayes Nash equilibrium of an expansion of `S` induces only Bayes correlated equilibria of
-- `(G, S)`.
private theorem isObedient_of_induces (G : BasicGame ι A Θ)
    {S' : InformationStructure ι (fun i => T i × T₂ i) Θ} {S : InformationStructure ι T Θ}
    {β : ∀ i, T i × T₂ i → A i → ℝ} {σ : DecisionRule ι A T Θ} (hS : IsExpansion S' S)
    (hβ : IsStrategyProfile β) (hBN : IsBayesNash G S' β) (hσ : Induces S' S β σ) :
    IsObedient G S σ := by
  obtain ⟨S₂, hcomb⟩ := hS
  intro i tᵢ aᵢ aᵢ'
  -- The gain of `aᵢ` over `aᵢ'` at the signal `(tᵢ, c)` of the expansion.
  set W : T₂ i → ℝ := fun c => ∑ θ,
      ∑ t ∈ univ.filter (fun t : ∀ j, T j × T₂ j => t i = (tᵢ, c)),
        ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
          G.prior θ * S'.signal θ t * (∏ j ∈ univ.erase i, β j (t j) (a j)) *
            (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) with hW
  have hWnonneg : ∀ c, 0 ≤ β i (tᵢ, c) aᵢ * W c := by
    intro c
    rcases ((hβ i (tᵢ, c)).1 aᵢ).lt_or_eq with hpos | hzero
    · refine mul_nonneg hpos.le ?_
      have h := hBN i (tᵢ, c) aᵢ aᵢ' hpos
      simp only [hW, mul_sub, sum_sub_distrib]
      linarith
    · rw [← hzero, zero_mul]
  -- The obedience sum is the sum over `c` of these gains, weighted by `β i (tᵢ, c) aᵢ`.
  have key : (∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
      ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
        G.prior θ * S.signal θ t * σ.prob t θ a *
          (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ)) =
      ∑ c, β i (tᵢ, c) aᵢ * W c := by
    symm
    calc ∑ c, β i (tᵢ, c) aᵢ * W c
        = ∑ c, ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
            ∑ t₂ ∈ univ.filter (fun t₂ : ∀ j, T₂ j => t₂ i = c),
              ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
                G.prior θ * S'.signal θ (fun j => (t j, t₂ j)) *
                  (∏ j, β j (t j, t₂ j) (a j)) *
                    (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) := by
          refine sum_congr rfl fun c _ => ?_
          rw [hW, mul_sum]
          refine sum_congr rfl fun θ _ => ?_
          rw [sum_filter_pair, mul_sum]
          refine sum_congr rfl fun t ht => ?_
          rw [mul_sum]
          refine sum_congr rfl fun t₂ ht₂ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun a ha => ?_
          simp only [mem_filter, mem_univ, true_and] at ht ht₂ ha
          rw [← mul_prod_erase univ (fun j => β j (t j, t₂ j) (a j)) (mem_univ i)]
          simp only [ht, ht₂, ha]
          ring
      _ = ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ), ∑ c,
            ∑ t₂ ∈ univ.filter (fun t₂ : ∀ j, T₂ j => t₂ i = c),
              ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
                G.prior θ * S'.signal θ (fun j => (t j, t₂ j)) *
                  (∏ j, β j (t j, t₂ j) (a j)) *
                    (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) := by
          rw [sum_comm]
          exact sum_congr rfl fun θ _ => sum_comm
      _ = ∑ θ, ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ), ∑ t₂ : ∀ j, T₂ j,
              ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = aᵢ),
                G.prior θ * S'.signal θ (fun j => (t j, t₂ j)) *
                  (∏ j, β j (t j, t₂ j) (a j)) *
                    (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) := by
          refine sum_congr rfl fun θ _ => sum_congr rfl fun t _ => ?_
          exact sum_fiberwise univ (fun t₂ : ∀ j, T₂ j => t₂ i) _
      _ = _ := by
          refine sum_congr rfl fun θ _ => sum_congr rfl fun t _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [show G.prior θ * S.signal θ t * σ.prob t θ a *
              (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) =
              G.prior θ * (S.signal θ t * σ.prob t θ a) *
                (G.utility i a θ - G.utility i (Function.update a i aᵢ') θ) by ring,
            signal_mul_prob_eq hcomb hσ θ t a, mul_sum, sum_mul]
          exact sum_congr rfl fun t₂ _ => by ring
  rw [key]
  exact sum_nonneg fun c _ => hWnonneg c

/-! ### The expansion by recommendations -/

omit [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (T i)] [Fintype Θ] in
-- The expansion by recommendations of `S` for `σ`: the extra signal of player `i` is her
-- recommended action, drawn with the signal profile `t` and the state `θ` with probability
-- `π(t | θ) σ(a | t, θ)`.
private theorem isDistribution_recommendation (S : InformationStructure ι T Θ)
    (σ : DecisionRule ι A T Θ) (θ : Θ) :
    NoRegretDynamics.IsDistribution (fun t : ∀ i, T i × A i =>
      S.signal θ (fun i => (t i).1) * σ.prob (fun i => (t i).1) θ (fun i => (t i).2)) := by
  refine ⟨fun t => mul_nonneg ((S.isDistribution_signal θ).1 _) ((σ.isDistribution_prob _ θ).1 _),
    ?_⟩
  rw [sum_pair]
  simp only [← mul_sum, (σ.isDistribution_prob _ θ).2, mul_one]
  exact (S.isDistribution_signal θ).2

-- The information structure of the expansion by recommendations.
private def recommendation (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ) :
    InformationStructure ι (fun i => T i × A i) Θ where
  signal θ t := S.signal θ (fun i => (t i).1) * σ.prob (fun i => (t i).1) θ (fun i => (t i).2)
  isDistribution_signal θ := isDistribution_recommendation S σ θ

-- The information structure whose signals are the recommended actions alone, distributed as the
-- outcome of `σ`.
private def recommendedActions (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ) :
    InformationStructure ι A Θ where
  signal θ a := σ.outcome S θ a
  isDistribution_signal θ := ⟨σ.outcome_nonneg S θ, σ.sum_outcome S θ⟩

-- Following the recommendation: play the action that is the second component of the signal.
private def follow : ∀ i, T i × A i → A i → ℝ := fun _ p b => if b = p.2 then 1 else 0

-- Against `follow`, the Bayes Nash sums of the expansion by recommendations are the sums of the
-- obedience condition.
private theorem sum_recommendation_follow (G : BasicGame ι A Θ) (S : InformationStructure ι T Θ)
    (σ : DecisionRule ι A T Θ) (θ : Θ) (i : ι) (tᵢ : T i) (rᵢ : A i) (h : (∀ j, A j) → ℝ) :
    ∑ t ∈ univ.filter (fun t : ∀ j, T j × A j => t i = (tᵢ, rᵢ)),
        ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = rᵢ),
          G.prior θ * (recommendation S σ).signal θ t *
            (∏ j ∈ univ.erase i, follow j (t j) (a j)) * h a =
      ∑ t ∈ univ.filter (fun t : ∀ j, T j => t i = tᵢ),
        ∑ a ∈ univ.filter (fun a : ∀ j, A j => a i = rᵢ),
          G.prior θ * S.signal θ t * σ.prob t θ a * h a := by
  rw [sum_filter_pair]
  refine sum_congr rfl fun t _ => sum_congr rfl fun r hr => ?_
  simp only [mem_filter, mem_univ, true_and] at hr
  rw [sum_eq_single_of_mem r (by simp [hr])]
  · have h1 : ∏ j ∈ univ.erase i, follow j (t j, r j) (r j) = 1 :=
      prod_eq_one fun j _ => by simp [follow]
    simp only [recommendation, h1, mul_one]
    ring
  · intro a ha hne
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ r j := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    have hji : j ≠ i := by
      rintro rfl
      exact hj (ha.trans hr.symm)
    have h0 : ∏ j ∈ univ.erase i, follow j (t j, r j) (a j) = 0 :=
      prod_eq_zero (mem_erase.2 ⟨hji, mem_univ j⟩) (by simp [follow, hj])
    simp only [h0, mul_zero, zero_mul]

-- An obedient decision rule is induced by following the recommendations, a Bayes Nash
-- equilibrium of the expansion by recommendations.
private theorem exists_expansion_of_isObedient (G : BasicGame ι A Θ)
    {S : InformationStructure ι T Θ} {σ : DecisionRule ι A T Θ} (hσ : IsObedient G S σ) :
    IsExpansion (recommendation S σ) S ∧ IsStrategyProfile (T := fun i => T i × A i) follow ∧
      IsBayesNash G (recommendation S σ) follow ∧ Induces (recommendation S σ) S follow σ := by
  refine ⟨⟨recommendedActions S σ, fun θ t₁ => ?_, fun θ t₂ => ?_⟩, fun i p => ⟨fun b => ?_, ?_⟩,
    fun i p aᵢ aᵢ' hpos => ?_, fun t₁ θ a hpos => ?_⟩
  · simp only [recommendation]
    rw [← mul_sum, (σ.isDistribution_prob t₁ θ).2, mul_one]
  · simp only [recommendation, recommendedActions, DecisionRule.outcome]
    exact sum_congr rfl fun t _ => mul_comm _ _
  · simp only [follow]
    split_ifs <;> norm_num
  · simp [follow]
  · obtain ⟨tᵢ, rᵢ⟩ := p
    have hrᵢ : aᵢ = rᵢ := by
      by_contra hne
      simp [follow, hne] at hpos
    subst hrᵢ
    have hob := hσ i tᵢ aᵢ aᵢ'
    simp only [mul_sub, sum_sub_distrib] at hob
    simp only [sum_recommendation_follow G S σ _ i tᵢ aᵢ]
    linarith
  · simp only [recommendation, follow]
    rw [eq_div_iff hpos.ne']
    simp_rw [prod_ite_eq_ite, mul_ite, mul_one, mul_zero, sum_ite_eq]
    simp only [mem_univ, ite_true]
    ring

/-! ### Bayes correlated equilibria are the Bayes Nash behavior of expansions -/

/-- **Bayes correlated equilibria are the Bayes Nash behavior of expanded information
structures.** Let $G$ be a basic game, with finitely many players $i$, finite action sets $A_i$,
the action profiles $a \in A = \prod_i A_i$, utilities $u_i(a, \theta)$ for the payoff states
$\theta$ of a finite set $\Theta$, and a prior $\psi$ on $\Theta$ with full support, and let
$S = (T, \pi)$ be an information structure, with finite signal sets $T_i$, the signal profiles
$t \in T = \prod_i T_i$ and, for each state $\theta$, a distribution $\pi(\cdot \mid \theta)$ on
$T$. A decision rule $\sigma$ of $(G, S)$ gives a distribution $\sigma(\cdot \mid t, \theta)$ on $A$
for each signal profile $t$ and state $\theta$; it is a Bayes correlated equilibrium of $(G, S)$
if it is obedient: for every player $i$, every signal $t_i \in T_i$ and all actions
$a_i, a_i' \in A_i$,

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi((t_i, t_{-i}) \mid \theta)\,
  \sigma((a_i, a_{-i}) \mid (t_i, t_{-i}), \theta)\,
  \bigl[u_i((a_i, a_{-i}), \theta) - u_i((a_i', a_{-i}), \theta)\bigr] \ge 0 .
$$

Here and below, $t_{-i} = (t_j)_{j \ne i}$ and $a_{-i} = (a_j)_{j \ne i}$ range over the signals
and actions of the players other than $i$, $(t_i, t_{-i})$ and $(a_i, a_{-i})$ are the profiles
they form with $t_i$ and $a_i$, and $(a_i', a_{-i})$ replaces $a_i$ by $a_i'$.

An information structure $S^* = (T^*, \pi^*)$ is a combination of $S^1 = (T^1, \pi^1)$ and
$S^2 = (T^2, \pi^2)$ if $T_i^* = T_i^1 \times T_i^2$ for every player $i$, writing a signal
profile of $S^*$ as a pair $(t^1, t^2)$ of signal profiles $t^1 = (t_j^1)_j$ of $S^1$ and
$t^2 = (t_j^2)_j$ of $S^2$ (player $j$'s signal being $(t_j^1, t_j^2)$), and $\pi^*$ has the
marginals $\pi^1$ and $\pi^2$: $\sum_{t^2 \in T^2} \pi^*(t^1, t^2 \mid \theta) =
\pi^1(t^1 \mid \theta)$ and $\sum_{t^1 \in T^1} \pi^*(t^1, t^2 \mid \theta) =
\pi^2(t^2 \mid \theta)$ for all $t^1 \in T^1$, $t^2 \in T^2$ and $\theta \in \Theta$; it is an
expansion of $S^1$ if it is a combination of $S^1$ and some information structure $S^2$. A
behavioral strategy profile of $(G, S^*)$ is $\beta = (\beta_i)_i$ with a distribution
$\beta_i(\cdot \mid t_i)$ on $A_i$ for each $t_i \in T_i^*$; it is a Bayes Nash equilibrium of
$(G, S^*)$ if, for every player $i$, every $t_i \in T_i^*$ and every $a_i \in A_i$ with
$\beta_i(a_i \mid t_i) > 0$, the action $a_i$ maximizes

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi^*((t_i, t_{-i}) \mid \theta)
  \prod_{j \ne i} \beta_j(a_j \mid t_j)\, u_i((a_i', a_{-i}), \theta)
$$

over $a_i' \in A_i$. When $S^*$ is a combination of $S^1$ and $S^2$, a behavioral strategy
profile $\beta$ of $(G, S^*)$ induces the decision rule $\sigma$ of $(G, S^1)$ if

$$
\sigma(a \mid t^1, \theta) = \frac{\sum_{t^2 \in T^2} \pi^*(t^1, t^2 \mid \theta)
  \prod_j \beta_j(a_j \mid t_j^1, t_j^2)}{\pi^1(t^1 \mid \theta)}
$$

for every action profile $a = (a_j)_j$ whenever $\pi^1(t^1 \mid \theta) > 0$. Then a decision
rule $\sigma$ of $(G, S)$ is a Bayes correlated equilibrium of $(G, S)$ if and only if there are
an expansion $S^*$ of $S$ and a Bayes Nash equilibrium of $(G, S^*)$ that induces $\sigma$.

Source: D. Bergemann and S. Morris, *Bayes correlated equilibrium and the comparison of
information structures in games*, Theoretical Economics 11(2) (2016) 487–522, in the published
version (the version read): Theorem 1 (p. 495), with Definitions 1 and 2 (p. 493),
Definitions 3–5 (p. 494) and the induced decision rule (p. 495), which are stated there for players
$1, \ldots, I$ with finite sets of actions, signals and states. -/
theorem isBayesCorrelatedEquilibrium_iff_exists_expansion (G : BasicGame ι A Θ)
    (S : InformationStructure ι T Θ) (σ : DecisionRule ι A T Θ) :
    IsBayesCorrelatedEquilibrium G S σ ↔
      ∃ (T₂ : ι → Type u) (_ : ∀ i, Fintype (T₂ i)) (_ : ∀ i, DecidableEq (T₂ i))
        (S' : InformationStructure ι (fun i => T i × T₂ i) Θ) (β : ∀ i, T i × T₂ i → A i → ℝ),
        IsExpansion S' S ∧ IsStrategyProfile (T := fun i => T i × T₂ i) β ∧
          IsBayesNash G S' β ∧ Induces S' S β σ := by
  constructor
  · intro hσ
    exact ⟨A, inferInstance, inferInstance, recommendation S σ, follow,
      exists_expansion_of_isObedient G hσ⟩
  · rintro ⟨T₂, _, _, S', β, hS, hβ, hBN, hind⟩
    exact isObedient_of_induces G hS hβ hBN hind

end MathlibExt.GameTheory.BayesCorrelatedEquilibrium
