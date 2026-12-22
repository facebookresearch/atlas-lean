/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.MechanismDesign.ExPostNash
public import MathlibExt.GameTheory.MechanismDesign.InformationTiming
public import Mathlib.Data.Set.Operations

/-!
# Ex-post Nash implementation and the revelation principle

In a private-value game, as in `MathlibExt.GameTheory.MechanismDesign.ExPostNash`, agent `i` has
types `Θ i`, actions `X i` and utilities `u i θᵢ (g x)`, where `g` maps action profiles to
outcomes. Ex-post Nash equilibria are weaker than dominant strategies only because of actions that
are never used: restricted to the ranges of its strategies, an ex-post Nash equilibrium is a
dominant-strategy profile (`IsExPostNash.isDominantStrategyProfile_restrict`).

An indirect mechanism has an outcome function `a` and payments `pay`, the outcome of the action
profile `x` being `(a x, pay x)`. If it implements a social choice function `f` in an ex-post Nash
equilibrium `s`, the direct mechanism `t ↦ (a (s t), pay (s t))`, which plays the indirect mechanism
at `s` on the reported types, is dominant-strategy incentive compatible, implements `f` with the
same payments, and stays dominant-strategy incentive compatible when each agent reports a utility
function of one of its types instead of a type (`revelationPrinciple_exPostNash`). With finitely
many agents and types, an ex-post Nash equilibrium is also a Bayesian Nash equilibrium for every
prior, by `IsExPostNash.isBayesNash`.

The utilities are general private values on outcomes with payments, so quasilinear utilities
`u i θᵢ (a, p) = vᵢ(θᵢ, a) - p i` are a special case; for them, the utility functions of an agent's
types correspond one to one to its valuations `vᵢ(θᵢ, ·)`.

The same two results are also formalized in the external library CSLib Frontier.

## References

* N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §9.4: Definitions 9.21, 9.22 and 9.24, Proposition 9.23,
  Proposition 9.25 and Corollary 9.26; §9.6.1, the remark that an ex-post Nash implementation is
  a Bayesian implementation for every prior. The author's preprint numbers these 1.21–1.26.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign

variable {ι : Type*} [DecidableEq ι] {Θ X : ι → Type*} {O : Type*}

/-- **Restricting action spaces turns ex-post Nash equilibria into dominant strategies.** Let
`u` be private-value utilities, `g` a map from action profiles to outcomes and `s` an ex-post Nash
equilibrium. Restrict the actions of each agent `i` to the range `{s i θᵢ : θᵢ ∈ Θ i}` of its
strategy, and play `g` on the restricted action profiles. Then the strategies `θᵢ ↦ s i θᵢ`, with
values in the ranges, form a dominant-strategy profile of the restricted game.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, Proposition 9.23 (Proposition 1.23 in
the author's preprint, the version read). -/
theorem IsExPostNash.isDominantStrategyProfile_restrict {u : ∀ i, Θ i → O → ℝ}
    {g : (∀ i, X i) → O} {s : ∀ i, Θ i → X i} (hs : IsExPostNash u g s) :
    IsDominantStrategyProfile u (fun y : ∀ i, Set.range (s i) => g fun i => (y i).1)
      (fun i θi => ⟨s i θi, θi, rfl⟩) := by
  intro i θi y b
  choose t ht using fun j => (y j).2
  have hval : ∀ c : Set.range (s i),
      (fun k => (Function.update y i c k).1) = Function.update (fun k => (y k).1) i c.1 :=
    fun c => funext fun k => Function.apply_update (fun k (z : Set.range (s k)) => z.1) y i c k
  have hplay : (fun j => s j (Function.update t i θi j)) =
      Function.update (fun k => (y k).1) i (s i θi) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Function.update_of_ne hj, ht j]
  have key := isExPostNash_iff.mp hs (Function.update t i θi) i b.1
  simp only [Function.update_self, hplay, Function.update_idem] at key
  simpa only [hval] using key

/-- **Revelation principle for ex-post Nash implementation.** Let `u` be private-value utilities on
outcomes `(a', p')` of an alternative `a'` and a payment vector `p'`, and consider the indirect
mechanism with outcome function `a` and payments `pay`, whose outcome at the action profile `x` is
`(a x, pay x)`. Suppose that it implements the social choice function `f` in the ex-post Nash
equilibrium `s`: `a (s t) = f t` for every type profile `t`, where `s t` is the action profile
`(s j (t j))_j`. Let `d` be the direct mechanism `d t = (a (s t), pay (s t))`. Then:

* truthful reporting is an ex-post Nash equilibrium of `d`;
* `d` is dominant-strategy incentive compatible;
* `d` implements `f`: `(d t).1 = f t` for every type profile `t`;
* `d` charges the equilibrium payments: `(d t).2 = pay (s t)` for every type profile `t`;
* the direct mechanism on reported utility functions, in which each agent `i` reports a utility
  function `u i θᵢ` of one of its types and which plays `d` at a type profile with the reported
  utility functions (one type chosen for each utility function), is dominant-strategy incentive
  compatible;
* for finitely many agents with finitely many types each, `s` is a Bayesian Nash equilibrium of
  the indirect mechanism for every prior on type profiles.

Source's version: Corollary 9.26 is stated for quasilinear mechanisms (Definition 9.24), in which
agent `i` of type `tᵢ` has utility `vᵢ(tᵢ, a(x)) - pᵢ(x)` at the action profile `x`, and its
incentive compatibility is that of direct mechanisms on valuations (Definitions 9.14 and 9.15);
for quasilinear utilities the reported utility functions correspond one to one to the valuations
`vᵢ(tᵢ, ·)`. The Bayesian remark of §9.6.1 is stated for independent priors `Dᵢ` on the type
sets. The general utilities, the incentive compatibility on reported utility functions and the
priors on type profiles, correlated ones included, are derived here.

Source: N. Nisan, "Introduction to mechanism design (for computer scientists)", Chapter 9 of
*Algorithmic Game Theory*, Cambridge University Press, 2007, Corollary 9.26 and its proof, with
Definitions 9.14, 9.15 and 9.24, and §9.6.1 for the Bayesian clause (Corollary 1.26, Definitions
1.14, 1.15 and 1.24 and §1.6.1 in the author's preprint, the version read). -/
theorem revelationPrinciple_exPostNash {A : Type*} {u : ∀ i, Θ i → A × (ι → ℝ) → ℝ}
    {a : (∀ i, X i) → A} {pay : (∀ i, X i) → ι → ℝ} {s : ∀ i, Θ i → X i}
    {f : (∀ i, Θ i) → A} (hs : IsExPostNash u (fun x => (a x, pay x)) s)
    (hf : ∀ t : ∀ i, Θ i, a (fun j => s j (t j)) = f t) :
    IsExPostNash u (fun t => (a (fun j => s j (t j)), pay (fun j => s j (t j)))) (fun _ t => t) ∧
      IsDominantStrategyIncentiveCompatible u
        (fun t => (a (fun j => s j (t j)), pay (fun j => s j (t j)))) ∧
      (∀ t : ∀ i, Θ i, (a (fun j => s j (t j)), pay (fun j => s j (t j))).1 = f t) ∧
      (∀ t : ∀ i, Θ i,
        (a (fun j => s j (t j)), pay (fun j => s j (t j))).2 = pay (fun j => s j (t j))) ∧
      IsDominantStrategyIncentiveCompatible (fun i (w : Set.range (u i)) o => w.1 o)
        (fun w => (a (fun j => s j (Set.rangeSplitting (u j) (w j))),
          pay (fun j => s j (Set.rangeSplitting (u j) (w j))))) ∧
      ∀ [Fintype ι] [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)]
        (p : (∀ j, Θ j) → ℝ) (hp : ∀ θ, 0 ≤ p θ) (h1 : ∑ θ, p θ = 1),
        IsBayesNash p hp h1 (fun i θ => u i (θ i)) (fun x => (a x, pay x)) s := by
  have hdsic : IsDominantStrategyIncentiveCompatible u
      (fun t => (a (fun j => s j (t j)), pay (fun j => s j (t j)))) :=
    revelationPrinciple_dominantStrategy hs.isDominantStrategyProfile_restrict
  refine ⟨isExPostNash_truthful_iff.mpr hdsic, hdsic, hf, fun _ => rfl, ?_,
    fun p hp h1 => hs.isBayesNash hp h1⟩
  intro i w w'
  have hw : ∀ j, u j (Set.rangeSplitting (u j) (w j)) = (w j).1 :=
    fun j => Set.apply_rangeSplitting (u j) (w j)
  have hupd : (fun j => s j (Set.rangeSplitting (u j) (Function.update w i w' j))) =
      Function.update (fun j => s j (Set.rangeSplitting (u j) (w j))) i
        (s i (Set.rangeSplitting (u i) w')) :=
    funext fun j => Function.apply_update (fun j z => s j (Set.rangeSplitting (u j) z)) w i w' j
  have key := isExPostNash_iff.mp hs (fun j => Set.rangeSplitting (u j) (w j)) i
    (s i (Set.rangeSplitting (u i) w'))
  rw [hw i] at key
  simpa only [hupd] using key

end MathlibExt.GameTheory.MechanismDesign
