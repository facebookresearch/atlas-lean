/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Nontrivial regret forces the commitment utility to have norm below one

The wanted statement that, for a regret representation $(\mu, K)$ of a preference over menus of
lotteries, with $K \ge 0$ and $\mu$ a probability measure concentrated on the normalized
utilities, nontrivial regret (some menu strictly preferred to a larger menu containing it) forces
the commitment utility $\int u\, \mu(du)$ to have Euclidean norm below one.

## Conventions

* A menu is a nonempty closed subset of `{p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1}`.
* The maxima are `sSup`, and `‖v‖` is `Real.sqrt (∑ z, v z ^ 2)`.
* A measure on 𝒰 is a probability measure on `Z → ℝ` giving 𝒰 full measure.
* `A ≿ B` is `pref A B`, and `A ≻ B` is `pref A B ∧ ¬ pref B A`.
-/

public section

open MeasureTheory

namespace WantedExt.Economics.AnticipatedRegret

/-- **Nontrivial regret forces the commitment utility to have norm below one.** Let $Z$ be a
finite set of prizes, let $\Delta(Z)$ be the set of lotteries on $Z$, and call the nonempty
closed subsets of $\Delta(Z)$ menus. For $u \in \mathbb{R}^Z$ and a lottery $p$ write
$u(p) = \sum_z u_z p_z$. Let

$$\mathcal U = \{u \in \mathbb{R}^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

let $\mu$ be a Borel probability measure on $\mathbb{R}^Z$ concentrated on $\mathcal U$, and let
$K \ge 0$. Suppose that $(\mu, K)$ is a regret representation of a preference $\succsim$ on
menus: for all menus $A$ and $B$, $A \succsim B$ if and only if $V(A) \ge V(B)$, where

$$V(A) = \max_{p \in A} \int \Bigl[u(p) - K\Bigl(\max_{q \in A} u(q) - u(p)\Bigr)\Bigr]\, \mu(du).$$

Let $v = \int u\, \mu(du) \in \mathbb{R}^Z$, and let $\|v\|$ be its Euclidean norm. If the
preference has nontrivial regret, that is, some menus $A \subseteq B$ have $A \succ B$ (so
$A \succsim B$ and not $B \succsim A$), then $\|v\| < 1$.

Source: as stated on the repository page [Nontrivial regret forces the commitment utility to have norm below one](https://github.com/facebookresearch/atlas-lean/blob/cb6dcfb5a83486056eb4b80eb26f2004689925c5/graph/roadmap/Economics/choice-and-utility/menu-preferences-and-temptation/anticipated-regret/nontrivial-regret-forces-commitment-utility-norm-below-one.md),
which credits [T. Sarver, *Anticipating regret: why fewer options may be better* (Appendix C.3,
Lemma 17 and its proof, p. 297)][sarver2008anticipating] (not read; unverified). -/
public theorem_wanted commitmentUtility_norm_lt_one_of_nontrivialRegret
    {Z : Type*} [Fintype Z]
    (μ : Measure (Z → ℝ)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ u ∂μ, ∑ z, u z = 0 ∧ ∑ z, u z ^ 2 = 1)
    (K : ℝ) (hK : 0 ≤ K)
    (V : Set (Z → ℝ) → ℝ)
    (hV : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A →
      A ⊆ {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1} →
      V A = sSup ((fun p => ∫ u, (∑ z, u z * p z -
        K * (sSup ((fun q => ∑ z, u z * q z) '' A) - ∑ z, u z * p z)) ∂μ) '' A))
    (pref : Set (Z → ℝ) → Set (Z → ℝ) → Prop)
    (hpref : ∀ A B : Set (Z → ℝ),
      A.Nonempty → IsClosed A → A ⊆ {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1} →
      B.Nonempty → IsClosed B → B ⊆ {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1} →
      (pref A B ↔ V B ≤ V A))
    (hregret : ∃ A B : Set (Z → ℝ),
      A.Nonempty ∧ IsClosed A ∧ A ⊆ {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1} ∧
      B.Nonempty ∧ IsClosed B ∧ B ⊆ {p | (∀ z, 0 ≤ p z) ∧ ∑ z, p z = 1} ∧
      A ⊆ B ∧ pref A B ∧ ¬ pref B A) :
    Real.sqrt (∑ z, (∫ u, u z ∂μ) ^ 2) < 1

end WantedExt.Economics.AnticipatedRegret
