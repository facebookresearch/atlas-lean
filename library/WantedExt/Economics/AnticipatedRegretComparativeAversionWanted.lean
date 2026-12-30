/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.MenuSupportFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# More regret averse if and only if regret is larger at a common scale

The wanted statement that, for two regret preferences over menus of lotteries that satisfy
singleton nontriviality, the first is more regret averse than the second exactly when, for some
$\alpha > 0$, the expected utility vector of the second is $\alpha$ times that of the first and the
regret of the second is at most $\alpha$ times that of the first on every menu.

## Conventions

* A menu is a nonempty closed subset of `lotterySimplex Z`, and a lottery is a point of it.
* $\max_{q \in A} u(q)$ is `supportFunction Z A u`; the other maxima are `sSup`, and the minima
  are `sInf`.
* A measure on 𝒰 is a probability measure on `Z → ℝ` giving `tangentSphere Z` full measure.
* `A ≿ᵢ B` is `prefᵢ A B`, and `A ≻ᵢ B` is `prefᵢ A B ∧ ¬ prefᵢ B A`.
-/

public section

open MeasureTheory MathlibExt.Economics.MenuSupportFunctionsWanted

namespace WantedExt.Economics.AnticipatedRegret

/-- **More regret averse if and only if regret is larger at a common scale.** Let $Z$ be a
finite set of prizes, let $\Delta(Z)$ be the set of lotteries on $Z$, and call the nonempty
closed subsets of $\Delta(Z)$ menus. For $u \in \mathbb{R}^Z$ and a lottery $p$ write
$u(p) = \sum_z u_z p_z$, and let

$$\mathcal U = \{u \in \mathbb{R}^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\}.$$

When $Z$ has fewer than two elements, $\mathcal U$ is empty, so no probability measure is
concentrated on it and the hypotheses below cannot hold.

For $i = 1, 2$ let $\mu_i$ be a Borel probability measure on $\mathbb{R}^Z$ concentrated on
$\mathcal U$, let $K_i \ge 0$, and suppose that $(\mu_i, K_i)$ is a regret representation of a
preference $\succsim_i$ on menus: for all menus $A$ and $B$, $A \succsim_i B$ if and only if
$V_i(A) \ge V_i(B)$, where

$$V_i(A) = \max_{p \in A} \int \Bigl[u(p) - K_i\Bigl(\max_{q \in A} u(q) - u(p)\Bigr)\Bigr]\,
\mu_i(du).$$

Let $v_i$ be the vector $\int u\, \mu_i(du) \in \mathbb{R}^Z$, so that
$v_i(p) = \sum_z (v_i)_z p_z = \int u(p)\, \mu_i(du)$ for every lottery $p$, and for every menu
$A$ let

$$r_i(A) = \min_{p \in A} \int K_i\Bigl(\max_{q \in A} u(q) - u(p)\Bigr)\, \mu_i(du).$$

Write $A \succ_i B$ when $A \succsim_i B$ and not $B \succsim_i A$, and suppose that both
preferences satisfy singleton nontriviality: $\{p\} \succ_i \{q\}$ for some lotteries $p$ and
$q$. The preference $\succsim_1$ is more regret averse than $\succsim_2$ if, for every menu $A$
and every lottery $p$, $\{p\} \succ_2 A$ implies $\{p\} \succ_1 A$. Sarver (2008, Section 3.3,
Theorem 6; not read; unverified) states that $\succsim_1$ is more regret averse than $\succsim_2$
if and only if there is $\alpha > 0$ with $v_2 = \alpha v_1$ and $r_2(A) \le \alpha\, r_1(A)$ for
every menu $A$.

Source: as stated on the repository page [More regret averse if and only if regret is larger at a common scale](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Economics/choice-and-utility/menu-preferences-and-temptation/anticipated-regret/more-regret-averse-iff-scaled-regret-dominates.md),
which credits [T. Sarver, *Anticipating regret: why fewer options may be better* (Section 3.3,
Definition 4 and Theorem 6, and Appendix C.5)][sarver2008anticipating] (not read; unverified). -/
public theorem_wanted moreRegretAverse_iff_scaled_regret_dominates
    {Z : Type*} [Fintype Z]
    (μ₁ μ₂ : Measure (Z → ℝ)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁ : ∀ᵐ u ∂μ₁, u ∈ tangentSphere Z)
    (hμ₂ : ∀ᵐ u ∂μ₂, u ∈ tangentSphere Z)
    (K₁ K₂ : ℝ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (V₁ V₂ r₁ r₂ : Set (Z → ℝ) → ℝ)
    (hV₁ : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      V₁ A = sSup ((fun p => ∫ u, (∑ z, u z * p z -
        K₁ * (supportFunction Z A u - ∑ z, u z * p z)) ∂μ₁) '' A))
    (hV₂ : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      V₂ A = sSup ((fun p => ∫ u, (∑ z, u z * p z -
        K₂ * (supportFunction Z A u - ∑ z, u z * p z)) ∂μ₂) '' A))
    (hr₁ : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      r₁ A = sInf ((fun p => ∫ u, K₁ *
        (supportFunction Z A u - ∑ z, u z * p z) ∂μ₁) '' A))
    (hr₂ : ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      r₂ A = sInf ((fun p => ∫ u, K₂ *
        (supportFunction Z A u - ∑ z, u z * p z) ∂μ₂) '' A))
    (pref₁ pref₂ : Set (Z → ℝ) → Set (Z → ℝ) → Prop)
    (hpref₁ : ∀ A B : Set (Z → ℝ),
      A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      B.Nonempty → IsClosed B → B ⊆ lotterySimplex Z →
      (pref₁ A B ↔ V₁ B ≤ V₁ A))
    (hpref₂ : ∀ A B : Set (Z → ℝ),
      A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      B.Nonempty → IsClosed B → B ⊆ lotterySimplex Z →
      (pref₂ A B ↔ V₂ B ≤ V₂ A))
    (hnontrivial₁ : ∃ p ∈ lotterySimplex Z, ∃ q ∈ lotterySimplex Z,
      pref₁ {p} {q} ∧ ¬ pref₁ {q} {p})
    (hnontrivial₂ : ∃ p ∈ lotterySimplex Z, ∃ q ∈ lotterySimplex Z,
      pref₂ {p} {q} ∧ ¬ pref₂ {q} {p}) :
    (∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
      ∀ p ∈ lotterySimplex Z,
        pref₂ {p} A ∧ ¬ pref₂ A {p} → pref₁ {p} A ∧ ¬ pref₁ A {p}) ↔
      ∃ α : ℝ, 0 < α ∧ (∀ z, ∫ u, u z ∂μ₂ = α * ∫ u, u z ∂μ₁) ∧
        ∀ A : Set (Z → ℝ), A.Nonempty → IsClosed A → A ⊆ lotterySimplex Z →
          r₂ A ≤ α * r₁ A

end WantedExt.Economics.AnticipatedRegret
