/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Rat

/-!
# Fixed points of period mutations for two periodical species

Two species emerge with periods `c₁, c₂ ≥ 2`, and a function `F` gives their global fitness,
`(F c₁ c₂).1` for the first species and `(F c₁ c₂).2` for the second. In the evolution game of
Goles, Slapničar and Lardies, each species in turn proposes a new period, at least `2`, that
differs from its own by at most `p`, and keeps it when this raises its own global fitness. A pair
of periods is a `p`-fixed point (`IsPFixedPoint`) when no such proposal raises the fitness of the
species that makes it, and a global fixed point (`IsGlobalFixedPoint`) when this holds for every
`p`; `isGlobalFixedPoint_iff` says that then no change of period at all raises the fitness of the
species that makes it.

## References

* [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical species*
  (Section 2.3)][goles2020universal]
-/

@[expose] public section

namespace Domains.Biology.Ecology.PeriodFixedPoints

/-- **$p$-fixed point of period mutations.** Let $F$ map each pair of emergence periods
$(c_1, c_2)$ of two species to the pair $(F_1(c_1, c_2), F_2(c_1, c_2))$ of rational numbers, their
global fitness, and let $p \in \mathbb N$. A pair $(c_1, c_2)$ of periods
$c_1, c_2 \ge 2$ is a $p$-fixed point when no change of one period by at most $p$ to a new period
of at least $2$ raises the fitness of the species that changes it: $F_1(c, c_2) \le F_1(c_1, c_2)$
for every $c \ge 2$ with $|c - c_1| \le p$, and $F_2(c_1, c) \le F_2(c_1, c_2)$ for every $c \ge 2$
with $|c - c_2| \le p$.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Section 2.3)][goles2020universal], whose evolution algorithm proposes new periods of at
least $2$. -/
def IsPFixedPoint (F : ℕ → ℕ → ℚ × ℚ) (p c₁ c₂ : ℕ) : Prop :=
  2 ≤ c₁ ∧ 2 ≤ c₂ ∧
    (∀ c, 2 ≤ c → c ≤ c₁ + p → c₁ ≤ c + p → (F c c₂).1 ≤ (F c₁ c₂).1) ∧
    ∀ c, 2 ≤ c → c ≤ c₂ + p → c₂ ≤ c + p → (F c₁ c).2 ≤ (F c₁ c₂).2

/-- **Global fixed point of period mutations.** Let $F$ map each pair of emergence periods
$(c_1, c_2)$ of two species to the pair $(F_1(c_1, c_2), F_2(c_1, c_2))$ of their global fitness,
as in `IsPFixedPoint`. A pair $(c_1, c_2)$ of periods is a global fixed point when it is a $p$-fixed
point for every $p \in \mathbb N$: $c_1, c_2 \ge 2$, and no change of one period by any amount, to
a new period of at least $2$, raises the fitness of the species that changes it.

Source: [E. Goles, I. Slapničar and M. A. Lardies, *Universal evolutionary model for periodical
species* (Section 2.3)][goles2020universal]. -/
def IsGlobalFixedPoint (F : ℕ → ℕ → ℚ × ℚ) (c₁ c₂ : ℕ) : Prop := ∀ p, IsPFixedPoint F p c₁ c₂

/-- **Global fixed points resist every change of period.** Let $F$ map each pair of emergence
periods $(c_1, c_2)$ of two species to the pair $(F_1(c_1, c_2), F_2(c_1, c_2))$ of their global
fitness. A pair $(c_1, c_2)$ is a global fixed point exactly when
$c_1, c_2 \ge 2$, $F_1(c, c_2) \le F_1(c_1, c_2)$ for every $c \ge 2$, and
$F_2(c_1, c) \le F_2(c_1, c_2)$ for every $c \ge 2$.

Source: derived here. -/
theorem isGlobalFixedPoint_iff {F : ℕ → ℕ → ℚ × ℚ} {c₁ c₂ : ℕ} :
    IsGlobalFixedPoint F c₁ c₂ ↔ 2 ≤ c₁ ∧ 2 ≤ c₂ ∧ (∀ c, 2 ≤ c → (F c c₂).1 ≤ (F c₁ c₂).1) ∧
      ∀ c, 2 ≤ c → (F c₁ c).2 ≤ (F c₁ c₂).2 := by
  constructor
  · intro h
    obtain ⟨h₁, h₂, -, -⟩ := h 0
    refine ⟨h₁, h₂, fun c hc => ?_, fun c hc => ?_⟩
    · exact (h (c + c₁)).2.2.1 c hc (by omega) (by omega)
    · exact (h (c + c₂)).2.2.2 c hc (by omega) (by omega)
  · rintro ⟨h₁, h₂, h₃, h₄⟩ p
    exact ⟨h₁, h₂, fun c hc _ _ => h₃ c hc, fun c hc _ _ => h₄ c hc⟩

end Domains.Biology.Ecology.PeriodFixedPoints
