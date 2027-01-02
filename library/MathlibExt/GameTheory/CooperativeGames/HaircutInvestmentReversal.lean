/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # Investment reversals under a debt workout -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.HaircutInvestmentReversal

/-- **Shareholder and creditor returns on three investment choices.** Scale $u>0$.
Doing nothing yields $4u$. Investment one costs equity $3u$ and returns $8u$ for
certain. Investment two costs equity $3u$ and returns $18u$ with probability one
third and zero otherwise. Debt of face $d≥0$ takes priority; shareholders own residual
assets, but separately pay the full investment cost. The pair lists expected equity
then expected debt.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes claims
against available assets. The project menu and priority repayments are defined here. -/
def returns (u d : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(max 0 (4 * u - d), min d (4 * u)), (max 0 (8 * u - d) - 3 * u, min d (8 * u)),
    (max 0 (18 * u - d) / 3 - 3 * u, min d (18 * u) / 3)]

/-- **A modest haircut can destroy surplus even though a deeper one restores it.**
The safe investment uniquely maximizes expected total net resources ($5u$, versus
$4u$ idle and $3u$ for the risky investment). Shareholders maximizing expected net
equity choose safety up to debt $3u$, risk between $3u$ and $9u$, and inactivity
from $9u$ on; adjacent choices tie at the two boundaries. From a face above $9u$
a cut into the middle interval lowers expected total surplus;
a cut below $3u$ raises it. No bare haircut inducing a strict project choice makes the
old creditor strictly better off. For reduced face $d<3u$, a fixed cash payment $t$
from shareholders to the creditor makes both strictly better off than at the old idle
outcome precisely for $4u-d<t<5u-d$; the payment is independent of the project chosen.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns a limited
estate. The two workout reversals and transfer window are proved here. -/
theorem workout (u : ℝ) (pos : 0 < u) :
    let best := fun d (i : Fin 3) => ∀ j, (returns u d j).1 ≤ (returns u d i).1
    (∀ d≥0,∀ i, best d i ↔ (i=1 ∧ d≤3 * u) ∨ (i=2 ∧ 3 * u≤d ∧ d≤9 * u) ∨ (i=0 ∧ 9 * u≤d)) ∧
      (∀ d≥0,∀ i, (returns u d i).1 + (returns u d i).2=(![4 * u, 5 * u, 3 * u] : Fin 3 → ℝ) i) ∧
      (∀ d≥0,∀ i, best d i → (returns u d i).2 ≤ 4 * u) ∧
      ∀ D d t : ℝ, 9 * u<D → 0≤d → d<3 * u →
        ((returns u D 0).1 < (returns u d 1).1 - t ∧ (returns u D 0).2 < (returns u d 1).2 + t ↔
          t ∈ Set.Ioo (4 * u - d) (5 * u - d)) := by
  intro best
  have rule d (i : Fin 3) : best d i ↔ (i=1 ∧ d≤3 * u) ∨ (i=2 ∧ 3 * u≤d ∧ d≤9 * u) ∨
      (i=0 ∧ 9 * u≤d) := by
    have comp : best d i ↔ (returns u d 0).1 ≤ (returns u d i).1 ∧
        (returns u d 1).1 ≤ (returns u d i).1 ∧ (returns u d 2).1 ≤ (returns u d i).1 := by
      constructor
      · intro h; exact ⟨h 0, h 1, h 2⟩
      · rintro ⟨a, b, c⟩ j; fin_cases j <;> assumption
    rw [comp]; fin_cases i <;> norm_num [returns] <;> grind
  refine ⟨fun d _ i => rule d i, ?_, ?_, ?_⟩
  · intro d _ i; fin_cases i <;> dsimp [returns] <;> grind
  · intro d _ i ok; rcases (rule _ _).1 ok with ⟨rfl, le⟩|⟨rfl, lo, hi⟩|⟨rfl, hi⟩ <;>
      dsimp [returns] <;> grind
  · intro D d t big nonneg small; dsimp [returns]; rw [Set.mem_Ioo]; grind

end MathlibExt.GameTheory.HaircutInvestmentReversal
