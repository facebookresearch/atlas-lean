/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CommitmentAgainstLearners
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# What a strategic opponent can extract from a learner: tests

The examples check the statements of `MathlibExt.GameTheory.CommitmentAgainstLearners` on
numbers.

* In the example game, over $3$ rounds of the periodic play: external regret $0$ for the learner,
  $8$ for the optimizer, that is $8/3$ per round, and commitment value $0$.
* In the example game, every learner whose swap regret is at most $0$ gives the optimizer at most
  $0$ in total.
* In the game where both players get $1$ when their actions match and $0$ otherwise, committing to
  the first action gives the optimizer at least $T - R$ against every learner with external regret
  at most $R$.

In the last two examples the learner's simplex conditions and regret bounds are assumed; the
remaining hypotheses are proved.
-/

@[expose] public section

open Convexity MathlibExt.GameTheory MathlibExt.GameTheory.Regret
open MathlibExt.GameTheory.CommitmentAgainstLearners

namespace MathlibExtTest.GameTheory.CommitmentAgainstLearners

/-! ### The example game -/

/-- In the example game, over $3$ rounds of the periodic play, the learner has external regret $0$
and the optimizer gets $8$, that is $8/3$ per round, while its commitment value is $0$. -/
example :
    externalRegret (exampleCols 3) (learnerLoss exampleLearner (exampleRows 3)) = 0 ∧
    optimizerTotal exampleOptimizer (exampleRows 3) (exampleCols 3) = 8 ∧
    IsGreatest (commitmentPayoffs exampleOptimizer exampleLearner) 0 := by
  obtain ⟨h1, -, h3, -, h5⟩ := example_exploits 1
  norm_num at h3 h5
  exact ⟨h3, h5, h1⟩

/-- In the example game, against every learner whose swap regret is at most $0$, the optimizer
gets at most $0$ in total. -/
example {T : ℕ} (x : Fin T → StdSimplex ℝ (Fin 2)) (p : Fin T → Fin 3 → ℝ)
    (hp : ∀ t, IsSimplex (p t)) (hswap : swapRegret p (learnerLoss exampleLearner x) ≤ 0) :
    optimizerTotal exampleOptimizer x p ≤ 0 := by
  have h := optimizerTotal_le_of_swapRegret exampleOptimizer exampleLearner x p hp
    (example_exploits 0).1.2 hswap
  simpa using h

/-! ### A game of matching actions -/

/-- Both players get $1$ when their actions match and $0$ otherwise. -/
private def matching : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

/-- In the game where both players get $1$ when their actions match and $0$ otherwise, committing to
the first action in every round gives the optimizer at least $T - R$ against every learner with
external regret at most $R$: the learner's best response has margin $1$ and the optimizer's payoff
there is $1$. -/
example {T : ℕ} (p : Fin T → Fin 2 → ℝ) (hp : ∀ t, IsSimplex (p t)) {R : ℝ}
    (hR : externalRegret p (learnerLoss matching fun _ => StdSimplex.single 0) ≤ R) :
    T - R ≤ optimizerTotal matching (fun _ => StdSimplex.single 0) p := by
  have hcol : ∀ j, BestReplyAlternative.mixedPayoff matching (StdSimplex.single 0) j =
      matching 0 j := fun j => BestReplyAlternative.mixedPayoff_single matching 0 j
  have h := optimizerTotal_ge_of_margin matching matching (StdSimplex.single 0) p hp (b := 0)
    (δ := 1) (D := 1) one_pos (fun j hj => by
      fin_cases j
      · exact absurd rfl hj
      · simp [hcol, matching])
    (fun j => by fin_cases j <;> simp [hcol, matching]) hR
  simpa [hcol, matching] using h

end MathlibExtTest.GameTheory.CommitmentAgainstLearners
