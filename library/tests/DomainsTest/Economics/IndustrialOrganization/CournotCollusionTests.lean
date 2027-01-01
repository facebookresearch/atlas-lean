/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.IndustrialOrganization.CournotCollusion
import Mathlib.Tactic

/-! Examples for collusion in the repeated Cournot duopoly with profits $q(1 - q - r)$ on
$[0, 1]$; every discount factor below lies in $[0, 1)$.

* At $\delta = 1/2$, Nash reversion is not subgame perfect, but the one-period symmetric
  punishment with output $5/12$ is.
* At $\delta = 9/17$, Nash reversion is subgame perfect.
* At $\delta = 1/4$, no one-period symmetric punishment is subgame perfect.
* At $\delta = 1/10$, no subgame-perfect profile produces $1/4$ each along its whole path.

The last example assumes a subgame-perfect profile; every other hypothesis is proved. -/

namespace DomainsTest.Economics.CournotCollusion

open Set MathlibExt.GameTheory.DiscountedRepeatedGame MathlibExt.Economics.CournotCollusion

/-- At $\delta = 1/2$, Nash reversion is not subgame perfect. -/
example : ¬ IsSubgamePerfect stage (1 / 2) grim := by
  rw [grim_isSubgamePerfect_iff (by norm_num) (by norm_num)]
  norm_num

/-- At $\delta = 9/17$, Nash reversion is subgame perfect. -/
example : IsSubgamePerfect stage (9 / 17) grim :=
  (grim_isSubgamePerfect_iff (by norm_num) (by norm_num)).2 le_rfl

/-- At $\delta = 1/2$, the one-period symmetric punishment with output $5/12$ is subgame perfect. -/
example : IsSubgamePerfect stage (1 / 2) (stickCarrot ⟨5 / 12, by norm_num, by norm_num⟩) := by
  rw [stickCarrot_isSubgamePerfect_iff (by norm_num) (by norm_num)]
  norm_num

/-- At $\delta = 1/4$, no one-period symmetric punishment is subgame perfect. -/
example : ¬ ∃ x : Icc (0 : ℝ) 1, IsSubgamePerfect stage (1 / 4) (stickCarrot x) := by
  rw [exists_stickCarrot_isSubgamePerfect_iff (by norm_num) (by norm_num)]
  norm_num

/-- At $\delta = 1/10$, no subgame-perfect profile produces $1/4$ each along its whole path. -/
example (σ : Policy Output) (hs : IsSubgamePerfect stage (1 / 10) σ) :
    ¬ ∀ n, σ (historyAt σ [] n) = both monopoly := by
  intro hpath
  have := le_of_isSubgamePerfect (by norm_num) (by norm_num) hs hpath
  norm_num at this

end DomainsTest.Economics.CournotCollusion
