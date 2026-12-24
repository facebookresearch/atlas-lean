/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CoreLPOptimum

/-!
# Balanced weights and approximate cores

The minimum balanced cost characterizes all feasible budget factors of a finite cost game.
-/

public section

namespace MathlibExt.GameTheory.ApproximateCore

open ShapleyValue

/-- **Bondareva–Shapley characterization of the γ-core.** Let $c$ be a real cost game on a
finite agent set $A$, with $c(∅) = 0$. For each real $γ$, real shares can collect at least
$γ c(A)$ without charging any coalition more than its cost if and only if every balanced family
has weighted cost at least $γ c(A)$. The weights are nonnegative, vanish at the empty coalition
and cover each agent with total weight one. When $A$ is empty, every factor is feasible.
If $c(A) > 0$, the greatest feasible factor is the minimum balanced cost divided by $c(A)$.

Source for the conventions: K. Jain and M. Mahdian, *Cost Sharing*, in *Algorithmic Game Theory*
(2007), Definitions 15.5 and 15.7 and program (15.2) (not read; unverified). -/
theorem gammaCore_iff_and_greatest_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : CoopGame ι) :
    (∀ γ : ℝ, (∃ x, IsGammaCore c γ x) ↔
      ∀ w : Finset ι → ℝ, IsBalancedWeights w → γ * c.charFun Set.univ ≤ ∑ S, w S * c.charFun ↑S) ∧
    (0 < c.charFun Set.univ → ∃ v : ℝ,
      IsLeast {t | ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧ t = ∑ S, w S * c.charFun ↑S} v ∧
      IsGreatest {γ | ∃ x, IsGammaCore c γ x} (v / c.charFun Set.univ)) := by
  obtain ⟨v, hmax, hmin⟩ := costCoreLP_optimum_attained c
  obtain ⟨x, hx, htotal⟩ := hmax.1
  have feasible (γ : ℝ) : (∃ y, IsGammaCore c γ y) ↔ γ * c.charFun Set.univ ≤ v := by
    refine ⟨?_, fun h => ⟨x, h.trans_eq htotal, hx⟩⟩
    rintro ⟨y, hy⟩
    exact hy.budgetBalance.trans (hmax.2 ⟨y, hy.noOvercharge, rfl⟩)
  constructor
  · intro γ
    rw [feasible]
    refine ⟨fun h w hw => h.trans (hmin.2 ⟨w, hw, rfl⟩), ?_⟩
    obtain ⟨w, hw, hv⟩ := hmin.1
    exact fun h => (h w hw).trans_eq hv.symm
  · intro hc
    refine ⟨v, hmin, (feasible _).2 (div_mul_cancel₀ v hc.ne').le, ?_⟩
    exact fun γ hγ => (le_div_iff₀ hc).2 ((feasible γ).1 hγ)

end MathlibExt.GameTheory.ApproximateCore
