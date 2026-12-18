/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Reiter's condition for amenability of discrete groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ReiterConditionWanted

open scoped ENNReal

/-- For a group `G`, `1 ≤ p < ∞`, `g ∈ G` and `f ∈ ℓ^p(G; ℝ)`, the left translate of `f` by `g` is
the function in `ℓ^p(G; ℝ)` given by `(g · f)(x) = f(g⁻¹ * x)`. -/
def leftTranslate {G : Type*} [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p < ∞) (g : G) (f : lp (fun _ : G ↦ ℝ) p) : lp (fun _ : G ↦ ℝ) p :=
  ⟨fun x ↦ f (g⁻¹ * x), by
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos_iff.mpr
      ⟨lt_of_lt_of_le zero_lt_one Fact.out, hp⟩
    exact memℓp_gen ((Equiv.mulLeft g⁻¹).summable_iff.mpr ((lp.memℓp f).summable hp0))⟩

/-- **Reiter's condition `(P_p)` characterizes amenability.** For any discrete group `G`
and any real exponent `1 ≤ p < ∞`, a left-invariant mean exists if and only if, for every
finite subset `F` and every `ε > 0`, there is a finitely supported, pointwise nonnegative
real `ℓ^p(G)` function `f` of norm one with `‖g · f - f‖ < ε` for every `g ∈ F`.
Here `(g · f)(x) = f(g⁻¹ * x)`. Finite support is included as in the cited theorem.

Sources: Hans Reiter, *On some properties of locally compact groups* (1965), pp. 697–701;
Alan L. T. Paterson, *Amenability* (1988), Chapters 0 and 4; Bachir Bekka, Pierre de la Harpe,
and Alain Valette, *Kazhdan's Property (T)* (2008), Appendix G, Theorem G.3.2. -/
theorem_wanted nonempty_leftInvariantMean_iff_reiterCondition
    (G : Type*) [Group G] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p < ∞) :
    Nonempty (MetaMathlibExt.LeftInvariantMean G) ↔
      ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ f : lp (fun _ : G ↦ ℝ) p,
          (Function.support f).Finite ∧
          (∀ x : G, 0 ≤ f x) ∧
          ‖f‖ = 1 ∧
          ∀ g ∈ F, ‖leftTranslate p hp g f - f‖ < ε

end MathlibExt.GroupTheory.ReiterConditionWanted
