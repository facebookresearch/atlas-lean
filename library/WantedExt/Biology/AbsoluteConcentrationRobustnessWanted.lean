/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.AbsoluteConcentrationRobustness

/-!
# Global attraction and absolute concentration robustness

## References

* [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
  Robustness* (§§2, 4.1 and 4.4)][joshi2022foundations]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ConcentrationSystem

/-- If the positive equilibrium `a` attracts every positive initial state, each coordinate
has a full basin dynamic ACR value.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.6(2))][joshi2022foundations]. -/
theorem_wanted IsGloballyAttracting.fullBasinACR {ι : Type*} [Fintype ι]
    {D : ConcentrationSystem ι} {a : ι → ℝ} (h : D.IsGloballyAttracting a) (i : ι) :
    ∃ b, D.IsFullBasinACR i b

/-- If each coordinate has a dynamic ACR value, there is a globally attracting positive
steady state and each coordinate has full basin dynamic ACR.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (Theorem 2.6(3) and Corollary 2.7)][joshi2022foundations]. -/
theorem_wanted globallyAttracting_and_fullBasinACR_of_forall_dynamicACR
    {ι : Type*} [Fintype ι] (D : ConcentrationSystem ι) (h : ∀ i, ∃ a, D.IsDynamicACR i a) :
    (∃ x, D.IsGloballyAttracting x) ∧ ∀ i, ∃ a, D.IsFullBasinACR i a

/-- For positive rates `k'` on `2A → 3A` and `k` on `A → 0`, the scalar field
`x (k' x - k)` has just one positive equilibrium, `k / k'`. It gives static ACR but not
dynamic ACR. The equilibrium repels: from each other positive point sufficiently close to it,
the maximal solution reaches or crosses the boundary of that neighborhood in positive time.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (§4.1, Example 1)][joshi2022foundations]. -/
theorem_wanted autocatalysis_static_not_dynamicACR (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    ∃ D : ConcentrationSystem (Fin 1),
      D.field = (fun x i => x i * (k' * x i - k)) ∧
      D.positiveSteadyStates = {fun _ => k / k'} ∧ D.IsStaticACR 0 (k / k') ∧
      (∃ ε > 0, ∀ x : Fin 1 → ℝ, 0 < x 0 → x 0 ≠ k / k' → |x 0 - k / k'| < ε →
        ∃ I γ, D.IsUniqueMaximalSolution x I γ ∧
          ∃ t ∈ I, 0 < t ∧ ε ≤ |γ t 0 - k / k'|) ∧
      ¬ D.HasDynamicACR

/-- For positive inflow and outflow rates `k` and `k'` in `0 ⇌ A`, the scalar field
`k - k' x` has a globally attracting positive equilibrium `k / k'`. This is both the static
and the full basin dynamic ACR value.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (§4.1, Example 2)][joshi2022foundations]. -/
theorem_wanted inflowOutflow_static_and_fullBasinACR (k k' : ℝ) (hk : 0 < k) (hk' : 0 < k') :
    ∃ D : ConcentrationSystem (Fin 1), D.field = (fun x i => k - k' * x i) ∧
      D.IsGloballyAttracting (fun _ => k / k') ∧ D.IsStaticACR 0 (k / k') ∧
      D.IsFullBasinACR 0 (k / k')

/-- With `0 ⇌ A` at positive rates `k, k'` and a separate inflow `0 → B` at positive rate `g`,
the equations are `a' = k - k' a` and `b' = g`. The system has no positive equilibrium and
hence no static ACR, but the first coordinate has full basin dynamic ACR at `k / k'`.

Source: [B. Joshi and G. Craciun, *Foundations of Static and Dynamic Absolute Concentration
Robustness* (§4.4, Example 11)][joshi2022foundations]. -/
theorem_wanted independentInflow_fullBasin_not_staticACR (k k' g : ℝ)
    (hk : 0 < k) (hk' : 0 < k') (hg : 0 < g) :
    ∃ D : ConcentrationSystem (Fin 2),
      D.field = (fun x i => if i = 0 then k - k' * x 0 else g) ∧
      D.positiveSteadyStates = ∅ ∧ ¬ D.HasStaticACR ∧ D.IsFullBasinACR 0 (k / k')

end Domains.Biology.Dynamics.ConcentrationSystem
