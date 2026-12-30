/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.MultitypePreyPredatorStability

/-! # Tests for multitype Lotka–Volterra prey–predator systems -/

namespace DomainsTest.Biology.Dynamics.MultitypePreyPredator

open Matrix Domains.Biology.Dynamics.MultitypePreyPredator
open Domains.Biology.Dynamics.LotkaVolterraCommunities

-- One prey type and one predator type: `b = 2`, `d = 0`, `c = 1`, `B = 1`, `r = 1/2`, `D = 1/4`.
private noncomputable def ex : Parameters 1 1 where
  birth := fun _ => 2
  death := fun _ => 0
  C := !![1]
  B := !![1]
  r := 1 / 2
  D := fun _ => 1 / 4
  B_nonneg := fun i l => by fin_cases i; fin_cases l; simp
  r_pos := by norm_num
  D_pos := fun _ => by norm_num

-- Its coexistence equilibrium `(n*, h*) = (1/2, 3/2)`.
private noncomputable def zstar : Fin 1 ⊕ Fin 1 → ℝ := Sum.elim (fun _ => 1 / 2) fun _ => 3 / 2

private theorem ex_interaction_inl (w : Fin 1 ⊕ Fin 1 → ℝ) :
    (ex.interaction *ᵥ w) (Sum.inl 0) = w (Sum.inl 0) + w (Sum.inr 0) := by
  simp [Parameters.interaction_def, mulVec, dotProduct, ex]

private theorem ex_interaction_inr (w : Fin 1 ⊕ Fin 1 → ℝ) :
    (ex.interaction *ᵥ w) (Sum.inr 0) = -(1 / 2 * w (Sum.inl 0)) := by
  simp [Parameters.interaction_def, mulVec, dotProduct, ex]

private theorem ex_growth_inl : ex.growth (Sum.inl 0) = 2 := by
  simp [Parameters.growth_def, ex]

private theorem ex_growth_inr : ex.growth (Sum.inr 0) = -(1 / 4) := by
  simp [Parameters.growth_def, ex]

-- `C + Cᵀ = (2)` is positive definite.
private theorem ex_posDef : (ex.C + ex.Cᵀ).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simp [ex, vecHead, Function.swap]
  · have hx0 : x 0 ≠ 0 := fun h => hx (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
    simp [ex, dotProduct, mulVec]
    nlinarith [mul_self_pos.2 hx0]

-- Every subsystem has at most one equilibrium with all of its types present.
private theorem ex_nondegenerate : ex.HasNondegenerateSubsystems := by
  rw [Parameters.hasNondegenerateSubsystems_def]
  intro z z' hz hz' hsupp
  obtain ⟨hz0, hzA⟩ := isEquilibrium_iff.1 hz
  obtain ⟨hz0', hzA'⟩ := isEquilibrium_iff.1 hz'
  have key : z (Sum.inl 0) = z' (Sum.inl 0) ∧ z (Sum.inr 0) = z' (Sum.inr 0) := by
    by_cases hh : 0 < z (Sum.inr 0)
    · have e1 := hzA _ hh
      have e1' := hzA' _ ((hsupp _).1 hh)
      rw [ex_interaction_inr, ex_growth_inr] at e1 e1'
      have hn : z (Sum.inl 0) = 1 / 2 := by linarith
      have hn' : z' (Sum.inl 0) = 1 / 2 := by linarith
      have e2 := hzA _ (by rw [hn]; norm_num)
      have e2' := hzA' _ (by rw [hn']; norm_num)
      rw [ex_interaction_inl, ex_growth_inl] at e2 e2'
      constructor <;> linarith
    · have hh0 : z (Sum.inr 0) = 0 := le_antisymm (not_lt.1 hh) (hz0 _)
      have hh0' : z' (Sum.inr 0) = 0 :=
        le_antisymm (not_lt.1 fun h => hh ((hsupp _).2 h)) (hz0' _)
      by_cases hn : 0 < z (Sum.inl 0)
      · have e2 := hzA _ hn
        have e2' := hzA' _ ((hsupp _).1 hn)
        rw [ex_interaction_inl, ex_growth_inl] at e2 e2'
        constructor <;> linarith
      · have hn0 : z (Sum.inl 0) = 0 := le_antisymm (not_lt.1 hn) (hz0 _)
        have hn0' : z' (Sum.inl 0) = 0 :=
          le_antisymm (not_lt.1 fun h => hn ((hsupp _).2 h)) (hz0' _)
        exact ⟨hn0.trans hn0'.symm, hh0.trans hh0'.symm⟩
  funext k
  rcases k with i | l
  · rw [Subsingleton.elim i 0]
    exact key.1
  · rw [Subsingleton.elim l 0]
    exact key.2

-- `(1/2, 3/2)` is an equilibrium with both types present, so it is uninvadable.
private theorem ex_uninvadable : ex.IsUninvadableEquilibrium zstar := by
  refine (ex.isUninvadableEquilibrium_def zstar).2
    ⟨isEquilibrium_iff.2 ⟨fun k => ?_, fun k _ => ?_⟩, fun k hk => ?_⟩
  · rcases k with i | l <;> norm_num [zstar]
  · rcases k with i | l
    · rw [Subsingleton.elim i 0, ex_interaction_inl, ex_growth_inl]
      norm_num [zstar]
    · rw [Subsingleton.elim l 0, ex_interaction_inr, ex_growth_inr]
      norm_num [zstar]
  · exfalso
    rcases k with i | l <;> norm_num [zstar] at hk

-- The invasion fitnesses vanish at the coexistence equilibrium.
example : ex.invasionFitness zstar (Sum.inl 0) = 0 ∧ ex.invasionFitness zstar (Sum.inr 0) = 0 := by
  rw [ex.invasionFitness_inl, ex.invasionFitness_inr]
  norm_num [ex, zstar, mulVec, dotProduct]

-- The coexistence equilibrium is globally asymptotically stable for positive initial conditions
-- and the only uninvadable equilibrium.
example : ex.IsGloballyAsymptoticallyStable zstar ∧
    ∀ z, ex.IsUninvadableEquilibrium z → z = zstar :=
  ex.globalStability ex_posDef ex_nondegenerate ex_uninvadable

-- In general, every positive solution converges to the uninvadable equilibrium.
example {d m : ℕ} (p : Parameters d m) (hC : (p.C + p.Cᵀ).PosDef)
    (hnd : p.HasNondegenerateSubsystems) {z₀ : Fin d ⊕ Fin m → ℝ}
    (hz : p.IsUninvadableEquilibrium z₀) {x : ℝ → Fin d ⊕ Fin m → ℝ}
    (hx : IsSolution p.growth p.interaction x) (h0 : ∀ k, 0 < x 0 k) :
    Filter.Tendsto x Filter.atTop (nhds z₀) :=
  ((p.isGloballyAsymptoticallyStable_def z₀).1 (p.globalStability hC hnd hz).1).2 x hx h0

end DomainsTest.Biology.Dynamics.MultitypePreyPredator
