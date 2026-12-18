/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GravityCommutingFlow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the gravity model of commuting flows

On three units with populations `2`, `3`, `4` and symmetric positive distances, with
`θ = 2` and `ρ = 1`: the log-linear form, the `θ`- and `τf`-free destination-choice
ratio and the factored total outflow on the pair `(0, 1)` and from `0` with `τf = 1`
and `τf ≠ τt = 2`; the failure of symmetry with distinct exponents; and symmetry,
including the concrete pair `(0, 1)`, with `τf = τt = 1`.

Sources: M. Ajelli, B. Gonçalves, D. Balcan, V. Colizza, H. Hu, J. J. Ramasco, S. Merler and
A. Vespignani, "Comparing large-scale computational approaches to epidemic modeling:
agent-based versus structured metapopulation models", BMC Infect. Dis. 10 (2010) 190,
doi:10.1186/1471-2334-10-190, Eq. (1); D. Balcan, V. Colizza, B. Gonçalves, H. Hu,
J. J. Ramasco and A. Vespignani, "Multiscale mobility networks and the spatial spreading of
infectious diseases", Proc. Natl. Acad. Sci. USA 106 (2009) 21484–21489,
doi:10.1073/pnas.0906910106.
-/

namespace DomainsTest.Biology.GravityCommutingFlow

open WantedExt.Biology.GravityCommutingFlowWanted

private def N : Fin 3 → ℝ := fun i => (i.val : ℝ) + 2

private def d : Fin 3 → Fin 3 → ℝ := fun i j => (i.val : ℝ) + (j.val : ℝ) + 1

private theorem hN : ∀ i, 0 < N i := by
  intro i
  unfold N
  positivity

private theorem hd : ∀ i j, i ≠ j → 0 < d i j := by
  intro i j _
  unfold d
  positivity

private theorem hdsymm : ∀ i j, d i j = d j i := by
  intro i j
  unfold d
  ring

private theorem hex : ∃ a b, N a ≠ N b := by
  exact ⟨0, 1, by unfold N; norm_num⟩

-- Log-linear form on the pair (0, 1) with θ = 2, τf = 1, τt = 2, ρ = 1.
example : Real.log (gravityFlow N d 2 1 2 1 0 1)
    = Real.log 2 + 1 * Real.log (N 0) + 2 * Real.log (N 1) - 1 * Real.log (d 0 1) := by
  have h := (gravityCommutingFlow N d 2 1 2 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).1 0 1 (by decide)
  exact h

-- Destination-choice probability is θ- and τf-free on (0, 1).
example : destChoiceProb N d 2 1 2 1 0 1
    = ((N 1 ^ (2 : ℝ)) * ((d 0 1) ^ (-(1 : ℝ))))
      / (∑ l ∈ Finset.univ.filter (· ≠ (0 : Fin 3)),
        (N l ^ (2 : ℝ)) * ((d 0 l) ^ (-(1 : ℝ)))) := by
  have h := (gravityCommutingFlow N d 2 1 2 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.1 0 1 (by decide)
  exact h

-- Total outflow from 0 factors as θ N₀^τf times the reduced sum.
example : (∑ l ∈ Finset.univ.filter (· ≠ (0 : Fin 3)), gravityFlow N d 2 1 2 1 0 l)
    = 2 * (N 0 ^ (1 : ℝ))
      * (∑ l ∈ Finset.univ.filter (· ≠ (0 : Fin 3)),
        (N l ^ (2 : ℝ)) * ((d 0 l) ^ (-(1 : ℝ)))) := by
  have h := (gravityCommutingFlow N d 2 1 2 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.1 0
  exact h

-- With distinct exponents τf = 1 ≠ τt = 2, flows cannot be symmetric.
example : ¬ (∀ i j, i ≠ j →
    gravityFlow N d 2 1 2 1 i j = gravityFlow N d 2 1 2 1 j i) := by
  have hiff := (gravityCommutingFlow N d 2 1 2 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 hdsymm hex
  intro hsymm
  have heq : (1 : ℝ) = 2 := hiff.mp hsymm
  norm_num at heq

-- With equal exponents τf = τt = 1, flows are symmetric.
example : ∀ i j, i ≠ j →
    gravityFlow N d 2 1 1 1 i j = gravityFlow N d 2 1 1 1 j i := by
  have hiff := (gravityCommutingFlow N d 2 1 1 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 hdsymm hex
  exact hiff.mpr rfl

-- Concrete symmetric pair (0, 1) with equal exponents.
example : gravityFlow N d 2 1 1 1 0 1 = gravityFlow N d 2 1 1 1 1 0 := by
  have hiff := (gravityCommutingFlow N d 2 1 1 1 hN hd (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2 hdsymm hex
  exact hiff.mpr rfl 0 1 (by decide)

end DomainsTest.Biology.GravityCommutingFlow
