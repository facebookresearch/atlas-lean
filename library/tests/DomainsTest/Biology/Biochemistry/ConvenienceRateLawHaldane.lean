/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.ConvenienceRateLawHaldane
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for the Haldane relation of the convenience rate law

For one substrate and one product with unit stoichiometry (reversible Michaelis–Menten
kinetics), a vanishing rate gives $b/a = (k^{\mathrm{cat}}_+/k^{\mathrm{cat}}_-)\,(k^{\mathrm M}_b
/k^{\mathrm M}_a)$. With a saturating activator at concentration zero the rate vanishes although
this relation fails, so the restriction to the rate law without modifiers is needed.
-/

open WantedExt.Biology.ConvenienceRateLawWanted
open Domains.Biology.Biochemistry.ConvenienceRateLawHaldane

-- Reversible Michaelis–Menten kinetics: at a positive equilibrium, `b / a = (k₊/k₋)(K_b/K_a)`.
example (a Ka b Kb : Fin 1 → ℝ) (E kPlus kMinus : ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hE : 0 < E) (hkPlus : 0 < kPlus) (hkMinus : 0 < kMinus)
    (hKa : ∀ i, 0 < Ka i) (hKb : ∀ j, 0 < Kb j)
    (hv : (convenience_rate_law 1 1 0 0 (fun _ => 1) (fun _ => 1) a Ka b Kb E kPlus kMinus
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 (fun _ => one_pos) (fun _ => one_pos)
      (fun i => (ha i).le) (fun j => (hb j).le) hE.le hkPlus hkMinus hKa hKb
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)).val = 0) :
    b 0 / a 0 = kPlus / kMinus * (Kb 0 / Ka 0) := by
  have h := prod_div_prod_eq_of_rate_eq_zero (fun _ => 1) (fun _ => 1) a Ka b Kb E kPlus kMinus
    (fun _ => one_pos) (fun _ => one_pos) ha hb hE hkPlus hkMinus hKa hKb hv
  simpa only [Fin.prod_univ_one, pow_one] using h

-- With a saturating activator at concentration zero the rate vanishes for `a = b = 1`,
-- unit constants and turnover rates `2` and `1`, although `b / a = 1` is not
-- `(k₊/k₋)(K_b/K_a) = 2`.
example : (convenience_rate_law 1 1 1 0 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) 1 2 1 (fun _ => 0) (fun _ => 1) (fun _ => false) Fin.elim0
      Fin.elim0 (fun _ => one_pos) (fun _ => one_pos) (fun _ => zero_le_one)
      (fun _ => zero_le_one) zero_le_one two_pos one_pos (fun _ => one_pos) (fun _ => one_pos)
      (fun _ => le_rfl) (fun _ => one_pos) (fun i => i.elim0) (fun i => i.elim0)).val = 0 ∧
    (1 : ℝ) / 1 ≠ 2 / 1 * (1 / 1) := by
  refine ⟨?_, by norm_num⟩
  rw [(convenience_rate_law 1 1 1 0 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) 1 2 1 (fun _ => 0) (fun _ => 1) (fun _ => false) Fin.elim0
      Fin.elim0 (fun _ => one_pos) (fun _ => one_pos) (fun _ => zero_le_one)
      (fun _ => zero_le_one) zero_le_one two_pos one_pos (fun _ => one_pos) (fun _ => one_pos)
      (fun _ => le_rfl) (fun _ => one_pos) (fun i => i.elim0) (fun i => i.elim0)).property]
  simp [activationFactor]
