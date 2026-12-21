/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.PublicKey.GapCDH
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Gap-CDH regression checks -/

namespace Cslib.Crypto.PublicKey.Assumptions

open Cslib.Crypto.Framework

private abbrev G₂ := Multiplicative (ZMod 2)
private abbrev g : G₂ := Multiplicative.ofAdd 1
private abbrev Solver := OracleComp (G₂ × G₂ × G₂) Bool G₂

private theorem generating (X : G₂) : X ∈ Subgroup.zpowers g := by
  refine Subgroup.mem_zpowers_iff.mpr ⟨X.toAdd.val, ?_⟩
  apply Multiplicative.toAdd.injective
  rw [toAdd_zpow, show (g.toAdd : ZMod 2) = 1 from rfl, zsmul_one, Int.cast_natCast,
    ZMod.natCast_zmod_val]

private theorem order_two : Fintype.card G₂ = 2 := by simp [G₂, ZMod.card]

local notation "E" => (gpow g : ZMod 2 → G₂)
local notation "O" => ddhOracle generating order_two

private theorem E_injective : Function.Injective E := by
  intro a b h
  exact (gpowEquiv generating order_two).injective (by simpa only [gpowEquiv_apply] using h)

-- In mod 2 the product is one only when both exponents are one. For each pair, exactly
-- the column for that product is true. The table also covers queries with the identity.
example : [O (E 0, E 0, E 0), O (E 0, E 0, E 1), O (E 0, E 1, E 0), O (E 0, E 1, E 1),
    O (E 1, E 0, E 0), O (E 1, E 0, E 1), O (E 1, E 1, E 0), O (E 1, E 1, E 1)] =
    [true, false, true, false, true, false, false, true] := by
  simp only [ddhOracle_gpow]
  decide

private theorem eq_of_pure_eq {a b : G₂} (h : PMF.pure a = PMF.pure b) : a = b := by
  apply (PMF.mem_support_pure_iff b a).mp
  rw [← h]
  exact (PMF.mem_support_pure_iff a a).mpr rfl

private theorem run_done (a : G₂) : OracleComp.run O (pure a) = a := by
  apply eq_of_pure_eq
  rw [← OracleComp.evalPMF_pure_comp, FreeM.evalPMF_pure]

private theorem run_query (t : G₂ × G₂ × G₂) (k : Bool → Solver) :
    OracleComp.run O (.liftBind t k) = OracleComp.run O (k (O t)) := by
  apply eq_of_pure_eq
  rw [← OracleComp.evalPMF_pure_comp, FreeM.evalPMF_liftBind, PMF.pure_bind,
    OracleComp.evalPMF_pure_comp]

private abbrev identitySolver (_ _ _ : G₂) (_ : Unit) : Solver := pure (E 0)

-- With no queries and one coin value, outputting the identity wins on (0,0), (0,1), (1,0).
private theorem identity_success :
    winProb (gapCdhGame generating order_two identitySolver) = 3 / 4 := by
  have hcount : (Finset.univ.filter fun ω : ZMod 2 × ZMod 2 × Unit =>
      (0 : ZMod 2) = ω.1 * ω.2.1).card = 3 := by decide
  rw [winProb_gapCdhGame]
  simp_rw [identitySolver, run_done, E_injective.eq_iff, hcount]
  norm_num [Fintype.card_prod, ZMod.card]

-- A fair bit chooses between the supplied generator and the identity. Exactly one bit
-- wins for each of the four exponent pairs, so the success rate is 4/8.
example : winProb (gapCdhGame generating order_two
    (fun base _ _ (coin : Bool) => pure (if coin then base else E 0))) = 1 / 2 := by
  have htwo : ∀ a : G₂, a = 1 ∨ a = g := by decide
  have hE1 : E 1 = g := by
    rcases htwo (E 1) with h | h
    · rw [← gpow_zero (q := 2) g] at h
      exact (one_ne_zero (E_injective h)).elim
    · exact h
  have hout (coin : Bool) : (if coin then g else E 0) = E (if coin then 1 else 0) := by
    cases coin <;> simp only [Bool.false_eq_true, ite_false, ite_true, hE1]
  have hcount : (Finset.univ.filter fun ω : ZMod 2 × ZMod 2 × Bool =>
      (if ω.2.2 then (1 : ZMod 2) else 0) = ω.1 * ω.2.1).card = 4 := by decide
  rw [winProb_gapCdhGame]
  simp_rw [run_done, hout, E_injective.eq_iff, hcount]
  norm_num [Fintype.card_prod, ZMod.card]

-- The second query depends on the first answer; the branches deliberately return an incorrect
-- value if the second answer is false. The two groups of exponent pairs use different branches.
private def adaptiveSolver (_ X Y : G₂) (_ : Unit) : Solver :=
  .liftBind (X, Y, E 0) fun ok =>
    if ok then
      .liftBind (E 1, E 1, E 1) fun b => .pure (if b then E 0 else E 1)
    else
      .liftBind (X, Y, E 1) fun b => .pure (if b then E 1 else E 0)

private theorem adaptive_run (x y : ZMod 2) :
    (adaptiveSolver g (E x) (E y) ()).run O = E (x * y) := by
  have hcases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
  rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;>
    simp [adaptiveSolver, run_query, run_done, ddhOracle_gpow, -PFunctor.FreeM.liftBind_eq,
      -gpow_zero]

example : winProb (gapCdhGame generating order_two adaptiveSolver) = 1 := by
  have hrun (ω : ZMod 2 × ZMod 2 × Unit) :
      (adaptiveSolver g (E ω.1) (E ω.2.1) ω.2.2).run O = E (ω.1 * ω.2.1) := by
    rw [Subsingleton.elim ω.2.2 ()]
    exact adaptive_run _ _
  rw [winProb_gapCdhGame]
  simp_rw [hrun]
  simp

-- A family using this same two-element group at every parameter cannot satisfy the assumption
-- for any supplied class that admits the no-query solver above: its success stays at 3/4.
example (PPT : (ℕ → Unit → G₂ → G₂ → G₂ → Unit → Solver) → Prop)
    (hPPT : PPT (fun _ _ => identitySolver)) :
    ¬ GapCDH (fun _ => PMF.pure ()) (fun _ _ => 2) (fun _ _ => g)
      (fun _ _ => Nat.prime_two) (fun _ _ => generating) (fun _ _ => order_two) PPT := by
  intro h
  have hs := h.negligible_success hPPT
  have hconst : NegligibleAdv (fun _ => (3 / 4 : ℝ)) := by
    simpa only [PMF.pure_bind, identity_success] using hs
  exact not_negligibleAdv_const (by norm_num) hconst

end Cslib.Crypto.PublicKey.Assumptions
