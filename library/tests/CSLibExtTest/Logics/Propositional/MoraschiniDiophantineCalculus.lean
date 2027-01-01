/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.MoraschiniDiophantineCalculus
import Mathlib.Tactic.Ring

/-! # Expanded substitutions and the equation premise -/

open FirstOrder Cslib.Logic.Moraschini

namespace Cslib.Logic.Moraschini.Tests

local infix:50 " ⇔ₘ " => biconditional.apply₂
local notation "Formula" => diophantineLanguage.Term ℕ

private abbrev a : Formula := .var 5
private abbrev b : Formula := .var 6
private abbrev p : Language.ring.Term (Fin 1) := .var 0
private abbrev σ : Fin 1 → Formula := fun _ => a ⇔ₘ b

-- The guard substitutes a compound term. Neither fresh formula is fixed by that substitution.
example : DiophantineHilbertCalculus p {equationGuard p σ, a, a ⇔ₘ b} b :=
  .mp (.hyp (Set.mem_insert _ _)) (.hyp (.inr (.inl rfl))) (.hyp (.inr (.inr rfl)))

example : DiophantineHilbertCalculus p {equationGuard p σ, a, b} (a ⇔ₘ b) :=
  .pair (.hyp (Set.mem_insert _ _)) (.hyp (.inr (.inl rfl))) (.hyp (.inr (.inr rfl)))

example : DiophantineHilbertCalculus p {a ⇔ₘ b} ((a ⇔ₘ b) ⇔ₘ (b ⇔ₘ a)) :=
  .congr biconditional (.hyp rfl) (.symm (.hyp rfl))

-- The unwrapped rule (0 + x, x) accepts an expanded term even for a closed equation.
example : DiophantineHilbertCalculus (0 : Language.ring.Term (Fin 0)) ∅
    (instantiateRing (0 + (.var 0 : Language.ring.Term ℕ)) (fun _ => a ⇔ₘ b) ⇔ₘ (a ⇔ₘ b)) := by
  apply DiophantineHilbertCalculus.ring (fun _ => a ⇔ₘ b) (s := .var 0)
  simp [commutativeRingRulePairs]

-- The original calculus also admits a step using that pair backwards.
example :
    let x : Language.ring.Term ℕ := .var 0
    let t := (0 + x).subst Language.Term.var
    DiophantineHilbertCalculus p ∅
      ((a ⇔ₘ b) ⇔ₘ instantiateRing t (fun _ => a ⇔ₘ b)) := by
  intro x t
  have step : commutativeRingHilbertCalculus {x} t := by
    refine ⟨x, rfl, .single ⟨x, 0 + x, .inr ?_, Language.Term.var, rfl, rfl⟩⟩
    simp [commutativeRingRulePairs, x]
  obtain ⟨r, hr, h⟩ := DiophantineHilbertCalculus.of_ring_derivation p step (fun _ => a ⇔ₘ b)
  rw [Set.mem_singleton_iff.mp hr] at h
  exact h

-- With 0 ≈ 0 the guard is available by reflexivity alone.
example : DiophantineHilbertCalculus (0 : Language.ring.Term (Fin 0)) {b}
    (b ⇔ₘ (b ⇔ₘ b)) :=
  (DiophantineHilbertCalculus.guarded_iff (σ := Fin.elim0) (.refl _) b).mp (.hyp rfl)

-- Interpret the closed equation 1 ≈ 0 in the integers, designating only the value 1.
private instance instIntRing : Ring.CompatibleRing ℤ := Ring.compatibleRingOfRing ℤ

private instance instLink :
    (⟨fun k => PLift (k = 2), fun _ => Empty⟩ : Language).Structure ℤ where
  funMap {n} h v := by
    obtain ⟨rfl⟩ := h
    exact if v 0 = v 1 then 1 else 0
  RelMap r := by cases r

private def value (t : Formula) : ℤ := t.realize (fun _ => (0 : ℤ))

private theorem valid {x y : Formula} : value (x ⇔ₘ y) = 1 ↔ value x = value y := by
  change (if value x = value y then (1 : ℤ) else 0) = 1 ↔ _
  simp

private theorem value_inst {α : Type} (t : Language.ring.Term α) (τ : α → Formula) :
    value (instantiateRing t τ) = t.realize (fun i => value (τ i)) := by
  unfold value instantiateRing
  rw [Language.Term.realize_subst, Language.LHom.realize_onTerm]

private abbrev one : Language.ring.Term (Fin 0) := 1

private theorem invalid {τ} : value (equationGuard one τ) ≠ 1 := by
  simp [equationGuard, valid, value_inst, one]

private theorem sound {t} (h : DiophantineHilbertCalculus one ∅ t) : value t = 1 := by
  induction h with
  | hyp h => exact h.elim
  | refl => exact valid.mpr rfl
  | symm _ ih => exact valid.mpr (valid.mp ih).symm
  | trans _ _ ih ik => exact valid.mpr ((valid.mp ih).trans (valid.mp ik))
  | neg _ ih => exact valid.mpr (congrArg Neg.neg (valid.mp ih))
  | congr f _ _ ih ik =>
    apply valid.mpr
    simp only [value, Language.Functions.apply₂, Language.Term.realize_func]
    congr 1
    apply funext
    rw [Fin.forall_fin_two]
    exact ⟨valid.mp ih, valid.mp ik⟩
  | mp _ _ _ ih _ _ | pair _ _ _ ih _ _ | intro _ _ ih _ | elim _ _ ih _ =>
    exact (invalid ih).elim
  | ring τ mem =>
    rw [valid, value_inst, value_inst]
    have all (v : ℕ → ℤ) : ∀ q ∈ commutativeRingRulePairs, q.1.realize v = q.2.realize v := by
      simp [commutativeRingRulePairs]
      ring_nf
      simp
    exact all _ _ mem

example : ¬DiophantineHilbertCalculus one ∅ (equationGuard one Fin.elim0) :=
  fun h => invalid (sound h)

end Cslib.Logic.Moraschini.Tests
