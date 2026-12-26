/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SurfacePresentation
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

open SurfacePresentation
open scoped commutatorElement

noncomputable section

namespace SurfacePresentationTest

private abbrev rel : FreeGroup (Fin 2 × Bool) := ((List.finRange 2).map fun i =>
  ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod
private abbrev O := orientableSurfaceGroup 2
private abbrev a : O := PresentedGroup.of (0, false)
private abbrev b : O := PresentedGroup.of (0, true)
private abbrev τ := Equiv.Perm (Fin 3)
private abbrev u : τ := Equiv.swap 0 1
private abbrev v : τ := Equiv.swap 1 2
private def labels (p : Fin 2 × Bool) : τ :=
  if (p.1 = 0) = (p.2 = false) then u else v

-- Assign (01),(12) to the first pair, and reverse the pair on the second handle.
-- The full surface relation holds; the first handle's commutator does not vanish in π.
private def detect : O →* τ := PresentedGroup.toGroup (f := labels) (by
  rintro _ (rfl : _ = rel)
  simp only [rel, ← List.ofFn_eq_map, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, map_mul, map_commutatorElement, FreeGroup.lift_apply_of]
  decide)

example : ⁅a,b⁆ ≠ 1 ∧ orientableAb 2 (Additive.ofMul (Group.Abelianization.of ⁅a,b⁆)) = 0 := by
  constructor
  · intro h
    have ha : detect a = u := PresentedGroup.toGroup.of ..
    have hb : detect b = v := PresentedGroup.toGroup.of ..
    have e := congrArg detect h
    rw [map_commutatorElement, map_one, ha, hb] at e
    exact (by decide : ⁅u,v⁆ ≠ 1) e
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute.mpr (.all ..)]
    exact (orientableAb 2).map_zero

-- A product of signed powers of two marked generators; the two free coordinates are
-- independent rather than merely giving the rank.
example : let h := orientableAb 2 (Additive.ofMul (Group.Abelianization.of (a ^ (3 : ℤ) *
    b ^ (-5 : ℤ))))
    h (0, false) = 3 ∧ h (0, true) = -5 ∧ h (1, false) = 0 := by
  intro h
  have eq : h = (3 : ℤ) • orientableAb 2 (Additive.ofMul (Group.Abelianization.of a)) +
      (-5 : ℤ) • orientableAb 2 (Additive.ofMul (Group.Abelianization.of b)) := by
    dsimp only [h]
    simp only [map_mul Group.Abelianization.of, map_zpow Group.Abelianization.of, ofMul_mul,
      ofMul_zpow, map_add, map_zsmul]
  rw [eq]; norm_num [a, b, orientableAb_generator, Pi.add_apply, Pi.smul_apply]

private abbrev N := nonorientableSurfaceGroup 3
private abbrev c (i : Fin 3) : N := PresentedGroup.of i
private abbrev cls (i : Fin 3) := Additive.ofMul (Group.Abelianization.of (c i))

-- The distinguished crosscap has negative free coordinates and parity one. It is not
-- itself torsion in genus three; the sum of the three generators is the order-two class.
example : (nonorientableAb 2 (cls 0)).1 1 = -1 ∧ (nonorientableAb 2 (cls 0)).2 = 1 ∧
    ¬ IsOfFinAddOrder (cls 0) ∧ addOrderOf (crosscapClass 2) = 2 := by
  have h := nonorientableAb_generator 2 (0 : Fin 3)
  change nonorientableAb 2 (cls 0) = _ at h
  have last : (nonorientableAb 2 (cls 0)).1 1 = -1 := (congrArg (fun t => t.1 1) h).trans rfl
  refine ⟨last, (congrArg Prod.snd h).trans rfl, ?_, (crosscap_torsion 2).1⟩
  intro ht
  rcases ((crosscap_torsion 2).2 _).mp ht with h₀ | h₂
  · rw [h₀, map_zero] at last; exact (by decide : (0 : ℤ) ≠ -1) last
  · rw [h₂, nonorientableAb_crosscapClass] at last; exact (by decide : (0 : ℤ) ≠ -1) last

-- A character supported on only the middle crosscap is allowed. It detects the actual
-- ordered product of all three before abelianizing.
example : let f := modTwoCharacters 3 (fun i => Multiplicative.ofAdd (if i = 1 then 1 else 0))
    (f (c 0 * c 1 * c 2)).toAdd = (1 : ZMod 2) ∧ (f (c 1 ^ 2)).toAdd = 0 := by
  intro f
  simp only [map_mul, map_pow, toAdd_mul, toAdd_pow, f, c, modTwoCharacters_generator]
  decide

-- Infinitely many generator names are allowed. For a mixed-sign relator supported only at
-- 7 and 13, check both entries and a third, untouched entry before taking the quotient.
example : let w := (FreeGroup.of (7 : ℕ)) ^ (-3 : ℤ) * (FreeGroup.of 13) ^ (2 : ℤ)
    let v := PresentedGroup.wordVector (FreeAbelianGroup.equivFinsupp ℕ) w
    v 7 = -3 ∧ v 13 = 2 ∧ v 1000 = 0 ∧
      PresentedGroup.abelianizationCoordinates {w} (FreeAbelianGroup.equivFinsupp ℕ)
        (Additive.ofMul (Group.Abelianization.of (PresentedGroup.mk {w} w))) = 0 := by
  intro w v
  have h : v = (-3 : ℤ) • Finsupp.single 7 (1 : ℤ) + (2 : ℤ) • Finsupp.single 13 1 := by
    dsimp only [v, w]
    rw [PresentedGroup.wordVector_mul, PresentedGroup.wordVector_zpow,
      PresentedGroup.wordVector_zpow,
      PresentedGroup.wordVector_of, PresentedGroup.wordVector_of]
    change (-3 : ℤ) • FreeAddCommGroup.toFinsupp (FreeAddCommGroup.of (7 : ℕ)) +
      (2 : ℤ) • FreeAddCommGroup.toFinsupp (FreeAddCommGroup.of (13 : ℕ)) = _
    simp only [FreeAddCommGroup.toFinsupp_of]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h]; norm_num [Finsupp.smul_apply, Finsupp.single_apply]
  · rw [h]; norm_num [Finsupp.smul_apply, Finsupp.single_apply]
  · rw [h]; norm_num [Finsupp.smul_apply, Finsupp.single_apply]
  · rw [PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]
    exact (PresentedGroup.abelianizationCoordinates {w} (FreeAbelianGroup.equivFinsupp ℕ)).map_zero

end SurfacePresentationTest
