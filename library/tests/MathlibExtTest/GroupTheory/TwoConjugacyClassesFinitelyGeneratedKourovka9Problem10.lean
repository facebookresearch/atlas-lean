/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Simple

open MathlibExt.GroupTheory.TwoConjugacyClassesFinitelyGeneratedKourovka9Problem10Wanted

-- Any two nonidentity elements of the group are conjugate. So it is simple, and it is infinite,
-- since in a finite group of order `n` the size `n - 1` of this class would divide `n`.
example : ∃ (G : Type) (_ : Group G), Group.FG G ∧ (∀ x y : G, x ≠ 1 → y ≠ 1 → IsConj x y) ∧
    IsSimpleGroup G ∧ Infinite G := by
  obtain ⟨G, inst, hfg, hcard, hiso⟩ := existsFGTwoConjugacyClasses_holds
  obtain ⟨c, hc, huniq⟩ := (Nat.card_eq_two_iff' (1 : ConjClasses G)).mp hcard
  have hne (x : G) (hx : x ≠ 1) : ConjClasses.mk x ≠ 1 := fun h =>
    hx (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
  have hconj (x y : G) (hx : x ≠ 1) (hy : y ≠ 1) : IsConj x y :=
    ConjClasses.mk_eq_mk_iff_isConj.mp ((huniq _ (hne x hx)).trans (huniq _ (hne y hy)).symm)
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  have ha : a ≠ 1 := fun h => hc (by rw [h]; rfl)
  have : Nontrivial G := ⟨a, 1, ha⟩
  refine ⟨G, inst, hfg, hconj, ⟨fun H hH => H.bot_or_exists_ne_one.imp_right ?_⟩, ?_⟩
  · rintro ⟨x, hx, hx1⟩
    refine H.eq_top_iff'.mpr fun y => ?_
    by_cases hy : y = 1
    · exact hy ▸ H.one_mem
    · obtain ⟨g, rfl⟩ := isConj_iff.mp (hconj x y hx1 hy)
      exact hH.conj_mem x hx g
  · by_contra hinf
    have := Finite.of_not_infinite hinf
    have horb : MulAction.orbit (ConjAct G) a = {1}ᶜ := by
      ext y
      rw [ConjAct.mem_orbit_conjAct, Set.mem_compl_singleton_iff]
      exact ⟨fun h hy => ha (isConj_one_right.mp (hy ▸ h)), fun hy => hconj _ _ hy ha⟩
    have hdvd := (MulAction.stabilizer (ConjAct G) a).index_dvd_card
    rw [MulAction.index_stabilizer, horb, Set.ncard_compl, Set.ncard_singleton] at hdvd
    change Nat.card G - 1 ∣ Nat.card G at hdvd
    have hG : Nat.card G = 2 := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Finite.one_lt_card (α := G))
      rw [hn, show 1 + n + 1 - 1 = n + 1 by omega, show 1 + n + 1 = (n + 1) + 1 by omega,
        Nat.dvd_add_right dvd_rfl] at hdvd
      have := Nat.le_of_dvd one_pos hdvd
      omega
    exact hiso.false (mulEquivOfPrimeCardEq (p := 2) hG
      ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2)))

-- The group `ℤ/2ℤ`, which the statement excludes, has two conjugacy classes itself.
example : Group.FG (Multiplicative (ZMod 2)) ∧
    Nat.card (ConjClasses (Multiplicative (ZMod 2))) = 2 :=
  ⟨inferInstance, (Nat.card_congr ConjClasses.mkEquiv.symm).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 2))⟩
