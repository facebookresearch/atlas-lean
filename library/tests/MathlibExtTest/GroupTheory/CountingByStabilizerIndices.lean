/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.CountingByStabilizerIndices
import Mathlib.GroupTheory.Perm.Fin

/-!
# Tests for `CountingByStabilizerIndices`
-/

open MathlibExt.GroupTheory.CountingByStabilizerIndicesWanted

-- Exact signature check matching the retired `WantedExt` declaration.
example : ∀ (G X : Type*) [Group G] [MulAction G X] [Fintype X] (m : ℕ) (x : Fin m → X),
    Function.Bijective
      (fun i : Fin m => (Quotient.mk'' (x i) : MulAction.orbitRel.Quotient G X)) →
    Fintype.card X = ∑ i : Fin m, (MulAction.stabilizer G (x i)).index :=
  @card_eq_sum_index_stabilizer

-- Degenerate case: empty set X = Fin 0, m = 0.
example : Fintype.card (Fin 0) =
    ∑ i : Fin 0, (MulAction.stabilizer (Equiv.Perm (Fin 0)) (Fin.elim0 i : Fin 0)).index := by
  refine card_eq_sum_index_stabilizer (Equiv.Perm (Fin 0)) (Fin 0) 0 Fin.elim0 ⟨?_, ?_⟩
  · intro i; exact i.elim0
  · intro ω
    refine Quotient.inductionOn' ω fun y => y.elim0

-- Transitive action: S₃ acting on Fin 3 has 1 orbit of size [S₃ : stab 0] = 3.
example : (MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)).index = 3 := by
  have hx : Function.Bijective
      (fun _ : Fin 1 => (Quotient.mk'' (0 : Fin 3) :
        MulAction.orbitRel.Quotient (Equiv.Perm (Fin 3)) (Fin 3))) := by
    refine ⟨fun i j _ => Subsingleton.elim i j, fun ω => ?_⟩
    refine Quotient.inductionOn' ω fun y => ⟨0, Quotient.sound' ?_⟩
    exact ⟨Equiv.swap 0 y, by simp [Equiv.Perm.smul_def]⟩
  have h := card_eq_sum_index_stabilizer (Equiv.Perm (Fin 3)) (Fin 3) 1 (fun _ => 0) hx
  simpa [Fintype.card_fin] using h.symm

-- Multiple singleton orbits of the same size: trivial action of ℤ (infinite group!) on Fin 3.
@[instance_reducible] private def trivialMulAction (G X : Type*) [Group G] : MulAction G X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

example :
    let _ : MulAction (Multiplicative ℤ) (Fin 3) := trivialMulAction _ _
    Fintype.card (Fin 3) =
      ∑ i : Fin 3, (MulAction.stabilizer (Multiplicative ℤ) i).index := by
  let _ : MulAction (Multiplicative ℤ) (Fin 3) := trivialMulAction _ _
  refine card_eq_sum_index_stabilizer (Multiplicative ℤ) (Fin 3) 3 id ⟨?_, ?_⟩
  · intro i j h
    have hrel : MulAction.orbitRel (Multiplicative ℤ) (Fin 3) i j := Quotient.exact' h
    obtain ⟨_, hg⟩ := hrel
    exact hg.symm
  · intro ω
    refine Quotient.inductionOn' ω fun y => ⟨y, rfl⟩

-- Non-trivial action with unequal orbit sizes:
-- ZMod 2 acts on Fin 3 by swapping 0 and 1 and fixing 2 (orbits of size 2 and 1).
private def swap01Hom : Multiplicative (ZMod 2) →* Equiv.Perm (Fin 3) where
  toFun g := if g = Multiplicative.ofAdd (1 : ZMod 2) then Equiv.swap 0 1 else 1
  map_one' := by
    have hne : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
    simp [hne]
  map_mul' a b := by
    have h : ∀ x y : Multiplicative (ZMod 2),
        (if x * y = Multiplicative.ofAdd (1 : ZMod 2) then Equiv.swap (0 : Fin 3) 1 else 1) =
        (if x = Multiplicative.ofAdd (1 : ZMod 2) then Equiv.swap 0 1 else 1) *
        (if y = Multiplicative.ofAdd (1 : ZMod 2) then Equiv.swap 0 1 else 1) := by decide
    exact h a b

example :
    let _ : MulAction (Multiplicative (ZMod 2)) (Fin 3) := MulAction.compHom (Fin 3) swap01Hom
    (MulAction.stabilizer (Multiplicative (ZMod 2)) (0 : Fin 3)).index +
      (MulAction.stabilizer (Multiplicative (ZMod 2)) (2 : Fin 3)).index = 3 := by
  let _ : MulAction (Multiplicative (ZMod 2)) (Fin 3) := MulAction.compHom (Fin 3) swap01Hom
  let reps : Fin 2 → Fin 3 := ![0, 2]
  have hreps : Function.Bijective
      (fun i : Fin 2 => (Quotient.mk'' (reps i) :
        MulAction.orbitRel.Quotient (Multiplicative (ZMod 2)) (Fin 3))) := by
    refine ⟨?_, ?_⟩
    · intro i j h
      have hrel : MulAction.orbitRel (Multiplicative (ZMod 2)) (Fin 3) (reps i) (reps j) :=
        Quotient.exact' h
      obtain ⟨g, hg⟩ := hrel
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso
        have : ∀ k : Multiplicative (ZMod 2), swap01Hom k (2 : Fin 3) ≠ 0 := by decide
        exact this g hg
      · exfalso
        have : ∀ k : Multiplicative (ZMod 2), swap01Hom k (0 : Fin 3) ≠ 2 := by decide
        exact this g hg
      · rfl
    · intro ω
      refine Quotient.inductionOn' ω fun y => ?_
      fin_cases y
      · exact ⟨0, rfl⟩
      · refine ⟨0, Quotient.sound' ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩⟩
        change swap01Hom (Multiplicative.ofAdd (1 : ZMod 2)) 1 = 0
        simp [swap01Hom]
      · exact ⟨1, rfl⟩
  have h := card_eq_sum_index_stabilizer (Multiplicative (ZMod 2)) (Fin 3) 2 reps hreps
  simpa [Fin.sum_univ_two, reps, Fintype.card_fin] using h.symm
