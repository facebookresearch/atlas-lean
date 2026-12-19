/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.StrategyImprovement

namespace Cslib.Games.ParityGame.StrategyImprovement

open MetaMathlibExt.BitstringEncoding

private def emptyScore : Value 3 := ↑(toColex fun i : Fin 3 => (⟨0⟩ : Count i.val))

-- Priority one outweighs the two occurrences of zero, but two outweighs one.
example : extend 1 (extend 0 (extend 0 emptyScore)) < emptyScore := by
  apply WithTop.coe_lt_coe.mpr
  refine ⟨1, ?_, by decide⟩
  intro j hj
  have : j = 2 := by omega
  subst j
  rfl

example : emptyScore < extend 2 (extend 1 emptyScore) := by
  apply WithTop.coe_lt_coe.mpr
  exact ⟨2, fun j hj => by omega, by decide⟩

example : extend 1 (⊤ : Value 3) = ⊤ := rfl

private def loop (p : Player) (q : ℕ) : ParityGame (Fin 1) where
  owner _ := p
  Move := Eq
  priority _ := q
  serial v := ⟨v, rfl⟩

-- Stopping immediately contributes no priority and allows no infinite continuation.
example : evaluations (loop .even 2) Set.univ (fun _ => none) 3 0 = {emptyScore} := by
  ext x
  constructor
  · rintro (⟨w, u, hw, -, -, -, rfl⟩ | ⟨-, π, -, hπ⟩)
    · cases hw with
      | refl => rfl
      | stepL h _ => cases h.2.2.2.2 rfl
    · cases (hπ 0).2.2.2.2 rfl
  · rintro rfl
    exact Or.inl ⟨[], 0, .refl, Set.mem_univ _, rfl, rfl, rfl⟩

-- A single switch at this even vertex turns the initial stop into an infinite play.
example : Switch (loop .even 2) Set.univ (fun _ => none) (fun _ => emptyScore) some := by
  refine ⟨{(0, 0)}, ⟨(0, 0), rfl⟩, ?_, ?_⟩
  · rintro e (rfl : e = (0, 0))
    refine ⟨⟨Set.mem_univ _, rfl, rfl, Set.mem_univ _, ?_⟩, rfl⟩
    apply WithTop.coe_lt_coe.mpr
    exact ⟨2, fun j hj => by omega, by decide⟩
  · intro u hu
    exact False.elim (hu 0 (by simp [Subsingleton.elim u 0]))

example : (⊤ : Value 3) ∈ evaluations (loop .even 2) Set.univ some 3 0 :=
  Or.inr ⟨rfl, ⟨fun _ => 0⟩, rfl, fun _ =>
    ⟨rfl, Set.mem_univ _, Set.mem_univ _, rfl, fun _ => rfl⟩⟩

-- On an Adam-only odd loop, the all-stop strategy cannot block the cycle.
example : 0 ∉ live (loop .odd 1) := by
  intro h
  apply h
  apply subset_attractor
  refine ⟨[0], .stepL ?_ .refl, by simp, 0, by simp, odd_one, fun _ _ => le_rfl⟩
  exact ⟨rfl, Set.mem_univ _, Set.mem_univ _, rfl, by simp [loop]⟩

example : gameWord (n := 1) ⟨fun _ => false, fun _ _ => true, fun _ => 2⟩ =
    bitEncode [(false, 2, [true])] := rfl

-- At top there is no improving edge. A chosen successor zero is distinct from stop.
example : roundWord (loop .even 2) Set.univ some (fun _ => (⊤ : Value 3)) =
    bitEncode [(true, 1, (true, ([] : List ℕ)), [false])] := by
  simp [roundWord, List.ofFn_succ, Improving]

end Cslib.Games.ParityGame.StrategyImprovement
