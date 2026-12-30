/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.SimplerHilbertTenth
import Mathlib.Computability.Primrec.List

/-!
# SHTP checks

1. The system $z_0 = 1$, $z_1 = 1$, $z_2 = z_0 + z_1$, $z_3 = z_2 \cdot z_1$ is an input with the
   solution $(1, 1, 2, 2)$.
2. The system $z_0 = 1$, $z_1 = 1$, $z_2 = z_0 + z_1$, $z_0 = z_2 \cdot z_1$ is an input with no
   solution, since it forces $z_0 = 2$.
3. The entry $z_0 = z_0 + z_1$ repeats a variable, so a system containing it is not an input.
4. The empty system is an input and has a solution.
5. Systems are coded by natural numbers: their type is `Primcodable`.
-/

open Cslib.Decidability.SimplerHilbertTenth

namespace CSLibExtTest.Computability.Decidability.SimplerHilbertTenth

-- 1. A solvable input.
example : IsInput [.inl 0, .inl 1, .inr (.inl (2, 0, 1)), .inr (.inr (3, 2, 1))] := by
  simp [IsInput]

example : HasSolution [.inl 0, .inl 1, .inr (.inl (2, 0, 1)), .inr (.inr (3, 2, 1))] :=
  ⟨fun i => if i ≤ 1 then 1 else 2, by simp⟩

-- 2. An unsolvable input.
example : IsInput [.inl 0, .inl 1, .inr (.inl (2, 0, 1)), .inr (.inr (0, 2, 1))] := by
  simp [IsInput]

example : ¬ HasSolution [.inl 0, .inl 1, .inr (.inl (2, 0, 1)), .inr (.inr (0, 2, 1))] := by
  rintro ⟨S, hS⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hS
  obtain ⟨h0, h1, h2, h3⟩ := hS
  rw [h2, h1, h0] at h3
  omega

-- 3. A repeated variable.
example : ¬ IsInput [.inr (.inl (0, 0, 1))] := by
  simp [IsInput]

-- 4. The empty system.
example : IsInput [] := by
  simp [IsInput]

example : HasSolution [] :=
  ⟨fun _ => 0, by simp⟩

-- 5. The coding of systems.
example : Primcodable (List Entry) :=
  inferInstance

end CSLibExtTest.Computability.Decidability.SimplerHilbertTenth
