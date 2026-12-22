/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.FixedSupportNoise

/-! # Fixed, not averaged, error locations in a two-word code -/

open MathlibExt.Combinatorics.Coding.FixedSupportNoise Finset

namespace FixedSupportNoiseTest

private def c : Fin 5 → Fin 5 := fun _ ↦ 0
private def w : Fin 5 → Fin 5 := fun _ ↦ 1
private def C : Finset (Fin 5 → Fin 5) := {c,w}
private def S : Finset (Fin 5) := {0,1,2}

private lemma sep : (C : Set (Fin 5 → Fin 5)).Pairwise (fun x y ↦ 5 ≤ hammingDist x y) := by
  intro x hx y hy hne
  simp only [C, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | exact (hne rfl).elim | decide

-- Three of five positions are corrupted, strictly past half the distance. Of 4³ outcomes,
-- exactly ten have at least two ones in S and therefore a competitor within radius three.
example : (words c S).card = 64 ∧ (bad C c S).card = 10 := by decide +kernel

-- Two substitutions cannot put both codewords within distance two.
example : bad C c {0,1} = ∅ :=
  (fixed_support_bound C c {0,1} (by simp [C])
    (by decide : ({0,1} : Finset (Fin 5)).card < 5) sep).2.2
    (by decide)

end FixedSupportNoiseTest
