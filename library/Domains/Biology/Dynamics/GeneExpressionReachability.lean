/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReactionReachability
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Reachability of the two-species gene-expression example -/

@[expose] public section

namespace ReactionNetworkAlgebra.GeneExpression

open MathlibExt.Biology.Dynamics.ComplexBalanced Network

/-- The single-gene model on `(R,P)` with four reactions in order: `0 → R`, `R → R + P`,
`R → 0`, and `P → 0`.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §1, pp. 1–2. -/
def network : ReactionNetwork (Fin 2) (Fin 4) where
  src := ![![0, 0], ![1, 0], ![1, 0], ![0, 1]]
  prod := ![![1, 0], ![1, 1], ![0, 0], ![0, 0]]

/-- Producing one `R`, using it in translation, and degrading it has ordered sum `0 → P`.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §1, pp. 1–2. -/
theorem translation_sum : (pair network 0 * pair network 1) * pair network 2 =
    ⟨![0, 0], ![0, 1]⟩ := by apply ReactionPair.ext <;> funext i <;> fin_cases i <;> rfl

private theorem addProtein (a b : ℕ) : Reaches network ![a, b] ![a, b + 1] := by
  have gen (j : Fin 4) : pair network j ∈ closure network :=
    Submonoid.subset_closure ⟨j, rfl⟩
  have hm := (closure network).mul_mem ((closure network).mul_mem (gen 0) (gen 1)) (gen 2)
  rw [translation_sum] at hm
  apply (reaches_iff network).mpr
  refine ⟨_, hm, ![a, b], ?_, ?_⟩ <;> funext i <;> fin_cases i <;> simp [Nat.add_comm]

private theorem zeroPaths (a b : ℕ) :
    Reaches network ![0, 0] ![a, b] ∧ Reaches network ![a, b] ![0, 0] := by
  induction b with
  | zero =>
    induction a with
    | zero => exact ⟨.refl, .refl⟩
    | succ a ih =>
      constructor
      · apply ih.1.tail
        refine ⟨0, ![a, 0], ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
          simp [pair, network, Nat.add_comm]
      · apply Relation.ReflTransGen.head _ ih.2
        refine ⟨2, ![a, 0], ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
          simp [pair, network, Nat.add_comm]
  | succ b ih =>
    refine ⟨ih.1.trans (addProtein a b), Relation.ReflTransGen.head ?_ ih.2⟩
    refine ⟨3, ![a, b], ?_, ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [pair, network, Nat.add_comm]

/-- Any pair of nonnegative counts in the single-gene network leads to any other pair.

Sources: Hoessly, Wiuf and Xia, arXiv:2105.04353, §1, pp. 1–2. -/
theorem reaches_all (x z : Fin 2 → ℕ) : Reaches network x z := by
  have eta (v : Fin 2 → ℕ) : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  rw [← eta x, ← eta z]
  exact (zeroPaths (x 0) (x 1)).2.trans (zeroPaths (z 0) (z 1)).1

end ReactionNetworkAlgebra.GeneExpression
