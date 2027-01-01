/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052

namespace MathlibExtTest.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052

open MathlibExt.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052Wanted

-- Some hereditary family of at most factorial speed has no induced-universal graphs of order n^c.
example : ∃ F : GraphFamily, IsHereditary F ∧ HasFactorialSpeed F ∧
    ∀ (c : ℕ) (U : ∀ n : ℕ, SimpleGraph (Fin (n ^ c))),
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), F n G ∧
        ∀ σ : Fin n ↪ Fin (n ^ c), G ≠ (U n).comap σ := by
  classical
  by_contra! h
  apply implicitGraphConjecture_refuted
  intro F hh hs
  obtain ⟨c, U, hu⟩ := h F hh hs
  let Code (n : ℕ) := Fin (c * (Nat.log 2 n + 1)) → Bool
  have he (n : ℕ) : Nonempty (Fin (n ^ c) ↪ Code n) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Code, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _
  let e (n) := Classical.choice (he n)
  refine ⟨c, fun n a b ↦ decide (∃ x y, e n x = a ∧ e n y = b ∧ (U n).Adj x y), ?_⟩
  intro n G hg
  obtain ⟨σ, rfl⟩ := hu n G hg
  refine ⟨e n ∘ σ, fun u v _ ↦ ?_⟩
  simp [SimpleGraph.comap_adj]

end MathlibExtTest.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052
