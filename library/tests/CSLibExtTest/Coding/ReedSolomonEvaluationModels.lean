/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedSolomonEvaluationModels

namespace Cslib.CodingTheory.ReedSolomon

open scoped ENNReal

variable (F : Type) [Field F] [Fintype F] (n k : ℕ)

example (hk : k ≤ n) : Submodule.span (EvaluationField F n)
    (Set.range fun j : Fin k => fun i => symbolicPoint F n i ^ j.val) = genericCode F n k := by
  let m := evaluationModels F n k hk
  have rows : (fun j => m.generator j) = fun j i => symbolicPoint F n i ^ j.val :=
    funext fun j => funext (m.rows j)
  rw [← rows, m.span]

example : genericCode F n 0 = ⊥ := by
  rw [← (evaluationModels F n 0 (Nat.zero_le n)).span, Set.range_eq_empty, Submodule.span_empty]

variable (hk : k ≤ n)

example (P : LinearCode (EvaluationField F n) (Fin n) → Prop) :
    (evaluationModels F n k hk).property P ↔ P (genericCode F n k) :=
  (evaluationModels F n k hk).test P

example : (evaluationModels F n k hk).property
    (fun C => Module.finrank (EvaluationField F n) C = k) :=
  ((evaluationModels F n k hk).test _).mpr (evaluationModels F n k hk).dimension

variable [h : Nonempty (Fin n ↪ F)]

example (e : Fin n ↪ F) :
    ((evaluationModels F n k hk).sample h).map Prod.fst e =
      (Fintype.card (Fin n ↪ F) : ℝ≥0∞)⁻¹ := by
  rw [(evaluationModels F n k hk).sample_marginals.1, PMF.uniformFintype_apply]

example : ((evaluationModels F n k hk).sample h).map Prod.snd = randomPuncturing F n k :=
  (evaluationModels F n k hk).sample_marginals.2

end Cslib.CodingTheory.ReedSolomon
