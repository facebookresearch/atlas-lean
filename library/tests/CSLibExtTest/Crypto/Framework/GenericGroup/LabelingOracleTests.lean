/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.GenericGroup.LabelingOracle
import CSLibExt.Crypto.Framework.GenericGroup.RandomEncoding

/-! # Tests for the generic group oracle with labelings -/

namespace CSLibExtTest.Crypto.Framework.GenericGroup.LabelingOracleTests

open Cslib.Crypto.Framework Cslib.Crypto.Framework.GenericGroup LabelingOracle

-- Coefficients may be negative and need not be units: `3 * 2 - 5 = 1` in `ZMod 6`.
example {S : Type*} (L : ZMod 6 ↪ S) :
    respond L (.combine (L 2) (L 5) 3 (-1)) = some (L 1) := by
  rw [respond_combine, show (3 : ZMod 6) * 2 + -1 * 5 = 1 by decide]

-- Integer coefficients act through their residues, as exponents of group elements do.
example {q : ℕ} {S : Type*} (L : ZMod q ↪ S) (β₁ β₂ : ZMod q) (k₁ k₂ : ℤ) :
    respond L (.combine (L β₁) (L β₂) k₁ k₂) = some (L (k₁ • β₁ + k₂ • β₂)) := by
  simp

-- A labeling of `ZMod 2` by four labels, with image `{1, 3}`.
private def sparse : ZMod 2 ↪ Fin 4 where
  toFun β := if β = 0 then 1 else 3
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | contradiction

private theorem zero_notMem_range : (0 : Fin 4) ∉ Set.range sparse := by
  rintro ⟨β, hβ⟩
  revert β
  decide

-- One bad label in either position is enough to reject, even with coefficient zero.
example : respond sparse (.combine 0 3 0 1) = none :=
  (respond_combine_eq_none_iff ..).2 (.inl zero_notMem_range)
example : respond sparse (.combine 3 0 1 0) = none :=
  (respond_combine_eq_none_iff ..).2 (.inr zero_notMem_range)

-- With exactly `q` labels every label is in the image, so nothing is rejected.
example {q : ℕ} [NeZero q] {S : Type*} [Fintype S] (hS : Fintype.card S = q) (L : ZMod q ↪ S)
    (ℓ₁ ℓ₂ : S) (κ₁ κ₂ : ZMod q) : respond L (.combine ℓ₁ ℓ₂ κ₁ κ₂) ≠ none := by
  have hL : Function.Surjective L :=
    ((Fintype.bijective_iff_injective_and_card L).2 ⟨L.injective, by rw [ZMod.card, hS]⟩).2
  simp [respond_combine_eq_none_iff, hL.range_eq]

-- Three queries: a rejected group operation, a labeling query and an accepted group operation.
private def probe :
    OracleComp (Request 2 (Fin 4)) (Option (Fin 4)) (Option (Fin 4) × Option (Fin 4)) :=
  .query (.combine 0 0 1 1) fun rejected => .query (.label 1) fun one =>
    .query (.combine (one.getD 0) (one.getD 0) 1 1) fun double => .done (rejected, double)

private theorem respond_bad : respond sparse (.combine 0 0 1 1) = none :=
  (respond_combine_eq_none_iff ..).2 (.inl zero_notMem_range)

example : probe.run (respond sparse) = (none, some 1) := by
  change (respond sparse (.combine 0 0 1 1),
    respond sparse (.combine (sparse 1) (sparse 1) 1 1)) = _
  rw [respond_bad, respond_combine]
  rfl

-- The rejected operation is charged, the labeling query is not.
example : groupOpCount sparse probe = 2 := by
  rw [probe, groupOpCount_query_combine, respond_bad, groupOpCount_query_label,
    groupOpCount_query_combine, groupOpCount_done]
example : (probe.queries (respond sparse)).length = 3 := rfl

-- With `S = ZMod q` and a permutation as labeling, multiplication and inversion of the
-- fixed-encoding model are group-operation queries.
example {q : ℕ} [Fact (1 < q)] (enc : Equiv.Perm (ZMod q)) (a b : Label q) :
    respond enc.toEmbedding (.combine a b 1 1) = some (gmul enc a b) := by
  simpa using respond_combine enc.toEmbedding (enc.symm a) (enc.symm b) 1 1
example {q : ℕ} [Fact (1 < q)] (enc : Equiv.Perm (ZMod q)) (a : Label q) :
    respond enc.toEmbedding (.combine a a (-1) 0) = some (ginv enc a) := by
  simpa using respond_combine enc.toEmbedding (enc.symm a) (enc.symm a) (-1) 0

-- With bit strings as labels, each call of the random bit-string model is one query.
private def request {N n k : ℕ} (enc : RandomEncoding.Encoding N n) (env : Fin k → ZMod N) :
    RandomEncoding.Call k → Request N (Fin n → Bool)
  | .identity => .label 0
  | .inverse i => .combine (enc (env i)) (enc (env i)) (-1) 0
  | .compose i j => .combine (enc (env i)) (enc (env j)) 1 1

example {N n k : ℕ} (enc : RandomEncoding.Encoding N n) (env : Fin k → ZMod N)
    (op : RandomEncoding.Call k) :
    respond enc (request enc env op) = some (enc (op.value env)) := by
  cases op <;> simp [request, RandomEncoding.Call.value]

-- Two group elements have `4 * 3` labelings by four labels.
example (L : ZMod 2 ↪ Fin 4) : randomLabeling (by decide) L = (12 : ENNReal)⁻¹ := by
  rw [randomLabeling_apply]
  norm_num [Nat.descFactorial]

-- In the group of order two, comparing the input label with the label of `0` finds the exponent.
-- The answer is always right, and labeling queries and comparisons cost nothing.
private def compareWithZero : Algorithm 2 (Fin 4) Unit (ZMod 2) := fun y =>
  .query (.label 0) fun zero => .done (if zero = some (y ()) then 0 else 1)

example (x : Unit → ZMod 2) :
    (experiment (by decide) (PMF.pure ()) (fun _ => compareWithZero) x).map Prod.snd =
      PMF.pure (x (), 0) := by
  have hrun (L : ZMod 2 ↪ Fin 4) :
      (compareWithZero fun i => L (x i)).run (respond L) = x () := by
    change (if some (L 0) = some (L (x ())) then (0 : ZMod 2) else 1) = x ()
    simp only [Option.some.injEq, L.injective.eq_iff]
    generalize x () = β
    revert β
    decide
  have hcost (L : ZMod 2 ↪ Fin 4) : groupOpCount L (compareWithZero fun i => L (x i)) = 0 := rfl
  simp only [experiment, PMF.map_bind, PMF.pure_map, hrun, hcost, PMF.bind_const]

end CSLibExtTest.Crypto.Framework.GenericGroup.LabelingOracleTests
