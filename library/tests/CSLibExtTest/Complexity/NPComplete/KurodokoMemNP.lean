/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KurodokoMemNP
-- Decidability of connectivity on finite graphs, used to check the connection rule.
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-!
# Tests for KURODOKO membership

One verifier must accept short certificates for boards with exponentially many squares, and
reject every short certificate for a board whose white squares cannot be connected.
-/

namespace CSLibExtTest.Complexity.NPComplete.KurodokoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Kurodoko

-- A row of `n` squares whose first square carries the number `k`.
private abbrev line (n k : ℕ) : KurodokoInstance := (n, 1, [((0, 0), k)])

private theorem dec_iff (i : KurodokoInstance) :
    kurodokoDec (bitEncode i) = true ↔ WellFormed i ∧ KurodokoFeasible i := by
  simp [kurodokoDec]

-- Without black squares the first square sees the whole row.
private theorem white (n : ℕ) : kurodokoDec (bitEncode (line (n + 1) (n + 1))) = true := by
  refine (dec_iff _).mpr ⟨by simp [WellFormed], ∅, by simp, by simp, ?_, fun q hq v _ => ?_⟩
  · have h : (Grid (line (n + 1) (n + 1))).Preconnected :=
      (SimpleGraph.preconnected_pathGraph _).boxProd (SimpleGraph.preconnected_pathGraph _)
    have e : {v : Fin 1 × Fin (n + 1) | v ∉ (∅ : Finset _)} = Set.univ := by simp
    rw [e]
    exact (SimpleGraph.induceUnivIso _).preconnected_iff.mpr h
  · have h : Visible ∅ v = fun _ => True := by
      funext u
      simp [Visible, Subsingleton.elim (α := Fin 1) u.1 v.1]
    rw [List.mem_singleton.mp hq]
    simp [h]

local instance instDecidableRelGridAdj (i : KurodokoInstance) : DecidableRel (Grid i).Adj :=
  fun _ _ => decidable_of_iff' _ SimpleGraph.boxProd_adj

local instance instDecidablePredPreconnected (i : KurodokoInstance) :
    DecidablePred fun B : Finset (Fin i.2.1 × Fin i.1) =>
      ((Grid i).induce {v | v ∉ B}).Preconnected := fun _ => inferInstance

local instance instDecidablePredKurodokoFeasible : DecidablePred KurodokoFeasible := fun _ => by
  unfold KurodokoFeasible; infer_instance

-- The second square would have to be black, and would cut off the third one.
private theorem cut : kurodokoDec (bitEncode (line 3 1)) = false :=
  Bool.eq_false_iff.mpr fun h => (by decide : ¬KurodokoFeasible (line 3 1)) ((dec_iff _).mp h).2

example : ∃ (b : Polynomial ℕ) (f : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime f ∧
    (∀ k : ℕ, ∃ w : List Bool, w.length ≤ b.eval (bitEncode (line (2 ^ k) (2 ^ k))).length ∧
      f (bitEncode (line (2 ^ k) (2 ^ k)), w) = true) ∧
    (∀ w : List Bool, w.length ≤ b.eval (bitEncode (line 3 1)).length →
      f (bitEncode (line 3 1), w) = false) := by
  obtain ⟨b, f, hf, e⟩ := kurodoko_mem_NP
  refine ⟨b, f, hf, fun k => (e _).mp ?_, fun w hw => Bool.eq_false_iff.mpr fun h => ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.mpr (Nat.two_pow_pos k)
    rw [hn]
    exact white n
  · exact Bool.false_ne_true (cut.symm.trans ((e _).mpr ⟨w, hw, h⟩))

end CSLibExtTest.Complexity.NPComplete.KurodokoMemNP
