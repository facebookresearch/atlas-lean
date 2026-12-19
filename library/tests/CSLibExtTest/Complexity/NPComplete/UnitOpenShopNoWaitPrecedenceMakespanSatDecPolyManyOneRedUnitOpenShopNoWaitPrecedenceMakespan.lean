/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespanSatDecPolyManyOneRedUnitOpenShopNoWaitPrecedenceMakespan
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for SAT reduction to NO-WAIT OPEN SHOP O|p_ij=1;prec;no-wait|Cmax

The concrete instances have two machines and two jobs. With the first job preceding the second,
they test acceptance at the bound `K = 4` and rejection at `K = 3`. Without precedence, both jobs
start together and finish by `K = 2`, which a flow shop could not do. Malformed input is
rejected: a cyclic precedence, a job with a non-unit operation, and no machines. The reduction
tests exercise its polynomial-time witness and decision preservation on a satisfiable formula, a
contradictory formula and undecodable input, and derive NP-hardness of the no-wait open shop.
-/

open MetaMathlibExt MetaMathlibExt.Complexity.NPComplete.UnitFlowShopPrecedenceMakespan
open MetaMathlibExt.Complexity.NPComplete.UnitOpenShopNoWaitPrecedenceMakespan
open Cslib.CookLevin

private theorem prec_lt {a b : Fin 2} (h : Prec [(0, 1)] a b) : a.val < b.val := by
  simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
  omega

private theorem acyclic_chain (j : Fin 2) : ¬ Relation.TransGen (Prec [(0, 1)]) j j := by
  have key : ∀ a b : Fin 2, Relation.TransGen (Prec [(0, 1)]) a b → a.val < b.val := by
    intro a b hab
    induction hab with
    | single h => exact prec_lt h
    | tail _ h ih => exact ih.trans (prec_lt h)
  exact fun h => lt_irrefl _ (key j j h)

private theorem wellFormed_chain (K : ℕ) :
    WellFormed ((2, [[1, 1], [1, 1]], [(0, 1)], K) : UnitFlowShopPrecedenceMakespanInstance) := by
  refine ⟨Nat.zero_lt_two, ?_, ?_, acyclic_chain⟩
  · simp [UnitJobs]
  · simp

-- The jobs run back to back: job `j` uses machine `k` at time `2 j + k`.
private theorem feasible_chain_four :
    UnitOpenShopNoWaitPrecedenceMakespanFeasible
      ((2, [[1, 1], [1, 1]], [(0, 1)], 4) : UnitFlowShopPrecedenceMakespanInstance) := by
  refine ⟨fun k j => 2 * j.val + k.val, ⟨fun k a b h => ?_, fun j a b h => ?_, ?_⟩,
    fun j => ⟨2 * j.val, fun k => ?_⟩, ?_⟩
  · simp only at h
    exact Fin.ext (by omega)
  · simp only at h
    exact Fin.ext (by omega)
  · intro a b h k k'
    have := prec_lt h
    have hk := k.isLt
    have hk' := k'.isLt
    simp only
    omega
  · have hk : k.val < 2 := k.isLt
    simp only
    omega
  · intro k j
    have hk : k.val < 2 := k.isLt
    have hj : j.val < 2 := j.isLt
    simp only
    omega

private theorem not_feasible_chain_three :
    ¬ UnitOpenShopNoWaitPrecedenceMakespanFeasible
      ((2, [[1, 1], [1, 1]], [(0, 1)], 3) : UnitFlowShopPrecedenceMakespanInstance) := by
  rintro ⟨σ, ⟨-, hjob, hprec⟩, -, hK⟩
  have h01 : Prec [(0, 1)] (0 : Fin 2) 1 := by simp [Prec]
  have d0 : σ 0 0 ≠ σ 1 0 := fun h => absurd (hjob 0 h) (by decide)
  have d1 : σ 0 1 ≠ σ 1 1 := fun h => absurd (hjob 1 h) (by decide)
  have p1 := hprec 0 1 h01 0 0
  have p2 := hprec 0 1 h01 0 1
  have p3 := hprec 0 1 h01 1 0
  have p4 := hprec 0 1 h01 1 1
  have k0 := hK 0 1
  have k1 := hK 1 1
  change σ 0 1 + 1 ≤ 3 at k0
  change σ 1 1 + 1 ≤ 3 at k1
  omega

-- Unlike in a flow shop, two jobs may start together: job `j` uses machine `k` at time
-- `(j + k) mod 2`, so two independent jobs finish by time `2`.
private theorem feasible_parallel_two :
    UnitOpenShopNoWaitPrecedenceMakespanFeasible
      ((2, [[1, 1], [1, 1]], [], 2) : UnitFlowShopPrecedenceMakespanInstance) := by
  refine ⟨fun k j => (j.val + k.val) % 2, ⟨fun k a b h => ?_, fun j a b h => ?_, ?_⟩,
    fun j => ⟨0, fun k => ?_⟩, ?_⟩
  · have ha : a.val < 2 := a.isLt
    have hb : b.val < 2 := b.isLt
    have hk : k.val < 2 := k.isLt
    simp only at h
    exact Fin.ext (by omega)
  · have ha : a.val < 2 := a.isLt
    have hb : b.val < 2 := b.isLt
    have hj : j.val < 2 := j.isLt
    simp only at h
    exact Fin.ext (by omega)
  · intro a b h
    simp [Prec] at h
  · simp only
    omega
  · intro k j
    simp only
    omega

example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((2, [[1, 1], [1, 1]], [(0, 1)], 4) : UnitFlowShopPrecedenceMakespanInstance)) = true := by
  classical
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  exact ⟨wellFormed_chain 4, feasible_chain_four⟩

example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((2, [[1, 1], [1, 1]], [], 2) : UnitFlowShopPrecedenceMakespanInstance)) = true := by
  classical
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨⟨Nat.zero_lt_two, by simp [UnitJobs], by simp, fun j h => ?_⟩, feasible_parallel_two⟩
  have key : ∀ a b : Fin 2, Relation.TransGen (Prec []) a b → False := by
    intro a b hab
    induction hab with
    | single h => simp [Prec] at h
    | tail _ h _ => simp [Prec] at h
  exact key j j h

example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((2, [[1, 1], [1, 1]], [(0, 1)], 3) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not, not_and]
  exact fun _ => not_feasible_chain_three

-- Malformed instances are rejected: a precedence cycle, a non-unit operation, no machines.
example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((2, [[1, 1], [1, 1]], [(0, 1), (1, 0)], 10) : UnitFlowShopPrecedenceMakespanInstance)) =
      false := by
  classical
  simp only [unitOpenShopNoWaitPrecedenceMakespanDec, BitstringEncoding.bitDecode_bitEncode,
    decide_eq_false_iff_not, not_and]
  rintro ⟨-, -, -, hacyc⟩ -
  exact hacyc ⟨0, by simp⟩ (Relation.TransGen.tail
    (Relation.TransGen.single (b := ⟨1, by simp⟩) (by simp [Prec])) (by simp [Prec]))

example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((2, [[1, 2], [1, 1]], [], 10) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitOpenShopNoWaitPrecedenceMakespanDec, WellFormed, UnitJobs]

example : unitOpenShopNoWaitPrecedenceMakespanDec (BitstringEncoding.bitEncode
    ((0, [[], []], [], 10) : UnitFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [unitOpenShopNoWaitPrecedenceMakespanDec, WellFormed]

example : unitOpenShopNoWaitPrecedenceMakespanDec [] = false := rfl

private theorem satDec_encode_iff (φ : CNF) :
    satDec (encodeCNF φ) = true ↔ CNFSat φ := by
  classical
  simp only [satDec, Set.mem_ofPred_eq, SATLang, IsSATEncoded]
  simp [encodeCNF_injective.eq_iff]

private theorem twoUnits_satisfiable : CNFSat [[(0, true)], [(1, false)]] := by
  refine ⟨fun n => n == 0, ?_⟩
  intro C hC
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl
  · exact ⟨0, true, by simp⟩
  · exact ⟨1, false, by simp⟩

private theorem oppositeUnits_unsatisfiable : ¬ CNFSat [[(0, true)], [(0, false)]] := by
  rintro ⟨p, hp⟩
  obtain ⟨x, b, hxb, hb⟩ := hp [(0, true)] (by simp)
  obtain ⟨y, c, hyc, hc⟩ := hp [(0, false)] (by simp)
  simp only [List.mem_singleton, Prod.mk.injEq] at hxb hyc
  obtain ⟨rfl, rfl⟩ := hxb
  obtain ⟨rfl, rfl⟩ := hyc
  exact Bool.noConfusion (hb.symm.trans hc)

example : ∃ reduce : List Bool → List Bool,
    Cslib.Complexity.IsPolyTime reduce ∧
      unitOpenShopNoWaitPrecedenceMakespanDec (reduce (encodeCNF [[(0, true)], [(1, false)]])) =
        true ∧
      unitOpenShopNoWaitPrecedenceMakespanDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) =
        false ∧
      unitOpenShopNoWaitPrecedenceMakespanDec (reduce []) = false := by
  obtain ⟨reduce, hp, hr⟩ := satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceMakespan
  refine ⟨reduce, hp, ?_, ?_, ?_⟩
  · rw [← hr]
    exact (satDec_encode_iff _).mpr twoUnits_satisfiable
  · rw [← hr]
    have hn := (satDec_encode_iff _).not.mpr oppositeUnits_unsatisfiable
    cases h : satDec (encodeCNF [[(0, true)], [(0, false)]]) <;> simp_all
  · rw [← hr]
    classical
    have hn : ¬ IsSATEncoded [] := by
      rintro ⟨φ, hφ, _⟩
      have h := decodeCNF_encodeCNF φ
      rw [hφ] at h
      change none = some φ at h
      cases h
    simp [satDec, SATLang, hn]

-- Every problem in NP reduces to the no-wait open shop, through SAT.
example (L : Cslib.Complexity.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    PolyManyOneRed L unitOpenShopNoWaitPrecedenceMakespanDec := by
  obtain ⟨f, hf, hfx⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨g, hg, hgx⟩ := satDec_polyManyOneRed_unitOpenShopNoWaitPrecedenceMakespan
  exact ⟨g ∘ f, hf.comp hg, fun x => (hfx x).trans (hgx (f x))⟩
