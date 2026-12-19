/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespanSatDecPolyManyOneRedMultiprocessorTaskFlowShopPrecedenceMakespan
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# Tests for SAT reduction to `FMPT|prec; p_ij = 1|C_max`

The concrete instance has two machines, the singleton stages `{M_1}`, `{M_2}` and two jobs, the
first preceding the second. The tests check acceptance at the bound `K = 4`, rejection at `K = 3`,
and rejection of malformed input: repeated stage machine sets and undecodable input. The reduction
tests exercise its polynomial-time witness and decision preservation on a satisfiable formula, a
contradictory formula and undecodable input, and derive NP-hardness of the MPT flow shop.
-/

namespace CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan

open MetaMathlibExt MetaMathlibExt.Complexity.NPComplete
open MultiprocessorTaskFlowShopPrecedenceMakespan

open BitstringEncoding
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open Cslib.CookLevin

private abbrev chain (bound : ℕ) : MultiprocessorTaskFlowShopPrecedenceMakespanInstance :=
  (2, [[0], [1]], [[1, 1], [1, 1]], [(0, 1)], bound)

private theorem chain_wellFormed (bound : ℕ) : WellFormed (chain bound) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [StagesWellFormed]
  · simp [UnitJobs]
  · refine ⟨?_, ?_⟩
    · rintro a ha
      have heq : a = (0, 1) := List.mem_singleton.mp ha
      subst a
      change 0 < 2 ∧ 1 < 2
      decide
    · intro j h
      have increasing {a b : Fin 2} (hab : Relation.TransGen (Prec [(0, 1)]) a b) :
          (a : ℕ) < (b : ℕ) := by
        induction hab with
        | single h =>
          simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
          omega
        | tail _ h ih =>
          simp only [Prec, List.mem_singleton, Prod.mk.injEq] at h
          omega
      exact (Nat.lt_irrefl _) (increasing h)

private theorem chain_completion (σ : Fin 2 → Fin 2 → ℕ) (i s : Fin 2) :
    σ i s + 1 ≤ completionTime (fun _ _ => 1) σ i :=
  Finset.le_sup (f := fun s => σ i s + 1) (Finset.mem_univ s)

example : multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (chain 4)) = true := by
  classical
  simp only [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
    decide_eq_true_eq, chain_wellFormed, true_and]
  let σ (i s : Fin 2) := 2 * i.val + s.val
  refine ⟨σ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i s hs
    rfl
  · intro i s j t hne _
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_Ico, σ] at hx hy
    apply hne
    congr 1 <;> apply Fin.ext <;> omega
  · intro i j hij s
    simp only [Prec, chain, List.mem_singleton, Prod.mk.injEq] at hij
    apply Finset.sup_le
    intro t _
    dsimp [σ]
    omega
  · intro i
    apply Finset.sup_le
    intro s _
    change 2 * i.val + s.val + 1 ≤ 4
    have hi : i.val < 2 := i.isLt
    have hs : s.val < 2 := s.isLt
    omega

example : multiprocessorTaskFlowShopPrecedenceMakespanDec (bitEncode (chain 3)) = false := by
  classical
  simp only [multiprocessorTaskFlowShopPrecedenceMakespanDec, bitDecode_bitEncode,
    decide_eq_false_iff_not, chain_wellFormed, true_and]
  rintro ⟨σ, ⟨⟨horder, _⟩, hprec⟩, hbound⟩
  have h₀ : σ 0 0 + 1 ≤ σ 0 1 := horder 0 0 (by decide)
  have h₁ : σ 1 0 + 1 ≤ σ 1 1 := horder 1 0 (by decide)
  have h₂ : σ 0 1 + 1 ≤ σ 1 0 :=
    (chain_completion σ 0 1).trans (hprec 0 1 (by simp [Prec]) 0)
  have h₃ : σ 1 1 + 1 ≤ 3 := (chain_completion σ 1 1).trans (hbound 1)
  omega

example : multiprocessorTaskFlowShopPrecedenceMakespanDec
    (bitEncode ((2, [[0], [0]], [[1, 1], [1, 1]], [(0, 1)], 4) :
      MultiprocessorTaskFlowShopPrecedenceMakespanInstance)) = false := by
  classical
  simp [multiprocessorTaskFlowShopPrecedenceMakespanDec, WellFormed, StagesWellFormed]

example : multiprocessorTaskFlowShopPrecedenceMakespanDec [] = false := by
  unfold multiprocessorTaskFlowShopPrecedenceMakespanDec
  rw [show bitDecode (α := MultiprocessorTaskFlowShopPrecedenceMakespanInstance) [] = none
    by decide]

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
      multiprocessorTaskFlowShopPrecedenceMakespanDec (reduce (encodeCNF [[(0, true)], [(1, false)]])) =
        true ∧
      multiprocessorTaskFlowShopPrecedenceMakespanDec (reduce (encodeCNF [[(0, true)], [(0, false)]])) =
        false ∧
      multiprocessorTaskFlowShopPrecedenceMakespanDec (reduce []) = false := by
  obtain ⟨reduce, hp, hr⟩ := satDec_polyManyOneRed_multiprocessorTaskFlowShopPrecedenceMakespan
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

-- Every problem in NP reduces to the MPT flow shop, through SAT.
example (L : Cslib.Complexity.DecisionProblem) (hL : L ∈ Cslib.Complexity.NP) :
    Cslib.Complexity.PolyManyOneRed L multiprocessorTaskFlowShopPrecedenceMakespanDec := by
  obtain ⟨f, hf, hfx⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hL
  obtain ⟨g, hg, hgx⟩ := satDec_polyManyOneRed_multiprocessorTaskFlowShopPrecedenceMakespan
  exact ⟨g ∘ f, hf.comp hg, fun x => (hfx x).trans (hgx (f x))⟩

end CSLibExtTest.Complexity.NPComplete.MultiprocessorTaskFlowShopPrecedenceMakespan
