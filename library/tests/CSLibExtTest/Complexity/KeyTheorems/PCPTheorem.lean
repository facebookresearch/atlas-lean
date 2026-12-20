/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.PCPTheorem
import CSLibExt.Complexity.PCPTheorem.DinurAmplify
import CSLibExt.Computability.Complexity.PolyTimeLib

namespace MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem.Tests

open Cslib.Complexity.Classes
open Cslib.Complexity.Karp
open Cslib.Complexity.PCPTheorem
open Cslib.Complexity.PolyTimeCore
open Cslib.Complexity.PolyTimeLib
open MetaMathlibExt.ComplexityTheory

-- Exact signature of the main PCP theorem: `NP = PCP(O(log n), O(1))`.
example :
    MetaMathlibExt.ComplexityTheory.NP =
      {L : MetaMathlibExt.ComplexityTheory.DecisionProblem |
        ∃ c q, L ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q)} :=
  MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem.pcp_theorem

-- Both directions of the PCP theorem hold individually.
example : ∀ L ∈ NP, ∃ c q, L ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q) := by
  intro L hL
  rw [MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem.pcp_theorem] at hL
  exact hL

example : ∀ L, (∃ c q, L ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q)) → L ∈ NP := by
  intro L hL
  rw [MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem.pcp_theorem]
  exact hL

-- `3-COLOR` itself belongs to `PCP(O(log n), O(1))`.
example : ∃ c q, col3Dec ∈ PCP (fun n => c * Nat.log 2 (n + 1)) (fun _ => q) :=
  col3Dec_mem_pcp

-- Concrete checks on the `col3Dec` unary parser and `RawCSP16` reduction.
example : parseCol3 (encodeE 3 [(0, 1), (1, 2), (2, 0)]) =
    (true, (3, [(0, 1), (1, 2), (2, 0)])) :=
  parseCol3_encodeE 3 [(0, 1), (1, 2), (2, 0)] (by decide)

-- A 3-colorable triangle `K_3` reduces to a satisfiable `RawCSP16`.
example : (col3ToCSP (encodeE 3 [(0, 1), (1, 2), (2, 0)])).Satisfiable := by
  rw [col3ToCSP_satisfiable_iff]
  simp only [col3Dec, decide_eq_true_eq]
  refine ⟨3, [(0, 1), (1, 2), (2, 0)], rfl, by decide, ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val, v.isLt⟩)
    (fun {u v} hadj h => hadj.1 (Fin.ext (congrArg Fin.val h)))⟩

-- A non-3-colorable `K_4` reduces to an unsatisfiable `RawCSP16`.
example :
    ¬ (col3ToCSP (encodeE 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])).Satisfiable := by
  rw [col3ToCSP_satisfiable_iff]
  simp only [col3Dec, decide_eq_true_eq]
  rintro ⟨n, es, henc, hwf, ⟨c⟩⟩
  have hparse := congrArg parseCol3 henc
  rw [parseCol3_encodeE n es hwf, parseCol3_encodeE 4 _ (by decide)] at hparse
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Prod.mk.inj hparse).2
  have h01 : (c ⟨0, by omega⟩).val ≠ (c ⟨1, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have h02 : (c ⟨0, by omega⟩).val ≠ (c ⟨2, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have h03 : (c ⟨0, by omega⟩).val ≠ (c ⟨3, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨0, by omega⟩ ⟨3, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have h12 : (c ⟨1, by omega⟩).val ≠ (c ⟨2, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨1, by omega⟩ ⟨2, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have h13 : (c ⟨1, by omega⟩).val ≠ (c ⟨3, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨1, by omega⟩ ⟨3, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have h23 : (c ⟨2, by omega⟩).val ≠ (c ⟨3, by omega⟩).val :=
    fun h => c.valid (show (edgeGraph 4 _).Adj ⟨2, by omega⟩ ⟨3, by omega⟩ from
      ⟨by simp, Or.inl (by simp)⟩) (Fin.ext h)
  have hc0 := (c ⟨0, by omega⟩).isLt
  have hc1 := (c ⟨1, by omega⟩).isLt
  have hc2 := (c ⟨2, by omega⟩).isLt
  have hc3 := (c ⟨3, by omega⟩).isLt
  omega

-- Empty input is rejected cleanly.
example : (col3ToCSP []).Satisfiable ↔ col3Dec [] = true :=
  col3ToCSP_satisfiable_iff []

-- Concrete checks on the base RVW expander involution and Dinur parameters.
example : baseExpanderRot (baseExpanderRot 42 7).1 (baseExpanderRot 42 7).2 = (42, 7) := by
  decide

example : (0 : ℚ) < dinurGap := dinurGap_pos
example : (0 : ℚ) < ampCap := ampCap_pos
example : (0 : ℚ) < alphabetReduceSoundLoss := alphabetReduceSoundLoss_pos

-- Alphabet reduction size, completeness, and soundness checks on a small `PoweredCSP`.
example (B t : ℕ) (P : PoweredCSP B t) :
    (alphabetReduce B t P).numVars =
      P.numVars * 2 ^ arLabelBits B + P.edges.length * arEdgeVarBlock B t :=
  alphabetReduce_numVars B t P

example (B t : ℕ) (P : PoweredCSP B t) (hwf : P.WellFormed) (hsat : P.Satisfiable) :
    (alphabetReduce B t P).Satisfiable :=
  alphabetReduce_complete hwf hsat

-- Graph powering & preprocessing checks.
example (G : RawCSP16) (t : ℕ) : (powerCSP explicitExpanderFamily G t).WellFormed :=
  powerCSP_wellFormed explicitExpanderFamily G t

example (G : RawCSP16) (t : ℕ) (hG : G.WellFormed) (hm : 0 < G.edges.length)
    (hsat : G.Satisfiable) : (dinurStep t G).Satisfiable :=
  dinurStep_complete t G hG hm hsat

-- Polynomial-time library checks (`PolyTimeCore` and `PolyTimeLib`).
example : allBitstrings 2 = [[false, false], [false, true], [true, false], [true, true]] := by
  decide

example : bitsToNat [true, false, true, true] = 13 := by decide

example : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2 + Nat.log 2 (p.1 + 1)) :=
  (isPolyTime_pair isPolyTime_natMul
    (((isPolyTime_pair isPolyTime_fst (isPolyTime_const (1 : ℕ))).comp isPolyTime_natAdd).comp
      isPolyTime_natLog2)).comp isPolyTime_natAdd

example : IsPolyTime (fun l : List ℕ => l.map (fun n => n + 1)) :=
  isPolyTime_map ((isPolyTime_pair isPolyTime_id (isPolyTime_const (1 : ℕ))).comp
    isPolyTime_natAdd)

end MetaMathlibExt.Complexity.KeyTheorems.PCPTheorem.Tests
