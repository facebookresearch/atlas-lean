/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTimeTwoProcessorUnitJobShopChainsCompletionTimeMemNP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for NP membership of two-processor unit-time job shops with chains

The verifier given by `twoProcessorUnitJobShopChainsCompletionTime_mem_NP` accepts a short
certificate for the encoding of every well-formed feasible instance, and accepts no certificate
for an infeasible instance, a cyclic instance or an undecodable bitstring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

private abbrev Instance := TwoProcessorUnitJobShopChainsCompletionTimeInstance

/-- The membership verifier, restated on encoded instances: completeness on yes-instances,
soundness on short accepted certificates, and rejection of undecodable inputs. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    IsPolyTime R ∧
    (∀ i : Instance, WellFormed i → TwoProcessorUnitJobShopChainsCompletionTimeFeasible i →
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w)) ∧
    (∀ (i : Instance) (w : List Bool), w.length ≤ p.eval (bitEncode i).length →
      R (bitEncode i, w) → WellFormed i ∧
        TwoProcessorUnitJobShopChainsCompletionTimeFeasible i) ∧
    (∀ x, bitDecode (α := Instance) x = none →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hr, h⟩ := twoProcessorUnitJobShopChainsCompletionTime_mem_NP
  refine ⟨p, R, hr, ?_, ?_, ?_⟩
  · intro i hw hf
    apply (h (bitEncode i)).mp
    simp [twoProcessorUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode, hw, hf]
  · intro i w hl ha
    have hy := (h (bitEncode i)).mpr ⟨w, hl, ha⟩
    simpa [twoProcessorUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode] using hy
  · intro x hx w hl
    apply Bool.eq_false_iff.mpr
    intro ha
    have hy := (h x).mpr ⟨w, hl, ha⟩
    simp [twoProcessorUnitJobShopChainsCompletionTimeDec, hx] at hy

/-- Two one-task jobs on processors `1` and `2`, the arc `0 → 1`, and the bound `K`. -/
private abbrev chain (K : ℕ) : Instance := ((2, [[(1, 1)], [(1, 2)]], K), [(0, 1)])

private theorem chain_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (chain K) := by
  refine ⟨by
      unfold JobShopScheduling.WellFormed; dsimp only
      exact ⟨by decide, by decide, by decide, by decide, hK⟩,
    rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, ?_⟩
  have harc : ∀ a b, Arc (chain K) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    unfold Arc; dsimp only; decide
  have htrans : ∀ a b, Relation.TransGen (Arc (chain K)) a b → (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  intro j h
  have := htrans j j h
  omega

/-- With bound `3` the chain instance is a yes-instance (completion times `1` and `2`), so the
verifier accepts some short certificate for its encoding. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 3)).length ∧
      R (bitEncode (chain 3), w) := by
  obtain ⟨p, R, hr, h⟩ := twoProcessorUnitJobShopChainsCompletionTime_mem_NP
  have hf : TwoProcessorUnitJobShopChainsCompletionTimeFeasible (chain 3) :=
    ⟨fun t => t.1.1, by decide, by decide, by decide, by unfold Arc; decide,
      fun j => j.1 + 1, by decide, by decide⟩
  refine ⟨p, R, hr, (h _).mp ?_⟩
  simp [twoProcessorUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    chain_wellFormed 3 (by decide), hf]

/-- With bound `2` the chain instance is well formed but infeasible, so the verifier accepts no
short certificate for its encoding. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode (chain 2)).length →
      R (bitEncode (chain 2), w) = false := by
  obtain ⟨p, R, hr, h⟩ := twoProcessorUnitJobShopChainsCompletionTime_mem_NP
  refine ⟨p, R, hr, fun w hl => Bool.eq_false_iff.mpr fun ha => ?_⟩
  have hy := (h (bitEncode (chain 2))).mpr ⟨w, hl, ha⟩
  simp only [twoProcessorUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq] at hy
  obtain ⟨σ, -, -, -, harc, C, hC, hsum⟩ := hy.2
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩ (by unfold Arc; decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl
  have c0 := hC ⟨0, by decide⟩ ⟨0, by decide⟩ rfl
  have c1 := hC ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change ∑ j : Fin 2, C j ≤ 2 at hsum
  rw [Fin.sum_univ_two] at hsum
  change σ _ + 1 ≤ σ _ at a
  change C 0 = σ _ + 1 at c0
  change C 1 = σ _ + 1 at c1
  omega

/-- The arcs `0 → 1` and `1 → 0` form a cycle, so the verifier accepts no short certificate for
the encoding of that instance. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R ∧
    ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (((2, [[(1, 1)], [(1, 2)]], 5), [(0, 1), (1, 0)]) :
        Instance)).length →
      R (bitEncode (((2, [[(1, 1)], [(1, 2)]], 5), [(0, 1), (1, 0)]) : Instance), w) =
        false := by
  obtain ⟨p, R, hr, h⟩ := twoProcessorUnitJobShopChainsCompletionTime_mem_NP
  refine ⟨p, R, hr, fun w hl => Bool.eq_false_iff.mpr fun ha => ?_⟩
  have hy := (h _).mpr ⟨w, hl, ha⟩
  simp only [twoProcessorUnitJobShopChainsCompletionTimeDec, bitDecode_bitEncode,
    decide_eq_true_eq] at hy
  exact hy.1.2.2.2.2.2.2 ⟨0, by decide⟩
    (.tail (b := (⟨1, by decide⟩ : Fin 2)) (.single (by unfold Arc; decide))
      (by unfold Arc; decide))

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsCompletionTime
