/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSATDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.CircuitPoly
import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Tableau
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Succinct 3SAT is NEXP-hard

`polyManyOneRed_of_mem_NEXP`: every problem in `NEXP` has a polynomial-time many-one reduction to
succinct 3SAT.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding

-- Every problem in `NEXP` reduces to succinct 3SAT in polynomial time.
theorem polyManyOneRed_of_mem_NEXP {L : DecisionProblem} (hL : L ∈ NEXP) :
    Cslib.CookLevin.PolyManyOneRed L succinctThreeSatDec := by
  obtain ⟨p, c₁, c₂, k, S, _, ntm, htime, hdec⟩ := hL
  obtain ⟨c, cl, hcl, h⟩ := exists_localSat_iff_accepts ntm
  -- The numbers of bits of a row and of a column.
  let q : Polynomial ℕ := p + Polynomial.C (c₁ + c₂)
  let m (x : List Bool) : ℕ := q.eval x.length
  let M (x : List Bool) : ℕ := m x + x.length + 2
  have hm : PolyNat m := PolyNat.eval q
  have hM : PolyNat M := (hm.add (PolyNat.length PolyRaw.id)).add (.const 2)
  let δ := Dims.ofWord c m M
  have hpoly : PolyRaw fun x => ((δ x).n, (δ x).circ x (Dims.table c cl)) :=
    Dims.polyRaw_circ hm hM _
  refine ⟨_, (PolyRaw.isPolyTime hpoly).comp PHCollapse.polyEncode, fun x => ?_⟩
  have hT : c₁ * 2 ^ p.eval x.length + c₂ < 2 ^ m x := by
    have h₁ : c₁ + c₂ < 2 ^ (c₁ + c₂) := Nat.lt_two_pow_self
    have h₂ := Nat.two_pow_pos (p.eval x.length)
    calc c₁ * 2 ^ p.eval x.length + c₂ ≤ (c₁ + c₂) * 2 ^ p.eval x.length := by nlinarith
      _ < 2 ^ (c₁ + c₂) * 2 ^ p.eval x.length := Nat.mul_lt_mul_of_pos_right h₁ h₂
      _ = 2 ^ m x := by simp only [m, q, Polynomial.eval_add, Polynomial.eval_C, Nat.pow_add,
        Nat.mul_comm]
  have hlen : x.length < 2 ^ M x := Nat.lt_two_pow_self.trans
    (Nat.pow_lt_pow_right one_lt_two (by simp only [M]; omega))
  rw [Bool.eq_iff_iff, succinctThreeSatDec, Function.comp_apply, bitDecode_bitEncode]
  simp only [decide_eq_true_eq]
  exact (hdec x).trans <| ((h x _ _ (htime x) hT).symm.trans
    (Dims.satisfiable_circ_iff (d := δ x) hcl hlen rfl).symm).trans
      ⟨fun hs => ⟨Dims.s3WellFormed_circ, hs⟩, fun hs => hs.2⟩

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
