/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespanMemNP
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# Two parallel machines with a single server, unit setups, makespan, belongs to NP

This module proves `singleServerTwoMachinesUnitSetupMakespan_mem_NP`. The unit-setup problem is
the equal-setup problem `P2;S1|s_i=s|Cmax` restricted to `s = 1`, and its NP membership follows
from that problem's by a polynomial-time reduction.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualSetupMakespan
  (SingleServerTwoMachinesEqualSetupMakespanInstance singleServerTwoMachinesEqualSetupMakespanDec
    singleServerTwoMachinesEqualSetupMakespan_mem_NP)

-- The unit-setup problem `P2;S1|s_i=1|Cmax` has the instances `(s, P, K)` of the equal-setup
-- problem and asks in addition that `s = 1`; the first frame of an encoded instance is its setup
-- time `s`. A bit string whose first frame decodes to the setup time `1` is kept; every other bit
-- string is sent to the empty string, which decodes to no instance.
private def reduce (x : List Bool) : List Bool :=
  if decodeNat (firstFrame x) = 1 then x else []

-- `reduce` is polynomial-time: a test of the first frame, then the identity or a constant.
private theorem poly_reduce : IsPolyTime reduce := by
  have h := polyIte (polyNatEq polyFirstFrame (polyConst (encodeNat 1)))
    (⟨Turing.idComputableInPolyTime bitEncode⟩ : IsPolyTime fun x : List Bool => x)
    (polyConst [])
  convert h using 2 with x
  simp only [reduce, decode_encodeNat, decide_eq_true_eq]

-- The empty string decodes to no instance of the equal-setup problem.
private theorem equalSetupDec_nil : singleServerTwoMachinesEqualSetupMakespanDec [] = false := rfl

-- A bit string is a yes-instance of the unit-setup problem exactly when its image under `reduce`
-- is a yes-instance of the equal-setup problem.
private theorem reduce_correct (x : List Bool) :
    singleServerTwoMachinesUnitSetupMakespanDec x =
      singleServerTwoMachinesEqualSetupMakespanDec (reduce x) := by
  unfold reduce
  cases hx : bitDecode (α := SingleServerTwoMachinesEqualSetupMakespanInstance) x with
  | none =>
    have hl : singleServerTwoMachinesUnitSetupMakespanDec x = false := by
      simp only [singleServerTwoMachinesUnitSetupMakespanDec, hx]
    split_ifs
    · simp only [hl, singleServerTwoMachinesEqualSetupMakespanDec, hx]
    · rw [hl, equalSetupDec_nil]
  | some i =>
    obtain ⟨s, P, K⟩ := i
    have hs : decodeNat (firstFrame x) = s := Option.some.inj (decode_pair_fields hx).1
    rw [hs]
    by_cases h1 : s = 1
    · subst h1
      simp only [singleServerTwoMachinesUnitSetupMakespanDec,
        singleServerTwoMachinesEqualSetupMakespanDec, hx, ↓reduceIte]
      exact decide_eq_decide.2 (by simp [WellFormed])
    · simp only [h1, ↓reduceIte, equalSetupDec_nil]
      simp [singleServerTwoMachinesUnitSetupMakespanDec, hx, WellFormed, h1]

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, makespan (`P2;S1|s_i=1|Cmax`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem singleServerTwoMachinesUnitSetupMakespan_mem_NP :
    singleServerTwoMachinesUnitSetupMakespanDec ∈ Cslib.Complexity.NP := by
  -- NP membership transfers from the equal-setup problem through the polynomial-time `reduce`
  -- (`comp_mem_NP`).
  have h : singleServerTwoMachinesUnitSetupMakespanDec =
      singleServerTwoMachinesEqualSetupMakespanDec ∘ reduce :=
    funext reduce_correct
  rw [h]
  exact comp_mem_NP singleServerTwoMachinesEqualSetupMakespan_mem_NP poly_reduce

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesUnitSetupMakespan
