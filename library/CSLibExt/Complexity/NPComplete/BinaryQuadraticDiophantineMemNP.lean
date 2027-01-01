/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Verifier
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck

/-!
# BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP

A solution need not itself be short. A chain of scaled squarings certifies a sufficiently large
point of prescribed norm and residue. Shrinking the modulus at every division ensures that the
point has integral coordinates. The decoding argument follows the membership proof in
`CSLibExt.Complexity.NPComplete.AlgebraicEquationsOverGF2MemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open MetaMathlibExt BitstringEncoding

/-- **BINARY QUADRATIC DIOPHANTINE EQUATIONS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem binaryQuadraticDiophantine_mem_NP :
    binaryQuadraticDiophantineDec ∈ Cslib.Complexity.NP := by
  refine ⟨budget, verify, poly_verify, fun x => ?_⟩
  have pair (w : List Bool) :
      bitDecode (α := BinaryQuadraticDiophantineInstance × Certificate) (delimit x ++ w) =
        (bitDecode x).bind fun i => (bitDecode w).map fun c => (i, c) := by
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    rfl
  cases hi : bitDecode (α := BinaryQuadraticDiophantineInstance) x with
  | none => simp [binaryQuadraticDiophantineDec, hi, verify, pair]
  | some i =>
    simp only [binaryQuadraticDiophantineDec, hi, decide_eq_true_eq]
    constructor
    · intro hf
      obtain ⟨w, hw, ha⟩ := complete hi hf
      exact ⟨bitEncode w, hw, by simp [verify, pair, hi, bitDecode_bitEncode, ha]⟩
    · rintro ⟨w, -, hw⟩
      cases hc : bitDecode (α := Certificate) w with
      | none => simp [verify, pair, hi, hc] at hw
      | some c => exact sound (i := i) (w := c) (by simpa [verify, pair, hi, hc] using hw)

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
