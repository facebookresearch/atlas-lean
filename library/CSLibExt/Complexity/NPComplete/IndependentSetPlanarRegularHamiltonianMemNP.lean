/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Language
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.BookThicknessTwoMemNP
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitRegularMemNP
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Check
import CSLibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian.Verify
import CSLibExt.Complexity.NPComplete.InducedSubgraphIsomorphismMemNP
import CSLibExt.Computability.Complexity.PairedCertificates
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.Preimage

/-!
# Independent set on planar regular Hamiltonian graphs of degree four or five belongs to NP

Use a two-page embedding and a Hamiltonian circuit with the required regularity
on the same graph. The embedding order need not be the circuit order. An induced
copy of the edgeless graph on the requested number of vertices witnesses the
independent set. A separate polynomial-time test rejects failed decodes and
zero thresholds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian

/-- **INDEPENDENT SET on planar `k`-regular Hamiltonian graphs belongs to NP for `k = 4` and `k =
5`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem independentSetPlanarRegularHamiltonian_mem_NP (k : ℕ) (_hk : k = 4 ∨ k = 5) :
    independentSetPlanarRegularHamiltonianDec k ∈ Cslib.Complexity.NP := by
  obtain ⟨g, f, t, hg, hf, ht, bad, fields⟩ :=
    Cslib.Complexity.PolynomialEncoding.FrameLoop.graph_fields
  have hk : 4 ≤ k := by omega
  have graph := Cslib.Complexity.and_mem_NP BookThicknessTwo.bookThicknessTwo_mem_NP
    (HamiltonianCircuitRegular.hamiltonianCircuitRegular_mem_NP k hk)
  have both := Cslib.Complexity.and_mem_NP
    (ComplexityTheory.comp_mem_NP graph hg)
    (ComplexityTheory.comp_mem_NP InducedSubgraphIsomorphism.inducedSubgraphIsomorphism_mem_NP hf)
  obtain ⟨p, R, hR, hiff⟩ := both
  refine ⟨p, fun q => R q && t q.1,
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair hR
      (Cslib.Complexity.isPolyTime_fst.comp ht), fun x => ?_⟩
  simp only [Bool.and_eq_true, ← and_assoc, exists_and_right, ← hiff x]
  cases hx : BitstringEncoding.bitDecode
      (α := TriangleFreeIndependentSet.TriangleFreeIndependentSetInstance) x with
  | none => simp [independentSetPlanarRegularHamiltonianDec, hx, bad x hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    obtain ⟨hg', hf', ht'⟩ := fields x n E K hx
    simp only [independentSetPlanarRegularHamiltonianDec, Function.comp_apply,
      BookThicknessTwo.bookThicknessTwoDec, HamiltonianCircuitRegular.hamiltonianCircuitRegularDec,
      InducedSubgraphIsomorphism.inducedSubgraphIsomorphismDec,
      hx, hg', hf', Bool.and_eq_true, decide_eq_true_eq, ht']
    simpa only [and_assoc] using criteria hk n E K

end MetaMathlibExt.Complexity.NPComplete.IndependentSetPlanarRegularHamiltonian
