/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.SpeculativeNoninterference.SpeculativeSemantics

/-!
# Soundness of the non-speculative projection for μASM

The target concerns completed speculative runs only. It does not require progress on a
mispredicted path or assert the converse inclusion of run sets.
-/

@[expose] public section

namespace Cslib.Security.MuASM.Program

/-- For every μASM program and prediction oracle, each completed speculative run gives an
ordinary run with the same initial and final configurations and the non-speculative projection
of its trace. The projection removes rolled-back segments and all transaction markers. No
termination assumption on other initial configurations or bound on the oracle is required.

Source: ATLAS roadmap, *Speculative semantics with prediction oracles*, citing
[M. Guarnieri, B. Köpf, J. F. Morales, J. Reineke and A. Sánchez, *SPECTECTOR: Principled
Detection of Speculative Information Flows* (IEEE S&P 2020, §IV, Figure 6 and Proposition 1,
soundness direction)][guarnieri2020spectector] (not read; unverified). -/
theorem_wanted nonSpecProjection_mem_runs {R : Type*} (p : Program R) (O : PredictionOracle R)
    {σ σ' : Config R} {τ : List ExtObservation} (run : (σ, τ, σ') ∈ p.specRuns O) :
    (σ, nonSpecProjection τ, σ') ∈ p.runs

end Cslib.Security.MuASM.Program
