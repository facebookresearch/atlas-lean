/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.SpeculativeNoninterference.SpeculativeSemantics

/-!
# Speculative noninterference for μASM

We compare speculative traces for inputs that agree on the public locations and have
ordinary runs with a common trace. Each run starts in an initial configuration. The final
configurations need not agree, and the program need not terminate on other inputs.
-/

@[expose] public section

namespace Cslib.Security.MuASM

/-- A μASM program satisfies speculative noninterference for a prediction oracle $O$ and a security
policy $P$ if any two initial configurations that agree on $P$ and have the same non-speculative
trace also have equal speculative traces under $O$. Two initial configurations have the same
non-speculative trace when each has an ordinary run and the two runs emit the same trace; for a
terminating program this is equality of its trace function. The policy is a finite set of public
locations. Each location is either a register, which may be the program counter, or a memory
address indexed by a natural number. An input with no completed speculative run has trace
$\bot$, distinct from every completed trace, including the empty list.

Source: ATLAS roadmap, *Speculative noninterference*, citing
[M. Guarnieri, B. Köpf, J. F. Morales, J. Reineke and A. Sánchez, *SPECTECTOR: Principled
Detection of Speculative Information Flows* (IEEE S&P 2020, §V-A and §V-B,
Definition 1)][guarnieri2020spectector] (not read; unverified). -/
def Program.SpeculativeNoninterference {R : Type*} (p : Program R) (O : PredictionOracle R)
    (P : Finset (Reg R ⊕ ℕ)) : Prop :=
  ∀ ⦃σ σ' : Config R⦄ ⦃τ : List Observation⦄ ⦃s s' : Config R⦄,
    (σ, τ, s) ∈ p.runs → (σ', τ, s') ∈ p.runs →
    Set.EqOn (Sum.elim σ.read σ.mem) (Sum.elim σ'.read σ'.mem) P →
    p.specTrace O σ = p.specTrace O σ'

end Cslib.Security.MuASM
