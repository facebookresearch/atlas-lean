/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.FullyOpenNetworks

/-!
# Multistationarity of fully open networks with one non-flow reaction
-/

@[expose] public section

namespace WantedExt.Biology.FullyOpenNetworksWanted

open Domains.Biology.Dynamics.FullyOpenNetworks
open MathlibExt.Biology.Dynamics.ComplexBalanced

/-- **Multistationarity of fully open networks with one non-flow reaction.** In a finite fully
open mass-action system whose only non-flow reaction is `a → b`, some positive rates give two
distinct positive steady states iff the sum of the reactant coefficients over species with
`a i < b i` exceeds one. For a reversible pair, either direction can meet this threshold.
Whenever multistationarity is possible in these cases, it is possible with both states
nondegenerate.

Among these one-reaction systems, minimality for multistationarity under embedding among fully
open networks holds exactly for irreversible `p X → q X` with `1 < p < q` and irreversible
`X + Y → p X + q Y` with `1 < p` and `1 < q`, on just the displayed species. Containing such
an atom is equivalent to nondegenerate multistationarity in the one-reaction case and suffices
for multistationarity without any bound on the number of reactions.

Source: [B. Joshi, *Complete characterization by multistationarity of fully open networks
with one non-flow reaction* (arXiv:1207.6018, Theorems 4.1, 4.13 and
4.14)][joshi2013multistationarity] (not read; unverified) -/
theorem_wanted multistationarity_of_one_nonflow {S ρ : Type*} [Fintype S] [Fintype ρ]
    [DecidableEq S] (N : ReactionNetwork S ρ) (hopen : IsFullyOpen N) :
    (∀ (a b : S → ℕ) (rev : Bool), HasOneNonFlow N a b rev →
      (AdmitsMultistationarity N false ↔
        1 < ∑ i with a i < b i, a i ∨ (rev = true ∧ 1 < ∑ i with b i < a i, b i)) ∧
      (AdmitsMultistationarity N false → AdmitsMultistationarity N true) ∧
      (IsCFSTRAtom N false ↔ rev = false ∧ IsAtomForm a b) ∧
      (HasEmbeddedAtom N ↔ AdmitsMultistationarity N true)) ∧
    (HasEmbeddedAtom N → AdmitsMultistationarity N false)

end WantedExt.Biology.FullyOpenNetworksWanted
