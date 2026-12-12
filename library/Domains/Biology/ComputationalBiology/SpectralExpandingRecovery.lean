/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.SpectralExpanding
public import Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
import Mathlib.Basic.Countable.Basic

/-!
# Spectral-Expanding in the ring sampling model

This module connects Algorithms 1–2 of Chen, Kamath, Suh and Tse, *Community Recovery in Graphs
with Locality*, ICML 2016, [arXiv:1602.03828v3](https://arxiv.org/abs/1602.03828v3), §3.1.1,
to the noisy pairwise ring law of §2.1. The exact estimator takes its spectral core to be the
first `min r n` vertices and passes the resulting estimates to the progressive and synchronous
voting stages. No label prior or sample splitting is used.

`ringObservations` is a mathematical bridge from a function defined on all model edges to the
sparse input format. Its enumeration is not counted as a sparse input procedure. The executable
work bound on already sparse parity observations is stated separately in `CSLibExt`.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.CommunityRecoveryLocality

open Cslib.Algorithms.Lean.SpectralExpanding
open MeasureTheory

/-- Emit exactly one record for each pair of ring neighbors with a nonempty sample list. The
endpoints are in increasing order. The first sample and every subsequent sample are preserved;
nonedges and unsampled edges yield no record. This enumerates potential pairs to interpret the
function-valued sample space, not to model how a supplied sparse input is ingested. -/
def ringObservations (n r : ℕ) (Y : (ringGraph n r).edgeSet → SampleList Bool) :
    List (ObservedEdge n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).filterMap fun j =>
    if hij : i < j then
      if h : (ringGraph n r).Adj i j then
        match (Y ⟨s(i, j), h⟩).toList with
        | [] => none
        | b :: bs => some ⟨i, j, hij, b, bs⟩
      else none
    else none

/-- The exact Spectral-Expanding estimate on a ring with `n` vertices and locality radius `r`
after `t` synchronous refinement rounds. Algorithm 2 acts on the first `min r n` vertices;
Algorithm 1 expands in increasing index order and refines synchronously. It uses the same
samples throughout. For `min r n > 0` the initialization chooses a unit eigenvector of the largest
eigenvalue noncomputably, not by an executable eigensolver; for `min r n = 0` the core is empty, has
no eigenvalue, and the initialization is the empty vector.
Source: Chen–Kamath–Suh–Tse, §3.1.1, Algorithms 1–2. -/
noncomputable def spectralExpanding (n r t : ℕ)
    (Y : (ringGraph n r).edgeSet → SampleList Bool) : Fin n → Bool :=
  exactEstimate (Nat.min_le_right r n) t (ringObservations n r Y)

/-- The exact estimator is measurable: the finite product of countable discrete sample-list
spaces is countable and has measurable singletons. No measurable matrix selector is assumed. -/
theorem measurable_spectralExpanding (n r t : ℕ) : Measurable (spectralExpanding n r t) := by
  have : Countable (SampleList Bool) :=
    Function.Injective.countable (f := SampleList.toList) (by
      intro x y h
      cases x
      cases y
      cases h
      rfl)
  exact measurable_of_countable _

end Domains.Biology.ComputationalBiology.CommunityRecoveryLocality
