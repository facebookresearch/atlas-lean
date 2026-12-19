/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ControlTheory.Hybrid.ClosedDomainSwitching

/-!
# Tests for the domain condition at switching times

* On a closed segment of positive length with a closed domain, the switching state lies in the
  domain.
* Some execution of an automaton with closed domains leaves its domain for an instant.
* The open domain of the one-dimensional example, built explicitly, is not closed.
-/

namespace MathlibExtTest.ControlTheory.Hybrid.ClosedDomainSwitching

open Set _root_.ControlTheory.Hybrid

/-- On a closed segment of positive length with a closed domain, the switching state lies in the
domain. -/
example {Q : Type*} {n : ℕ} {N : WithTop ℕ} (H : Automaton Q n) (tr : Trajectory Q n N)
    (hex : H.IsExecution tr) (i : {i : ℕ // (i : WithTop ℕ) ≤ N}) (b : ℝ)
    (hcl : IsClosed (H.domain (tr.mode i (tr.time.interval i).start)))
    (hc : (tr.time.interval i).rightClosed) (hb : (tr.time.interval i).stop = b)
    (hlt : (tr.time.interval i).start < b) : tr.state i b ∈ H.domain (tr.mode i b) :=
  (execution_domain_at_switching_times.1 H tr hex i b hcl hc hb hlt).1

/-- Some execution of an automaton with closed domains leaves its domain for an instant. -/
example : ∃ (H : Automaton Unit 1) (tr : Trajectory Unit 1 2), (∀ q, IsClosed (H.domain q)) ∧
    H.IsExecution tr ∧ ∃ i : {i : ℕ // (i : WithTop ℕ) ≤ (2 : WithTop ℕ)},
      tr.state i (tr.time.interval i).start ∉ H.domain (tr.mode i (tr.time.interval i).start) := by
  obtain ⟨H, tr, hcl, hex, i, -, -, -, -, hout⟩ := execution_domain_at_switching_times.{0}.2.2.1
  exact ⟨H, tr, hcl, hex, i, hout⟩

/-- The open domain of the one-dimensional example, built explicitly, is not closed. -/
example : ¬ IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 < 1} := by
  let H : Automaton Unit 1 :=
    { field := fun _ _ => EuclideanSpace.single 0 1
      locallyLipschitz := fun _ => (LipschitzWith.const _).locallyLipschitz
      init := {((), 0)}
      domain := fun _ => {x | x 0 < 1}
      edges := {((), ())}
      guard := fun _ => {EuclideanSpace.single 0 1}
      reset := fun _ _ => {0} }
  exact (execution_domain_at_switching_times.{0}.2.2.2.1 H (fun _ _ => rfl) (fun _ => rfl) rfl
    (fun _ => rfl) (fun _ _ => rfl) rfl).1

end MathlibExtTest.ControlTheory.Hybrid.ClosedDomainSwitching
