/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.CSPObservations
public import Mathlib.Data.Set.Basic

namespace Cslib.LTS

/-- **The traces model of CSP.** The model consists of the nonempty, prefix-closed sets of
finite words over `Event` with an optional final termination signal. In an observation list,
`some a` is the event `a` and `none` is termination. For an LTS labelled by
`Option (Option Event)`, the outer `none` is silent, and `some` lifts the observable labels.
The model represents a state `p` by the trace component of `lts.cspObservations p`.
The refinement order is reverse inclusion: the value for `p` is at most the value for `q`
exactly when every trace of `q` is a trace of `p`. Trace equivalence is refinement in both
directions, or simply equality in the model.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(author's 2005 revision, §§1.3 and 8.2)][roscoe1997concurrency] (not read; unverified). -/
@[expose] public def cspTracesModel {State Event : Type*} (lts : LTS State (Option (Option Event)))
    (p : State) : OrderDual {T : Set (List (Option Event)) //
      T.Nonempty ∧ (∀ s ∈ T, ∃ u : List Event, s = u.map some ∨ s = u.map some ++ [none]) ∧
        (∀ ⦃s t⦄, s <+: t → t ∈ T → s ∈ T)} := by
  refine ⟨(lts.cspObservations p).1.1, ?_, (fun _ ht ↦ (mem_csp_traces_iff.mp ht).1), ?_⟩
  · exact ⟨[], mem_csp_traces_iff.mpr ⟨⟨[], Or.inl rfl⟩, p, SMTr.refl lts p⟩⟩
  · intro s t h ht
    obtain ⟨hValid, q, hRun⟩ := mem_csp_traces_iff.mp ht
    apply mem_csp_traces_iff.mpr
    constructor
    · have ordinary {u : List Event} (hu : s <+: u.map some) :
          ∃ v : List Event, s = v.map some ∨ s = v.map some ++ [none] := by
        obtain ⟨v, _, hv⟩ := List.prefix_map_iff.mp hu
        exact ⟨v, Or.inl hv⟩
      rcases hValid with ⟨u, rfl | rfl⟩
      · exact ordinary h
      · by_cases hle : s.length ≤ (u.map some).length
        · exact ordinary (List.prefix_of_prefix_length_le h (List.prefix_append _ _) hle)
        · exact ⟨u, Or.inr (h.eq_of_length_le (by simpa using Nat.lt_of_not_ge hle))⟩
    · clear ht hValid
      obtain ⟨u, rfl⟩ := h
      rw [List.map_append] at hRun
      induction s generalizing p with
      | nil => exact ⟨p, SMTr.refl lts p⟩
      | cons a s ih =>
        cases hRun with
        | stepL ha hs =>
          obtain ⟨r, hr⟩ := ih _ hs
          exact ⟨r, SMTr.stepL ha hr⟩

end Cslib.LTS
