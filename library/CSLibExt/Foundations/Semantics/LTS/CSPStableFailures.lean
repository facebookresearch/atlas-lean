/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.CSPTracesModel

/-!
# The stable failures model of CSP

The model records finite traces and stable failures as two separate components, because a trace
may carry no failure: a process that can only repeat a silent step has the empty trace and no
failure. We derive here that the traces and failures of any state of a labelled transition system
form an element of the model.
-/

namespace Cslib.LTS

variable {Event State : Type*}

/-- **The stable failures model of CSP.** For any alphabet `Event`, observations are ordinary
words with an optional final `none` (termination). Refusal sets are arbitrary subsets of
`Option Event`: they may contain termination and need not be finite. A model element consists of
a trace set and a failure set satisfying:

* T1: the traces are observations and form a nonempty, prefix-closed set;
* T2: the first component of every failure is a trace, hence an observation;
* F2: a refusal set of a failure may be replaced by any subset;
* F3: a refusal set of a failure may be enlarged by any set of events none of which extends the
  first component to a trace;
* F4: if a trace ends with termination, all ordinary events can be refused together just before
  that termination;
* T3: a trace that ends with termination admits every refusal set.

Refinement `P ≤ Q` is reverse inclusion in both components (`CSPStableFailures.le_iff`). A state
of a labelled transition system is represented by its traces and its failures
(`cspStableFailures`); that this pair satisfies the conditions is derived here.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(2005 revision, §8.4)][roscoe2005concurrency] (not read; unverified) -/
@[ext]
public structure CSPStableFailures (Event : Type*) where
  /-- The finite traces, with `none` for termination. -/
  traces : Set (List (Option Event))
  /-- The stable failures: pairs of a trace and a set of events that can be refused after it. -/
  failures : Set (List (Option Event) × Set (Option Event))
  admissible : ∀ {s}, s ∈ traces → cspAdmissible s
  nonempty : traces.Nonempty
  prefix_closed : ∀ {s t}, s <+: t → t ∈ traces → s ∈ traces
  t2 : ∀ {s X}, (s, X) ∈ failures → s ∈ traces
  f2 : ∀ {s X Y}, (s, X) ∈ failures → Y ⊆ X → (s, Y) ∈ failures
  f3 : ∀ {s X Y}, (s, X) ∈ failures → (∀ a ∈ Y, s ++ [a] ∉ traces) → (s, X ∪ Y) ∈ failures
  f4 : ∀ {s}, s ++ [none] ∈ traces → (s, Set.range some) ∈ failures
  t3 : ∀ {s X}, s ++ [none] ∈ traces → (s ++ [none], X) ∈ failures

namespace CSPStableFailures

public instance instPartialOrder : PartialOrder (CSPStableFailures Event) :=
  PartialOrder.lift (fun P => OrderDual.toDual (P.traces, P.failures)) fun _ _ h =>
    have h := Prod.ext_iff.mp (OrderDual.toDual.injective h)
    CSPStableFailures.ext h.1 h.2

/-- Refinement in the stable failures model is reverse inclusion of both traces and failures. -/
public theorem le_iff {P Q : CSPStableFailures Event} :
    P ≤ Q ↔ Q.traces ⊆ P.traces ∧ Q.failures ⊆ P.failures := Iff.rfl

end CSPStableFailures

variable {lts : LTS State (Option (Option Event))} {p q : State} {s : List (Option Event)}

/- An ordinary trace extends by any visible label offered at a state that it reaches. -/
private theorem trace_concat {u : List Event} {a : Option Event}
    (hr : lts.SMTr p ((u.map some).map some) q) (ha : lts.HasOutLabel q (some a)) :
    u.map some ++ [a] ∈ (lts.cspObservations p).1.1 := by
  obtain ⟨r, hstep⟩ := ha
  refine mem_csp_traces_iff.mpr ⟨?_, r, ?_⟩
  · cases a with
    | none => exact ⟨u, .inr rfl⟩
    | some b => exact ⟨u ++ [b], .inl (by simp)⟩
  · rw [List.map_append]
    exact hr.comp (.fromMTr (.single _ hstep))

/- A saturated run whose last label is visible passes, just before it, through a state offering
that label. The proof follows the private lemma `before_last` of
`CSLibExt.Foundations.Semantics.LTS.CSPFailuresDivergences`. -/
private theorem offers_last {a : Option Event} (hr : lts.SMTr p ((s ++ [a]).map some) q) :
    ∃ r, lts.SMTr p (s.map some) r ∧ lts.HasOutLabel r (some a) := by
  induction s generalizing p with
  | nil =>
    obtain _ | ⟨_ | ⟨hpre, hstep, _⟩, _⟩ := hr
    exact ⟨_, sMTr_τSTr_iff.mp hpre, _, hstep⟩
  | cons b s ih =>
    obtain _ | ⟨hb, hr⟩ := hr
    obtain ⟨r, hr, hout⟩ := ih hr
    exact ⟨r, .stepL hb hr, hout⟩

/-- The stable failures denotation of a state of any LTS with silent label `none`, termination
`some none` and ordinary events `some (some a)`. Its two components are the traces and the
failures from `cspObservations`, with nothing added after a divergence. -/
@[expose] public def cspStableFailures (lts : LTS State (Option (Option Event))) (p : State) :
    CSPStableFailures Event where
  traces := (lts.cspObservations p).1.1
  failures := (lts.cspObservations p).1.2
  admissible := fun hs => (OrderDual.ofDual (lts.cspTracesModel p)).property.2.1 _ hs
  nonempty := (OrderDual.ofDual (lts.cspTracesModel p)).property.1
  prefix_closed := fun hst ht => (OrderDual.ofDual (lts.cspTracesModel p)).property.2.2 hst ht
  t2 := by
    intro s X h
    obtain ⟨hs, q, hr, _⟩ := mem_csp_failures_iff.mp h
    exact mem_csp_traces_iff.mpr ⟨hs, q, hr⟩
  f2 := by
    intro s X Y h hYX
    obtain ⟨hs, q, hr, hq⟩ := mem_csp_failures_iff.mp h
    exact mem_csp_failures_iff.mpr ⟨hs, q, hr, hq.imp_right <| Or.imp
      (fun ⟨hn, ht, hX⟩ => ⟨hn, ht, fun a ha => hX a (hYX ha)⟩)
      (fun ⟨ht, hX⟩ => ⟨ht, fun ha => hX (hYX ha)⟩)⟩
  f3 := by
    intro s X Y h hY
    obtain ⟨hs, q, hr, hq⟩ := mem_csp_failures_iff.mp h
    refine mem_csp_failures_iff.mpr ⟨hs, q, hr, ?_⟩
    obtain ⟨u, rfl | rfl⟩ := hs
    · exact hq.imp_right <| Or.imp
        (fun ⟨hn, ht, hX⟩ => ⟨hn, ht, fun a ha hout =>
          ha.elim (fun ha => hX a ha hout) (fun ha => hY a ha (trace_concat hr hout))⟩)
        (fun ⟨ht, hX⟩ => ⟨ht, fun ha => ha.elim hX fun ha => hY none ha (trace_concat hr ht)⟩)
    · exact .inl (by simp)
  f4 := by
    intro s h
    have hs := (OrderDual.ofDual (lts.cspTracesModel p)).property.2.2 (s.prefix_append _) h
    obtain ⟨_, q, hr⟩ := mem_csp_traces_iff.mp h
    obtain ⟨r, hr, ht⟩ := offers_last hr
    exact mem_csp_failures_iff.mpr
      ⟨(mem_csp_traces_iff.mp hs).1, r, hr, .inr (.inr ⟨ht, by simp⟩)⟩
  t3 := by
    intro s X h
    obtain ⟨hs, q, hr⟩ := mem_csp_traces_iff.mp h
    exact mem_csp_failures_iff.mpr ⟨hs, q, hr, .inl (by simp)⟩

end Cslib.LTS
