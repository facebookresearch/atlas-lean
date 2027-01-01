/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.CSPObservations

/-!
# The failures-divergences model of CSP

The model records failures and divergences, not an independent set of traces. We derive here
that the flooded observations of any labelled transition system give an element of the model.
-/

namespace Cslib.LTS

variable {Event State : Type*} {s t : List (Option Event)} {a : Option Event}

/-- The traces of a failure set are the first components of its pairs. -/
@[expose] public def cspFailureTraces (F : Set (List (Option Event) × Set (Option Event))) :
    Set (List (Option Event)) := {s | ∃ X, (s, X) ∈ F}

/-- **The failures-divergences model of CSP.** For any alphabet `Event`, observations are ordinary
words with an optional final `none` (termination). Refusal sets may include termination and need
not be finite. A model element consists of a failure set and a divergence set satisfying:

* F1: the traces projected from failures form a nonempty, prefix-closed set;
* F2–F3: refusals are downward closed and may be enlarged by any set of events that cannot
  extend the trace;
* F4: if termination can follow a trace, all ordinary events can be refused together there;
* D1–D3: a divergent ordinary word admits every admissible continuation as a divergence,
  every divergence admits every refusal, and removing a final termination preserves divergence.

Refinement reverses inclusion in both components. The least element admits every failure and
divergence on admissible words. The denotation of an LTS state pairs its flooded failures with
its divergences (`cspFailuresDivergences`); its healthiness is derived here.

Source: [A. W. Roscoe, *The Theory and Practice of Concurrency*
(2005 revision, §8.3.1)][roscoe2005concurrency] (not read; unverified) -/
public structure CSPFailuresDivergences (Event : Type*) where
  failures : Set (List (Option Event) × Set (Option Event))
  divergences : Set (List (Option Event))
  admissible : ∀ {s}, s ∈ cspFailureTraces failures → cspAdmissible s
  nonempty : (cspFailureTraces failures).Nonempty
  prefix_closed : ∀ {s t}, s <+: t → t ∈ cspFailureTraces failures → s ∈ cspFailureTraces failures
  f2 : ∀ {s X Y}, (s, X) ∈ failures → Y ⊆ X → (s, Y) ∈ failures
  f3 : ∀ {s X Y}, (s, X) ∈ failures → (∀ a ∈ Y, s ++ [a] ∉ cspFailureTraces failures) →
    (s, X ∪ Y) ∈ failures
  f4 : ∀ {s}, s ++ [none] ∈ cspFailureTraces failures → (s, Set.range some) ∈ failures
  d1 : ∀ {u : List Event} {t}, u.map some ∈ divergences → cspAdmissible t →
    u.map some ++ t ∈ divergences
  d2 : ∀ {s X}, s ∈ divergences → (s, X) ∈ failures
  d3 : ∀ {s}, s ++ [none] ∈ divergences → s ∈ divergences

private theorem admissible_append (u : List Event) (ht : cspAdmissible t) :
    cspAdmissible (u.map some ++ t) := by
  obtain ⟨v, rfl | rfl⟩ := ht
  · exact ⟨u ++ v, .inl (List.map_append.symm)⟩
  · exact ⟨u ++ v, .inr (by rw [List.map_append, List.append_assoc])⟩

private theorem admissible_init (h : cspAdmissible (s ++ [a])) : cspAdmissible s := by
  obtain ⟨u, hu | hu⟩ := h
  · exact ⟨u.dropLast, .inl (by rw [List.map_dropLast, ← hu, List.dropLast_concat])⟩
  · exact ⟨u, .inl (by simpa using congrArg List.dropLast hu)⟩

private theorem prefix_closed_of_init {T : Set (List (Option Event))}
    (h : ∀ {s a}, s ++ [a] ∈ T → s ∈ T) (hp : s <+: t) (ht : t ∈ T) : s ∈ T := by
  obtain ⟨v, rfl⟩ := hp
  induction v using List.reverseRecOn with
  | nil => simpa using ht
  | append_singleton v b ih => exact ih (h (by rwa [List.append_assoc]))

namespace CSPFailuresDivergences

public instance instPartialOrder : PartialOrder (CSPFailuresDivergences Event) :=
  PartialOrder.lift (fun P => OrderDual.toDual (P.failures, P.divergences)) (by
    intro P Q h
    cases P; cases Q
    cases OrderDual.toDual.injective h
    rfl)

/-- Refinement is reverse containment of both failures and divergences. -/
public theorem le_iff {P Q : CSPFailuresDivergences Event} :
    P ≤ Q ↔ Q.failures ⊆ P.failures ∧ Q.divergences ⊆ P.divergences := Iff.rfl

/-- The least process admits every refusal and diverges on every admissible trace. -/
public instance instOrderBot : OrderBot (CSPFailuresDivergences Event) where
  bot := {
    failures := {f | cspAdmissible f.1}
    divergences := {s | cspAdmissible s}
    admissible := fun ⟨_, h⟩ => h
    nonempty := ⟨[], ∅, [], .inl rfl⟩
    prefix_closed := by
      intro s t hp ht
      refine prefix_closed_of_init ?_ hp ht
      rintro u a ⟨_, h⟩
      exact ⟨∅, admissible_init h⟩
    f2 := fun h _ => h
    f3 := fun h _ => h
    f4 := by rintro s ⟨_, h⟩; exact admissible_init h
    d1 := by intro u t _ ht; exact admissible_append u ht
    d2 := fun h => h
    d3 := by exact admissible_init
  }
  bot_le P := le_iff.mpr ⟨fun {_} h => P.admissible ⟨_, h⟩,
    fun {_} h => P.admissible ⟨∅, P.d2 h⟩⟩

end CSPFailuresDivergences

variable {lts : LTS State (Option (Option Event))} {p q : State}

/- If no silent path can stop, choosing one more silent step at every reachable state gives
an infinite silent execution. No finite-branching assumption is needed. -/
private theorem silent_alternative (lts : LTS State (Option (Option Event))) (q : State) :
    (∃ r, lts.τSTr q r ∧ ¬ lts.HasOutLabel r none) ∨ lts.Divergent q := by
  by_cases h : ∃ r, lts.τSTr q r ∧ ¬ lts.HasOutLabel r none
  · exact .inl h
  right
  let R := {r // lts.τSTr q r}
  have next : ∀ r : R, ∃ r' : R, lts.Tr r.val none r'.val := by
    intro r
    have hout : lts.HasOutLabel r.val none := by
      by_contra hn
      exact h ⟨r.val, r.property, hn⟩
    obtain ⟨r', hr'⟩ := hout
    exact ⟨⟨r', .tail r.property hr'⟩, hr'⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice next
  let start : R := ⟨q, .refl⟩
  refine ⟨⟨fun i => (f^[i] start).val⟩, ⟨fun _ => none⟩, ?_, rfl, fun _ => rfl⟩
  intro i
  change lts.Tr (f^[i] start).val none (f^[i + 1] start).val
  rw [Function.iterate_succ_apply']
  exact hf _

/- Every actual trace has a flooded failure, even when the endpoint is unstable. -/
private theorem failure_of_run (hs : cspAdmissible s) (hr : lts.SMTr p (s.map some) q) :
    s ∈ cspFailureTraces (lts.cspObservations p).2.2.2 := by
  refine ⟨∅, mem_csp_flooded_failures_iff.mpr ?_⟩
  obtain ⟨u, rfl | rfl⟩ := hs
  · rcases silent_alternative lts q with ⟨r, hqr, hstop⟩ | hdiv
    · have hrun := hr.comp (sMTr_τSTr_iff.mp hqr)
      rw [List.append_nil] at hrun
      refine .inl (mem_csp_failures_iff.mpr ⟨⟨u, .inl rfl⟩, r, hrun, .inr ?_⟩)
      by_cases ht : lts.HasOutLabel r (some none)
      · exact .inr ⟨ht, by simp⟩
      · exact .inl ⟨hstop, ht, by simp⟩
    · exact .inr (mem_csp_divergences_iff.mpr
        ⟨u, [], by simp, ⟨[], .inl rfl⟩, q, by rwa [List.map_map] at hr, hdiv⟩)
  · exact .inl (mem_csp_failures_iff.mpr ⟨⟨u, .inr rfl⟩, q, hr, .inl (by simp)⟩)

private theorem before_last (hr : lts.SMTr p ((s ++ [a]).map some) q) :
    ∃ r, lts.SMTr p (s.map some) r ∧ lts.HasOutLabel r (some a) := by
  induction s generalizing p with
  | nil =>
    cases hr with
    | stepL hs _ =>
      cases hs with
      | tr hpre hstep _ => exact ⟨_, sMTr_τSTr_iff.mp hpre, _, hstep⟩
  | cons b s ih =>
    cases hr with
    | stepL hb ht =>
      obtain ⟨r, hr, hout⟩ := ih ht
      exact ⟨r, .stepL hb hr, hout⟩

/- Either the last event is part of the arbitrary suffix after divergence, or it is an
ordinary event on the actual run leading to divergence. -/
private theorem divergence_init (h : s ++ [a] ∈ (lts.cspObservations p).2.1) :
    s ∈ (lts.cspObservations p).2.1 ∨ (a ≠ none ∧ s ++ [a] ∈ (lts.cspObservations p).1.1) := by
  obtain ⟨u, v, heq, hv, q, hr, hd⟩ := mem_csp_divergences_iff.mp h
  cases v using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at heq
    right
    refine ⟨fun ha => ?_, mem_csp_traces_iff.mpr ⟨⟨u, .inl heq⟩, q, ?_⟩⟩
    · have hn : none ∈ u.map some := by rw [← heq, ha]; simp
      simp at hn
    · rwa [heq, List.map_map]
  | append_singleton v b =>
    left
    rw [← List.append_assoc] at heq
    exact mem_csp_divergences_iff.mpr
      ⟨u, v, by simpa using congrArg List.dropLast heq, admissible_init hv, q, hr, hd⟩

private theorem trace_init (h : s ++ [a] ∈ cspFailureTraces (lts.cspObservations p).2.2.2) :
    s ∈ (lts.cspObservations p).2.1 ∨
      (cspAdmissible s ∧ ∃ q, lts.SMTr p (s.map some) q ∧ lts.HasOutLabel q (some a)) := by
  suffices s ∈ (lts.cspObservations p).2.1 ∨ s ++ [a] ∈ (lts.cspObservations p).1.1 by
    refine this.imp_right fun ht => ?_
    obtain ⟨hs, q, hr⟩ := mem_csp_traces_iff.mp ht
    exact ⟨admissible_init hs, before_last hr⟩
  obtain ⟨X, hX⟩ := h
  rcases mem_csp_flooded_failures_iff.mp hX with hf | hd
  · obtain ⟨hs, q, hr, _⟩ := mem_csp_failures_iff.mp hf
    exact .inr (mem_csp_traces_iff.mpr ⟨hs, q, hr⟩)
  · exact (divergence_init hd).imp_right And.right

/- F2 and F3 together: we can drop arbitrary events from a refusal set and add events
that cannot extend the observed word. -/
private theorem change_refusal {X Y : Set (Option Event)}
    (h : (s, X) ∈ (lts.cspObservations p).2.2.2)
    (hY : ∀ a ∈ Y, a ∈ X ∨ s ++ [a] ∉ cspFailureTraces (lts.cspObservations p).2.2.2) :
    (s, Y) ∈ (lts.cspObservations p).2.2.2 := by
  apply mem_csp_flooded_failures_iff.mpr
  rcases mem_csp_flooded_failures_iff.mp h with hf | hd
  · obtain ⟨hs, q, hr, hq⟩ := mem_csp_failures_iff.mp hf
    refine .inl (mem_csp_failures_iff.mpr ⟨hs, q, hr, ?_⟩)
    obtain ⟨u, rfl | rfl⟩ := hs
    · have old : ∀ a ∈ Y, lts.HasOutLabel q (some a) → a ∈ X := by
        rintro a ha ⟨r, hstep⟩
        refine (hY a ha).resolve_right (fun hn => hn (failure_of_run (q := r) ?_ ?_))
        · apply admissible_append
          cases a with
          | none => exact ⟨[], .inr rfl⟩
          | some b => exact ⟨[b], .inl rfl⟩
        · rw [List.map_append]
          exact hr.comp (.fromMTr (.single _ hstep))
      rcases hq with ht | ⟨hn, ht, hx⟩ | ⟨ht, hx⟩
      · exact .inl ht
      · exact .inr (.inl ⟨hn, ht, fun a ha hout => hx a (old a ha hout) hout⟩)
      · exact .inr (.inr ⟨ht, fun ha => hx (old none ha ht)⟩)
    · exact .inl (by simp)
  · exact .inr hd

/-- The failures-divergences denotation of a state of any LTS with silent label `none`,
termination `some none` and ordinary events `some (some a)`. Its two components are the
flooded failures and the divergences from `cspObservations`. -/
@[expose] public def cspFailuresDivergences (lts : LTS State (Option (Option Event))) (p : State) :
    CSPFailuresDivergences Event where
  failures := (lts.cspObservations p).2.2.2
  divergences := (lts.cspObservations p).2.1
  admissible := by
    rintro s ⟨X, h⟩
    rcases mem_csp_flooded_failures_iff.mp h with hf | hd
    · exact (mem_csp_failures_iff.mp hf).1
    · obtain ⟨u, v, rfl, hv, _⟩ := mem_csp_divergences_iff.mp hd
      exact admissible_append u hv
  nonempty := by exact ⟨[], failure_of_run ⟨[], .inl rfl⟩ (SMTr.refl _ _)⟩
  prefix_closed := by
    intro s t hp ht
    refine prefix_closed_of_init ?_ hp ht
    intro u a h
    rcases trace_init h with hd | ⟨hu, q, hr, _⟩
    · exact ⟨∅, mem_csp_flooded_failures_iff.mpr (.inr hd)⟩
    · exact failure_of_run hu hr
  f2 := by
    intro s X Y h hYX
    exact change_refusal h fun _ ha => .inl (hYX ha)
  f3 := by
    intro s X Y h hY
    exact change_refusal h fun a ha => ha.imp_right (hY a)
  f4 := by
    intro s h
    apply mem_csp_flooded_failures_iff.mpr
    rcases trace_init h with hd | ⟨hs, q, hr, hout⟩
    · exact .inr hd
    · exact .inl (mem_csp_failures_iff.mpr ⟨hs, q, hr, .inr (.inr ⟨hout, by simp⟩)⟩)
  d1 := by
    intro u t h ht
    obtain ⟨w, v, heq, _, q, hr, hd⟩ := mem_csp_divergences_iff.mp h
    obtain ⟨_, z, _, _, hz⟩ := List.map_eq_append_iff.mp heq
    exact mem_csp_divergences_iff.mpr ⟨w, z.map some ++ t,
      by rw [heq, hz, List.append_assoc], admissible_append z ht, q, hr, hd⟩
  d2 := fun h => mem_csp_flooded_failures_iff.mpr (.inr h)
  d3 := by
    intro s h
    exact (divergence_init h).resolve_right fun h' => h'.1 rfl

end Cslib.LTS
