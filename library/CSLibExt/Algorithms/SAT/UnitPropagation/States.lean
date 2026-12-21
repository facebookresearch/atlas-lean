/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.SAT.UnitPropagation.StatesDefs
import CSLibExt.Algorithms.SAT.CDCL.Basic
import Mathlib.Data.List.Nodup

/-!
# Unit resolution characterizes exhaustive propagation

A reachable trail certifies the unit derivability of each assignment, starting at its recorded
level. Conversely, at a conflict-free saturation point, every derived unit is on the trail:
resolving against a true unit only removes a false literal. The saturation point before each
decision thus determines all the assignments through the preceding level.
-/

namespace MathlibExt.Logic.UnitResolutionSATStatesWanted

open Cslib.Logic.LegacyPL Cslib.Algorithms.SAT.CDCL

variable {F : CNF} {C : CNFClause} {l : Literal} {S : SATState} {i : Nat} {τ : Trail}

/-! ### Eliminating falsified literals -/

private theorem resolveUnit (hC : UnitDerivable F C) (hl : l ∈ C)
    (hu : Derives F (complement l)) :
    UnitDerivable F (resolveOn l C [complement l]).eraseDups := by
  obtain ⟨x, _ | _⟩ := l
  · exact .resolve x _ _ hu hC (by simp [complement]) hl (.inl rfl)
  · exact .resolve x _ _ hC hu hl (by simp [complement]) (.inr rfl)

-- Resolving away one literal strictly decreases the number of distinct literals, even
-- for input clauses with repetitions. Only the empty and singleton cases need list equality.
private theorem reduceClause {K : CNFClause} (small : K.length ≤ 1)
    (hC : UnitDerivable F C.eraseDups) (hsub : K ⊆ C)
    (hrest : ∀ q ∈ C, q ∉ K → Derives F (complement q)) : UnitDerivable F K := by
  induction hn : C.toFinset.card using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    subst n
    by_cases h : C ⊆ K
    · suffices C.eraseDups = K by rwa [this] at hC
      match K with
      | [] =>
        rw [List.eq_nil_iff_forall_not_mem]
        exact fun q hq => List.not_mem_nil (h (List.mem_eraseDups.mp hq))
      | [a] =>
        cases C with
        | nil => exact (List.not_mem_nil (hsub (List.mem_singleton_self a))).elim
        | cons b C =>
          have hb := List.mem_singleton.mp (h List.mem_cons_self)
          subst b
          rw [List.eraseDups_cons]
          have hempty : C.filter (fun q => !(q == a)) = [] := by
            refine List.filter_eq_nil_iff.mpr fun q hq => ?_
            simp [List.mem_singleton.mp (h (List.mem_cons_of_mem a hq))]
          rw [hempty, List.eraseDups_nil]
      | _ :: _ :: _ => simp at small
    · have hex : ∃ p ∈ C, p ∉ K := by
        by_contra! hn
        exact h fun _ hq => hn _ hq
      obtain ⟨p, hp, hpK⟩ := hex
      let D := resolveOn p C.eraseDups [complement p]
      have hD : UnitDerivable F D.eraseDups :=
        resolveUnit hC (List.mem_eraseDups.mpr hp) (hrest p hp hpK)
      have mem (q : Literal) : q ∈ D ↔ q ∈ C ∧ q ≠ p := by
        simp [D, mem_resolveOn, List.mem_eraseDups, complement]
      have hlt : D.toFinset ⊂ C.toFinset := by
        refine ⟨fun q hq => List.mem_toFinset.mpr ((mem q).mp (List.mem_toFinset.mp hq)).1,
          fun hs => ?_⟩
        exact ((mem p).mp (List.mem_toFinset.mp (hs (List.mem_toFinset.mpr hp)))).2 rfl
      refine ih _ (Finset.card_lt_card hlt) hD ?_ ?_ rfl
      · exact fun q hq => (mem q).mpr ⟨hsub hq, fun he => hpK (he ▸ hq)⟩
      · exact fun q hq => hrest q ((mem q).mp hq).1

/-- A clause yields a unit if it contains that literal and unit resolution derives the
complement of each distinct alternative. -/
public theorem Derives.of_clause (hC : C ∈ F) (hl : l ∈ C)
    (hrest : ∀ q ∈ C, q ≠ l → Derives F (complement q)) : Derives F l := by
  apply reduceClause (K := [l]) (by simp) (.initial C hC) (by simpa using hl)
  simpa using hrest

/-- A clause whose literals all have unit-derivable complements gives a unit refutation. -/
public theorem OneInconsistent.of_clause (hC : C ∈ F)
    (hrest : ∀ q ∈ C, Derives F (complement q)) : OneInconsistent F :=
  reduceClause (K := []) (by simp) (.initial C hC) (by simp) fun q hq _ => hrest q hq

/-! ### Reachability invariants -/

private theorem Reaches.layout (h : Reaches S i τ) :
    τ.Pairwise (fun e f => e.literal.1 ≠ f.literal.1) ∧
    τ.Pairwise (fun e f => e.level ≤ f.level) ∧ (∀ e ∈ τ, e.level ≤ i) := by
  have extend {t : Trail} {m n : Nat} {p : Literal} (hmn : m ≤ n)
      (hf : t.unassigned p.1)
      (ht : t.Pairwise (fun e f => e.literal.1 ≠ f.literal.1) ∧
        t.Pairwise (fun e f => e.level ≤ f.level) ∧ (∀ e ∈ t, e.level ≤ m)) :
      (t ++ [Entry.mk p n]).Pairwise (fun e f => e.literal.1 ≠ f.literal.1) ∧
      (t ++ [Entry.mk p n]).Pairwise (fun e f => e.level ≤ f.level) ∧
      (∀ e ∈ t ++ [Entry.mk p n], e.level ≤ n) := by
    have hb : ∀ e ∈ t, e.level ≤ n := fun e he => (ht.2.2 e he).trans hmn
    refine ⟨List.pairwise_append.mpr ⟨ht.1, by simp, ?_⟩,
      List.pairwise_append.mpr ⟨ht.2.1, by simp, ?_⟩, ?_⟩
    · simpa [Trail.unassigned] using hf
    · simpa using hb
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hb e he
      · rw [List.mem_singleton.mp he]
  induction h with
  | start => simp
  | propagate _ _ _ _ _ hp ih => exact extend le_rfl hp.1 ih
  | decide _ _ _ _ _ hf ih => exact extend (Nat.le_succ _) hf ih

private theorem Reaches.entry_eq (h : Reaches S i τ) {e f : Entry} (he : e ∈ τ) (hf : f ∈ τ)
    (hx : e.literal.1 = f.literal.1) : e = f := by
  have nd : (τ.map fun a => a.literal.1).Nodup := List.pairwise_map.mpr h.layout.1
  exact List.inj_on_of_nodup_map nd he hf hx

private theorem Reaches.lookup (h : Reaches S i τ) {e : Entry} (he : e ∈ τ) :
    τ.variableLevel e.literal.1 = some e.level := by
  unfold Trail.variableLevel
  cases hfind : τ.find? (fun a => a.literal.1 == e.literal.1) with
  | none => exact (List.find?_eq_none.mp hfind e he (by simp)).elim
  | some a =>
    have hx := List.find?_some hfind
    have ha := h.entry_eq (List.mem_of_find?_eq_some hfind) he (eq_of_beq hx)
    rw [ha, Option.map_some]

private theorem status (τ : Trail) (l : Literal) :
    τ.trueOn l ∨ τ.falseOn l ∨ τ.unassigned l.1 := by
  by_cases hu : τ.unassigned l.1
  · exact .inr (.inr hu)
  unfold Trail.unassigned at hu
  push Not at hu
  obtain ⟨e, he, hx⟩ := hu
  by_cases hb : e.literal.2 = l.2
  · exact .inl ⟨e, he, Prod.ext hx hb⟩
  · exact .inr (.inl ⟨e, he, Prod.ext hx (Bool.eq_not_of_ne hb)⟩)

private theorem Reaches.noClash (h : Reaches S i τ) (l : Literal) :
    ¬ (τ.trueOn l ∧ τ.falseOn l) := by
  rintro ⟨⟨e, he, rfl⟩, f, hf, hfl⟩
  have hx := congrArg Prod.fst hfl
  have hef := h.entry_eq hf he hx
  subst f
  have hb := congrArg Prod.snd hfl.symm
  exact Bool.not_ne_self _ hb

/-- A decision already taken occurs at its prescribed level on every reachable trail. -/
public theorem Reaches.decision_mem (h : Reaches S i τ) (j : Fin S.decisions.length)
    (hj : j.val < i) : ⟨S.decisions[j], j.val + 1⟩ ∈ τ := by
  induction h with
  | start => omega
  | propagate _ _ _ _ _ _ ih => exact List.mem_append_left _ (ih hj)
  | decide k _ _ _ _ _ ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact List.mem_append_left _ (ih hlt)
    · obtain rfl := Fin.ext heq
      simp

/-- Every reachable entry has a unit derivation from each prefix containing its level. -/
public theorem Reaches.derives (h : Reaches S i τ) {m : Nat} {e : Entry} (he : e ∈ τ)
    (hm : e.level ≤ m) : Derives (S.prefix m).formula e.literal := by
  induction h generalizing e with
  | start => simp at he
  | propagate i t p ht _ hp ih =>
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih he hm
    obtain ⟨_, D, hD, hpD, hr⟩ := hp
    refine Derives.of_clause (List.mem_append_left _ hD) hpD fun q hq hne => ?_
    obtain ⟨a, ha, hqa⟩ := hr q hq hne
    rw [← hqa]
    exact ih ha ((ht.layout.2.2 a ha).trans hm)
  | decide j t _ _ _ _ ih =>
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact ih he hm
    have hj : S.decisions[j] ∈ S.decisions.take m :=
      List.mem_take_iff_getElem.mpr ⟨j.val, lt_min hm j.isLt, rfl⟩
    exact UnitDerivable.initial [S.decisions[j]]
      (List.mem_append_right _ (List.mem_map_of_mem hj))

/-- A conflict on any reachable trail refutes the current prefix by unit resolution. -/
public theorem Reaches.inconsistent_of_conflict (h : Reaches S i τ)
    (hc : Conflict (S.input ++ S.learned) τ) : OneInconsistent (S.prefix i).formula := by
  obtain ⟨D, hD, hr⟩ := hc
  refine OneInconsistent.of_clause (List.mem_append_left _ hD) fun q hq => ?_
  obtain ⟨e, he, heq⟩ := hr q hq
  rw [← heq]
  exact h.derives he (h.layout.2.2 e he)

/-! ### Completeness at a saturation point -/

-- The invariant for a derived clause is an implication for each candidate last literal.
-- It also applies to the empty clause, which would force both polarities of any variable.
private theorem Reaches.closed (h : Reaches S i τ) (hc : ¬ Conflict (S.input ++ S.learned) τ)
    (hs : Saturated (S.input ++ S.learned) τ) (hC : UnitDerivable (S.prefix i).formula C)
    (l : Literal) (hr : ∀ q ∈ C, q ≠ l → τ.falseOn q) : τ.trueOn l := by
  induction hC generalizing l with
  | initial D hD =>
    simp only [List.mem_eraseDups] at hr
    rcases List.mem_append.mp hD with hD | hD
    · have hm : l ∈ D := by
        by_contra hnot
        exact hc ⟨D, hD, fun q hq => hr q hq (fun he => hnot (he ▸ hq))⟩
      rcases status τ l with ht | hf | hu
      · exact ht
      · refine (hc ⟨D, hD, fun q hq => ?_⟩).elim
        by_cases he : q = l
        · exact he.symm ▸ hf
        · exact hr q hq he
      · exact (hs l ⟨hu, D, hD, hm, hr⟩).elim
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hD
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hp
      have ht : τ.trueOn S.decisions[j] :=
        ⟨_, h.decision_mem ⟨j, (lt_min_iff.mp hj).2⟩ (lt_min_iff.mp hj).1, rfl⟩
      by_cases he : S.decisions[j] = l
      · exact he ▸ ht
      · exact (h.noClash _ ⟨ht, hr _ List.mem_cons_self he⟩).elim
  | resolve x D E _ _ _ _ hunit ihD ihE =>
    rcases hunit with rfl | rfl
    · have ht := ihD (x, true) (by simp)
      apply ihE l
      intro q hq hn
      by_cases he : q = (x, false)
      · subst q
        exact ht
      exact hr q (List.mem_eraseDups.mpr (CNFClause.mem_resolvent.mpr (.inr ⟨hq, he⟩))) hn
    · have ht := ihE (x, false) (by simp)
      apply ihD l
      intro q hq hn
      by_cases he : q = (x, true)
      · subst q
        exact ht
      exact hr q (List.mem_eraseDups.mpr (CNFClause.mem_resolvent.mpr (.inl ⟨hq, he⟩))) hn

/-- A conflict-free saturated reachable trail rules out a unit refutation at its level. -/
public theorem Reaches.oneConsistent (h : Reaches S i τ)
    (hc : ¬ Conflict (S.input ++ S.learned) τ) (hs : Saturated (S.input ++ S.learned) τ) :
    OneConsistent (S.prefix i).formula := by
  intro hnil
  have hall (l : Literal) := h.closed hc hs (C := []) hnil l (by simp)
  exact h.noClash (0, true) ⟨hall _, hall _⟩

/-- Unit resolution cannot derive a literal missing from a conflict-free saturated reachable
trail at the current prefix. -/
public theorem Reaches.trueOn_of_derives (h : Reaches S i τ)
    (hc : ¬ Conflict (S.input ++ S.learned) τ) (hs : Saturated (S.input ++ S.learned) τ)
    (hd : Derives (S.prefix i).formula l) : τ.trueOn l :=
  h.closed hc hs hd l (by simp)

-- Only a decision crosses a level boundary. At that step the preceding trail is saturated
-- and conflict-free; subsequent extensions preserve the entries witnessing completeness.
private theorem Reaches.complete (h : Reaches S i τ) {m : Nat} (hm : m ≤ i)
    (hend : m = i → ¬ Conflict (S.input ++ S.learned) τ ∧ Saturated (S.input ++ S.learned) τ)
    (hd : Derives (S.prefix m).formula l) : ∃ e ∈ τ, e.literal = l ∧ e.level ≤ m := by
  suffices earlier : ∀ {j t}, Reaches S j t → m < j →
      ∃ e ∈ t, e.literal = l ∧ e.level ≤ m by
    rcases hm.eq_or_lt with rfl | hlt
    · obtain ⟨hc, hs⟩ := hend rfl
      obtain ⟨e, he, hel⟩ := h.trueOn_of_derives hc hs hd
      exact ⟨e, he, hel, h.layout.2.2 e he⟩
    · exact earlier h hlt
  intro j t ht hlt
  induction ht with
  | start => omega
  | propagate _ _ _ _ _ _ ih =>
    obtain ⟨e, he, her⟩ := ih hlt
    exact ⟨e, List.mem_append_left _ he, her⟩
  | decide k t hk hc hs _ ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hlt | rfl
    · obtain ⟨e, he, her⟩ := ih hlt
      exact ⟨e, List.mem_append_left _ he, her⟩
    · obtain ⟨e, he, hel⟩ := hk.trueOn_of_derives hc hs hd
      exact ⟨e, List.mem_append_left _ he, hel, hk.layout.2.2 e he⟩

/-! ### Normal states -/

/-- Before a pending decision in a normal state, no reachable trail has a conflict or
assigns the pending variable, even if propagation is still possible. -/
public theorem Reaches.before_decision (hn : S.normal) {j : Fin S.decisions.length}
    (h : Reaches S j.val τ) :
    ¬ Conflict (S.input ++ S.learned) τ ∧ τ.unassigned S.decisions[j].1 := by
  obtain ⟨hcons, hpos, hneg⟩ := hn j
  refine ⟨fun hc => hcons (h.inconsistent_of_conflict hc), ?_⟩
  rcases status τ S.decisions[j] with ht | hf | hu
  · obtain ⟨e, he, heq⟩ := ht
    exact (hpos (heq ▸ h.derives he (h.layout.2.2 e he))).elim
  · obtain ⟨e, he, heq⟩ := hf
    exact (hneg (heq ▸ h.derives he (h.layout.2.2 e he))).elim
  · exact hu

private theorem Reaches.level_le (h : Reaches S i τ) : i ≤ S.decisions.length := by
  induction h with
  | start => exact Nat.zero_le _
  | propagate _ _ _ _ _ _ ih => exact ih
  | decide j _ _ _ _ _ _ => exact j.isLt

/-- A normal state admits a terminal reachable trail. -/
public theorem SATState.normal.exists_assignmentTrail (hn : S.normal) :
    ∃ i τ, AssignmentTrail S i τ := by
  -- Count free variables of the full formula so even decisions absent from the database
  -- strictly decrease the measure.
  let free (t : Trail) := S.formula.vars \ (t.map fun e => e.literal.1).toFinset
  suffices finish : ∀ {i t}, Reaches S i t → ∃ j u, AssignmentTrail S j u from
    finish .start
  intro i t h
  induction hnfree : (free t).card using Nat.strong_induction_on generalizing i t with
  | _ n ih =>
    subst n
    have step {p : Literal} {j : Nat} (hx : p.1 ∈ S.formula.vars) (hu : t.unassigned p.1)
        (hr : Reaches S j (t ++ [⟨p, j⟩])) : ∃ k u, AssignmentTrail S k u := by
      have hsub : free (t ++ [⟨p, j⟩]) ⊂ free t := by
        constructor
        · intro x hmem
          obtain ⟨hvar, hnot⟩ := Finset.mem_sdiff.mp hmem
          refine Finset.mem_sdiff.mpr ⟨hvar, fun hprev => hnot ?_⟩
          rw [List.map_append]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hprev))
        · intro hback
          have hm : p.1 ∈ free t := by
            refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
            simpa [Trail.unassigned] using hu
          exact (Finset.mem_sdiff.mp (hback hm)).2 (by simp)
      exact ih _ (Finset.card_lt_card hsub) hr rfl
    by_cases hc : Conflict (S.input ++ S.learned) t
    · exact ⟨i, t, h, .inl hc⟩
    by_cases hs : Saturated (S.input ++ S.learned) t
    · rcases h.level_le.eq_or_lt with he | hlt
      · exact ⟨i, t, h, .inr ⟨he, hs⟩⟩
      let j : Fin S.decisions.length := ⟨i, hlt⟩
      have hu := (h.before_decision hn (j := j)).2
      refine step ?_ hu (.decide j t h hc hs hu)
      exact CNF.mem_vars.mpr ⟨[S.decisions[j]], List.mem_append_right _
        (List.mem_map_of_mem (List.getElem_mem hlt)), _, List.mem_cons_self⟩
    · unfold Saturated at hs
      push Not at hs
      obtain ⟨p, hp⟩ := hs
      refine step ?_ hp.1 (.propagate i t p h hc hp)
      obtain ⟨_, D, hD, hpD, _⟩ := hp
      exact CNF.mem_vars.mpr ⟨D, List.mem_append_left _ hD, p.2, hpD⟩

/-- In a terminal run, the entries through any 1-consistent level are exactly the literals
derived by unit resolution from that decision prefix. -/
public theorem AssignmentTrail.prefix_iff (ha : AssignmentTrail S i τ) {m : Nat} (hm : m ≤ i)
    (hcons : OneConsistent (S.prefix m).formula) (l : Literal) :
    (∃ e ∈ τ, e.literal = l ∧ e.level ≤ m) ↔ Derives (S.prefix m).formula l := by
  constructor
  · rintro ⟨e, he, rfl, hle⟩
    exact ha.1.derives he hle
  · refine ha.1.complete hm ?_
    rintro rfl
    have hc : ¬ Conflict (S.input ++ S.learned) τ :=
      fun h => hcons (ha.1.inconsistent_of_conflict h)
    exact ⟨hc, (ha.2.resolve_left hc).2⟩

/-- Every terminal reachable trail of a normal state has the specified assignment, level,
conflict and prefix properties. -/
public theorem AssignmentTrail.properties (ha : AssignmentTrail S i τ) (hn : S.normal) :
    TrailProperties S i τ := by
  have h := ha.1
  have hlen : i = S.decisions.length := by
    rcases h.level_le.eq_or_lt with he | hlt
    · exact he
    exact (ha.2.resolve_left (h.before_decision hn (j := ⟨i, hlt⟩)).1).1
  have hprev (m : Nat) (hm : m < i) : OneConsistent (S.prefix m).formula :=
    (hn ⟨m, hm.trans_le h.level_le⟩).1
  refine {
    completedLevels := hlen
    uniqueVariables := h.layout.1
    orderedLevels := h.layout.2.1
    boundedLevels := h.layout.2.2
    assignedLevel := fun _ he => h.lookup he
    sharedLevel := fun _ => rfl
    literalStatus := fun l => ⟨status τ l, h.noClash l⟩
    decisionsTrue := fun j => h.decision_mem j (hlen.symm ▸ j.isLt)
    conflictExactly := ?_
    earlierConsistent := hprev
    prefixCorrespondence := fun _ hm => ha.prefix_iff hm
    leastLevel := ?_ }
  · have he : (S.prefix i).formula = S.formula := by
      simp [SATState.prefix, hlen]
    rw [← he]
    refine ⟨h.inconsistent_of_conflict, fun hu => ?_⟩
    by_contra hc
    exact h.oneConsistent hc (ha.2.resolve_left hc).2 hu
  · intro e he hcons
    have hbound := h.layout.2.2 e he
    refine ⟨⟨hbound.trans h.level_le, (ha.prefix_iff hbound hcons _).mp ⟨e, he, rfl, le_rfl⟩⟩,
      ?_⟩
    intro m hm
    by_contra! hlt
    have hmi := hlt.trans_le hbound
    obtain ⟨f, hf, hfe, hfm⟩ := (ha.prefix_iff hmi.le (hprev m hmi) _).mpr hm.2
    have heq := h.entry_eq hf he (congrArg Prod.fst hfe)
    exact (not_le_of_gt hlt) (heq ▸ hfm)

/-! ### Examples: a forbidden decision and two propagation orders -/

private theorem nonNormalExample :
    ¬ nonNormalState.normal ∧ nonNormalState.impliedAt 0 (0, true) := by
  have hd : Derives (nonNormalState.prefix 0).formula (0, true) :=
    UnitDerivable.initial [(0, true)] (by decide)
  exact ⟨fun hn => (hn ⟨0, by decide⟩).2.2 hd, ⟨Nat.zero_le _, hd⟩, fun _ _ => Nat.zero_le _⟩

private theorem rootSaturation :
    Reaches conflictState 0 [⟨(0, true), 0⟩] ∧
    ¬ Conflict (conflictState.input ++ conflictState.learned) [⟨(0, true), 0⟩] ∧
    Saturated (conflictState.input ++ conflictState.learned) [⟨(0, true), 0⟩] := by
  refine ⟨.propagate 0 [] (0, true) .start ?_ ?_, ?_, ?_⟩
  · rintro ⟨C, hC, hf⟩
    simp only [conflictState, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      simpa [Trail.falseOn, Trail.trueOn] using hf _ List.mem_cons_self
  · exact ⟨by simp [Trail.unassigned], [(0, true)], by decide, by simp, by simp⟩
  · rintro ⟨C, hC, hf⟩
    simp only [conflictState, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      simpa [Trail.falseOn, Trail.trueOn, complement] using hf _ List.mem_cons_self
  · rintro l ⟨hu, C, hC, hl, hr⟩
    simp only [conflictState, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with (rfl | rfl | rfl) <;>
      simp [Trail.unassigned, Trail.falseOn, Trail.trueOn, complement] at hu hr

private theorem conflictExampleNormal : conflictState.normal := by
  obtain ⟨h, hc, hs⟩ := rootSaturation
  intro j
  have hj : j = ⟨0, by decide⟩ := by
    apply Fin.ext
    have hj := j.isLt
    change j.val < 1 at hj
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  refine ⟨h.oneConsistent hc hs, fun hd => ?_, fun hd => ?_⟩
  · have ht := h.trueOn_of_derives hc hs (l := (1, true)) hd
    simp [Trail.trueOn] at ht
  · have ht := h.trueOn_of_derives hc hs (l := (1, false)) hd
    simp [Trail.trueOn] at ht

private theorem conflictExampleLevels :
    conflictState.impliedAt 0 (0, true) ∧ conflictState.impliedAt 1 (0, false) := by
  have hp : Derives (conflictState.prefix 0).formula (0, true) :=
    UnitDerivable.initial [(0, true)] (by decide)
  have ha : Derives (conflictState.prefix 1).formula (1, true) :=
    UnitDerivable.initial [(1, true)] (by decide)
  have hu : Derives (conflictState.prefix 1).formula (2, true) := by
    refine Derives.of_clause (C := [(1, false), (2, true)]) (by decide) (by decide) ?_
    intro q hq hn
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ha
    · exact (hn (List.mem_singleton.mp hq)).elim
  refine ⟨⟨⟨Nat.zero_le _, hp⟩, fun _ _ => Nat.zero_le _⟩, ⟨by decide, ?_⟩, ?_⟩
  · refine Derives.of_clause (C := [(1, false), (2, false), (0, false)])
      (by decide) (by decide) ?_
    intro q hq hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hu
    · exact (hn rfl).elim
  · intro m hm
    cases m with
    | zero =>
      obtain ⟨h, hc, hs⟩ := rootSaturation
      exact (h.noClash (0, true) ⟨h.trueOn_of_derives hc hs hp,
        h.trueOn_of_derives hc hs hm.2⟩).elim
    | succ m => exact Nat.succ_pos m

private theorem conflictExampleTrails :
    AssignmentTrail conflictState 1 positiveTrail ∧ AssignmentTrail conflictState 1 negativeTrail ∧
    Conflict conflictState.input positiveTrail ∧ Conflict conflictState.input negativeTrail := by
  obtain ⟨h, hc, hs⟩ := rootSaturation
  have ha : Reaches conflictState 1 [⟨(0, true), 0⟩, ⟨(1, true), 1⟩] :=
    .decide ⟨0, by decide⟩ _ h hc hs (by simp [Trail.unassigned, conflictState])
  have hnc : ¬ Conflict (conflictState.input ++ conflictState.learned)
      [⟨(0, true), 0⟩, ⟨(1, true), 1⟩] := by
    rintro ⟨C, hC, hf⟩
    simp only [conflictState, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl | rfl
    · simpa [Trail.falseOn, Trail.trueOn, complement] using hf (0, true) (by decide)
    · simpa [Trail.falseOn, Trail.trueOn, complement] using hf (2, true) (by decide)
    · simpa [Trail.falseOn, Trail.trueOn, complement] using hf (2, false) (by decide)
  have hp : Conflict conflictState.input positiveTrail := by
    refine ⟨[(1, false), (2, false), (0, false)], by decide, ?_⟩
    simp [positiveTrail, Trail.falseOn, Trail.trueOn, complement]
  have hn : Conflict conflictState.input negativeTrail := by
    refine ⟨[(1, false), (2, true)], by decide, ?_⟩
    simp [negativeTrail, Trail.falseOn, Trail.trueOn, complement]
  refine ⟨⟨.propagate _ _ (2, true) ha hnc ?_, .inl hp⟩,
    ⟨.propagate _ _ (2, false) ha hnc ?_, .inl hn⟩, hp, hn⟩
  · refine ⟨by simp [Trail.unassigned], [(1, false), (2, true)], by decide, by decide, ?_⟩
    simp [Trail.falseOn, Trail.trueOn, complement]
  · refine ⟨by simp [Trail.unassigned], [(1, false), (2, false), (0, false)],
      by decide, by decide, ?_⟩
    simp [Trail.falseOn, Trail.trueOn, complement]

/--
Every normal SAT state admits a trail obtained by exhaustive unit propagation at each decision level
and stopped at the first falsified clause. Every such trail assigns each variable at most once,
gives both polarities of each assigned variable its recorded level, and makes each decision true at
its level. At every consistent prefix, its assignments are exactly the unit-derived literals and
have their least derivation levels. Normality permits each next decision after propagation.

At the final inconsistent level this correspondence need not hold: the displayed state
derives `p` at level zero and its complement at level one, while either displayed propagation
order retains `p` at level zero and stops in conflict. The two orders assign opposite values
to `u`. The separate non-normal state illustrates that SAT states need not be normal.

Source: K. Pipatsrisawat and A. Darwiche, "On the power of clause-learning SAT solvers with
restarts", revised version of the CP 2009 paper, LNCS 5732, Springer, 2009, pp. 654–668,
Section 3.1. Assignment levels here belong to one trail stopped at its first conflict;
literal derivation levels are kept separate. List clauses are read as sets of literals.
-/
public theorem unitResolutionSATStates :
    (∀ S : SATState, S.normal →
      (∃ i τ, AssignmentTrail S i τ) ∧
      (∀ i τ, AssignmentTrail S i τ → TrailProperties S i τ) ∧
      (∀ (j : Fin S.decisions.length) (τ : Trail),
        Reaches S j.val τ → Saturated (S.input ++ S.learned) τ →
        ¬ Conflict (S.input ++ S.learned) τ ∧ τ.unassigned S.decisions[j].1)) ∧
    (¬ nonNormalState.normal ∧ nonNormalState.impliedAt 0 (0, true)) ∧
    (conflictState.normal ∧
      conflictState.impliedAt 0 (0, true) ∧
      conflictState.impliedAt 1 (0, false) ∧
      AssignmentTrail conflictState 1 positiveTrail ∧
      AssignmentTrail conflictState 1 negativeTrail ∧
      Conflict conflictState.input positiveTrail ∧
      Conflict conflictState.input negativeTrail ∧
      positiveTrail.trueOn (0, true) ∧ negativeTrail.trueOn (0, true) ∧
      positiveTrail.variableLevel 0 = some 0 ∧ negativeTrail.variableLevel 0 = some 0 ∧
      positiveTrail.trueOn (2, true) ∧ negativeTrail.falseOn (2, true)) := by
  obtain ⟨hp, hn, hcp, hcn⟩ := conflictExampleTrails
  obtain ⟨hzero, hone⟩ := conflictExampleLevels
  refine ⟨?_, nonNormalExample, conflictExampleNormal, hzero, hone, hp, hn, hcp, hcn,
    ?_, ?_, rfl, rfl, ?_, ?_⟩
  · intro S h
    exact ⟨h.exists_assignmentTrail, fun _ _ ha => ha.properties h,
      fun j _ hr _ => hr.before_decision h (j := j)⟩
  all_goals simp [positiveTrail, negativeTrail, Trail.falseOn, Trail.trueOn, complement]

end MathlibExt.Logic.UnitResolutionSATStatesWanted
