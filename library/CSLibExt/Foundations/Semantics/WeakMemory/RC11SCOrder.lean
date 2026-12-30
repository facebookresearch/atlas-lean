/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.WeakMemory.RC11
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Fintype.Fin
import Mathlib.Order.Extension.Linear

/-!
# Total orders on sequentially consistent events

The SC condition of RC11 admits a strict total order formulation on just the SC events.
The test using only the composite with that order requires a separate argument excluding
self-loops. Coherence suffices, and a single SC fence illustrates what can fail without it.
-/

public section

namespace Cslib.Semantics.WeakMemory.RC11.Execution

open Relation

variable {L V : Type*} [Finite L] [Finite V] {zero : V} {n : ℕ} (G : Execution L V zero n)

/-- The events of the execution labeled with mode `sc`, including SC fences. -/
abbrev SCEvent := {e : Fin n // (G.lab e).mode = .sc}

/-- The identity guard `scEvents` selects precisely the diagonal of the SC event subtype. -/
theorem scEvents_iff_exists_scEvent {a b : Fin n} :
    G.scEvents a b ↔ ∃ e : G.SCEvent, e.val = a ∧ e.val = b := by
  constructor
  · exact fun h => ⟨⟨a, h.2⟩, rfl, h.1⟩
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨rfl, e.property⟩

/-- The partial SC relation restricted to the SC events. -/
@[expose] def pscOnSC (a b : G.SCEvent) : Prop := G.psc a b

/-- Every partial SC edge has both endpoints in the SC subtype. Restriction retains every
edge of `psc`, without assuming consistency. -/
theorem psc_iff_pscOnSC {a b : Fin n} :
    G.psc a b ↔ ∃ (ha : (G.lab a).mode = .sc) (hb : (G.lab b).mode = .sc),
      G.pscOnSC ⟨a, ha⟩ ⟨b, hb⟩ := by
  refine ⟨fun h => ⟨G.psc_source h, ?_, h⟩, ?_⟩
  · rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩
    · rcases h with ⟨rfl, h⟩ | ⟨_, _, rfl, _, h⟩ <;> exact h
    · obtain ⟨rfl, _, h⟩ := h
      exact h
  · rintro ⟨_, _, h⟩
    exact h

private theorem acyclic_iff_order_extension {α : Type*} (r : α → α → Prop) :
    Acyclic r ↔ ∃ S, IsStrictTotalOrder α S ∧ r ≤ S := by
  constructor
  · intro h
    let pathOrder : IsStrictOrder α (TransGen r) := { irrefl := h.irrefl }
    let reachability : PartialOrder α := partialOrderOfSO (TransGen r)
    have hinj : Function.Injective (toLinearExtension (α := α)) := fun _ _ he => he
    refine ⟨InvImage (· < ·) (toLinearExtension (α := α)),
      InvImage.isStrictTotalOrder (r := ((· < ·) : LinearExtension α → _ → Prop)) hinj, ?_⟩
    intro a b hab
    exact toLinearExtension.monotone.strictMono_of_injective hinj
      (show a < b from TransGen.single hab)
  · rintro ⟨S, hS, h⟩
    exact ⟨fun a p => hS.irrefl a (transGen_minimal h a a p)⟩

private theorem acyclic_psc_iff_restrict : Acyclic G.psc ↔ Acyclic G.pscOnSC := by
  constructor
  · intro h
    have lift := TransGen.lift (r := G.pscOnSC) (p := G.psc) Subtype.val (fun _ _ e => e)
    exact ⟨fun a p => h.irrefl a (lift a a p)⟩
  · intro h
    have path {a b : Fin n} (p : TransGen G.psc a b) :
        ∃ (ha : (G.lab a).mode = .sc) (hb : (G.lab b).mode = .sc),
          TransGen G.pscOnSC ⟨a, ha⟩ ⟨b, hb⟩ := by
      induction p with
      | single e =>
        obtain ⟨ha, hb, he⟩ := G.psc_iff_pscOnSC.mp e
        exact ⟨ha, hb, .single he⟩
      | tail _ e ih =>
        obtain ⟨ha, _, p⟩ := ih
        obtain ⟨_, hb, he⟩ := G.psc_iff_pscOnSC.mp e
        exact ⟨ha, hb, p.tail he⟩
    constructor
    intro a cycle
    obtain ⟨_, _, p⟩ := path cycle
    exact h.irrefl _ p

/-- **The RC11 SC condition as a total order.** For any execution, acyclicity of `psc`
is equivalent to the existence of a strict total order on the SC events containing every
partial SC edge. No other consistency condition is assumed.

Source: O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, "Repairing sequential
consistency in C/C++11", *Proceedings of the 38th ACM SIGPLAN Conference on Programming
Language Design and Implementation (PLDI 2017)*, 2017, <https://plv.mpi-sws.org/scfix/paper.pdf>,
Section 2, paragraph "Fixing the Model", Section 3.2 and Section 3.4 ("Comparison with C11"),
Proposition 2 (not read; unverified). The composite-only criterion in Proposition 2 needs
self-loops excluded, for example by coherence. -/
theorem acyclic_psc_iff_exists_scOrder :
    Acyclic G.psc ↔ ∃ S, IsStrictTotalOrder G.SCEvent S ∧ G.pscOnSC ≤ S :=
  G.acyclic_psc_iff_restrict.trans (acyclic_iff_order_extension _)

private theorem pscOnSC_le_iff {S : G.SCEvent → G.SCEvent → Prop}
    (hS : IsStrictTotalOrder G.SCEvent S) :
    G.pscOnSC ≤ S ↔ Std.Irrefl G.psc ∧ Std.Irrefl (Comp S G.pscOnSC) := by
  constructor
  · intro h
    refine ⟨⟨fun e he => ?_⟩, ⟨?_⟩⟩
    · obtain ⟨_, _, p⟩ := G.psc_iff_pscOnSC.mp he
      exact hS.irrefl _ (h _ _ p)
    · rintro a ⟨b, hab, hba⟩
      exact hS.irrefl a (hS.trans a b a hab (h b a hba))
  · rintro ⟨hi, hc⟩ a b p
    rcases trichotomous_of S a b with h | rfl | h
    · exact h
    · exact (hi.irrefl a p).elim
    · exact (hc.irrefl b ⟨a, h, p⟩).elim

/-- For every execution, SC holds exactly when `psc` is irreflexive and there is a strict
total order on the SC events whose composition with the restricted `psc` is irreflexive. -/
theorem acyclic_psc_iff_irrefl_and_exists_scOrder :
    Acyclic G.psc ↔ Std.Irrefl G.psc ∧
      ∃ S, IsStrictTotalOrder G.SCEvent S ∧ Std.Irrefl (Comp S G.pscOnSC) := by
  rw [G.acyclic_psc_iff_exists_scOrder]
  constructor
  · rintro ⟨S, hS, h⟩
    obtain ⟨hi, hc⟩ := (G.pscOnSC_le_iff hS).mp h
    exact ⟨hi, S, hS, hc⟩
  · rintro ⟨hi, S, hS, hc⟩
    exact ⟨S, hS, (G.pscOnSC_le_iff hS).mpr ⟨hi, hc⟩⟩

private theorem scb_hb_or_eco {a b : Fin n} (h : G.scb a b) :
    G.hb a b ∨ (G.eco a b ∧ a ≠ b) := by
  rcases h with (((hs | ⟨i, hi, j, hij, hj⟩) | ⟨hb, _⟩) | hm) | hr
  · exact .inl (.single (.inl hs))
  · exact .inl ((TransGen.single (.inl hi.1)).trans (hij.tail (.inl hj.1)))
  · exact .inl hb
  · refine .inr ⟨.single (.inl (.inr hm)), ?_⟩
    rintro rfl
    exact G.mo_irrefl _ hm
  · refine .inr ⟨.single (.inr hr), ?_⟩
    rintro rfl
    obtain ⟨w, rf, mo⟩ := hr
    have read := (G.rf_spec _ _ rf).2.1
    have write := (G.mo_spec _ _ mo).2.1
    cases he : G.lab a <;> simp [he, Label.isRead, Label.isWrite] at read write

/-- The coherence condition of RC11 alone forbids self-loops in the partial SC relation. -/
theorem psc_irrefl_of_coherence (h : Std.Irrefl (Comp G.hb (ReflGen G.eco))) :
    Std.Irrefl G.psc := by
  have noHB (a) (ha : G.hb a a) := h.irrefl a ⟨a, ha, .refl⟩
  have noReturn (a b) (hab : G.hb a b) (hba : G.eco b a) :=
    h.irrefl a ⟨b, hab, .single hba⟩
  constructor
  rintro e (⟨a, ha, b, hab, hb⟩ | ⟨a, h₁, b, hab, h₂⟩)
  · have left : e = a ∨ G.hb e a := by
      rcases ha with ⟨h, _⟩ | ⟨i, ⟨rfl, _⟩, hi⟩
      · exact .inl h
      · cases hi with
        | refl => exact .inl rfl
        | single hi => exact .inr hi
    have right : b = e ∨ G.hb b e := by
      rcases hb with ⟨h, _⟩ | ⟨i, hi, ⟨rfl, _⟩⟩
      · exact .inl h
      · cases hi with
        | refl => exact .inl rfl
        | single hi => exact .inr hi
    have edge := G.scb_hb_or_eco hab
    rcases left with rfl | l <;> rcases right with rfl | r <;>
      rcases edge with mid | ⟨mid, ne⟩
    · exact noHB _ mid
    · exact ne rfl
    · exact noHB _ (mid.trans r)
    · exact noReturn _ _ r mid
    · exact noHB _ (l.trans mid)
    · exact noReturn _ _ l mid
    · exact noHB _ (l.trans (mid.trans r))
    · exact noReturn _ _ (r.trans l) mid
  · obtain ⟨rfl, _⟩ := h₁
    obtain ⟨rfl, _⟩ := h₂
    rcases hab with loop | ⟨i, left, j, mid, right⟩
    · exact noHB _ loop
    · exact noReturn _ _ (right.trans left) mid

/-- Under RC11 coherence, SC holds exactly when some strict total order on the SC events
has irreflexive composition with the restricted `psc`. -/
theorem acyclic_psc_iff_exists_irrefl_comp_of_coherence
    (h : Std.Irrefl (Comp G.hb (ReflGen G.eco))) :
    Acyclic G.psc ↔ ∃ S, IsStrictTotalOrder G.SCEvent S ∧ Std.Irrefl (Comp S G.pscOnSC) :=
  G.acyclic_psc_iff_irrefl_and_exists_scOrder.trans (and_iff_right (G.psc_irrefl_of_coherence h))

-- Initialization (0), then a single thread with w₁ (1), fence (2), w₂ (3).
private abbrev reversedWrites : Execution (Fin 1) Bool false 4 where
  lab e := if e = 0 then .write .na 0 false else if e = 2 then .fence .sc
    else .write .rlx 0 true
  legal := by decide
  init _ := 0
  init_lab := by decide
  sb := (· < ·)
  sb_irrefl := by decide
  sb_trans := by decide
  init_sb := by decide
  rmw _ _ := False
  rmw_spec := fun _ _ h => h.elim
  rf _ _ := False
  rf_spec := fun _ _ h => h.elim
  rf_unique := fun _ _ _ h => h.elim
  mo a b := (a = 0 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ b = 1)
  mo_spec := by unfold Label.SameLoc; decide
  mo_irrefl := by decide
  mo_trans := by decide
  mo_total := by unfold Label.SameLoc; decide

/-- When modification order reverses the two relaxed writes around a single SC fence,
the fence can have a `pscF` self-loop. In this execution coherence and SC both fail, yet
the empty relation is a strict total order on the SC events with irreflexive composite. -/
theorem exists_pscF_loop_with_irrefl_comp :
    ∃ H : Execution (Fin 1) Bool false 4,
      H.lab 1 = .write .rlx 0 true ∧ H.lab 2 = .fence .sc ∧ H.lab 3 = .write .rlx 0 true ∧
      H.sb 1 2 ∧ H.sb 2 3 ∧ H.mo 3 1 ∧ (∀ e, (H.lab e).mode = .sc ↔ e = 2) ∧
      H.pscF 2 2 ∧ ¬ Std.Irrefl (Comp H.hb (ReflGen H.eco)) ∧ ¬ Acyclic H.psc ∧
      IsStrictTotalOrder H.SCEvent (fun _ _ => False) ∧
      Std.Irrefl (Comp (fun _ _ => False) H.pscOnSC) := by
  let H := reversedWrites
  have only : ∀ e, (H.lab e).mode = .sc ↔ e = 2 := by decide
  have left : H.hb 1 2 := .single (.inl (by decide))
  have right : H.hb 2 3 := .single (.inl (by decide))
  have back : H.eco 3 1 := .single (.inl (.inr (by decide)))
  have loop : H.pscF 2 2 :=
    ⟨2, ⟨rfl, rfl, rfl⟩, 2, .inr ⟨3, right, 1, back, left⟩, rfl, rfl, rfl⟩
  refine ⟨H, rfl, rfl, rfl, by decide, by decide, by decide, only, loop, ?_, ?_, ?_, ?_⟩
  · exact fun h => h.irrefl 1 ⟨3, left.trans right, .single back⟩
  · exact fun h => h.irrefl 2 (.single (.inr loop))
  · exact { irrefl := fun _ h => h
            trans := fun _ _ _ h => h.elim
            trichotomous := fun a b _ _ =>
              Subtype.ext (((only _).mp a.property).trans ((only _).mp b.property).symm) }
  · exact ⟨fun _ ⟨_, h, _⟩ => h⟩

end Cslib.Semantics.WeakMemory.RC11.Execution
