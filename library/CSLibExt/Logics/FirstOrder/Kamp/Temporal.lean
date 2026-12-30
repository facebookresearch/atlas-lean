/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Kamp.FiniteAction
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

/-!
# Temporal tests on a partial step

Closure under next and until passes both to a restriction by a source test and to
jumps between consecutive occurrences of that test.
-/

@[expose] public section

namespace Cslib.LTL.Word.Kamp

open Relation

variable {S : Type} {R : S → S → Prop} {C P Q : S → Prop}

/-- A family of predicates containing truth and closed under negation and conjunction. -/
structure Tests (S : Type) where
  test : (S → Prop) → Prop
  top : test (fun _ => True)
  neg : ∀ {P}, test P → test (fun x => ¬ P x)
  conj : ∀ {P Q}, test P → test Q → test (fun x => P x ∧ Q x)

/-- Some immediate successor satisfies the test. -/
def Next (R : S → S → Prop) (P : S → Prop) (x : S) : Prop := ∃ y, R x y ∧ P y

/-- Reach a `Q` state after finitely many steps, testing `P` at each source. -/
def Until (R : S → S → Prop) (P Q : S → Prop) (x : S) : Prop :=
  ∃ y, ReflTransGen (fun a b => P a ∧ R a b) x y ∧ Q y

/-- The family of tests is closed under next and until along `R`. -/
structure Modal (D : Tests S) (R : S → S → Prop) : Prop where
  next : ∀ {P}, D.test P → D.test (Next R P)
  reach : ∀ {P Q}, D.test P → D.test Q → D.test (Until R P Q)

variable (D : Tests S)

lemma Tests.of_iff (hp : D.test P) (h : ∀ x, P x ↔ Q x) : D.test Q :=
  (funext fun x => propext (h x) : P = Q) ▸ hp

lemma Tests.const (p : Prop) : D.test (fun _ => p) := by
  by_cases h : p
  · exact D.of_iff D.top fun _ => iff_of_true trivial h
  · exact D.of_iff (D.neg D.top) fun _ => iff_of_false (not_not_intro trivial) h

lemma Tests.disj (hp : D.test P) (hq : D.test Q) : D.test (fun x => P x ∨ Q x) :=
  D.of_iff (D.neg (D.conj (D.neg hp) (D.neg hq))) fun _ => by tauto

lemma Tests.any {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, D.test (p i)) :
    D.test (fun x => ∃ i, p i x) := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : D.test (fun x => ∃ i ∈ s, p i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using D.const False
    | insert i s _ ih => exact D.of_iff (D.disj (h i) ih) fun x => by simp
  simpa using aux Finset.univ

lemma Tests.every {I : Type} [Finite I] {p : I → S → Prop} (h : ∀ i, D.test (p i)) :
    D.test (fun x => ∀ i, p i x) :=
  D.of_iff (D.neg (D.any fun i => D.neg (h i))) fun _ => by simp

variable {D}

lemma Modal.avoid (u : Modal D R) (hc : D.test C) : Modal D (Kamp.avoid R C) := by
  constructor
  · intro P hp
    apply D.of_iff (D.conj (D.neg hc) (u.next hp))
    exact fun _ => ⟨fun ⟨h, y, e, p⟩ => ⟨y, ⟨h, e⟩, p⟩, fun ⟨y, e, p⟩ => ⟨e.1, y, e.2, p⟩⟩
  · intro P Q hp hq
    exact D.of_iff (u.reach (D.conj hp (D.neg hc)) hq) fun _ => by
      simp only [Until, Kamp.avoid, and_assoc]

private lemma follow {x y : S} (hc : C x)
    (h : ReflTransGen (fun a b => (C a → P a) ∧ R a b) x y) :
    (C y ∧ ReflTransGen (fun a b => P a ∧ jump R C a b) x y) ∨
    (¬ C y ∧ ∃ v, ReflTransGen (fun a b => P a ∧ jump R C a b) x v ∧
      C v ∧ P v ∧ ∃ z, R v z ∧ ReflTransGen (avoid R C) z y) := by
  induction h with
  | refl => exact .inl ⟨hc, .refl⟩
  | @tail y t _ e ih =>
    rcases ih with ⟨cy, hy⟩ | ⟨cy, v, hv, cv, pv, z, hz, hzy⟩
    · have py := e.1 cy
      by_cases ct : C t
      · exact .inl ⟨ct, hy.tail ⟨py, cy, ct, t, e.2, .refl⟩⟩
      · exact .inr ⟨ct, y, hy, cy, py, t, e.2, .refl⟩
    · have hzt := hzy.tail ⟨cy, e.2⟩
      by_cases ct : C t
      · exact .inl ⟨ct, hv.tail ⟨pv, cv, ct, z, hz, hzt⟩⟩
      · exact .inr ⟨ct, v, hv, cv, pv, z, hz, hzt⟩

private lemma jump_until (R : S → S → Prop) (C P Q : S → Prop) (x : S) :
    Until (jump R C) P Q x ↔
      (¬ C x ∧ Q x) ∨ (C x ∧ Until R (fun a => C a → P a) (fun a => C a ∧ Q a) x) := by
  constructor
  · rintro ⟨y, h, hq⟩
    by_cases hc : C x
    · right
      refine ⟨hc, y, ?_, ?_, hq⟩
      · clear hq
        induction h with
        | refl => exact .refl
        | @tail y t _ e ih =>
          obtain ⟨hp, _, _, z, hz, hzt⟩ := e
          have hr : avoid R C ≤ (fun a b => (C a → P a) ∧ R a b) :=
            fun _ _ h => ⟨fun c => (h.1 c).elim, h.2⟩
          exact ih.trans (.head ⟨fun _ => hp, hz⟩ (ReflTransGen.mono hr z t hzt))
      · cases h with
        | refl => exact hc
        | tail _ e => exact e.2.2.1
    · rcases h.cases_head with rfl | ⟨_, e, _⟩
      · exact .inl ⟨hc, hq⟩
      · exact (hc e.2.1).elim
  · rintro (⟨_, hq⟩ | ⟨hc, y, h, cy, hq⟩)
    · exact ⟨x, .refl, hq⟩
    · exact ⟨y, ((follow hc h).resolve_right fun u => u.1 cy).2, hq⟩

lemma Modal.jump (u : Modal D R) (hc : D.test C) : Modal D (Kamp.jump R C) := by
  constructor
  · intro Q hq
    apply D.of_iff (D.conj hc (u.next (u.reach (D.neg hc) (D.conj hc hq))))
    intro x
    constructor
    · rintro ⟨cx, z, e, y, p, cy, q⟩
      exact ⟨y, ⟨cx, cy, z, e, p⟩, q⟩
    · rintro ⟨y, ⟨cx, cy, z, e, p⟩, q⟩
      exact ⟨cx, z, e, y, p, cy, q⟩
  · intro P Q hp hq
    have guard := D.of_iff (D.neg (D.conj hc (D.neg hp)))
      (Q := fun x => C x → P x) (fun _ => by simp)
    exact D.of_iff (D.disj (D.conj (D.neg hc) hq) (D.conj hc (u.reach guard (D.conj hc hq))))
      fun x => (jump_until R C P Q x).symm

end Cslib.LTL.Word.Kamp
