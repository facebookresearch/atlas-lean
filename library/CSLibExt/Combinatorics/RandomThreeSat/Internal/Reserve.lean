/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Expose

/-!
# Keeping one alternative assignment during unit propagation

A query of a negative token shortens a clause. If it creates a unit, the next query must be
that unit's partner. No positive token is queried before the negative queue empties. This
allows a second way to finish a partial assignment: count just one chosen marked token as
true. At a unit we may instead waive that clause and count no marked token as true. Either
option can be transported across a forced assignment, and a clash consumes the option.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy
open scoped BigOperators

/-- A frame with a predicate for live clauses and a partial marking of the tokens. -/
structure Board (n : ℕ) extends Frame n where
  /-- Clauses still requiring a true token. -/
  live : C → Prop
  /-- `none` for free tokens and the chosen truth value otherwise. -/
  mark : T → Option Bool

namespace Board

variable {n : ℕ} {B : Board n}

/-- Initially every clause is live and every token is free. -/
def initial (F : Frame n) : Board n := ⟨F,fun _ => True,fun _ => none⟩

/-- A free token uses the assignment; a marked token uses the predicate `f`. -/
def Lit (B : Board n) (a : Fin n → Bool) (f : B.T → Prop) (t : B.T) : Prop :=
  if B.mark t = none then a (B.label t).1 = (B.label t).2 else f t

/-- Existence of an assignment under promises `f` and exemptions `r`. -/
def Can (B : Board n) (π : B.P ≃ B.T) (f : B.T → Prop) (r : B.C → Prop) : Prop :=
  ∃ a : Fin n → Bool, ∀ c, B.live c → ¬r c →
    ∃ p, B.clause p = c ∧ B.Lit a f (π p)

/-- Ordinary completion or, if guarded, one marked token or one allowed exemption. -/
def Finish (B : Board n) (π : B.P ≃ B.T) (guard : Bool) (unit : B.C → Prop) : Prop :=
  B.Can π (fun t => B.mark t = some true) (fun _ => False) ∨
    (guard = true ∧ ((∃ t, B.mark t ≠ none ∧ B.Can π (· = t) (fun _ => False)) ∨
      ∃ c, unit c ∧ B.Can π (fun _ => False) (· = c)))

open Classical in
/-- Loss indicator for the guarded problem on a particular matching. -/
def cost (B : Board n) (guard : Bool) (unit : B.C → Prop) (π : B.P ≃ B.T) : ℝ :=
  if B.Finish π guard unit then 0 else 1

open Classical in
/-- Expected loss over uniform bijections of the remaining positions and tokens. -/
def risk (B : Board n) (guard : Bool) (unit : B.C → Prop := fun _ => False) : ℝ :=
  𝔼 π, B.cost guard unit π

-- Mean loss is bounded by one.
theorem risk_le (B : Board n) (g : Bool) (u : B.C → Prop) : B.risk g u ≤ 1 := by
  classical
  have : Nonempty (B.P ≃ B.T) := ⟨Fintype.equivOfCardEq B.balanced⟩
  exact expect_le univ_nonempty fun _ _ => by unfold cost; split <;> simp

open Classical in
/-- Delete a newly matched pair and supply the marks and clauses of the residual problem. -/
def cut (B : Board n) (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop) : Board n :=
  { C := B.C
    T := Rest t
    P := Rest p
    clause := fun y => B.clause y.val
    label := fun x => B.label x.val
    balanced := rest_card B.balanced p t
    live := l
    mark := fun x => m x.val }

/-- Remove a matched occurrence without discharging a clause. -/
def shrink (B : Board n) (p : B.P) (t : B.T) : Board n := B.cut p t B.mark B.live

/-- The remaining obligations after discharging the clause of `p`. -/
def dropAt (B : Board n) (p : B.P) : B.C → Prop := fun c => B.live c ∧ c ≠ B.clause p

/-- Mark all free tokens of the same variable according to agreement with the forced sign. -/
def force (B : Board n) (t x : B.T) : Option Bool :=
  if B.mark x = none ∧ (B.label x).1 = (B.label t).1 then
    some (decide ((B.label x).2 = (B.label t).2)) else B.mark x

/-- Turn all pending tokens into false tokens on spending the reserve. -/
def reset (B : Board n) (t : B.T) : Option Bool := (B.mark t).map fun _ => false

/-- Mark the free tokens of the forced variable and retire the touched clause. -/
def child (B : Board n) (p : B.P) (t : B.T) : Board n := B.cut p t (B.force t) (B.dropAt p)

/-- Spend the reserve and retire the unit at a collision. -/
def repair (B : Board n) (p : B.P) (t : B.T) : Board n := B.cut p t B.reset (B.dropAt p)

/-- Remove a satisfied clause or discard a slot in a clause already discharged. -/
def discard (B : Board n) (p : B.P) (t : B.T) : Board n := B.cut p t B.mark (B.dropAt p)

private theorem lift_can {p : B.P} {t : B.T} {e : Rest p ≃ Rest t} {m : B.T → Option Bool}
    {l : B.C → Prop} {f : Rest t → Prop} {r : B.C → Prop}
    (h : (B.cut p t m l).Can e f r) {f' : B.T → Prop} {r' : B.C → Prop}
    (tr : ∀ a, ∃ a', (∀ x : Rest t, (B.cut p t m l).Lit a f x → B.Lit a' f' x.val) ∧
      ∀ c, B.live c → ¬r' c → (l c ∧ ¬r c) ∨ (B.clause p = c ∧ B.Lit a' f' t)) :
    B.Can (glue p t e) f' r' := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨a',h₁,h₂⟩ := tr a
  refine ⟨a',fun c hc hr => ?_⟩
  rcases h₂ c hc hr with ⟨hl,hn⟩|⟨he,ht⟩
  · obtain ⟨q,hq,hv⟩ := ha c hl hn
    refine ⟨q.val,hq,?_⟩
    exact (congrArg (B.Lit a' f') (glue_rest p t e q)).mpr (h₁ _ hv)
  · exact ⟨p,he,by rw [glue_at]; exact ht⟩

private theorem finish_shrink (p : B.P) (t : B.T) (ht : B.mark t = some false)
    (guard : Bool) (e : Rest p ≃ Rest t)
    (h : (B.shrink p t).Finish e guard (· = B.clause p)) :
    B.Finish (glue p t e) guard (fun _ => False) := by
  rcases h with h|⟨hg,⟨x,hx,h⟩|⟨c,hc,h⟩⟩
  · exact Or.inl (lift_can h fun a => ⟨a,fun _ h => h,fun c hc hn => Or.inl ⟨hc,hn⟩⟩)
  · exact Or.inr ⟨hg,Or.inl ⟨x.val,hx,lift_can h fun a =>
      ⟨a,fun y hy => by
        change (if B.mark y.val = none then a (B.label y.val).1 = (B.label y.val).2 else
          y = (x : Rest t)) at hy
        unfold Lit
        by_cases hh : B.mark y.val = none
        · simpa only [hh, ↓reduceIte] using hy
        · simp only [hh, ↓reduceIte] at hy ⊢
          exact congrArg Subtype.val hy,
        fun _ hl hn => Or.inl ⟨hl,hn⟩⟩⟩⟩
  · refine Or.inr ⟨hg,Or.inl ⟨t,by simp [ht],lift_can h fun a => ⟨a,?_,?_⟩⟩⟩
    · intro x hx
      change (if B.mark x.val = none then a (B.label x.val).1 = (B.label x.val).2 else False) at hx
      unfold Lit
      by_cases hh : B.mark x.val = none
      · simpa [hh] using hx
      · simp [hh] at hx
    · intro d hd _
      by_cases hdc : d = c
      · exact Or.inr ⟨hc.symm.trans hdc.symm,by simp [Lit,ht]⟩
      · exact Or.inl ⟨hd,hdc⟩

private theorem force_lift (p : B.P) (t : B.T) (e : Rest p ≃ Rest t) {f : Rest t → Prop}
    (h : (B.child p t).Can e f (fun _ => False)) {b : Bool} {f' : B.T → Prop} {r' : B.C → Prop}
    (hunit : ∀ a : Fin n → Bool, a (B.label t).1 = b → r' (B.clause p) ∨ B.Lit a f' t)
    (hmark : ∀ x : Rest t, f x → B.force t x.val ≠ none →
      (B.mark x.val = none ∧ (B.label x.val).1 = (B.label t).1 ∧ (B.label x.val).2 = b) ∨
      (B.mark x.val ≠ none ∧ f' x.val)) : B.Can (glue p t e) f' r' := by
  refine lift_can h fun a => ⟨Function.update a (B.label t).1 b,?_,?_⟩
  · intro x hx
    change (if B.force t x.val = none then a (B.label x.val).1 = (B.label x.val).2 else f x) at hx
    unfold Lit
    split at hx
    · rename_i hf
      have hx' : B.mark x.val = none ∧ (B.label x.val).1 ≠ (B.label t).1 := by
        unfold force at hf
        split at hf
        · contradiction
        · rename_i h'
          exact ⟨hf, fun he => h' ⟨hf,he⟩⟩
      rw [Function.update_of_ne hx'.2]
      simpa [hx'.1] using hx
    · rcases hmark x hx ‹_› with ⟨hm,he,hb⟩|⟨hm,hf⟩
      · simp [hm,he,hb]
      · simpa [hm] using hf
  · intro c hc hne
    by_cases he : c = B.clause p
    · subst c
      exact Or.inr ⟨rfl,(hunit _ (Function.update_self _ _ _)).resolve_left hne⟩
    · exact Or.inl ⟨⟨hc,he⟩,id⟩

private theorem finish_child (p : B.P) (t : B.T) (ht : B.mark t = none) (guard : Bool)
    (e : Rest p ≃ Rest t) (h : (B.child p t).Finish e guard (fun _ => False)) :
    B.Finish (glue p t e) guard (· = B.clause p) := by
  have hs (a : Fin n → Bool) (f : B.T → Prop) (ha : a (B.label t).1 = (B.label t).2) :
      False ∨ B.Lit a f t := Or.inr (by simp [Lit,ht,ha])
  rcases h with h|⟨hg,⟨x,hx,h⟩|⟨_,hc,_⟩⟩
  · refine Or.inl (force_lift p t e h (b := (B.label t).2) (fun a => hs a _) ?_)
    intro x he _
    change B.force t x.val = some true at he
    unfold force at he
    split at he
    · exact Or.inl ⟨‹_ ∧ _›.1,‹_ ∧ _›.2,of_decide_eq_true (Option.some.inj he)⟩
    · exact Or.inr ⟨by simp [he],he⟩
  · by_cases h₀ : B.mark x.val = none
    · have he : (B.label x.val).1 = (B.label t).1 := by
        change B.force t x.val ≠ none at hx
        by_contra hv
        exact hx (by simp [force,hv,h₀])
      refine Or.inr ⟨hg, Or.inr ⟨B.clause p,rfl,
        force_lift p t e h (b := (B.label x.val).2) (fun _ _ => Or.inl rfl) ?_⟩⟩
      rintro y rfl _
      exact Or.inl ⟨h₀,he,rfl⟩
    · refine Or.inr ⟨hg,Or.inl ⟨x.val,h₀,
        force_lift p t e h (b := (B.label t).2) (fun a => hs a _) ?_⟩⟩
      rintro y rfl _
      exact Or.inr ⟨h₀,rfl⟩
  · exact hc.elim

private theorem finish_repair (p : B.P) (t : B.T) (e : Rest p ≃ Rest t)
    (h : (B.repair p t).Finish e false (fun _ => False)) :
    B.Finish (glue p t e) true (· = B.clause p) := by
  rcases h with h|⟨hg,_⟩
  · refine Or.inr ⟨rfl,Or.inr ⟨B.clause p,rfl,lift_can h fun a =>
      ⟨a,?_,fun _ hl hn => Or.inl ⟨⟨hl,hn⟩,id⟩⟩⟩⟩
    intro x hx
    simp only [Lit,repair,cut,reset] at hx ⊢
    cases hm : B.mark x.val with
    | none => simpa only [hm, Option.map_none, ↓reduceIte] using hx
    | some _ => simp [hm] at hx
  · contradiction

/-- All free occurrences of the same variable have the sign of this token. -/
def Pure (B : Board n) (t : B.T) : Prop :=
  ∀ x, B.mark x = none → (B.label x).1 = (B.label t).1 → (B.label x).2 = (B.label t).2

private theorem pure_lit {t : B.T} (ht : B.Pure t) (a : Fin n → Bool) {x : B.T}
    {f : B.T → Prop} (hx : B.Lit a f x) :
    B.Lit (Function.update a (B.label t).1 (B.label t).2) f x := by
  unfold Lit at hx ⊢
  split
  · rename_i hm
    by_cases h : (B.label x).1 = (B.label t).1
    · rw [h,Function.update_self,ht x hm h]
    · rw [Function.update_of_ne h]; simpa [hm] using hx
  · simpa [‹B.mark x ≠ none›] using hx

private theorem finish_pure (p : B.P) (t : B.T) (ht : B.mark t = none) (hp : B.Pure t)
    (guard : Bool) (e : Rest p ≃ Rest t) (h : (B.discard p t).Finish e guard (fun _ => False)) :
    B.Finish (glue p t e) guard (· = B.clause p) := by
  have hl {f : B.T → Prop} (h : (B.discard p t).Can e (fun y => f y.val) (fun _ => False)) :
      B.Can (glue p t e) f (fun _ => False) := by
    refine lift_can h fun a => ⟨Function.update a (B.label t).1 (B.label t).2,
      fun x hx => pure_lit hp a (x := x.val) hx,?_⟩
    intro c hc hn
    by_cases he : c = B.clause p
    · subst c; exact Or.inr ⟨rfl,by simp [Lit,ht]⟩
    · exact Or.inl ⟨⟨hc,he⟩,hn⟩
  rcases h with h|⟨hg,⟨x,hx,h⟩|⟨_,hc,_⟩⟩
  · exact Or.inl (hl h)
  · refine Or.inr ⟨hg,Or.inl ⟨x.val,hx,hl ?_⟩⟩
    have eq : (fun y : (B.discard p t).T => y.val = x.val) = (· = x) := by
      funext y; exact propext Subtype.val_inj
    rw [eq]
    exact h
  · exact hc.elim

private theorem finish_discard (p : B.P) (t : B.T)
    (ht : B.mark t = some true ∨ ¬B.live (B.clause p)) (e : Rest p ≃ Rest t)
    (h : (B.discard p t).Finish e false (fun _ => False)) :
    B.Finish (glue p t e) false (fun _ => False) := by
  rcases h with h|⟨hg,_⟩
  · refine Or.inl (lift_can h fun a => ⟨a,fun _ hx => hx,?_⟩)
    intro c hc hn
    by_cases he : c = B.clause p
    · subst c
      have ht' := ht.resolve_right (not_not.mpr hc)
      exact Or.inr ⟨rfl,by simp [Lit,ht']⟩
    · exact Or.inl ⟨⟨hc,he⟩,hn⟩
  · contradiction

private theorem mono_cost {E : Board n} {g g' : Bool} {u : B.C → Prop}
    {u' : E.C → Prop} {π : B.P ≃ B.T} {π' : E.P ≃ E.T}
    (h : E.Finish π' g' u' → B.Finish π g u) : B.cost g u π ≤ E.cost g' u' π' := by
  unfold cost
  split_ifs <;> first | simp | solve_by_elim

open Classical in
private theorem local_bound (p : B.P) (t : B.T) (m : B.T → Option Bool) (l : B.C → Prop)
    (g g' : Bool) (u u' : B.C → Prop)
    (h : ∀ e : Rest p ≃ Rest t, (B.cut p t m l).Finish e g' u' → B.Finish (glue p t e) g u) :
    (𝔼 e : Rest p ≃ Rest t, B.cost g u (glue p t e)) ≤ (B.cut p t m l).risk g' u' := by
  classical
  let idE : (Rest p ≃ Rest t) ≃ ((B.cut p t m l).P ≃ (B.cut p t m l).T) := Equiv.refl _
  let f := fun e : Rest p ≃ Rest t => (B.cut p t m l).cost g' u' e
  have he : (𝔼 e, f e) = (B.cut p t m l).risk g' u' :=
    Fintype.expect_equiv idE f ((B.cut p t m l).cost g' u') (fun _ => rfl)
  rw [← he]
  exact expect_le_expect fun e _ => mono_cost (E := B.cut p t m l) (π' := e) (h e)

open Classical in
/-- The remaining loss after resolving a pending unit at a particular token. -/
def forcedRisk (B : Board n) (guard : Bool) (p : B.P) (t : B.T) : ℝ :=
  if B.mark t = none then
    if B.Pure t then (B.discard p t).risk guard else (B.child p t).risk guard
  else if guard then (B.repair p t).risk false else 1

open Classical in
-- In the one-clause exemption bound, a marked partner consumes the guard if available and
-- otherwise costs one.
theorem unit_bound (B : Board n) (guard : Bool) (p : B.P) :
    B.risk guard (· = B.clause p) ≤ 𝔼 t, B.forcedRisk guard p t := by
  classical
  rw [risk,expect_glue B.balanced p]
  apply expect_le_expect
  intro t _
  unfold forcedRisk
  split
  · rename_i ht
    split
    · rename_i hp
      exact local_bound (B := B) p t B.mark (B.dropAt p) guard guard _ (fun _ => False)
        (finish_pure p t ht hp guard)
    · exact local_bound (B := B) p t (B.force t) (B.dropAt p) guard guard _ (fun _ => False)
        (finish_child p t ht guard)
  · split
    · subst guard
      exact local_bound (B := B) p t B.reset (B.dropAt p) true false _ (fun _ => False)
        (finish_repair p t)
    · have : Nonempty (Rest p ≃ Rest t) := ⟨Fintype.equivOfCardEq (rest_card B.balanced p t)⟩
      exact expect_le univ_nonempty fun _ _ => by unfold cost; split <;> simp

open Classical in
-- For a token marked false, bound risk by the mean after shortening with a possible clause
-- exemption.
theorem negative_bound (B : Board n) (g : Bool) (t : B.T) (ht : B.mark t = some false) :
    B.risk g ≤ 𝔼 p : B.P, (B.shrink p t).risk g (· = B.clause p) := by
  classical
  rw [risk,expect_glue_symm B.balanced t]
  exact expect_le_expect fun p _ => local_bound (B := B) p t B.mark B.live g g
    (fun _ => False) (· = B.clause p) (finish_shrink p t ht g)

open Classical in
-- Bound risk by the mean unguarded risk after discharging the clause hit by a token marked true.
theorem positive_bound (B : Board n) (g : Bool) (t : B.T) (ht : B.mark t = some true) :
    B.risk g ≤ 𝔼 p : B.P, (B.discard p t).risk false := by
  classical
  rw [risk,expect_glue_symm B.balanced t]
  refine expect_le_expect fun p _ => local_bound (B := B) p t B.mark (B.dropAt p) g false
    (fun _ => False) (fun _ => False) ?_
  intro e he
  exact Or.inl ((finish_discard p t (Or.inl ht) e he).resolve_right (by simp))

open Classical in
-- With no guard, bound risk by the average after discarding a retired position and its partner.
theorem dust_bound (B : Board n) (p : B.P) (hp : ¬ B.live (B.clause p)) :
    B.risk false ≤ 𝔼 t : B.T, (B.discard p t).risk false := by
  classical
  rw [risk,expect_glue B.balanced p]
  exact expect_le_expect fun t _ => local_bound (B := B) p t B.mark (B.dropAt p) false false
    (fun _ => False) (fun _ => False) (finish_discard p t (Or.inr hp))

end Board

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
