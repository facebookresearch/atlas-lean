/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/Tactic/CategoryTheory/BicategoryCoherence.lean` (Mathlib):
Copyright (c) 2022 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno
-/

/-
Author : @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Basic
public meta import MathlibExt.CategoryTheory.Bicategory.FreeFunctor.Options

/-!
# Lifting layer for `functor_coherence`

This file provides the foundational lifting typeclasses that reify
pseudofunctor-constraint goals into the free bicategory syntax defined
in `FreeFunctor.Basic`. The lift is an `outParam` index, not a field;
classes are `Prop`, following Gurski's Theorem 2.4.2.

It defines `BicatSort`, `BicatSort.Free`, `liftId`, `LiftObj`, `LiftHom`, `LiftHom₂`
and accessors, together with the tactic `functor_coherence` and its bounded
three-valued diagnostics `probe_lifts`, `probe_cause`, `dump_sites`,
`vocab_audit`. Regression checks live in `TacticTests`.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory FreeFunctorBicategory

universe w v u

set_option linter.checkUnivs false in
/-- A sort of the free bicategory-with-formal-pseudofunctors: a bicategory,
bundled so the sort of an object can be computed from its type. -/
structure BicatSort where
  /-- the underlying type -/
  carrier : Type u
  [str : Bicategory.{w, v} carrier]

attribute [instance] BicatSort.str

namespace BicatSort

/-- The sort of a bicategory. -/
abbrev of (C : Type u) [Bicategory.{w, v} C] : BicatSort.{w, v, u} := ⟨C⟩

/-- Generators: the objects of each bicategory. -/
abbrev Gen : BicatSort.{w, v, u} → Type u := BicatSort.carrier

/-- Formal functors: the pseudofunctors between them. -/
abbrev Fn (s t : BicatSort.{w, v, u}) := s.carrier ⥤ᵖ t.carrier

/-- The free bicategory-with-formal-pseudofunctors on the family of all bicategories. -/
abbrev Free (s : BicatSort.{w, v, u}) := FObj Gen Fn s

end BicatSort

open BicatSort in
/-- The tautological interpretation: every generator is itself, every formal functor is itself. -/
abbrev liftId : ∀ s : BicatSort.{w, v, u}, Free s ⥤ᵖ s.carrier :=
  lift (fun s => Prefunctor.id s.carrier) (fun _ _ F => F)

namespace Mathlib.Tactic.FunctorCoherence

open BicatSort

/-!
### The lifting classes

The lift is an `outParam` index, not a field, and these empty `Prop` classes
are reifier markers rather than semantic equality witnesses. The proof driver
checks the interpreted candidate against the original goal before using it.
-/

/-- The reifier marker associating object `a` with candidate index `l`.
This empty class carries no interpretation-equality proof. -/
class LiftObj {C : Type u} [Bicategory.{w, v} C] (a : C) (l : outParam (Free (of C))) : Prop where

/-- The reifier marker associating 1-morphism `f` with candidate index `m`.
The driver checks interpretation against its original goal. -/
class LiftHom {C : Type u} [Bicategory.{w, v} C] {a b : C} {la lb : outParam (Free (of C))}
    (f : a ⟶ b) (m : outParam (la ⟶ lb)) : Prop where

/-- The reifier marker associating 2-morphism `η` with candidate index `Γ`.
Marker synthesis alone is not a semantic equality proof. -/
class LiftHom₂ {C : Type u} [Bicategory.{w, v} C] {a b : C} {la lb : outParam (Free (of C))}
    {f g : a ⟶ b} {mf mg : outParam (la ⟶ lb)} (η : f ⟶ g) (Γ : outParam (mf ⟶ mg)) : Prop where

/-- Read the lift of an object back out of the synthesised instance. -/
def liftO {C : Type u} [Bicategory.{w, v} C] (a : C) {l : Free (of C)} [LiftObj a l] :
    Free (of C) := l

/-- Read the lift of a 1-morphism back out of the synthesised instance. -/
def liftH {C : Type u} [Bicategory.{w, v} C] {a b : C} {la lb : Free (of C)} (f : a ⟶ b)
    {m : la ⟶ lb} [LiftHom f m] : la ⟶ lb := m

/-- Read the lift of a 2-morphism back out of the synthesised instance. -/
def lift₂ {C : Type u} [Bicategory.{w, v} C] {a b : C} {la lb : Free (of C)} {f g : a ⟶ b}
    {mf mg : la ⟶ lb} (η : f ⟶ g) {Γ : mf ⟶ mg} [LiftHom₂ η Γ] : mf ⟶ mg := Γ

/- The following lift instances carry object/type variables that appear via
`LiftObj` / `LiftHom` indices with `outParam` driving synthesis. Lean's
`unusedArguments` linter correctly sees those index occurrences as used, so no
suppression is needed; the shared family reason is index-driven inference. -/

section
variable {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D] [Bicategory.{w, v} E]

instance (priority := 100) liftObjOf (a : C) : LiftObj a (FObj.of a) := ⟨⟩

instance liftObjMap (F : C ⥤ᵖ D) (a : C) (la : Free (of C)) [LiftObj a la] :
    LiftObj (F.obj a) (FObj.map (F : Fn (of C) (of D)) la) := ⟨⟩

instance (priority := 2000) liftObjComp (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) (a : C) (l : Free (of E))
    [LiftObj (K.obj (F.obj a)) l] : LiftObj ((F.comp K).obj a) l := ⟨⟩

instance (priority := 2000) liftObjId (a : C) (l : Free (of C)) [LiftObj a l] :
    LiftObj ((Pseudofunctor.id C).obj a) l := ⟨⟩

instance (priority := 100) liftHomOf {a b : C} (f : a ⟶ b) :
    LiftHom (la := FObj.of a) (lb := FObj.of b) f (Hom.of f) := ⟨⟩

instance liftHomId (a : C) (la : Free (of C)) [LiftObj a la] :
    LiftHom (la := la) (lb := la) (𝟙 a) (𝟙 la) := ⟨⟩

-- `[LiftObj b lb]` comes first so the middle object is determined before the two `LiftHom`
-- premises.
instance liftHomComp {a b c : C} {la lb lc : Free (of C)} (f : a ⟶ b) (g : b ⟶ c)
    [LiftObj b lb] {mf : la ⟶ lb} {mg : lb ⟶ lc} [LiftHom f mf] [LiftHom g mg] :
    LiftHom (f ≫ g) (mf ≫ mg) := ⟨⟩

instance liftHomMap (F : C ⥤ᵖ D) {a b : C} {la lb : Free (of C)} (f : a ⟶ b) {m : la ⟶ lb}
    [LiftHom f m] :
    LiftHom (la := FObj.map (F : Fn (of C) (of D)) la)
      (lb := FObj.map (F : Fn (of C) (of D)) lb) (F.map f)
      (Hom.map (s := of C) (t := of D) F m) := ⟨⟩

instance (priority := 2000) liftHomCompFun (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) {a b : C}
    {la lb : Free (of E)} (f : a ⟶ b) {m : la ⟶ lb} [LiftHom (K.map (F.map f)) m] :
    LiftHom ((F.comp K).map f) m := ⟨⟩

instance (priority := 2000) liftHomIdFun {a b : C} {la lb : Free (of C)} (f : a ⟶ b)
    {m : la ⟶ lb} [LiftHom f m] : LiftHom ((Pseudofunctor.id C).map f) m := ⟨⟩

-- 2-morphisms. Same rule as `liftHomComp`: wherever a middle cell appears, its `LiftHom`
-- premise comes first so the index is determined.
variable {a b c d : C} {la lb lc ld : Free (of C)}

instance liftHom₂Id (f : a ⟶ b) {m : la ⟶ lb} [LiftHom f m] : LiftHom₂ (𝟙 f) (𝟙 m) := ⟨⟩

instance liftHom₂Comp {f g h : a ⟶ b} {mf mg mh : la ⟶ lb} [LiftHom g mg] (η : f ⟶ g)
    (θ : g ⟶ h) {Γη : mf ⟶ mg} {Γθ : mg ⟶ mh} [LiftHom₂ η Γη] [LiftHom₂ θ Γθ] :
    LiftHom₂ (η ≫ θ) (Γη ≫ Γθ) := ⟨⟩

instance liftHom₂WhiskerLeft (f : a ⟶ b) {mf : la ⟶ lb} [LiftHom f mf] {g h : b ⟶ c}
    {mg mh : lb ⟶ lc} (η : g ⟶ h) {Γ : mg ⟶ mh} [LiftHom₂ η Γ] :
    LiftHom₂ (f ◁ η) (mf ◁ Γ) := ⟨⟩

instance liftHom₂WhiskerRight {f g : a ⟶ b} {mf mg : la ⟶ lb} (η : f ⟶ g) {Γ : mf ⟶ mg}
    [LiftHom₂ η Γ] (h : b ⟶ c) {mh : lb ⟶ lc} [LiftHom h mh] :
    LiftHom₂ (η ▷ h) (Γ ▷ mh) := ⟨⟩

instance liftHom₂AssocHom (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {mf : la ⟶ lb} {mg : lb ⟶ lc}
    {mh : lc ⟶ ld} [LiftHom f mf] [LiftHom g mg] [LiftHom h mh] :
    LiftHom₂ (α_ f g h).hom (α_ mf mg mh).hom := ⟨⟩

instance liftHom₂AssocInv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) {mf : la ⟶ lb} {mg : lb ⟶ lc}
    {mh : lc ⟶ ld} [LiftHom f mf] [LiftHom g mg] [LiftHom h mh] :
    LiftHom₂ (α_ f g h).inv (α_ mf mg mh).inv := ⟨⟩

instance liftHom₂LeftUnitorHom (f : a ⟶ b) {mf : la ⟶ lb} [LiftHom f mf] :
    LiftHom₂ (λ_ f).hom (λ_ mf).hom := ⟨⟩

instance liftHom₂LeftUnitorInv (f : a ⟶ b) {mf : la ⟶ lb} [LiftHom f mf] :
    LiftHom₂ (λ_ f).inv (λ_ mf).inv := ⟨⟩

instance liftHom₂RightUnitorHom (f : a ⟶ b) {mf : la ⟶ lb} [LiftHom f mf] :
    LiftHom₂ (ρ_ f).hom (ρ_ mf).hom := ⟨⟩

instance liftHom₂RightUnitorInv (f : a ⟶ b) {mf : la ⟶ lb} [LiftHom f mf] :
    LiftHom₂ (ρ_ f).inv (ρ_ mf).inv := ⟨⟩

end

section
variable {C D E : Type u} [Bicategory.{w, v} C] [Bicategory.{w, v} D] [Bicategory.{w, v} E]
variable {a b c : C} {la lb lc : Free (of C)}

-- the pseudofunctor constraints
instance liftHom₂Map₂ (F : C ⥤ᵖ D) {f g : a ⟶ b} {mf mg : la ⟶ lb} (η : f ⟶ g) {Γ : mf ⟶ mg}
    [LiftHom₂ η Γ] :
    LiftHom₂ (F.map₂ η) (map₂ (F : Fn (of C) (of D)) Γ) := ⟨⟩

instance liftHom₂MapIdHom (F : C ⥤ᵖ D) (x : C) {lx : Free (of C)} [LiftObj x lx] :
    LiftHom₂ (F.mapId x).hom (mapIdIso (s := of C) (t := of D) F lx).hom := ⟨⟩

instance liftHom₂MapIdInv (F : C ⥤ᵖ D) (x : C) {lx : Free (of C)} [LiftObj x lx] :
    LiftHom₂ (F.mapId x).inv (mapIdIso (s := of C) (t := of D) F lx).inv := ⟨⟩

instance liftHom₂MapCompHom (F : C ⥤ᵖ D) (f : a ⟶ b) (g : b ⟶ c) {mf : la ⟶ lb} {mg : lb ⟶ lc}
    [LiftHom f mf] [LiftHom g mg] :
    LiftHom₂ (F.mapComp f g).hom (mapCompIso (s := of C) (t := of D) F mf mg).hom := ⟨⟩

instance liftHom₂MapCompInv (F : C ⥤ᵖ D) (f : a ⟶ b) (g : b ⟶ c) {mf : la ⟶ lb} {mg : lb ⟶ lc}
    [LiftHom f mf] [LiftHom g mg] :
    LiftHom₂ (F.mapComp f g).inv (mapCompIso (s := of C) (t := of D) F mf mg).inv := ⟨⟩

-- and the constraints of a composite or identity pseudofunctor, decomposed by their `rfl`
-- expansions. These let goals mentioning `𝟙 C ≫ h` lift.
instance (priority := 2000) liftHom₂CompFunMap₂ (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) {f g : a ⟶ b}
    (η : f ⟶ g) {le₁ le₂ : Free (of E)} {mf mg : le₁ ⟶ le₂} {Γ : mf ⟶ mg}
    [LiftHom₂ (K.map₂ (F.map₂ η)) Γ] : LiftHom₂ ((F.comp K).map₂ η) Γ := ⟨⟩

instance (priority := 2000) liftHom₂CompFunMapIdHom (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) (x : C)
    {le₁ le₂ : Free (of E)} {mf mg : le₁ ⟶ le₂} {Γ : mf ⟶ mg}
    [LiftHom₂ (K.map₂ (F.mapId x).hom ≫ (K.mapId (F.obj x)).hom) Γ] :
    LiftHom₂ ((F.comp K).mapId x).hom Γ := ⟨⟩

instance (priority := 2000) liftHom₂CompFunMapIdInv (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) (x : C)
    {le₁ le₂ : Free (of E)} {mf mg : le₁ ⟶ le₂} {Γ : mf ⟶ mg}
    [LiftHom₂ ((K.mapId (F.obj x)).inv ≫ K.map₂ (F.mapId x).inv) Γ] :
    LiftHom₂ ((F.comp K).mapId x).inv Γ := ⟨⟩

instance (priority := 2000) liftHom₂CompFunMapCompHom (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) (u : a ⟶ b)
    (v : b ⟶ c) {le₁ le₂ : Free (of E)} {mf mg : le₁ ⟶ le₂} {Γ : mf ⟶ mg}
    [LiftHom₂ (K.map₂ (F.mapComp u v).hom ≫ (K.mapComp (F.map u) (F.map v)).hom) Γ] :
    LiftHom₂ ((F.comp K).mapComp u v).hom Γ := ⟨⟩

instance (priority := 2000) liftHom₂CompFunMapCompInv (F : C ⥤ᵖ D) (K : D ⥤ᵖ E) (u : a ⟶ b)
    (v : b ⟶ c) {le₁ le₂ : Free (of E)} {mf mg : le₁ ⟶ le₂} {Γ : mf ⟶ mg}
    [LiftHom₂ ((K.mapComp (F.map u) (F.map v)).inv ≫ K.map₂ (F.mapComp u v).inv) Γ] :
    LiftHom₂ ((F.comp K).mapComp u v).inv Γ := ⟨⟩

instance (priority := 2000) liftHom₂IdFunMap₂ {f g : a ⟶ b} {mf mg : la ⟶ lb} (η : f ⟶ g)
    {Γ : mf ⟶ mg} [LiftHom₂ η Γ] : LiftHom₂ ((Pseudofunctor.id C).map₂ η) Γ := ⟨⟩

instance (priority := 2000) liftHom₂IdFunMapIdHom (x : C) {lx : Free (of C)} [LiftObj x lx] :
    LiftHom₂ ((Pseudofunctor.id C).mapId x).hom (𝟙 (𝟙 lx)) := ⟨⟩

instance (priority := 2000) liftHom₂IdFunMapIdInv (x : C) {lx : Free (of C)} [LiftObj x lx] :
    LiftHom₂ ((Pseudofunctor.id C).mapId x).inv (𝟙 (𝟙 lx)) := ⟨⟩

instance (priority := 2000) liftHom₂IdFunMapCompHom (u : a ⟶ b) (v : b ⟶ c) {mu : la ⟶ lb}
    {mv : lb ⟶ lc} [LiftHom u mu] [LiftHom v mv] :
    LiftHom₂ ((Pseudofunctor.id C).mapComp u v).hom (𝟙 (mu ≫ mv)) := ⟨⟩

instance (priority := 2000) liftHom₂IdFunMapCompInv (u : a ⟶ b) (v : b ⟶ c) {mu : la ⟶ lb}
    {mv : lb ⟶ lc} [LiftHom u mu] [LiftHom v mv] :
    LiftHom₂ ((Pseudofunctor.id C).mapComp u v).inv (𝟙 (mu ≫ mv)) := ⟨⟩

end

end Mathlib.Tactic.FunctorCoherence

end CategoryTheory

namespace CategoryTheory.Mathlib.Tactic.FunctorCoherence

open Lean Elab Tactic Meta
open CategoryTheory

/-! ### Three-valued reifier queries — search outcomes are not mathematical refutations -/
/-- Three-valued search outcome for `LiftObj`/`LiftHom`/`LiftHom₂` queries:
a candidate was found, synthesis found no candidate, or the elapsed-heartbeat
classifier reported budget exhaustion. None is a mathematical refutation. -/
private inductive LiftVerdict
  /-- The lift was synthesised (instance search succeeded). -/
  | yes
  /-- Current synthesis found no candidate. This does not prove semantic nonexistence. -/
  | no
  /-- Elapsed-heartbeat classification indicates budget exhaustion; no conclusion about the goal. -/
  | budget
  deriving Inhabited

/-- `yes` / `no` / `UNKNOWN(budget)`. -/
private meta def LiftVerdict.str : LiftVerdict → String
  | .yes => "yes"
  | .no => "no"
  | .budget => "UNKNOWN(budget)"

noncomputable section

/-- Did this query fail because it ran out of budget rather than because it found nothing? -/
private meta def classifyFailure (budget h0 h1 : Nat) : LiftVerdict :=
  if budget != 0 && h1 - h0 ≥ budget * 1000 then .budget else .no

/-- Run a lifting query and classify it three ways. -/
private meta def liftVerdict (act : TacticM Unit) : TacticM LiftVerdict := do
  let budget := functorCoherence.searchHeartbeats.get (← getOptions)
  let h0 ← IO.getNumHeartbeats
  let ok ← tryCatch (do act; pure true) (fun _ => pure false)
  if ok then return .yes
  return classifyFailure budget h0 (← IO.getNumHeartbeats)

/-- Elaborate `<ident> <x>` (one of `liftO`/`liftH`/`lift₂`) and classify the outcome. -/
private meta def probeLift (fn : Name) (x : Expr) : TacticM LiftVerdict :=
  liftVerdict do
    Term.withoutErrToSorry do
      let s ← Term.exprToSyntax x
      let _ ← Term.elabTerm (← `($(mkIdent fn) $s)) none
      Term.synthesizeSyntheticMVarsNoPostponing

set_option quotPrecheck false in
/-- Build an interpreted candidate `(liftId _).map₂ (lift₂ e)` and force its
synthetic variables. The canonical instances are intended to reproduce `e`,
but an arbitrary empty marker does not guarantee that equality. The caller's
`MVarId.change` checks the original goal before the candidate is used. -/
meta def mkLiftMap₂LiftExpr (e : Expr) : TermElabM Expr := do
  let budget := functorCoherence.searchHeartbeats.get (← getOptions)
  let h0 ← IO.getNumHeartbeats
  let r ← Term.elabTerm
    (← ``((CategoryTheory.liftId _).map₂ (lift₂ $(← Term.exprToSyntax e)))) none
  let threw ← tryCatch (do Term.synthesizeSyntheticMVarsNoPostponing; pure false)
    (fun _ => pure true)
  let r ← instantiateMVars r
  if threw || r.hasExprMVar then
    match classifyFailure budget h0 (← IO.getNumHeartbeats) with
    | .budget =>
      throwError "functor_coherence: SEARCH BUDGET EXHAUSTED on this side:{indentExpr e}\n\
        ⚠️ This is a BUDGET RESULT, NOT A VERDICT — the goal may well be liftable.  Raise \
        `functorCoherence.searchHeartbeats` (currently {budget}) and re-run before concluding \
        anything about the goal."
    | _ =>
      throwError "functor_coherence: cannot lift this side into the free \
        bicategory-with-formal-pseudofunctors:{indentExpr e}\n\
        Search finished within budget ({budget}), so this IS a verdict: the side contains a \
        2-cell that is not constraint data, or a spelling the `Lift*` instances do not \
        decompose.  Run `vocab_audit`, then `probe_lifts`, and read its PER-LAYER VERDICT line \
        (`LiftObj`/`LiftHom`/`LiftHom₂`) rather than the offending term."
  return r

/-- Proves `η = θ` when both sides lift to parallel 2-cells of the free bicategory
with formal pseudofunctors within the configured search budget; fails otherwise. -/
meta def functorCoherence (extra : Array Name) (g : MVarId) : TermElabM Unit := g.withContext do
  withOptions (fun opts =>
      ((synthInstance.maxHeartbeats.set
        (synthInstance.maxSize.set opts (max 8192 (synthInstance.maxSize.get opts)))
          (functorCoherence.searchHeartbeats.get opts)).setBool
          `backward.isDefEq.respectTransparency false)) do
    let mut thms := [``Iso.trans, ``Iso.symm, ``Iso.refl,
      ``Bicategory.whiskerRightIso, ``Bicategory.whiskerLeftIso].foldl
      (·.addDeclToUnfoldCore ·) {}
    for n in extra do thms ← thms.addConst n
    let (ty, _) ← dsimp (← g.getType) (← Simp.mkContext (simpTheorems := #[thms]))
    let some (_, lhs, rhs) := (← whnfR ty).eq?
      | throwTacticEx `functor_coherence g "not an equation of 2-morphisms"
    let liftLhs ← mkLiftMap₂LiftExpr lhs
    let liftRhs ← mkLiftMap₂LiftExpr rhs
    let g₁ ← g.change (← mkEq liftLhs liftRhs)
    let [g₂] ← g₁.applyConst ``congrArg
      | throwTacticEx `functor_coherence g "congrArg failed"
    let [] ← g₂.applyConst ``Subsingleton.elim
      | throwTacticEx `functor_coherence g "Subsingleton.elim left goals"

end -- noncomputable

@[inherit_doc functorCoherence]
syntax "functor_coherence" (" [" ident,+ "]")? : tactic

elab_rules : tactic
  | `(tactic| functor_coherence) => withMainContext do
      functorCoherence #[] (← getMainGoal); replaceMainGoal []
  | `(tactic| functor_coherence [$ls,*]) => withMainContext do
      let ns ← ls.getElems.mapM fun i => realizeGlobalConstNoOverload i
      functorCoherence ns (← getMainGoal); replaceMainGoal []

/-- Diagnostic companion to `functor_coherence`: report the *minimal* 2-cell subterms of the goal
for which `LiftHom₂` cannot be synthesised, and for each whether the fault is at the object,
1-cell or 2-cell layer. -/
@[nolint defsWithUnderscore]
elab "probe_lifts" : tactic => withMainContext do
  withOptions (fun o => ((synthInstance.maxHeartbeats.set
      (synthInstance.maxSize.set o 8192)
        (functorCoherence.searchHeartbeats.get o)).setBool
        `backward.isDefEq.respectTransparency false)) do
    let ty ← whnfR (← (← getMainGoal).getType)
    let some (_, lhs, rhs) := ty.eq? | throwError "probe_lifts: not an equation"
    let ref ← IO.mkRef (#[] : Array Expr)
    for side in #[lhs, rhs] do
      side.forEach fun e => do
        unless e.hasLooseBVars do
          let t ← (do whnfR (← inferType e)) <|> pure (mkSort 0)
          if t.isAppOfArity ``Quiver.Hom 4 then
            let a ← (do whnfR (t.getArg! 0)) <|> pure (mkSort 0)
            if a.isAppOfArity ``Quiver.Hom 4 then
              ref.modify (·.push e)
    let subs ← ref.get
    let mut fails : Array Expr := #[]
    let mut unknown : Array Expr := #[]
    for e in subs do
      match ← probeLift ``lift₂ e with
      | .yes => pure ()
      | .no => fails := fails.push e
      | .budget => unknown := unknown.push e
    let minimal := fails.filter fun e =>
      ! fails.any fun e' => e' != e && (e.find? (· == e')).isSome
    logInfo m!"probe_lifts: {subs.size} two-cell subterms, {fails.size} unliftable, \
      {minimal.size} minimal, {unknown.size} UNKNOWN(budget)"
    unless unknown.isEmpty do
      logInfo m!"⚠️ probe_lifts: {unknown.size} two-cell queries hit the search budget. \
        Those are NOT verdicts — raise `functorCoherence.searchHeartbeats` and re-run before \
        concluding anything from this report."
    let ref1 ← IO.mkRef (#[] : Array Expr)
    for side in #[lhs, rhs] do
      side.forEach fun e => do
        unless e.hasLooseBVars do
          let t ← (do whnfR (← inferType e)) <|> pure (mkSort 0)
          if t.isAppOfArity ``Quiver.Hom 4 then
            let a ← (do whnfR (t.getArg! 0)) <|> pure (mkSort 0)
            unless a.isAppOfArity ``Quiver.Hom 4 do ref1.modify (·.push e)
    let ones ← ref1.get
    let mut f1 : Array Expr := #[]
    let mut u1 : Array Expr := #[]
    for e in ones do
      match ← probeLift ``liftH e with
      | .yes => pure ()
      | .no => f1 := f1.push e
      | .budget => u1 := u1.push e
    let min1 := f1.filter fun e => ! f1.any fun e' => e' != e && (e.find? (· == e')).isSome
    logInfo m!"probe_lifts: {ones.size} one-cell subterms, {f1.size} unliftable, \
      {min1.size} minimal, {u1.size} UNKNOWN(budget)"
    for e in min1 do logInfo m!"MINIMAL UNLIFTABLE 1-CELL:{indentExpr e}"
    for e in minimal do
      let T ← whnfR (← inferType e)
      let mut verdict := m!"(could not read endpoints)"
      if T.isAppOfArity ``Quiver.Hom 4 then
        let H ← whnfR (T.getArg! 0)
        let f := T.getArg! 2
        let g := T.getArg! 3
        if H.isAppOfArity ``Quiver.Hom 4 then
          let a := H.getArg! 2
          let b := H.getArg! 3
          let oa ← probeLift ``liftO a
          let ob ← probeLift ``liftO b
          let hf ← probeLift ``liftH f
          let hg ← probeLift ``liftH g
          verdict := m!"LiftObj src={oa.str} tgt={ob.str} | LiftHom src={hf.str} tgt={hg.str}"
          match oa with
          | .yes => pure ()
          | _ => logInfo m!"BAD OBJECT:{indentExpr a}"
          match hf, oa, ob with
          | .yes, .yes, .yes => pure ()
          | _, _, _ =>
            logInfo m!"BAD 1-CELL:{indentExpr f}"
            withOptions (fun o => pp.explicit.set o true) do
              logInfo m!"BAD 1-CELL, EXPLICIT:{indentExpr f}"
      logInfo m!"MINIMAL UNLIFTABLE:{indentExpr e}\n{verdict}"

/-- Diagnostic: print the head constant and arity of the smallest subterms of the goal that
mention a given constant. Used to read off the exact shape of a rewrite site. -/
@[nolint defsWithUnderscore]
elab "dump_sites" n:ident : tactic => withMainContext do
  let nm := n.getId
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let ref ← IO.mkRef (#[] : Array Expr)
  tgt.forEach fun e => do
    unless e.hasLooseBVars do
      if e.isApp && e.getAppFn.isConst && !e.getAppFn.isConstOf nm &&
          (e.find? (fun y => y.isConstOf nm)).isSome then
        ref.modify (·.push e)
  let subs := (← ref.get).qsort (fun a b => a.approxDepth < b.approxDepth)
  for e in subs[0:6] do
    logInfo m!"HEAD {e.getAppFn} / {e.getAppNumArgs} args"

/-- Diagnostic: descend from each side of the goal along the 2-cell structure that `LiftHom₂`
actually recurses on, and report the deepest term that fails while all of its 2-cell children
succeed. -/
@[nolint defsWithUnderscore]
elab "probe_cause" : tactic => withMainContext do
  withOptions (fun o => ((synthInstance.maxHeartbeats.set
      (synthInstance.maxSize.set o 8192)
        (functorCoherence.searchHeartbeats.get o)).setBool
        `backward.isDefEq.respectTransparency false)) do
    let ty ← whnfR (← (← getMainGoal).getType)
    let some (_, lhs, rhs) := ty.eq? | throwError "probe_cause: not an equation"
    let isTwoCell : Expr → TacticM Bool := fun e => do
      if e.hasLooseBVars then return false
      let t ← (do whnfR (← inferType e)) <|> pure (mkSort 0)
      if t.isAppOfArity ``Quiver.Hom 4 then
        let a ← (do whnfR (t.getArg! 0)) <|> pure (mkSort 0)
        return a.isAppOfArity ``Quiver.Hom 4
      return false
    let mut sawBudget := false
    let lifts : Expr → TacticM Bool := fun e => do
      match ← probeLift ``lift₂ e with
      | .yes => pure true
      | _ => pure false
    for side in #[lhs, rhs] do
      let mut cur := side
      let mut go := true
      while go do
        go := false
        for c in cur.getAppArgs do
          if (← isTwoCell c) && !(← lifts c) then
            cur := c; go := true; break
        pure ()
      let T ← whnfR (← inferType cur)
      let mut ep := m!"(endpoints unreadable)"
      if T.isAppOfArity ``Quiver.Hom 4 then
        let src := T.getArg! 2
        let tgt := T.getArg! 3
        let s1 ← probeLift ``liftH src
        let s2 ← probeLift ``liftH tgt
        let isBudget : LiftVerdict → Bool := fun | .budget => true | _ => false
        if isBudget s1 || isBudget s2 then sawBudget := true
        ep := m!"LiftHom src={s1.str} tgt={s2.str}"
        match s1 with
        | .yes => pure ()
        | _ => logInfo m!"CAUSE BAD SRC 1-CELL:{indentExpr src}"
        match s2 with
        | .yes => pure ()
        | _ => logInfo m!"CAUSE BAD TGT 1-CELL:{indentExpr tgt}"
      let cv ← probeLift ``lift₂ cur
      match cv with
      | .budget => sawBudget := true
      | _ => pure ()
      logInfo m!"CAUSE (2-cell {cv.str}; {ep}; head {cur.getAppFn}):{indentExpr cur}"
    if sawBudget then
      logInfo m!"⚠️ probe_cause: at least one query hit the search budget. \
        A BUDGET result is NOT a cause — raise `functorCoherence.searchHeartbeats` and re-run."

/-- Diagnostic: enumerate the head constants of every subterm of the goal, with counts. No
instance search, so it is cheap. The census helps inspect the current vocabulary; it does not decide
mathematical provability. -/
@[nolint defsWithUnderscore]
elab "vocab_audit" : tactic => withMainContext do
  let tgt ← instantiateMVars (← (← getMainGoal).getType)
  let ref ← IO.mkRef (#[] : Array Name)
  tgt.forEach fun e => do
    match e.getAppFn with
    | .const n _ => ref.modify (·.push n)
    | _ => pure ()
  let names ← ref.get
  let uniq := names.toList.eraseDups
  let counted := (uniq.map fun n => (n, (names.filter (· == n)).size)).toArray
  for (n, c) in counted.qsort (fun a b => a.2 > b.2) do
    logInfo m!"{c} {n}"

end CategoryTheory.Mathlib.Tactic.FunctorCoherence
