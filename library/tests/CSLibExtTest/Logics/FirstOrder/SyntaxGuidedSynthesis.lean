/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.FirstOrder.SyntaxGuidedSynthesis

open TypedFirstOrder Cslib.Synthesis.SyGuS

namespace SyntaxGuidedSynthesisTest

private inductive Func : List Bool → Bool → Type
  | const : Func [] false
  | binary : Func [false, true] false

private def L : Signature Bool := ⟨Func, fun _ ↦ Empty⟩
private abbrev D := [false, true]
private abbrev Inputs := fun _ : Bool ↦ Unit
private abbrev Body := Term L (Parameter D) [] false
private abbrev Spec := Formula (extend L D false) Inputs []

private def first : Body := .free ⟨0, rfl⟩
private def constant : Body := .app .const (fun i ↦ i.elim0)

-- The terminal word preserves the argument order and both parameter positions.
example : prefixWord (.app .binary
    (Fin.cases first (Fin.cases (.free ⟨1, rfl⟩) (fun i ↦ i.elim0))) : Body) =
    [.func .binary, .param 0, .param 1] := rfl

private def call {Δ : List Bool} (x : Term (extend L D false) Inputs Δ false)
    (y : Term (extend L D false) Inputs Δ true) : Term (extend L D false) Inputs Δ false :=
  .app .target (Fin.cases x (Fin.cases y (fun i ↦ i.elim0)))

-- Calls inside calls, under two binders. The free input stays free; the reference to the
-- outer binder still skips the inner one.
example : expand first (.all false (.all true
    (.equal (call (call (.free ()) (.bound .zero)) (.bound .zero))
      (call (.bound (.succ .zero)) (.bound .zero)))) : Spec) =
    .all false (.all true (.equal (.free ()) (.bound (.succ .zero)))) := rfl

-- Two positions of the same sort still select different arguments.
example (a b : Term L Inputs [] false) :
    plug (dom := [false, false]) (Fin.cases a (Fin.cases b (fun i ↦ i.elim0)))
      (.free ⟨1, rfl⟩) = b := rfl

-- The unknown symbol may also be nullary.
example : prefixWord (.app .const (fun i ↦ i.elim0) : Term L (Parameter []) [] false) =
    [.func .const] := rfl

example : expandTerm (Γ := Inputs) (Δ := [])
    (.app .const (fun i ↦ i.elim0) : Term L (Parameter []) [] false)
    (.app .target (fun i ↦ i.elim0)) = .app .const (fun i ↦ i.elim0) := by
  apply congrArg (Term.app (L := L) (Γ := Inputs) (Δ := []) .const)
  funext i
  exact Fin.elim0 i

private def model : Interpretation L where
  Carrier _ := Bool
  nonempty_carrier _ := ⟨false⟩
  function _ _ := false
  RelMap p _ := nomatch p

private noncomputable def singletonGrammar :
    {g : ContextFreeGrammar (Token L D) // g.language = {prefixWord first}} :=
  Classical.indefiniteDescription _ (Cslib.Language.IsContextFree.singleton_word _)

private noncomputable def problem (φ : Spec) : Problem L D false Inputs where
  theory := ⟨{model}, ⟨model, rfl⟩⟩
  grammar := singletonGrammar.val
  wellSorted word hw := by
    rw [Cslib.Language.languageFrom_initial, singletonGrammar.property] at hw
    exact ⟨first, hw.symm⟩
  spec := φ

private def identitySpec : Spec := .equal (call (.free ()) (.free ())) (.free ())

example : (problem identitySpec).IsSolution first := by
  constructor
  · change prefixWord first ∈ singletonGrammar.val.language
    rw [singletonGrammar.property]
    exact rfl
  · intro _ _ _
    rfl

-- The specification alone accepts any body, but the grammar excludes the constant.
example : ¬ (problem (.implies .falsum .falsum)).IsSolution constant := by
  intro h
  have hw : prefixWord constant ∈ singletonGrammar.val.language := h.1
  rw [singletonGrammar.property] at hw
  change [Token.func (L := L) (dom := D) .const] = [.param 0] at hw
  cases hw

-- The projection is generated, but its free input need not equal the background constant.
example : ¬ (problem (.equal (call (.free ()) (.free ()))
    (.app (.original .const) (fun i ↦ i.elim0)))).IsSolution first := by
  intro h
  have he : true = false := h.2 model rfl (fun _ _ ↦ true)
  cases he

end SyntaxGuidedSynthesisTest
