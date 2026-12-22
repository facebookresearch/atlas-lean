/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Testing.IocoSoundness

/-!
# Minimal soundness examples for ioco testing

Tau-free examples over `Bool` states: the specification passes its
generated tests, while a mutant with a wrong output fails and is shown
not to conform by soundness contraposition.

- A quiet mutant with no outputs fails on quiescence and is shown not to conform.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Testing.Ioco.SoundnessTests

/-- Spec: input self-loops plus `false --output true--> true`. -/
def spec : LTS Bool (Action Unit Bool) where
  Tr s label t :=
    match label with
    | .input _ => s = t
    | .output o => o = true ∧ s = false ∧ t = true
    | .tau => False
/-- Mutant: input self-loops plus `false --output false--> true`. -/
def badImpl : LTS Bool (Action Unit Bool) where
  Tr s label t :=
    match label with
    | .input _ => s = t
    | .output o => o = false ∧ s = false ∧ t = true
    | .tau => False
/-- Observe any output, expecting `true`; quiescence fails. -/
def tObs : TestCase Unit Bool :=
  .observe (fun o => if o then .pass else .fail) .fail
/-- Offer input `()`, expecting output `true` on interruption. -/
def tOff : TestCase Unit Bool :=
  .offer () .pass (fun o => if o then .pass else .fail)
/-- With no tau steps, silent closure from `false` is just `false`. -/
private theorem tauSTr_spec_false (t : Bool) : spec.τSTr false t ↔ t = false := by
  constructor
  · intro h
    unfold LTS.τSTr at h
    cases h with
    | refl => rfl
    | tail _ h2 => exact False.elim h2
  · rintro rfl
    exact LTS.τSTr.refl
/-- (a) The empty word leaves only the start state behind. -/
theorem spec_after_nil : after spec false [] = {false} := by
  ext t
  rw [mem_after_nil, tauSTr_spec_false, Set.mem_singleton_iff]
/-- Only output `true` is possible from `{false}`. -/
private theorem mem_out_some_true : some true ∈ out spec {false} := by
  change ∃ s ∈ ({false} : Set Bool), ∃ t, spec.Tr s (.output true) t
  exact ⟨false, rfl, true, rfl, rfl, rfl⟩
/-- Output `false` is impossible from `{false}`. -/
private theorem mem_out_some_false : some false ∉ out spec {false} := by
  rintro ⟨s, _, _, ht⟩
  exact Bool.false_ne_true ht.1
/-- Quiescence is impossible from `{false}`. -/
private theorem mem_out_none : (none : Option Bool) ∉ out spec {false} := by
  rintro ⟨s, hs, hq⟩
  rw [Set.mem_singleton_iff] at hs
  subst hs
  exact hq.1 ⟨true, true, rfl, rfl, rfl⟩
/-- Any output from `{false}` must be `true`. -/
private theorem out_some_of_mem (o : Bool) (h : some o ∈ out spec {false}) : o = true := by
  obtain ⟨s, _, _, ht⟩ := h
  exact ht.1
/-- (b) The outputs from `{false}` are exactly `{some true}`. -/
theorem spec_out_start : out spec {false} = {some true} := by
  ext o
  cases o with
  | some a =>
      cases a with
      | true =>
          exact iff_of_true mem_out_some_true (Set.mem_singleton_iff.mpr rfl)
      | false =>
          refine iff_of_false mem_out_some_false ?_
          simp
  | none =>
      refine iff_of_false mem_out_none ?_
      simp
/-- (c) The observe test is generated from the start state. -/
theorem gen_tObs : GeneratedFrom spec false tObs := by
  unfold GeneratedFrom tObs
  rw [spec_after_nil]
  refine Generated.observe _ _ _ ?_ ?_ ?_ ?_
  · intro o h
    have ho := out_some_of_mem o h
    subst ho
    exact Generated.stop _
  · intro o h
    cases o with
    | true => exact False.elim (h mem_out_some_true)
    | false => rfl
  · intro h
    exact False.elim (mem_out_none h)
  · intro _
    rfl
/-- The input word `[inl ()]` keeps `false` reachable. -/
private theorem after_inl_nonempty : (afterSet spec {false} [Sum.inl ()]).Nonempty := by
  refine ⟨false, ?_⟩
  rw [afterSet_singleton]
  change (suspension spec).SMTr false [Action.input ()] false
  have hstep : (suspension spec).Tr false (Action.input ()) false := rfl
  exact LTS.SMTr.stepL (LTS.STr.single hstep) (LTS.SMTr.refl _ _)
/-- (d) The offer test is generated from the start state. -/
theorem gen_tOff : GeneratedFrom spec false tOff := by
  unfold GeneratedFrom tOff
  rw [spec_after_nil]
  refine Generated.offer _ _ _ _ after_inl_nonempty (Generated.stop _) ?_ ?_
  · intro o h
    have ho := out_some_of_mem o h
    subst ho
    exact Generated.stop _
  · intro o h
    cases o with
    | true => exact False.elim (h mem_out_some_true)
    | false => rfl
/-- (e) Input self-loops make every state weakly input-enabled. -/
private theorem inputEnabled_of_selfLoop (lts : LTS Bool (Action Unit Bool))
    (h : ∀ s, lts.Tr s (.input ()) s) : InputEnabled lts false := by
  intro s _ i
  cases i
  exact ⟨s, LTS.STr.single (h s)⟩
theorem spec_inputEnabled : InputEnabled spec false :=
  inputEnabled_of_selfLoop spec (fun _ => rfl)
theorem bad_inputEnabled : InputEnabled badImpl false :=
  inputEnabled_of_selfLoop badImpl (fun _ => rfl)
/-- (f) The specification conforms to itself. -/
theorem spec_conforms : Conforms spec false spec false :=
  ⟨spec_inputEnabled, fun _ _ => Set.Subset.rfl⟩
theorem spec_passes_tObs : Passes spec false tObs :=
  ioco_tests_sound spec spec false false tObs spec_conforms gen_tObs
theorem spec_passes_tOff : Passes spec false tOff :=
  ioco_tests_sound spec spec false false tOff spec_conforms gen_tOff
/-- The mutant takes a wrong-output step into a failing configuration. -/
private theorem bad_obs_step : Step badImpl (false, tObs) (true, TestCase.fail) := by
  have hstep : (suspension badImpl).Tr false (Action.output (some false)) true :=
    ⟨rfl, rfl, rfl⟩
  unfold tObs
  exact Step.outputObserve (o := false) hstep
/-- (g) The mutant fails the observe test, hence does not conform. -/
theorem bad_fails_tObs : ¬Passes badImpl false tObs := by
  intro h
  have hr : Relation.ReflTransGen (Step badImpl) (false, tObs) (true, TestCase.fail) :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl bad_obs_step
  exact h _ hr rfl
theorem bad_not_conforms : ¬Conforms badImpl false spec false := by
  intro h
  exact bad_fails_tObs (ioco_tests_sound spec badImpl false false tObs h gen_tObs)
/-- Quiet mutant: input self-loops only; no outputs, no tau. -/
def quietImpl : LTS Bool (Action Unit Bool) where
  Tr s label t :=
    match label with
    | .input _ => s = t
    | .output _ => False
    | .tau => False
/-- Every state of the quiet mutant is quiescent. -/
private theorem quiet_quiescent (s : Bool) : Quiescent quietImpl s :=
  ⟨fun ⟨_, _, h⟩ => h, fun ⟨_, h⟩ => h⟩
theorem quiet_inputEnabled : InputEnabled quietImpl false :=
  inputEnabled_of_selfLoop quietImpl (fun _ => rfl)
/-- The quiet mutant takes a suspension step into a failing configuration. -/
private theorem quiet_theta_step :
    Step quietImpl (false, tObs) (false, TestCase.fail) := by
  have hstep : (suspension quietImpl).Tr false (Action.output none) false :=
    ⟨rfl, quiet_quiescent false⟩
  unfold tObs
  exact Step.theta hstep
/-- The quiet mutant fails the observe test, hence does not conform. -/
theorem quiet_fails_tObs : ¬Passes quietImpl false tObs := by
  intro h
  have hr : Relation.ReflTransGen (Step quietImpl) (false, tObs) (false, TestCase.fail) :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl quiet_theta_step
  exact h _ hr rfl
theorem quiet_not_conforms : ¬Conforms quietImpl false spec false := by
  intro h
  exact quiet_fails_tObs (ioco_tests_sound spec quietImpl false false tObs h gen_tObs)
/-- Input continuation of `tOffer2`: keep observing after the input fires. -/
def tOffer2In : TestCase Unit Bool :=
  .observe (fun _ => .pass) .fail
/-- On `true` the test keeps observing with the given observe tree, on `false` it fails. -/
def tOffer2Out : Bool → TestCase Unit Bool :=
  fun o => if o then .observe (fun _ => .fail) .pass else .fail
/-- Offer `()` with distinct input and interrupting-output continuations. -/
def tOffer2 : TestCase Unit Bool :=
  .offer () tOffer2In tOffer2Out
/-- The offered input fires into exactly the input continuation. -/
theorem offer_input_step : Step spec (false, tOffer2) (false, tOffer2In) := by
  have hstep : (suspension spec).Tr false (Action.input ()) false := rfl
  unfold tOffer2
  exact Step.input hstep
/-- An interrupting `true` output lands in exactly its own continuation. -/
theorem offer_output_step : Step spec (false, tOffer2) (true, tOffer2Out true) := by
  have hstep : (suspension spec).Tr false (Action.output (some true)) true :=
    ⟨rfl, rfl, rfl⟩
  unfold tOffer2
  exact Step.outputOffer (o := true) hstep

#print axioms spec_after_nil
#print axioms spec_out_start
#print axioms gen_tObs
#print axioms gen_tOff
#print axioms spec_inputEnabled
#print axioms bad_inputEnabled
#print axioms spec_conforms
#print axioms spec_passes_tObs
#print axioms spec_passes_tOff
#print axioms bad_fails_tObs
#print axioms bad_not_conforms
#print axioms quiet_fails_tObs
#print axioms quiet_not_conforms
#print axioms offer_input_step
#print axioms offer_output_step

end Cslib.Testing.Ioco.SoundnessTests
