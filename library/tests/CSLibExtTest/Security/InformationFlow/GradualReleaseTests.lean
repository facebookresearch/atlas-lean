/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Security.InformationFlow.GradualRelease

/-! # Tests for gradual release -/

namespace Cslib.Security.InformationFlow.GradualReleaseTests

open Cslib.Security.InformationFlow ObservationConfig

private theorem take_terminate {Γ : Nat → Bool} :
    ([LowEvent.terminate] : List (LowEvent Γ)).take 0 = [] ∧
      ([LowEvent.terminate] : List (LowEvent Γ)).take (0 + 1) = [.terminate] :=
  ⟨rfl, rfl⟩

/- `skip` satisfies gradual release: its only complete trace is the termination event, which
leaves the knowledge unchanged. -/
example (Γ : Nat → Bool) : GradualRelease Γ CommandMarks.skip := by
  unfold GradualRelease
  intro low₀ trace htrace i hi _
  obtain ⟨s, t, -, hemit⟩ := mem_traceLanguage_iff.mp htrace
  obtain ⟨rfl, -⟩ := emits_skip_terminated_iff.mp hemit
  obtain rfl : i = 0 := by simpa using hi
  rw [take_terminate.1, take_terminate.2, terminationInsensitiveKnowledge_nil]
  ext u
  exact ⟨fun hu => ⟨⟨hu.1, _, emits_skip_terminated_iff.mpr ⟨rfl, rfl⟩⟩, hu⟩, fun h => h.2⟩

private theorem emits_assign_high (Γ : Nat → Bool) (s : IMP.State) {x : Nat} (hx : Γ x = true)
    (e : IMP.AExp) (release : Bool) :
    Emits Γ (.running (.assign (x := x) (e := e) release) s) [.terminate]
      (.terminated (Function.update s x (e.eval s))) := by
  refine emits_iff.mpr ⟨[none, some .terminate], ?_, rfl⟩
  refine LTS.MTr.stepL (s2 := .running .skip (Function.update s x (e.eval s))) ?_ ?_
  · simpa only [hx, Bool.true_eq_false, ite_false] using tr_assign Γ s x e release
  · exact LTS.MTr.single _ (tr_terminated_iff.mpr ⟨rfl, rfl, rfl⟩)

/- An assignment to a high variable, marked or not, satisfies gradual release. -/
example (Γ : Nat → Bool) {x : Nat} (hx : Γ x = true) (e : IMP.AExp) (release : Bool) :
    GradualRelease Γ (.assign (x := x) (e := e) release) := by
  unfold GradualRelease
  intro low₀ trace htrace i hi _
  rw [traceLanguage_assign_high Γ hx e release low₀, Set.mem_singleton_iff] at htrace
  subst htrace
  obtain rfl : i = 0 := by simpa using hi
  rw [take_terminate.1, take_terminate.2, terminationInsensitiveKnowledge_nil]
  ext u
  exact ⟨fun hu => ⟨⟨hu.1, _, emits_assign_high Γ u hx e release⟩, hu⟩, fun h => h.2⟩

/-! An ordinary assignment of a high variable to a low one violates gradual release: the write
event is not a release event, yet it reveals the high value. Variable `0` is low and every other
variable is high. -/

private def policy (x : Nat) : Bool := x != 0

private def store (low high : Nat) : Nat → Nat := fun x => if x = 0 then low else high

private def publicValue (value : Nat) : {x : Nat // policy x = false} → Nat := fun _ => value

/- The write event of `x₀ := x₁` from any store carries the value of `x₁`. -/
private theorem write_low (s : Nat → Nat) :
    (fun y : {y : Nat // policy y = false} =>
      Function.update s 0 ((IMP.AExp.var 1).eval s) y.val) = publicValue (s 1) := by
  funext y
  have hy : y.val = 0 := by simpa [policy] using y.property
  simp [publicValue, hy, IMP.AExp.eval]

private theorem emits_leak (s : Nat → Nat) :
    Emits policy (.running (.assign (x := 0) (e := .var 1) false) s)
      [.write (publicValue (s 1)), .terminate]
      (.terminated (Function.update s 0 ((IMP.AExp.var 1).eval s))) := by
  refine emits_iff.mpr ⟨[some (.write (publicValue (s 1))), some .terminate], ?_, rfl⟩
  refine LTS.MTr.stepL (s2 := .running .skip (Function.update s 0 ((IMP.AExp.var 1).eval s))) ?_
    (LTS.MTr.single _ (tr_terminated_iff.mpr ⟨rfl, rfl, rfl⟩))
  have h := tr_assign policy s 0 (.var 1) false
  simp only [show policy 0 = false by decide, ↓reduceIte, Bool.false_eq_true] at h
  rwa [write_low] at h

/- From the store `store 0 1`, no run of `x₀ := x₁` emits the write event of the value `0`. -/
private theorem not_emits_write_zero (q : ObservationConfig) :
    ¬ Emits policy (.running (.assign (x := 0) (e := .var 1) false) (store 0 1))
      [.write (publicValue 0)] q := by
  intro h
  obtain ⟨labels, hrun, hlabels⟩ := emits_iff.mp h
  cases hrun with
  | refl => simp at hlabels
  | stepL hstep hrest =>
    rename_i event q₁ rest
    cases q₁ with
    | terminated u => cases (tr_terminated_iff.mp hstep).1
    | running m u =>
      obtain ⟨_, hm⟩ := tr_running_iff.mp hstep
      cases hm
      simp only [show policy 0 = false by decide, ↓reduceIte, Bool.false_eq_true,
        write_low, List.filterMap_cons, id_eq, List.cons.injEq, LowEvent.write.injEq] at hlabels
      have := congrFun hlabels.1 ⟨0, rfl⟩
      simp [publicValue, store] at this

example : ¬ GradualRelease policy (.assign (x := 0) (e := .var 1) false) := by
  unfold GradualRelease
  intro h
  have hmem : [.write (publicValue 0), .terminate] ∈
      traceLanguage policy (.assign (x := 0) (e := .var 1) false) (store 0 0) :=
    ⟨store 0 0, _, LowEquiv.refl policy false _, emits_leak (store 0 0)⟩
  have key := h (store 0 0) _ hmem 0 (by simp) (by simp)
  have hin : store 0 1 ∈ initialKnowledge policy (.assign (x := 0) (e := .var 1) false)
      (store 0 0) := by
    refine ⟨?_, _, _, emits_leak (store 0 1)⟩
    change LowEquiv policy (⊥ : Bool) _ _
    rw [lowEquiv_bot_iff]
    intro x hx
    have hx' : x = 0 := by simpa [policy] using hx
    simp [store, hx']
  have hk : store 0 1 ∈ terminationInsensitiveKnowledge policy
      (.assign (x := 0) (e := .var 1) false) (store 0 0)
      (([.write (publicValue 0), .terminate] : List (LowEvent policy)).take 0) := by
    rw [show (([.write (publicValue 0), .terminate] : List (LowEvent policy)).take 0) = [] from rfl,
      terminationInsensitiveKnowledge_nil]
    exact hin
  rw [key] at hk
  obtain ⟨q, hq⟩ := hk.1.2
  exact not_emits_write_zero q hq

end Cslib.Security.InformationFlow.GradualReleaseTests
