/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.SessionTypes.Endpoint.Fragment
public import CSLibExt.Languages.SessionTypes.Endpoint.Renaming
import CSLibExt.Languages.ClassicalProcesses.Reduction

/-!
# Name transformations for π-calculus transitions

We use the capture-avoiding `mapProc` on `PiCalculus.Proc` from endpoint typing.
No typing or closedness condition is needed.
-/

@[expose] public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

/-- Processes built from inaction, output, input, parallel composition and restriction alone. -/
abbrev Core := FiniteLinear

/-- Extending two name transformations under a binder respects composition. -/
theorem under_comp (f g : Name → Name) : under (f ∘ g) = under f ∘ under g := by
  funext a
  rcases a with n | _ | i
  · exact (under_lift_zero f (g (.const n))).symm
  · rfl
  · exact (under_lift_zero f (g (.var i))).symm

/-- Applying two name transformations to a process acts by their composite. -/
theorem map_comp (f g : Name → Name) (p : Proc) :
    mapProc f (mapProc g p) = mapProc (f ∘ g) p := by
  induction p generalizing f g <;> simp [mapProc, under_comp, *]

/-- The identity name transformation fixes every process. -/
theorem map_id (p : Proc) : mapProc id p = p := by
  have e : under id = id := by
    funext a
    rcases a with n | _ | i <;> simp [under, liftName]
  induction p <;> simp [mapProc, *]

/-- Lifting before an extended transformation is lifting after the original one. -/
theorem map_lift (f : Name → Name) (p : Proc) :
    mapProc (under f) (liftProc 0 p) = liftProc 0 (mapProc f p) := by
  rw [← mapProc_liftName, ← mapProc_liftName, map_comp, map_comp]
  exact congrArg (fun g => mapProc g p) (funext (under_lift_zero f))

/-- The two new indices may be exchanged before or after transforming outer names. -/
theorem map_swap (f : Name → Name) (p : Proc) :
    mapProc (under (under f)) (swapProc 0 p) = swapProc 0 (mapProc (under (under f)) p) := by
  rw [← mapProc_swapNameAt, ← mapProc_swapNameAt, map_comp, map_comp]
  congr 1
  have e (a : Name) : swapNameAt 0 (liftName 0 (liftName 0 a)) = liftName 0 (liftName 0 a) := by
    cases a <;> simp [liftName, swapNameAt]
  funext a
  rcases a with n | _ | _ | i
  · exact (e (f (.const n))).symm
  · rfl
  · rfl
  · exact (e (f (.var i))).symm

/-- Transforming an instantiated body transforms the argument and the open body. -/
theorem map_subst (f : Name → Name) (p : Proc) (a : Name) :
    mapProc f (subst p a) = subst (mapProc (under f) p) (f a) := by
  simp only [subst, ← mapProc_substName, map_comp]
  congr 1
  funext x
  rcases x with n | _ | i
  · exact (substName_liftName (f a) (f (.const n)) 0).symm
  · rfl
  · exact (substName_liftName (f a) (f (.var i)) 0).symm

/-- Structural congruence is stable under arbitrary capture-avoiding name transformations. -/
theorem map_cong (f : Name → Name) {p q : Proc} (h : Cong p q) :
    Cong (mapProc f p) (mapProc f q) := by
  induction h generalizing f with
  | refl => exact .refl _
  | symm _ ih => exact (ih f).symm
  | trans _ _ ih ig => exact (ih f).trans (ig f)
  | par_comm => exact .par_comm _ _
  | par_assoc => exact .par_assoc _ _ _
  | par_nil => exact .par_nil _
  | par_cong _ _ ih ig => exact .par_cong (ih f) (ig f)
  | nu_cong _ ih => exact .nu_cong (ih (under f))
  | scope => simp only [mapProc, map_lift]; exact .scope _ _
  | sum_cong _ _ ih ig => exact .sum_cong (ih f) (ig f)
  | out_cong _ _ _ ih => exact .out_cong _ _ (ih f)
  | inp_cong _ _ ih => exact .inp_cong _ (ih (under f))
  | repl_cong _ ih => exact .repl_cong (ih f)
  | nu_nil => exact .nu_nil
  | nu_swap => simp only [mapProc, map_swap]; exact .nu_swap _
  | repl_unfold => exact .repl_unfold _

/-- Exchange moves the gap left by lifting at zero to index one, by
`Cslib.ClassicalProcesses.swapNameAt_comp_liftName` on names. -/
theorem swap_lift (p : Proc) : swapProc 0 (liftProc 0 p) = liftProc 1 p := by
  rw [← mapProc_swapNameAt, ← mapProc_liftName, map_comp,
    ClassicalProcesses.swapNameAt_comp_liftName, mapProc_liftName]

/-- Exchange moves the gap left by lifting at one to index zero. -/
theorem swap_lift_one (p : Proc) : swapProc 0 (liftProc 1 p) = liftProc 0 p := by
  rw [← swap_lift, swapProc_swapProc]

/-- Instantiating a body shifted above index zero with the new zero restores the body. -/
theorem subst_enter (p : Proc) : subst (liftProc 1 p) (.var 0) = p := by
  have e : substName (.var 0) 0 ∘ liftName 1 = id := by
    funext x
    rcases x with n | _ | i <;> rfl
  rw [subst, ← mapProc_substName, ← mapProc_liftName, map_comp, e, map_id]

/-- Instantiating index one after exchanging indices zero and one instantiates zero. -/
theorem subst_exchange (p : Proc) (a : Name) :
    substProc a 1 (swapProc 0 p) = subst p a := by
  have e : substName a 1 ∘ swapNameAt 0 = substName a 0 := by
    funext x
    rcases x with n | _ | _ | i <;> rfl
  rw [← mapProc_substName, ← mapProc_swapNameAt, map_comp, e, mapProc_substName, subst]

/-- The two orders of three adjacent exchanges reverse the same three indices. -/
theorem swap_braid (p : Proc) :
    swapProc 1 (swapProc 0 (swapProc 1 p)) = swapProc 0 (swapProc 1 (swapProc 0 p)) := by
  simp only [← mapProc_swapNameAt, map_comp]
  congr 1
  funext a
  rcases a with n | _ | _ | _ | i <;> rfl

end Cslib.PiCalculus.Harmony
