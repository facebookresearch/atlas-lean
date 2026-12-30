/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Harmony.Parallel
import CSLibExt.Languages.SessionTypes.Endpoint.RecursiveTrigger

/-!
# Exposing communicating prefixes

First expose the receiver opposite a single output. Then peel the sender's
parallel and restriction frames, carrying the whole receiver along. This order
avoids a measure on pairs of derivations when the other process must be lifted.
-/

public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

variable {p q r s : Proc} {a b : Name}

/-- Exchange the last two components by `Runtime.parallel_interchange` with fourth process nil. -/
private theorem slide (p q r : Proc) : Cong (.par (.par p q) r) (.par (.par p r) q) :=
  (Cong.par_cong (.refl _) (Cong.par_nil r).symm).trans
    ((Runtime.parallel_interchange p q r .nil).trans (.par_cong (.refl _) (.par_nil q)))

private theorem recv_step (h : Lab q (.recv a) s) (b : Name) (r : Proc) :
    Step (.par (.out a b r) q) (.par r (subst s b)) := by
  induction q generalizing a s b r with
  | inp =>
    cases h
    exact .commSelect (.refl _) (.refl _)
  | par p q ih ig =>
    cases h with
    | left t =>
      simp only [idle, binds, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .cong (Cong.par_assoc _ _ _).symm (.parL (ih t b r)) (.par_assoc _ _ _)
    | right t =>
      simp only [idle, binds, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .cong ((Cong.par_cong (.refl _) (.par_comm _ _)).trans (Cong.par_assoc _ _ _).symm)
        (.parL (ig t b r)) ((Cong.par_assoc _ _ _).trans (.par_cong (.refl _) (.par_comm _ _)))
  | nu p ih =>
    cases h with
    | hide t =>
      refine .cong (scope_left _ _).symm (.nu (ih t (liftName 0 b) (liftProc 0 r))) ?_
      simp only [bury, binds, ↓reduceIte, subst, substProc, Nat.zero_add, subst_exchange]
      exact scope_left _ _
  | nil | out | sum | repl => cases h

private theorem send_step (h : Lab p (.send a b) r) (g : Lab q (.recv a) s) :
    Step (.par p q) (.par r (subst s b)) := by
  induction p generalizing a b r q s with
  | out => cases h; exact recv_step g _ _
  | par p x ih ix =>
    cases h with
    | left t => exact .cong (slide _ _ _) (.parL (ih t g)) (slide _ _ _)
    | right t => exact .cong (.par_assoc _ _ _) (.parR (ix t g)) (Cong.par_assoc _ _ _).symm
  | nu p ih =>
    cases h with
    | hide t =>
      refine .cong (.scope _ _) (.nu (ih t g.lift)) ?_
      simp only [binds, ↓reduceIte, ← lift_subst]
      exact (Cong.scope _ _).symm
  | nil | inp | sum | repl => cases h

private theorem bound_step (h : Lab p (.sendBound a) r) (g : Lab q (.recv a) s) :
    Step (.par p q) (.nu (.par r s)) := by
  induction p generalizing a r q s with
  | par p x ih ix =>
    cases h with
    | left t =>
      exact .cong (slide _ _ _) (.parL (ih t g))
        ((Cong.scope _ _).trans (.nu_cong (slide _ _ _)))
    | right t =>
      exact .cong (.par_assoc _ _ _) (.parR (ix t g))
        ((scope_left _ _).symm.trans (.nu_cong (Cong.par_assoc _ _ _).symm))
  | nu p ih =>
    cases h with
    | hide t => exact .cong (.scope _ _) (.nu (ih t g.lift)) (close_scope _ _).symm
    | extrude t =>
      refine .cong (.scope _ _) (.nu (send_step t g.lift)) ?_
      simp only [binds, ↓reduceIte, subst_enter]
      exact .refl _
  | nil | inp | out | sum | repl => cases h

/-- Every raw internal move is a reduction, even without a fragment assumption. -/
theorem step_of_tau (h : Lab p .tau q) : Step p q := by
  induction p generalizing q with
  | par p x ih ix =>
    cases h with
    | left t => exact .parL (ih t)
    | right t => exact .parR (ix t)
    | commL t u => exact send_step t u
    | commR t u => exact .cong (.par_comm _ _) (send_step u t) (.par_comm _ _)
    | closeL t u => exact bound_step t u
    | closeR t u => exact .cong (.par_comm _ _) (bound_step u t) (.nu_cong (.par_comm _ _))
  | nu p ih => cases h with | hide t => exact .nu (ih t)
  | nil | inp | out | sum | repl => cases h

end Cslib.PiCalculus.Harmony
