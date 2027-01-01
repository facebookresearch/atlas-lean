/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Harmony.Parallel

/-!
# Matching moves across restrictions

Exchange accounts for the two possible orders of opening a name and crossing
a restriction. Scope extension can turn close into ordinary communication.
-/

public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

variable {p q r s : Proc} {a b : Name} {l : Act}

private theorem swap_move (h : Lab p l r) :
    Lab (swapProc 0 p) (mapAct (swapNameAt 0) l) (swapProc (if binds l then 1 else 0) r) := by
  cases l <;> simpa [post, binds, under_swapNameAt, mapProc_swapNameAt] using h.map (swapNameAt 0)

private theorem sim_swap (p : Proc) : Sim (.nu (.nu p)) (.nu (.nu (swapProc 0 p))) := by
  have outer (a : Name) : swapNameAt 0 (liftName 0 (liftName 0 a)) = liftName 0 (liftName 0 a) := by
    cases a <;> simp [liftName, swapNameAt]
  intro l r h
  cases h with
  | hide t =>
    generalize e : up l = k at t
    cases t with
    | @hide _ _ s u =>
      subst k
      have a : mapAct (swapNameAt 0) (up (up l)) = up (up l) := by
        cases l <;> simp only [mapAct, up, outer]
      have v := swap_move u
      rw [a] at v
      refine ⟨_, .hide (.hide v), ?_⟩
      cases l <;> simp only [bury, up, mapAct, binds, Bool.false_eq_true, ↓reduceIte,
        swapProc, Nat.zero_add, swap_braid] <;> exact Cong.nu_swap _
    | @extrude _ a s u =>
      -- The inner name opens here, so it opens last on the other side.
      cases l <;> simp only [up, mapAct, reduceCtorEq, Act.sendBound.injEq] at e
      subst a
      have v := swap_move u
      simp only [mapAct, binds, Bool.false_eq_true, ↓reduceIte, outer,
        show swapNameAt 0 (.var 0) = liftName 0 (.var 0) from rfl] at v
      exact ⟨_, .extrude (.hide v), .refl _⟩
  | @extrude _ a s t =>
    generalize e : Act.send (liftName 0 a) (.var 0) = k at t
    cases t with
    | hide u =>
      subst k
      have v := swap_move u
      simp only [mapAct, up, binds, Bool.false_eq_true, ↓reduceIte, outer,
        show swapNameAt 0 (liftName 0 (.var 0)) = .var 0 from rfl] at v
      refine ⟨_, .hide (.extrude v), ?_⟩
      simp only [bury, binds, Bool.false_eq_true, ↓reduceIte, swapProc_swapProc]
      exact .refl _
    | extrude => cases e

private theorem sim_nu (h : Sim p q) : Sim (.nu p) (.nu q) := by
  intro l r t
  cases t with
  | hide u =>
    obtain ⟨_, v, e⟩ := h u
    refine ⟨_, .hide v, .nu_cong ?_⟩
    split
    · simpa only [mapProc_swapNameAt] using map_cong (swapNameAt 0) e
    · exact e
  | extrude u =>
    obtain ⟨_, v, e⟩ := h u
    exact ⟨_, .extrude v, e⟩

private theorem bury_left (p q : Proc) (l : Act) :
    Cong (.par (bury l p) (idle l q)) (bury l (.par p (idle (up l) (liftProc 0 q)))) := by
  cases l <;> simp only [bury, idle, up, mapAct, binds, Bool.false_eq_true, ↓reduceIte,
    swapProc, swap_lift, liftProc_liftProc 0 0 le_rfl] <;> exact .scope _ _

private theorem bury_right (p q : Proc) (l : Act) :
    Cong (.par (idle l (.nu p)) q)
      (bury l (.par (idle (up l) p) (liftProc (if binds l then 1 else 0) q))) := by
  cases l <;> simp only [bury, idle, up, mapAct, binds, Bool.false_eq_true, ↓reduceIte,
    swapProc, swap_lift, swap_lift_one, liftProc] <;> exact .scope _ _

private theorem scope_in (p q : Proc) :
    Sim (.par (.nu p) q) (.nu (.par p (liftProc 0 q))) := by
  intro l r t
  cases t with
  | left u =>
    cases u with
    | hide v => exact ⟨_, .hide (.left v _), bury_left _ _ _⟩
    | extrude v => exact ⟨_, .extrude (.left v _), .refl _⟩
  | right u => exact ⟨_, .hide (.right u.lift _), bury_right _ _ _⟩
  | commL u v =>
    cases u with
    | hide w =>
      refine ⟨_, .hide (.commL w v.lift), ?_⟩
      simp only [bury, binds, Bool.false_eq_true, ↓reduceIte, ← lift_subst]
      exact .scope _ _
  | commR u v =>
    cases u with
    | hide w =>
      refine ⟨_, .hide (.commR w v.lift), ?_⟩
      simp only [bury, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, Nat.zero_add,
        subst_exchange]
      exact .scope _ _
  | closeL u v =>
    cases u with
    | hide w => exact ⟨_, .hide (.closeL w v.lift), close_scope _ _⟩
    | extrude w =>
      refine ⟨_, .hide (.commL w v.lift), ?_⟩
      simp only [bury, binds, Bool.false_eq_true, ↓reduceIte, subst_enter]
      exact .refl _
  | closeR u v =>
    cases u with
    | hide w => exact ⟨_, .hide (.closeR w v.lift), close_scope _ _⟩

private theorem scope_out (p q : Proc) :
    Sim (.nu (.par p (liftProc 0 q))) (.par (.nu p) q) := by
  have tau {l : Act} (e : up l = .tau) : l = .tau := by cases l <;> cases e; rfl
  have inj : Function.Injective up := by
    intro l k e
    cases l <;> cases k <;> simp_all only [up, mapAct, reduceCtorEq, Act.send.injEq,
      Act.recv.injEq, Act.sendBound.injEq, (liftName_injective 0).eq_iff]
  intro l r t
  cases t with
  | extrude u =>
    cases u with
    | left v => exact ⟨_, .left (.extrude v) _, .refl _⟩
    | right v =>
      obtain ⟨k, _, _, e, _⟩ := reflect_lift v
      cases k <;> simp [up, mapAct, liftName_zero_ne_var_zero] at e
  | hide u =>
    generalize e : up l = k at u
    cases u with
    | left v =>
      subst k
      exact ⟨_, .left (.hide v) _, (bury_left _ _ _).symm⟩
    | right v =>
      subst k
      obtain ⟨k, _, w, a, rfl⟩ := reflect_lift v
      obtain rfl := inj a
      exact ⟨_, .right w _, (bury_right _ _ _).symm⟩
    | @commL _ _ a b r s v w =>
      obtain rfl := tau e
      obtain ⟨k, s, w', f, rfl⟩ := reflect_lift w
      cases k <;> simp only [up, mapAct, reduceCtorEq, Act.recv.injEq] at f
      subst a
      -- Sending the surrounding binder is open followed by close. Otherwise it passes through.
      rcases (show b = .var 0 ∨ ∃ c, b = liftName 0 c from by
        rcases b with n | _ | i
        · exact .inr ⟨.const n, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨.var i, rfl⟩) with rfl | ⟨c, rfl⟩
      · refine ⟨_, .closeL (.extrude v) w', ?_⟩
        simp only [binds, ↓reduceIte, subst_enter]
        exact .refl _
      · refine ⟨_, .commL (.hide v) w', ?_⟩
        simp only [binds, ↓reduceIte, ← lift_subst]
        exact (Cong.scope _ _).symm
    | commR v w =>
      obtain rfl := tau e
      obtain ⟨k, _, w', f, rfl⟩ := reflect_lift w
      cases k <;> simp only [up, mapAct, reduceCtorEq, Act.send.injEq] at f
      obtain ⟨rfl, rfl⟩ := f
      refine ⟨_, .commR (.hide v) w', ?_⟩
      simp only [bury, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, Nat.zero_add,
        subst_exchange]
      exact (Cong.scope _ _).symm
    | closeL v w =>
      obtain rfl := tau e
      obtain ⟨k, _, w', f, rfl⟩ := reflect_lift w
      cases k <;> simp only [up, mapAct, reduceCtorEq, Act.recv.injEq] at f
      obtain rfl := f
      exact ⟨_, .closeL (.hide v) w', (close_scope _ _).symm⟩
    | closeR v w =>
      obtain rfl := tau e
      obtain ⟨k, _, w', f, rfl⟩ := reflect_lift w
      cases k <;> simp only [up, mapAct, reduceCtorEq, Act.sendBound.injEq] at f
      obtain rfl := f
      exact ⟨_, .closeR (.hide v) w', (close_scope _ _).symm⟩

/-- On the finite fragment, congruent processes match one another's labelled moves. -/
theorem sim_cong (h : Cong p q) (hp : Core p) : Sim p q ∧ Sim q p := by
  induction h with
  | refl => exact ⟨fun _ _ t => ⟨_, t, .refl _⟩, fun _ _ t => ⟨_, t, .refl _⟩⟩
  | symm h ih => exact (ih ((finiteLinear_cong h).mpr hp)).symm
  | trans h _ ih ig =>
    obtain ⟨a, b⟩ := ih hp
    obtain ⟨c, d⟩ := ig ((finiteLinear_cong h).mp hp)
    exact ⟨a.trans c, d.trans b⟩
  | par_comm => exact ⟨sim_comm _ _, sim_comm _ _⟩
  | par_assoc => exact sim_assoc _ _ _
  | par_nil => exact sim_nil _
  | par_cong h g ih ig =>
    obtain ⟨a, b⟩ := ih hp.1
    obtain ⟨c, d⟩ := ig hp.2
    exact ⟨a.par c h g, b.par d h.symm g.symm⟩
  | nu_cong _ ih => exact ⟨sim_nu (ih hp).1, sim_nu (ih hp).2⟩
  | scope => exact ⟨scope_in _ _, scope_out _ _⟩
  | out_cong _ _ h _ =>
    constructor <;> intro _ _ t <;> cases t
    · exact ⟨_, .send _ _ _, h⟩
    · exact ⟨_, .send _ _ _, h.symm⟩
  | inp_cong _ h _ =>
    constructor <;> intro _ _ t <;> cases t
    · exact ⟨_, .recv _ _, h⟩
    · exact ⟨_, .recv _ _, h.symm⟩
  | nu_nil =>
    constructor
    · intro _ _ t
      cases t with
      | hide u | extrude u => cases u
    · intro _ _ t; cases t
  | nu_swap p =>
    refine ⟨sim_swap _, ?_⟩
    simpa only [swapProc_swapProc] using sim_swap (swapProc 0 p)
  | sum_cong | repl_cong | repl_unfold => exact False.elim hp

end Cslib.PiCalculus.Harmony
