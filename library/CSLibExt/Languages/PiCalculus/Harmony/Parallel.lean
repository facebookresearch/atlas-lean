/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Harmony.Labels

/-!
# Matching parallel moves up to structural congruence
-/

@[expose] public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

/-- Each labelled move of `p` is matched by `q` with the same label and a congruent target. -/
def Sim (p q : Proc) : Prop := ∀ ⦃l r⦄, Lab p l r → ∃ s, Lab q l s ∧ Cong r s

variable {p q r p' q' : Proc}

/-- Matching moves up to congruence composes. -/
theorem Sim.trans (h : Sim p q) (g : Sim q r) : Sim p r := by
  intro _ _ t
  obtain ⟨_, u, a⟩ := h t
  obtain ⟨_, v, b⟩ := g u
  exact ⟨_, v, a.trans b⟩

private theorem idle_cong (l : Act) (h : Cong p q) : Cong (idle l p) (idle l q) := by
  unfold idle
  split
  · simpa only [mapProc_liftName] using map_cong (liftName 0) h
  · exact h

private theorem subst_cong (b : Name) (h : Cong p q) : Cong (subst p b) (subst q b) := by
  simpa only [mapProc_substName, subst] using map_cong (substName b 0) h

/-- Matching moves of congruent components suffice to match all moves of their parallel product. -/
theorem Sim.par (h : Sim p p') (g : Sim q q') (hp : Cong p p') (hq : Cong q q') :
    Sim (.par p q) (.par p' q') := by
  intro l r t
  cases t with
  | left u =>
    obtain ⟨_, v, a⟩ := h u
    exact ⟨_, .left v _, .par_cong a (idle_cong l hq)⟩
  | right u =>
    obtain ⟨_, v, a⟩ := g u
    exact ⟨_, .right v _, .par_cong (idle_cong l hp) a⟩
  | commL u v =>
    obtain ⟨_, u', a⟩ := h u
    obtain ⟨_, v', b⟩ := g v
    exact ⟨_, .commL u' v', .par_cong a (subst_cong _ b)⟩
  | commR u v =>
    obtain ⟨_, u', a⟩ := h u
    obtain ⟨_, v', b⟩ := g v
    exact ⟨_, .commR u' v', .par_cong (subst_cong _ a) b⟩
  | closeL u v =>
    obtain ⟨_, u', a⟩ := h u
    obtain ⟨_, v', b⟩ := g v
    exact ⟨_, .closeL u' v', .nu_cong (.par_cong a b)⟩
  | closeR u v =>
    obtain ⟨_, u', a⟩ := h u
    obtain ⟨_, v', b⟩ := g v
    exact ⟨_, .closeR u' v', .nu_cong (.par_cong a b)⟩

/-- Interchanging parallel components matches each move up to congruence. -/
theorem sim_comm (p q : Proc) : Sim (.par p q) (.par q p) := by
  intro l r t
  cases t with
  | left u => exact ⟨_, .right u _, .par_comm _ _⟩
  | right u => exact ⟨_, .left u _, .par_comm _ _⟩
  | commL u v => exact ⟨_, .commR v u, .par_comm _ _⟩
  | commR u v => exact ⟨_, .commL v u, .par_comm _ _⟩
  | closeL u v => exact ⟨_, .closeR v u, .nu_cong (.par_comm _ _)⟩
  | closeR u v => exact ⟨_, .closeL v u, .nu_cong (.par_comm _ _)⟩

/-- Removing an inactive right partner preserves moves up to congruence in both directions. -/
theorem sim_nil (p : Proc) : Sim (.par p .nil) p ∧ Sim p (.par p .nil) := by
  have e (l : Act) : idle l .nil = .nil := by cases l <;> rfl
  constructor
  · intro l r t
    cases t with
    | left u => rw [e]; exact ⟨_, u, .par_nil _⟩
    | right u | commL _ u | commR _ u | closeL _ u | closeR _ u => cases u
  · intro l r t
    refine ⟨_, .left t _, ?_⟩
    rw [e]
    exact (Cong.par_nil _).symm

/-- Pull a left component out of a restriction when it was lifted into its scope. -/
theorem scope_left (p q : Proc) : Cong (.nu (.par (liftProc 0 p) q)) (.par p (.nu q)) :=
  (Cong.nu_cong (.par_comm _ _)).trans ((Cong.scope q p).symm.trans (.par_comm _ _))

/-- Lifting an instantiated input body lifts its argument at zero and the body at one.
This is `map_subst` for `liftName 0`. -/
theorem lift_subst (q : Proc) (b : Name) :
    liftProc 0 (subst q b) = subst (liftProc 1 q) (liftName 0 b) := by
  simpa only [mapProc_liftName, under_liftName] using map_subst (liftName 0) q b

/-- Closing a pair across a restriction exchanges the two binders and lifts the partner
above the shared name. -/
theorem close_scope (p q : Proc) :
    Cong (.nu (.par (.nu (swapProc 0 p)) q)) (.nu (.nu (.par p (liftProc 1 q)))) := by
  apply (Cong.nu_cong (.scope _ _)).trans
  simpa only [swapProc, swapProc_swapProc, swap_lift] using
    Cong.nu_swap (.par (swapProc 0 p) (liftProc 0 q))

private theorem assoc_forward (p q r : Proc) :
    Sim (.par (.par p q) r) (.par p (.par q r)) := by
  have e (l : Act) (p q : Proc) : idle l (.par p q) = .par (idle l p) (idle l q) := by
    cases l <;> rfl
  intro l s t
  cases t with
  | left u =>
    cases u with
    | left v =>
      refine ⟨_, .left v _, ?_⟩
      rw [e]
      exact .par_assoc _ _ _
    | right v => exact ⟨_, .right (.left v _) _, .par_assoc _ _ _⟩
    | commL v w =>
      refine ⟨_, .commL v (.left w _), ?_⟩
      simp only [idle, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .par_assoc _ _ _
    | commR v w => exact ⟨_, .commR v (.left w _), .par_assoc _ _ _⟩
    | closeL v w => exact ⟨_, .closeL v (.left w _),
        (Cong.scope _ r).trans (.nu_cong (.par_assoc _ _ _))⟩
    | closeR v w => exact ⟨_, .closeR v (.left w _),
        (Cong.scope _ r).trans (.nu_cong (.par_assoc _ _ _))⟩
  | right u =>
    rw [e]
    exact ⟨_, .right (.right u _) _, .par_assoc _ _ _⟩
  | commL u v =>
    cases u with
    | left w =>
      refine ⟨_, .commL w (.right v _), ?_⟩
      simp only [idle, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .par_assoc _ _ _
    | right w => exact ⟨_, .right (.commL w v) _, .par_assoc _ _ _⟩
  | commR u v =>
    cases u with
    | left w =>
      refine ⟨_, .commR w (.right v _), ?_⟩
      simp only [idle, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .par_assoc _ _ _
    | right w =>
      refine ⟨_, .right (.commR w v) _, ?_⟩
      simp only [idle, binds, Bool.false_eq_true, ↓reduceIte, subst, substProc, substProc_liftProc]
      exact .par_assoc _ _ _
  | closeL u v =>
    cases u with
    | left w => exact ⟨_, .closeL w (.right v _), .nu_cong (.par_assoc _ _ _)⟩
    | right w => exact ⟨_, .right (.closeL w v) _,
        (Cong.nu_cong (.par_assoc _ _ _)).trans (scope_left p _)⟩
  | closeR u v =>
    cases u with
    | left w => exact ⟨_, .closeR w (.right v _), .nu_cong (.par_assoc _ _ _)⟩
    | right w => exact ⟨_, .right (.closeR w v) _,
        (Cong.nu_cong (.par_assoc _ _ _)).trans (scope_left p _)⟩

/-- Reassociating a parallel product matches its moves in both directions. -/
theorem sim_assoc (p q r : Proc) :
    Sim (.par (.par p q) r) (.par p (.par q r)) ∧
      Sim (.par p (.par q r)) (.par (.par p q) r) := by
  have same (x : Proc) : Sim x x := fun _ _ t => ⟨_, t, .refl _⟩
  refine ⟨assoc_forward p q r, ?_⟩
  -- Reverse the components and use the forward result in the opposite order.
  exact (sim_comm _ _).trans <|
    ((sim_comm q r).par (same p) (.par_comm _ _) (.refl _)).trans <|
    (assoc_forward r q p).trans <|
    ((same r).par (sim_comm q p) (.refl _) (.par_comm _ _)).trans (sim_comm _ _)

end Cslib.PiCalculus.Harmony
