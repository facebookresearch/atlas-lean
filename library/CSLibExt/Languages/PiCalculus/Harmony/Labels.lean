/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.PiCalculus.Harmony.Names
import Mathlib.Logic.Function.Basic

/-!
# Late transitions of locally nameless π-processes

Indices in the source may be open. An input or bound output places its binder
at index zero of the derivative, outside any restrictions retained by the move.
-/

@[expose] public section

namespace Cslib.PiCalculus.Harmony

open SessionTypes.Endpoint

/-- An internal move, free output with channel and object, input on a channel,
or output of a fresh name on a channel. -/
inductive Act where
  | tau
  | send (a b : Name)
  | recv (a : Name)
  | sendBound (a : Name)
  deriving DecidableEq

/-- Only input and bound output bind an index in the derivative. -/
def binds : Act → Bool
  | .recv _ | .sendBound _ => true
  | _ => false

/-- Act on the free names in a label, leaving its kind unchanged. -/
def mapAct (f : Name → Name) : Act → Act
  | .tau => .tau
  | .send a b => .send (f a) (f b)
  | .recv a => .recv (f a)
  | .sendBound a => .sendBound (f a)

/-- Lift the free names of a label under one restriction. -/
def up := mapAct (liftName 0)

/-- Lift the idle partner of a parallel move exactly when the label binds. -/
def idle (l : Act) (p : Proc) := if binds l then liftProc 0 p else p

/-- Retain a restriction in the target, moving it inside any binder of the action. -/
def bury (l : Act) (p : Proc) := Proc.nu (if binds l then swapProc 0 p else p)

/-- Raw late transitions. An input returns an open body. A free communication
instantiates that body, whereas close restricts the common name of both open bodies.
There is no closure under structural congruence or reduction. -/
inductive Lab : Proc → Act → Proc → Prop where
  | send (a b p) : Lab (.out a b p) (.send a b) p
  | recv (a p) : Lab (.inp a p) (.recv a) p
  | left {p l r} (h : Lab p l r) (q) : Lab (.par p q) l (.par r (idle l q))
  | right {q l r} (h : Lab q l r) (p) : Lab (.par p q) l (.par (idle l p) r)
  | hide {p l r} (h : Lab p (up l) r) : Lab (.nu p) l (bury l r)
  | extrude {p a r} (h : Lab p (.send (liftName 0 a) (.var 0)) r) :
      Lab (.nu p) (.sendBound a) r
  | commL {p q a b r s} (h : Lab p (.send a b) r) (g : Lab q (.recv a) s) :
      Lab (.par p q) .tau (.par r (subst s b))
  | commR {p q a b r s} (h : Lab p (.recv a) r) (g : Lab q (.send a b) s) :
      Lab (.par p q) .tau (.par (subst r b) s)
  | closeL {p q a r s} (h : Lab p (.sendBound a) r) (g : Lab q (.recv a) s) :
      Lab (.par p q) .tau (.nu (.par r s))
  | closeR {p q a r s} (h : Lab p (.recv a) r) (g : Lab q (.sendBound a) s) :
      Lab (.par p q) .tau (.nu (.par r s))

/-- Extend a transformation over the new binder of a binding action, if present. -/
def post (f : Name → Name) (l : Act) := if binds l then under f else f

variable {p r : Proc} {l : Act}

/-- Name transformations transport transitions, extending over the action's binder. -/
theorem Lab.map (h : Lab p l r) (f : Name → Name) :
    Lab (mapProc f p) (mapAct f l) (mapProc (post f l) r) := by
  induction h generalizing f with
  | send => exact .send _ _ _
  | recv => exact .recv _ _
  | @left p l r h q ih =>
    have e : mapProc (post f l) (idle l q) = idle (mapAct f l) (mapProc f q) := by
      cases l <;> simp [post, idle, mapAct, binds, map_lift]
    rw [mapProc, mapProc, e]
    exact .left (ih f) _
  | @right q l r h p ih =>
    have e : mapProc (post f l) (idle l p) = idle (mapAct f l) (mapProc f p) := by
      cases l <;> simp [post, idle, mapAct, binds, map_lift]
    rw [mapProc, mapProc, e]
    exact .right (ih f) _
  | @hide p l r h ih =>
    have t := ih (under f)
    have e : mapAct (under f) (up l) = up (mapAct f l) := by
      cases l <;> simp only [up, mapAct, under_lift_zero]
    rw [e] at t
    have g := Lab.hide (l := mapAct f l) t
    cases l <;> simpa [mapAct, up, post, binds, bury, mapProc, map_swap] using g
  | extrude h ih =>
    apply Lab.extrude
    simpa only [mapAct, post, binds, Bool.false_eq_true, ↓reduceIte, under_lift_zero,
      show under f (.var 0) = .var 0 from rfl] using ih (under f)
  | commL _ _ ih ig =>
    rw [mapProc, show post f .tau = f from rfl, mapProc, map_subst]
    exact .commL (ih f) (ig f)
  | commR _ _ ih ig =>
    rw [mapProc, show post f .tau = f from rfl, mapProc, map_subst]
    exact .commR (ih f) (ig f)
  | closeL _ _ ih ig => exact .closeL (ih f) (ig f)
  | closeR _ _ ih ig => exact .closeR (ih f) (ig f)

-- A map fixing the source fixes both the label and the (appropriately extended) target.
private theorem fixed (h : Lab p l r) (f : Name → Name) (hp : mapProc f p = p) :
    mapAct f l = l ∧ mapProc (post f l) r = r := by
  induction h generalizing f with
  | send | recv => simpa [mapProc, mapAct, post, binds, and_assoc] using hp
  | @left p l r h q ih =>
    obtain ⟨e, g⟩ := Proc.par.inj hp
    obtain ⟨a, b⟩ := ih f e
    refine ⟨a, ?_⟩
    rw [mapProc, b]
    cases l <;> simp [post, idle, binds, map_lift, g]
  | @right q l r h p ih =>
    obtain ⟨e, g⟩ := Proc.par.inj hp
    obtain ⟨a, b⟩ := ih f g
    refine ⟨a, ?_⟩
    rw [mapProc, b]
    cases l <;> simp [post, idle, binds, map_lift, e]
  | @hide p l r h ih =>
    obtain ⟨e, g⟩ := ih (under f) (Proc.nu.inj hp)
    cases l <;> simp_all only [up, mapAct, post, bury, binds, Bool.false_eq_true, ↓reduceIte,
      under_lift_zero, mapProc, map_swap, Act.send.injEq, Act.recv.injEq, Act.sendBound.injEq,
      (liftName_injective 0).eq_iff, and_self]
  | extrude h ih =>
    obtain ⟨e, g⟩ := ih (under f) (Proc.nu.inj hp)
    exact ⟨congrArg Act.sendBound (liftName_injective 0 (by
      rw [← under_lift_zero]; exact (Act.send.inj e).1)), g⟩
  | commL _ _ ih ig =>
    obtain ⟨e, g⟩ := Proc.par.inj hp
    obtain ⟨a, b⟩ := ih f e
    obtain ⟨_, c⟩ := ig f g
    simp only [post, binds, ↓reduceIte, Bool.false_eq_true] at b c
    exact ⟨rfl, by simp only [post, binds, Bool.false_eq_true, ↓reduceIte, mapProc, map_subst,
      b, c, (Act.send.inj a).2]⟩
  | commR _ _ ih ig =>
    obtain ⟨e, g⟩ := Proc.par.inj hp
    obtain ⟨_, b⟩ := ih f e
    obtain ⟨a, c⟩ := ig f g
    simp only [post, binds, ↓reduceIte, Bool.false_eq_true] at b c
    exact ⟨rfl, by simp only [post, binds, Bool.false_eq_true, ↓reduceIte, mapProc, map_subst,
      b, c, (Act.send.inj a).2]⟩
  | closeL _ _ ih ig | closeR _ _ ih ig =>
    obtain ⟨e, g⟩ := Proc.par.inj hp
    exact ⟨rfl, congrArg Proc.nu (congrArg₂ Proc.par (ih f e).2 (ig f g).2)⟩

/-- Every move after an injective name transformation comes from a move before it. -/
theorem reflect_map {f : Name → Name} (hf : Function.Injective f) (h : Lab (mapProc f p) l r) :
    ∃ k s, Lab p k s ∧ mapAct f k = l ∧ mapProc (post f k) s = r := by
  -- Project back along a left inverse. The round trip fixes the source, hence the move.
  have : Nonempty Name := ⟨.var 0⟩
  obtain ⟨g, hg⟩ := Function.Injective.hasLeftInverse hf
  have e : mapProc g (mapProc f p) = p := by rw [map_comp, hg.comp_eq_id, map_id]
  have t := h.map g
  rw [e] at t
  obtain ⟨a, b⟩ := fixed h (f ∘ g) (by rw [← map_comp, e])
  refine ⟨_, _, t, ?_, ?_⟩
  · cases l <;> exact a
  · cases l <;> simpa [mapAct, post, binds, under_comp, map_comp] using b

/-- Lifting a move shifts the target at one for a binding action and at zero otherwise. -/
theorem Lab.lift (h : Lab p l r) :
    Lab (liftProc 0 p) (up l) (liftProc (if binds l then 1 else 0) r) := by
  cases l <;> simpa [post, binds, up, under_liftName, mapProc_liftName] using h.map (liftName 0)

/-- Moves of a lifted process lift all label names and shift the target above any new binder. -/
theorem reflect_lift (h : Lab (liftProc 0 p) l r) :
    ∃ k s, Lab p k s ∧ up k = l ∧ liftProc (if binds k then 1 else 0) s = r := by
  rw [← mapProc_liftName] at h
  obtain ⟨k, s, t, a, b⟩ := reflect_map (liftName_injective 0) h
  refine ⟨k, s, t, a, ?_⟩
  cases k <;> simpa [post, binds, under_liftName, mapProc_liftName] using b

end Cslib.PiCalculus.Harmony
