/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Auxiliary
public import CSLibExt.Complexity.NPComplete.OrientalHouse.Logic

/-!
# From paired ports to the incidence network

Each end of a connection belongs to a local clockwise order. One end
is at a constraint and the other at a signal. Contract the pair to one arm,
using its constraint end as representative. This lets local truth tables and
connectivity checks use the same ports as the drawings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OrientalHouse

open Equiv Perm

/-- Clockwise orders at the two kinds of node and the matching of their ports.
A signal meets at most one constraint of arity different from two. -/
structure Network (D : Type) where
  rot : Perm D
  mate : D → D
  gate : D → Bool
  pair : Function.Involutive mate
  flip (d) : gate (mate d) = !gate d
  stay (d) : gate (rot d) = gate d
  small (d) : rot d = d ∨ rot (rot d) = d ∨ rot (rot (rot d)) = d
  isolated (d e) : gate d = false → rot.SameCycle d e →
    ¬ (rot (mate d) ≠ mate d ∧ rot (rot (mate d)) = mate d) →
    ¬ (rot (mate e) ≠ mate e ∧ rot (rot (mate e)) = mate e) → d = e
  connected (p : D → Prop) : (∀ d, p d → p (rot d)) → (∀ d, p d → p (mate d)) →
    ∀ d, p d → ∀ e, p e

namespace Network

variable {D : Type} (G : Network D)

/-- Use the constraint end of each connection to index the arms. -/
abbrev Arm := { d : D // G.gate d = true }

/-- Switch to the constraint end if this port is at a signal. -/
def arm (d : D) : G.Arm :=
  if h : G.gate d = true then ⟨d, h⟩ else ⟨G.mate d, by simp [G.flip, h]⟩

@[simp] theorem arm_val (a : G.Arm) : G.arm a.val = a := by
  simp [arm, a.property]

@[simp] theorem arm_mate (d : D) : G.arm (G.mate d) = G.arm d := by
  have e := G.pair d
  apply Subtype.ext
  cases h : G.gate d <;> simp [arm, G.flip, h, e]

/-- Clockwise rotation at the constraint end. -/
def constraint : Perm G.Arm where
  toFun a := ⟨G.rot a, (G.stay _).trans a.property⟩
  invFun a := ⟨G.rot.symm a, by
    have h := G.stay (G.rot.symm a)
    rw [apply_symm_apply] at h
    exact h.symm.trans a.property⟩
  left_inv a := Subtype.ext (G.rot.symm_apply_apply a)
  right_inv a := Subtype.ext (G.rot.apply_symm_apply a)

/-- Clockwise rotation at the signal end, transported through the mating. -/
def signal : Perm G.Arm where
  toFun a := ⟨G.mate (G.rot (G.mate a)), by simp [G.flip, G.stay, a.property]⟩
  invFun a := ⟨G.mate (G.rot.symm (G.mate a)), by
    have h := G.stay (G.rot.symm (G.mate a))
    rw [apply_symm_apply] at h
    rw [G.flip, ← h, G.flip, a.property]; rfl⟩
  left_inv := by
    intro a
    apply Subtype.ext
    change G.mate (G.rot.symm (G.mate (G.mate (G.rot (G.mate a))))) = a.val
    rw [G.pair _, symm_apply_apply, G.pair _]
  right_inv := by
    intro a
    apply Subtype.ext
    change G.mate (G.rot (G.mate (G.mate (G.rot.symm (G.mate a))))) = a.val
    rw [G.pair _, apply_symm_apply, G.pair _]

@[simp] theorem end_signal (a : G.Arm) : G.mate (G.signal a) = G.rot (G.mate a) :=
  G.pair _

private theorem transported [Finite D] {a b : G.Arm} (h : G.signal.SameCycle a b) :
    G.rot.SameCycle (G.mate a) (G.mate b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, end_signal]
    exact ih.apply_right

theorem connected_arms (p : G.Arm → Prop) (hs : ∀ a, p a → p (G.signal a))
    (hc : ∀ a, p a → p (G.constraint a)) (a) (ha : p a) (b) : p b := by
  have step (d) (hd : p (G.arm d)) : p (G.arm (G.rot d)) := by
    cases he : G.gate d
    · have h : G.arm (G.rot d) = G.signal (G.arm d) := by
        apply Subtype.ext
        apply G.pair.injective
        rw [end_signal]
        simp [arm, G.stay, he, G.pair d, G.pair (G.rot d)]
      rw [h]
      exact hs _ hd
    · have h : G.arm (G.rot d) = G.constraint (G.arm d) := by
        apply Subtype.ext
        change _ = G.rot (G.arm d)
        simp [arm, G.stay, he]
      rw [h]
      exact hc _ hd
  simpa using G.connected (fun d => p (G.arm d)) step
    (fun d hd => by simpa using hd) a (by simpa using ha) b

/-- Contract the paired ends to arms of a connected exact-one network. -/
def net [Finite D] : Net G.Arm where
  sig := G.signal
  gate := G.constraint
  small a := (G.small a).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  isolated := by
    intro a b h ha hb
    apply Subtype.ext
    apply G.pair.injective
    apply G.isolated _ _ (by simp [G.flip, a.property]) (G.transported h)
    · rw [G.pair _]
      exact fun e => ha ⟨fun eq => e.1 (congrArg Subtype.val eq), Subtype.ext e.2⟩
    · rw [G.pair _]
      exact fun e => hb ⟨fun eq => e.1 (congrArg Subtype.val eq), Subtype.ext e.2⟩
  connected := G.connected_arms

/-- At a leaf the constraint fixes true. At a two-port node it inverts.
At a three-port node it is the ternary relation used in the NAND construction. -/
def Local [DecidableEq D] (v : D → Bool) (d : D) : Prop :=
  if G.gate d then
    if G.rot d = d then v d = true
    else if G.rot (G.rot d) = d then v d ≠ v (G.rot d)
    else Logic.One (v d) (v (G.rot d)) (v (G.rot (G.rot d)))
  else v (G.rot d) = v d

/-- All ports satisfy their local rule and agree across each connection. -/
def Feasible [DecidableEq D] : Prop :=
  ∃ v, (∀ d, v (G.mate d) = v d) ∧ ∀ d, G.Local v d

variable [Finite D] [DecidableEq D]

private theorem exact_local (v : G.Arm → Bool) (a : G.Arm) :
    (∃! b, G.constraint.SameCycle a b ∧ v b = true) ↔ G.Local (fun d => v (G.arm d)) a := by
  let b := G.constraint a
  let c := G.constraint b
  have cands (x) : G.constraint.SameCycle a x ↔ x = a ∨ x = b ∨ x = c := by
    constructor
    · intro hx
      obtain ⟨n, rfl⟩ := hx.exists_nat_pow_eq
      clear hx
      induction n with
      | zero => exact .inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply]
        have h : b = a ∨ c = a ∨ G.constraint c = a := G.net.small a
        change _ = a ∨ _ = G.constraint a ∨ _ = G.constraint (G.constraint a) at ih ⊢
        dsimp only [c, b] at h
        grind
    · rintro (rfl | rfl | rfl)
      · exact .rfl
      · exact SameCycle.rfl.apply_right
      · exact SameCycle.rfl.apply_right.apply_right
  have eq₁ : G.rot a = a.val ↔ b = a :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have eq₂ : G.rot (G.rot a) = a.val ↔ c = a :=
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hb : G.arm (G.rot a) = b := G.arm_val b
  have hc : G.arm (G.rot (G.rot a)) = c := G.arm_val c
  simp only [Local, a.property, ite_true, G.arm_val, hb, hc, eq₁, eq₂,
    ExistsUnique, cands, or_and_right, or_imp, and_imp, forall_and, forall_eq, exists_or,
    and_assoc, exists_eq_left]
  have distinct : c = b ↔ b = a := G.constraint.injective.eq_iff
  have fixed : b = a → c = a := fun h => (congrArg G.constraint h).trans h
  cases va : v a <;> cases vb : v b <;> cases vc : v c <;> simp [Logic.One] <;> grind

/-- The Boolean port conditions are equivalent to a consistent exact-one choice. -/
theorem feasible_iff : G.Feasible ↔ ∃ v, G.net.Consistent v ∧ G.net.Exact v := by
  constructor
  · rintro ⟨v, paired, rules⟩
    have eq : (fun d => v (G.arm d)) = v := by
      funext d
      cases h : G.gate d <;> simp [arm, h, paired]
    refine ⟨fun a => v a, ?_, ?_⟩
    · intro a
      change v (G.mate (G.rot (G.mate a))) = v a
      have hs := rules (G.mate a)
      simp only [Local, G.flip, a.property, Bool.not_true, Bool.false_eq_true, ite_false] at hs
      rw [paired, hs, paired]
    · intro a
      apply (G.exact_local (fun b => v b) a).mpr
      simpa only [eq] using rules a
  rintro ⟨v, hv, he⟩
  refine ⟨fun d => v (G.arm d), by simp, fun d => ?_⟩
  cases h : G.gate d
  · have a : (G.arm d).val = G.mate d := by simp [arm, h]
    have e : G.arm (G.rot d) = G.signal (G.arm d) := by
      apply Subtype.ext
      change _ = G.mate (G.rot (G.mate (G.arm d)))
      rw [a, G.pair d]
      simp [arm, G.stay, h]
    simp only [Local, h, Bool.false_eq_true, ite_false, e]
    exact hv _
  · exact (G.exact_local v ⟨d, h⟩).mp (he _)

end Network

end MetaMathlibExt.Complexity.NPComplete.OrientalHouse
