/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Shear
import Mathlib.Tactic.Abel

/-!
# Commuting tests of finite Boolean patterns

The two tests at a site are complementary projections because `-2 = 1` in the coefficient
field. Evaluation at a coloring ignores the cursor and sends each toggle to its sign.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

open scoped symmDiff

/-- A finite list of requested bits. Repeated and incompatible requests are allowed. -/
abbrev Pattern (C : Type) := List (Site C × Bool)

/-- A Boolean assignment to all tagged sites. -/
abbrev Coloring (C : Type) := Site C → Bool

variable {C : Type}

/-- Every bit specified by the pattern agrees with the coloring. -/
def Agrees (ω : Coloring C) (P : Pattern C) : Prop := ∀ x ∈ P, ω x.1 = x.2

/-- Translate the sites of a pattern, leaving the requested values unchanged. -/
def relocate (z : Point) (P : Pattern C) : Pattern C :=
  P.map fun x => (shiftSite z x.1, x.2)

/-- An unlit index with cursor at `p`, as a unit vector. -/
noncomputable def cursor (p : Point) : Vec C := Finsupp.single (∅, p) 1

/-- Translate the cursor of a unit vector with no lamps. -/
theorem push_cursor (p z : Point) : push (slide p) (cursor z : Vec C) = cursor (p + z) := by
  rw [cursor, push_single, slide_apply]
  simp [cursor]

/-- Sign associated to one bit. -/
def sign (b : Bool) : ZMod 3 := if b then -1 else 1

/-- Evaluate the sign character specified by `ω`, ignoring the cursor. -/
noncomputable def evaluate (ω : Coloring C) : Vec C →ₗ[ZMod 3] ZMod 3 :=
  Finsupp.linearCombination (ZMod 3) fun i => ∏ a ∈ i.1, sign (ω a)

/-- By `Finsupp.linearCombination_single`, the unlit vector evaluates to one at every cursor. -/
@[simp] theorem evaluate_cursor (ω : Coloring C) (p : Point) : evaluate ω (cursor p) = 1 := by
  simp [evaluate, cursor]

/-- Translating a vector pulls the evaluation back along the translation of sites. -/
theorem evaluate_slide (ω : Coloring C) (p : Point) (r : Vec C) :
    evaluate ω (push (slide p) r) = evaluate (ω ∘ shiftSite p) r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single i a =>
    rw [push_single, slide_apply]
    simp only [evaluate, Finsupp.linearCombination_single, Finset.prod_map, Function.comp_apply]
    rfl

variable [DecidableEq C]

private theorem sign_switch (ω : Coloring C) (a : Site C) (A : Finset (Site C)) :
    (∏ b ∈ A ∆ {a}, sign (ω b)) = sign (ω a) * ∏ b ∈ A, sign (ω b) := by
  by_cases ha : a ∈ A
  · rw [toggle_erase a A ha, ← Finset.mul_prod_erase A (fun b => sign (ω b)) ha, ← mul_assoc]
    have hs : ∀ b, sign b * sign b = 1 := by decide
    rw [hs, one_mul]
  · have he : A ∆ {a} = insert a A := congrArg Prod.fst (toggle_insert a A 0 ha)
    rw [he, Finset.prod_insert ha]

/-- A single toggle multiplies an evaluation by the sign at that site. -/
theorem evaluate_toggle (ω : Coloring C) (a : Site C) (r : Vec C) :
    evaluate ω (push (toggle a) r) = sign (ω a) * evaluate ω r := by
  induction r using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
  | single i b =>
    rw [push_single]
    simp only [evaluate, Finsupp.linearCombination_single, toggle, Equiv.coe_fn_mk, sign_switch,
      smul_eq_mul]
    exact mul_left_comm ..

/-- Signed sum of a vector and its toggle, negated to normalize the bit test over `ZMod 3`. -/
noncomputable def gate (a : Site C) (b : Bool) : Vec C →ₗ[ZMod 3] Vec C :=
  -(LinearMap.id + sign b • (push (toggle a)).toLinearMap)

/-- The bit test on a vector. -/
theorem gate_apply (a : Site C) (b : Bool) (r : Vec C) :
    gate a b r = -(r + sign b • push (toggle a) r) := rfl

private theorem toggle_inv (a : Site C) (r : Vec C) :
    push (toggle a) (push (toggle a) r) = r := by
  rw [push_comp _ _ (slide 0) (fun i => by rw [toggle_twice, slide_zero]), push_zero]

private theorem toggles (a d : Site C) (r : Vec C) :
    push (toggle a) (push (toggle d) r) = push (toggle d) (push (toggle a) r) := by
  rw [push_comp _ _ (toggle d * toggle a) (toggle_comm a d),
    push_comp _ _ (toggle d * toggle a) (fun _ => rfl)]

/-- Tests at arbitrary sites commute, including at a repeated site. -/
theorem gate_comm (a d : Site C) (b e : Bool) (r : Vec C) :
    gate a b (gate d e r) = gate d e (gate a b r) := by
  simp only [gate_apply, map_neg, map_add, map_smul, smul_neg, smul_add, smul_smul,
    toggles a d, mul_comm (sign b) (sign e)]
  abel

/-- Opposite tests at a site have zero product. -/
theorem gate_opposite (a : Site C) (b : Bool) (r : Vec C) : gate a (!b) (gate a b r) = 0 := by
  cases b <;> simp [gate_apply, sign, toggle_inv]

/-- The two bit tests at a site sum to the identity. -/
theorem gate_total (a : Site C) (r : Vec C) : gate a false r + gate a true r = r := by
  have h : -(r + r) = r := by
    rw [← two_smul (ZMod 3), ← neg_smul, show (-2 : ZMod 3) = 1 by decide, one_smul]
  refine Eq.trans ?_ h
  simp only [gate_apply, sign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
  abel

/-- Reapplying the same bit test has no effect. -/
theorem gate_idem (a : Site C) (b : Bool) (r : Vec C) : gate a b (gate a b r) = gate a b r := by
  have h := gate_total a (gate a b r)
  cases b
  · have he : gate a true (gate a false r) = 0 := gate_opposite a false r
    rwa [he, add_zero] at h
  · have he : gate a false (gate a true r) = 0 := gate_opposite a true r
    rwa [he, zero_add] at h

/-- The generated subspace is closed under the bit tests. -/
theorem gate_mem {B : Finset (Vec C)} {r : Vec C} (a : Site C) (b : Bool)
    (hr : r ∈ generated B) : gate a b r ∈ generated B :=
  (generated B).neg_mem ((generated B).add_mem hr ((generated B).smul_mem _ (toggle_mem a hr)))

/-- The ordered product of the bit tests of a pattern. -/
noncomputable def project (P : Pattern C) : Vec C →ₗ[ZMod 3] Vec C :=
  P.foldr (fun x acc => (gate x.1 x.2).comp acc) LinearMap.id

/-- The empty test fixes every vector. -/
@[simp] theorem project_nil (r : Vec C) : project [] r = r := rfl

/-- Test the head bit after the tail of the pattern. -/
theorem project_cons (x : Site C × Bool) (P : Pattern C) (r : Vec C) :
    project (x :: P) r = gate x.1 x.2 (project P r) := rfl

/-- The generated subspace is closed under every pattern projection. -/
theorem project_mem {B : Finset (Vec C)} {r : Vec C} (P : Pattern C) (hr : r ∈ generated B) :
    project P r ∈ generated B := by
  induction P with
  | nil => exact hr
  | cons x _ ih => exact gate_mem x.1 x.2 ih

/-- A pattern test commutes with a single bit test. -/
theorem gate_project (a : Site C) (b : Bool) (P : Pattern C) (r : Vec C) :
    gate a b (project P r) = project P (gate a b r) := by
  induction P with
  | nil => rfl
  | cons x P ih => rw [project_cons, gate_comm, ih, project_cons]

/-- Two finite pattern tests commute. -/
theorem project_comm (P Q : Pattern C) (r : Vec C) :
    project P (project Q r) = project Q (project P r) := by
  induction P with
  | nil => rfl
  | cons x P ih => rw [project_cons, ih, gate_project, project_cons]

/-- A pattern enforces each of its component tests. -/
theorem gate_of_mem {x : Site C × Bool} {P : Pattern C} (h : x ∈ P) (r : Vec C) :
    gate x.1 x.2 (project P r) = project P r := by
  induction P with
  | nil => simp at h
  | cons a P ih =>
    rw [project_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [gate_idem]
    rw [gate_comm, ih h]

/-- Translating a finite test translates all its sites. -/
theorem slide_project (p : Point) (P : Pattern C) (r : Vec C) :
    push (slide p) (project P r) = project (relocate p P) (push (slide p) r) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    have hp (v : Vec C) : push (slide p) (push (toggle x.1) v) =
        push (toggle (shiftSite p x.1)) (push (slide p) v) := by
      rw [push_comp _ _ (toggle (shiftSite p x.1) * slide p) (slide_toggle p x.1),
        push_comp _ _ (toggle (shiftSite p x.1) * slide p) (fun _ => rfl)]
    simp only [relocate, List.map_cons, project_cons, gate_apply, map_neg, map_add, map_smul, hp]
    rw [ih]
    rfl

private theorem eval_gate (ω : Coloring C) (a : Site C) (b : Bool) (r : Vec C) :
    evaluate ω (gate a b r) = if ω a = b then evaluate ω r else 0 := by
  have h : ∀ d b : Bool, ∀ v : ZMod 3,
      -(v + sign b * (sign d * v)) = if d = b then v else 0 := by decide
  rw [gate_apply, map_neg, map_add, map_smul, smul_eq_mul, evaluate_toggle, h]

open Classical in
/-- Evaluation of a pattern projection is the original evaluation for a matching assignment,
and zero otherwise. -/
theorem evaluate_project (ω : Coloring C) (P : Pattern C) (r : Vec C) :
    evaluate ω (project P r) = if Agrees ω P then evaluate ω r else 0 := by
  induction P with
  | nil => simp [Agrees]
  | cons x P ih =>
    rw [project_cons, eval_gate, ih]
    have he : Agrees ω (x :: P) ↔ ω x.1 = x.2 ∧ Agrees ω P := by simp [Agrees]
    by_cases hx : ω x.1 = x.2 <;> simp [he, hx]

end Cslib.FiniteStateConjugacy
