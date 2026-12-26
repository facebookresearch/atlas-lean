/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.FiniteStateConjugacy.Tracks
public import Mathlib.Data.Fintype.Pi

/-!
# Finitely many states for the signal permutations

At the home index only equality of the earlier tracks matters. A failed comparison persists
even across delimiters. Other indices are reached by conjugation. The finite-state subgroup
then supplies finite sections for arbitrary finitely supported translations.
-/

@[expose] public section

namespace Cslib.FiniteStateConjugacy

open MathlibExt.GroupTheory.FiniteStateTree

variable {C : Type} [DecidableEq C]

/-- A single coefficient at the home index. -/
noncomputable def origin (a : ZMod 3) : Vec C := Finsupp.single home a

variable [Fintype C]

private theorem read_origin (w : List (Letter C)) (a : ZMod 3) :
    readPulse w (origin a) = if w.map Prod.fst = input w then a else 0 := by
  unfold readPulse origin
  rw [pulse_single, probe_home]
  simp

private theorem read_append (x y : List (Letter C)) (a : ZMod 3) :
    readPulse (x ++ y) (origin a) =
      readPulse y (origin (if x.map Prod.fst = input x then a else 0)) := by
  rw [read_origin, read_origin]
  have h : (x ++ y).map Prod.fst = input (x ++ y) ↔
      x.map Prod.fst = input x ∧ y.map Prod.fst = input y := by
    simp only [input, List.map_append]
    exact ⟨fun h => List.append_inj h (by simp), fun h => congrArg₂ (· ++ ·) h.1 h.2⟩
  simp only [h]
  by_cases hx : x.map Prod.fst = input x <;> simp [hx]

private theorem home_append (x y : List (Letter C)) (t a b : ZMod 3) :
    draw t (origin a) (origin b) (x ++ y) = draw t (origin a) (origin b) x ++
      draw t (origin (if x.map Prod.fst = input x then a else 0))
        (origin (if x.map Prod.fst = input x then b else 0)) y := by
  induction y using List.reverseRecOn with
  | nil => simp
  | append_singleton y l ih =>
    rw [← List.append_assoc, draw_snoc, ih, read_append, read_append x y b,
      List.append_assoc, draw_snoc]

omit [Fintype C] in
/-- For a finite tag set, home translations with any constant shear have finitely many
continuations. The proof uses a Boolean state to track equality. -/
theorem tails_home [Finite C] (t a b : ZMod 3) :
    HasTails (affine t (origin a) (origin b) : Perm C) := by
  let _ := Fintype.ofFinite C
  refine ⟨Bool, inferInstance, fun k => draw t (origin (if k then a else 0))
    (origin (if k then b else 0)), fun x => ?_⟩
  refine ⟨decide (x.map Prod.fst = input x), fun y => ?_⟩
  simpa only [affine, Equiv.coe_fn_mk, decide_eq_true_eq] using home_append x y t a b

/-- The finite-state subgroup pulled back from the numbered alphabet. -/
noncomputable def finitePerm (C : Type) [DecidableEq C] [Fintype C] : Subgroup (Perm C) :=
  (finiteStateAutomorphisms _).comap (number : Perm C ≃* _).toMonoidHom

/-- For a finite tag set the elementary changes of index are finite-state actions. -/
theorem finite_track (a : Step C) : track a ∈ finitePerm C :=
  finite_number (length_track a) ((tails_block a).resetting.onFirst (length_reset (length_block a)))

/-- For a finite tag set, a trit transformation supported at one index is finite-state. -/
theorem finite_one (i : Index C) (t a b : ZMod 3) :
    affine t (Finsupp.single i a) (Finsupp.single i b) ∈ finitePerm C := by
  let P (i : Index C) := affine t (Finsupp.single i a) (Finsupp.single i b) ∈ finitePerm C
  have hs (e : Step C) (j : Index C) (hj : P j) : P (action e j) := by
    have h := (finitePerm C).mul_mem ((finitePerm C).mul_mem (finite_track e) hj)
      ((finitePerm C).inv_mem (finite_track e))
    rw [track_affine, mul_inv_cancel_right, push_single, push_single] at h
    exact h
  refine index_induction (P := P) ?_ (fun e => hs (.inl e)) (fun c => hs (.inr c)) i
  exact finite_number (length_affine t (origin a) (origin b)) (tails_home t a b)

/-- For a finite tag set, all triangular affine transformations with finitely supported
coefficients belong to the ambient finite-state group. -/
theorem finite_affine (t : ZMod 3) (r s : Vec C) : affine t r s ∈ finitePerm C := by
  have hx (x : Vec C) : affine 0 x 0 ∈ finitePerm C := by
    induction x using Finsupp.induction_linear with
    | zero => rw [affine_zero]; exact (finitePerm C).one_mem
    | add x y h k => simpa [affine_mul] using (finitePerm C).mul_mem h k
    | single i a => simpa using finite_one i 0 a 0
  have hy (y : Vec C) : affine 0 0 y ∈ finitePerm C := by
    induction y using Finsupp.induction_linear with
    | zero => rw [affine_zero]; exact (finitePerm C).one_mem
    | add x y h k => simpa [affine_mul] using (finitePerm C).mul_mem h k
    | single i a => simpa using finite_one i 0 0 a
  have ht : affine t 0 0 ∈ finitePerm C := by simpa using finite_one home t 0 0
  simpa [affine_mul] using (finitePerm C).mul_mem ((finitePerm C).mul_mem (hx r) (hy s)) ht

end Cslib.FiniteStateConjugacy
