/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Group
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Signed words for the table model

The first four generators supply the commutators. The fifth supplies `s`, chosen
as a unit shift in the reading assignment. The sixth supplies `t` and can be
replaced by any word.
-/

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel

attribute [local instance] commutatorElement

/-- Lists of natural generator indices with Boolean signs. -/
public abbrev Word := List (ℕ × Bool)

/-- A single positive letter. -/
@[expose] public def letter (i : ℕ) : Word := [(i, true)]

/-- A power by concatenation, as in `FreeGroup.pow_mk`. -/
@[expose] public def power (w : Word) (n : ℕ) : Word := (List.replicate n w).flatten

/-- The word equating `u` and `v` when set equal to one. -/
@[expose] public def equation (u v : Word) : Word := u ++ FreeGroup.invRev v

/-- A commutator on signed lists. -/
@[expose] public def bracket (u v : Word) : Word :=
  u ++ v ++ FreeGroup.invRev u ++ FreeGroup.invRev v

/-- The pulse with `x,y,v,w` represented by indices zero through three. -/
@[expose] public def pulseWord (s t : Word) : Word :=
  let u := power (bracket (letter 0) (letter 1)) 2
  let h := bracket s (bracket t (bracket (letter 2) (letter 3)))
  bracket u (h ++ u ++ FreeGroup.invRev h)

/-- The four pulses of the mixed word on signed lists. -/
@[expose] public def mixedWord (s t : Word) : Word :=
  pulseWord s t ++ pulseWord s (power t 3) ++
    pulseWord (power s 3) t ++ pulseWord (power s 3) (power t 3)

/-- A state word using generator four for `s` and the supplied word for `t`. -/
@[expose] public def stateWord (N q : ℕ) (t : Word) : Word :=
  mixedWord (power (letter 4) 5) (power (letter 4) (1+30*q) ++ power t (30*N))

variable {H : Type} [Group H] (φ : FreeGroup ℕ →* H)

/-- Evaluate a signed word under a homomorphism out of the free group. -/
@[expose] public def eval (w : Word) : H := φ (FreeGroup.mk w)

/-- Concatenation evaluates to multiplication by `FreeGroup.mul_mk`. -/
public theorem eval_append (u v : Word) : eval φ (u ++ v) = eval φ u * eval φ v := by
  rw [eval, ← FreeGroup.mul_mk, map_mul]; rfl

/-- Positive letters evaluate to generator images. -/
public theorem eval_letter (i : ℕ) : eval φ (letter i) = φ (FreeGroup.of i) := rfl

/-- Repetition evaluates to a power by `FreeGroup.pow_mk`. -/
public theorem eval_power (w : Word) (n : ℕ) : eval φ (power w n) = eval φ w ^ n := by
  rw [eval, power, ← FreeGroup.pow_mk, map_pow]; rfl

private theorem eval_inv (w : Word) : eval φ (FreeGroup.invRev w) = (eval φ w)⁻¹ := by
  rw [eval, ← FreeGroup.inv_mk, map_inv]; rfl

/-- The equation word vanishes precisely when the two evaluations agree. -/
public theorem eval_equation (u v : Word) :
    eval φ (equation u v) = 1 ↔ eval φ u = eval φ v := by
  rw [equation, eval_append, eval_inv, mul_inv_eq_one]

private theorem eval_bracket (u v : Word) : eval φ (bracket u v) = ⁅eval φ u,eval φ v⁆ := by
  simp only [bracket, eval_append, eval_inv, commutatorElement_def]

private theorem eval_pulse (s t : Word) :
    eval φ (pulseWord s t) = pulse (eval φ (letter 0)) (eval φ (letter 1))
      (eval φ (letter 2)) (eval φ (letter 3)) (eval φ s) (eval φ t) := by
  simp only [pulseWord, eval_bracket, eval_power, eval_append, eval_inv, pulse]

/-- Under every evaluation the signed state word gives the group configuration expression
with the images of generators zero through four and the evaluation of `t`. -/
public theorem eval_state (N q : ℕ) (t : Word) :
    eval φ (stateWord N q t) = config N q (eval φ (letter 0)) (eval φ (letter 1))
      (eval φ (letter 2)) (eval φ (letter 3)) (eval φ (letter 4)) (eval φ t) := by
  simp only [stateWord, mixedWord, eval_append, eval_pulse, eval_power, config, mixed]

/-- Any six elements may be assigned to the first six letters. -/
public theorem assign (x y v w s t : H) :
    ∃ ψ : FreeGroup ℕ →* H, eval ψ (letter 0) = x ∧ eval ψ (letter 1) = y ∧
      eval ψ (letter 2) = v ∧ eval ψ (letter 3) = w ∧ eval ψ (letter 4) = s ∧
      eval ψ (letter 5) = t := by
  let a : ℕ → H
    | 0 => x
    | 1 => y
    | 2 => v
    | 3 => w
    | 4 => s
    | _ => t
  refine ⟨FreeGroup.lift a, ?_⟩
  simp [eval_letter, FreeGroup.lift_apply_of, a]

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted.LawModel
