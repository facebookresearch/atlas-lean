/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Frame
import Mathlib.Logic.Equiv.Option

/-!
# Deferred decisions for a uniform matching
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset
open scoped BigOperators

variable {P T : Type}

/-- Removing one designated point from a type. -/
abbrev Rest {α : Type} (a : α) := {x : α // x ≠ a}

open Classical in
/-- Extend a matching of the complements by matching `p` with `t`. -/
def glue (p : P) (t : T) (e : Rest p ≃ Rest t) : P ≃ T :=
  (Equiv.optionSubtypeNe p).symm.trans ((Equiv.optionSubtype t).symm e).val

-- Gluing sends the selected position `p` to the selected token `t`.
theorem glue_at (p : P) (t : T) (e : Rest p ≃ Rest t) : glue p t e p = t := by
  classical
  simp [glue]

-- Gluing leaves the matching of all other positions unchanged.
theorem glue_rest (p : P) (t : T) (e : Rest p ≃ Rest t) (x : Rest p) :
    glue p t e x.val = (e x).val := by
  classical
  simp [glue, Equiv.optionSubtypeNe_symm_of_ne x.property]

private theorem glue_bijective (p : P) :
    Function.Bijective (fun x : Σ t : T, Rest p ≃ Rest t => glue p x.1 x.2) := by
  classical
  constructor
  · rintro ⟨t,e⟩ ⟨u,f⟩ h
    change glue p t e = glue p u f at h
    have ht : t = u := (glue_at p t e).symm.trans ((congrArg (fun g : P ≃ T => g p) h).trans
      (glue_at p u f))
    subst u
    have he : e = f := by
      ext x
      rw [← glue_rest, h, glue_rest]
    rw [he]
  · intro π
    let e : Rest p ≃ Rest (π p) := π.subtypeEquiv fun a => π.injective.ne_iff.symm
    refine ⟨⟨π p,e⟩,?_⟩
    change glue p (π p) e = π
    apply Equiv.ext
    intro x
    by_cases h : x = p
    · subst x; exact glue_at _ _ _
    · exact glue_rest p (π p) e ⟨x,h⟩

variable [Fintype P] [Fintype T]

open Classical in
-- Deleting one point on each side preserves equal finite cardinalities.
theorem rest_card (h : Fintype.card P = Fintype.card T) (p : P) (t : T) :
    Fintype.card (Rest p) = Fintype.card (Rest t) := by
  classical
  simp [Rest, h]

open Classical in
-- For equally large finite sets, average first over the partner of a fixed position, then over
-- the remaining bijections.
theorem expect_glue (h : Fintype.card P = Fintype.card T) (p : P) (f : (P ≃ T) → ℝ) :
    (𝔼 π, f π) = 𝔼 t : T, 𝔼 e : Rest p ≃ Rest t, f (glue p t e) := by
  classical
  let e := Equiv.ofBijective (fun x : Σ t : T, Rest p ≃ Rest t => glue p x.1 x.2) (glue_bijective p)
  rw [← Fintype.expect_equiv e (fun x => f (glue p x.1 x.2)) f (fun _ => rfl)]
  simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_sigma, Fintype.card_sigma,
    Fintype.card_equiv (Fintype.equivOfCardEq (rest_card h p _)), sum_const, smul_eq_mul,
    Nat.cast_mul, div_eq_mul_inv, mul_inv, sum_mul, mul_assoc]
  simp only [mul_comm, mul_left_comm]

open Classical in
-- For equally large finite sets, average first over the position of a fixed token.
theorem expect_glue_symm (h : Fintype.card P = Fintype.card T) (t : T) (f : (P ≃ T) → ℝ) :
    (𝔼 π, f π) = 𝔼 p : P, 𝔼 e : Rest p ≃ Rest t, f (glue p t e) := by
  classical
  have hm (p : P) (e : Rest p ≃ Rest t) : (glue t p e.symm).symm = glue p t e := by
    apply Equiv.ext
    intro x
    rw [Equiv.symm_apply_eq]
    by_cases hx : x = p
    · subst x; rw [glue_at, glue_at]
    · rw [show glue p t e x = (e ⟨x,hx⟩).val from glue_rest _ _ _ ⟨x,hx⟩,
        glue_rest, Equiv.symm_apply_apply]
  let inv (A B : Type) : (A ≃ B) ≃ (B ≃ A) := ⟨Equiv.symm,Equiv.symm,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.expect_equiv (inv T P) (fun π => f π.symm) f (fun _ => rfl), expect_glue h.symm t]
  refine expect_congr rfl fun p _ => ?_
  exact (Fintype.expect_equiv (inv (Rest p) (Rest t)) _ _ (fun e => congrArg f (hm p e).symm)).symm

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
