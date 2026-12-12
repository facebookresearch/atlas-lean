/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Evaluation words on a hidden polynomial clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial messages evaluated at field elements.
Joint recovery from reindexed value and slope symbols is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WarpedValueSlopeEvaluation
open Polynomial
variable {F : Type*} [Field F] [CharZero F]

/-- **Value and intrinsic slope measured at a hidden polynomial key.** The second
symbol is the derivative of the message at the same key, not the derivative of the
composed readout with respect to the external site parameter.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses ordinary evaluation symbols. The paired value and
slope reader with a hidden clock is defined here. -/
noncomputable def readout (p u : F[X]) (x : F) := (p.eval (u.eval x),p.derivative.eval (u.eval x))

/-- **An unknown polynomial key clock is identifiable up to translation.** Let real
or other characteristic-zero field data come from two polynomial message and clock
pairs. The reference message and clock are nonconstant; each candidate's product of
degrees is less than the number of distinct external sites. Agreement of both channels
is equivalent to adding a constant to the reference clock and reindexing the comparison
message by that same translation to obtain the reference message. If the clocks share
one fixed key value, the comparison has no remaining ambiguity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan represents messages by polynomial evaluations.
Simultaneous calibration of a latent clock and the message from intrinsic slopes is proved here.
-/
theorem identify (p u q v : F[X]) (S : Finset F) (np : 0 < p.natDegree) (nu : 0 < u.natDegree)
    (hp : p.natDegree * u.natDegree < S.card) (hq : q.natDegree * v.natDegree < S.card) :
    let same := ∀ x∈S,readout p u x=readout q v x
    (same ↔ ∃ c : F, v=u+C c ∧ p=q.comp (X+C c)) ∧
      (same → ∀ x : F,u.eval x = v.eval x → u=v ∧ p=q) := by
  intro same
  have nonconst : u≠C (u.coeff 0) := by intro e; have := congrArg natDegree e; simp at this; omega
  have inject (a b : F[X]) (e : a.comp u=b.comp u) : a=b := by
    have z : (a-b).comp u=0 := by rw [sub_comp,e,sub_self]
    exact sub_eq_zero.mp ((comp_eq_zero_iff.mp z).resolve_right (fun h ↦ nonconst h.2))
  have grid (a b : F[X]) (h : a.natDegree≤p.natDegree) (k : b.natDegree≤q.natDegree)
      (obs : ∀ x∈S,a.eval (u.eval x)=b.eval (v.eval x)) : a.comp u=b.comp v := by
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : S ↦ (i:F)) Subtype.val_injective
    · intro i; simpa only [eval_comp] using obs _ i.property
    · simp only [Fintype.card_coe,natDegree_comp]; exact max_lt
        ((Nat.mul_le_mul_right _ h).trans_lt hp) ((Nat.mul_le_mul_right _ k).trans_lt hq)
  have equiv : same ↔ ∃ c : F,v=u+C c ∧ p=q.comp (X+C c) := by
    constructor
    · intro obs; have e := grid _ _ le_rfl le_rfl (fun x hx ↦ congrArg Prod.fst (obs x hx))
      have f := grid _ _ ((natDegree_derivative_le p).trans (Nat.sub_le ..))
        ((natDegree_derivative_le q).trans (Nat.sub_le ..))
        (fun x hx ↦ congrArg Prod.snd (obs x hx))
      have deriv := congrArg derivative e; rw [derivative_comp,derivative_comp,← f] at deriv
      have nz : p.derivative.comp u≠0 := fun h ↦
        derivative_ne_zero.mpr np.ne' (inject _ 0 (by simpa using h))
      have z : (v-u).derivative=0 := by rw [derivative_sub,mul_right_cancel₀ nz deriv,sub_self]
      let c := (v-u).coeff 0; have eq := eq_C_of_derivative_eq_zero z
      have clock : v=u+C c := by linear_combination eq
      refine ⟨c,clock,inject _ _ ?_⟩
      simp only [comp_assoc,add_comp,X_comp,C_comp]; simpa [clock] using e
    · rintro ⟨c,rfl,rfl⟩ x _; simp [readout,derivative_comp,eval_comp]
  refine ⟨equiv,?_⟩; intro fit x anchor; obtain ⟨c,clock,msg⟩ := equiv.mp fit
  rw [clock,eval_add,eval_C] at anchor; have z : c=0 := by linear_combination -anchor
  simp only [z,C_0,add_zero,comp_X] at clock msg; exact ⟨clock.symm,msg⟩

end MathlibExt.InformationTheory.WarpedValueSlopeEvaluation
