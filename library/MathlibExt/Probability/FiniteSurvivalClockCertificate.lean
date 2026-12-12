/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A finite observation test for a geometric survival clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, matrix powers for a finite walk, pp. 35–37; §4.2, surviving walk mass, pp. 96–97. Vadhan
bounds walk survival using restricted transition powers. The finite-prefix criterion without a
left-eigenlaw assumption is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FiniteSurvivalClockCertificate
open Finset Matrix Polynomial
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

/-- **Mass observed after a transition power.** Weight each starting row by its initial
mass and every terminal column by one. For a killed transition table this is the probability
that the walk remains alive, provided the initial masses form a law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, matrix powers for a finite walk, pp. 35–37; §4.2, surviving walk mass, pp. 96–97. Vadhan
studies powers of a walk matrix and restricts walks to a surviving set. This readout sums the
remaining mass. -/
noncomputable def readMass (p : I → ℝ) : Matrix I I ℝ →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, p i • entryLinearMap ℝ ℝ i j

private theorem finiteTest (P : Matrix I I ℝ) (L : Matrix I I ℝ →ₗ[ℝ] ℝ)
    (early : ∀ k < Fintype.card I, L (P ^ k) = 0) (k : ℕ) : L (P ^ k) = 0 := by
  let f : ℝ[X] := X^k %ₘ P.charpoly
  have ne : P.charpoly ≠ 1 := by
    intro he; have n := P.charpoly_natDegree_eq_dim
    rw [he,natDegree_one] at n; exact (Fintype.card_pos (α := I)).ne' n.symm
  have deg := natDegree_modByMonic_lt ((X : ℝ[X])^k) P.charpoly_monic ne
  rw [P.charpoly_natDegree_eq_dim] at deg
  rw [P.pow_eq_aeval_mod_charpoly k,aeval_eq_sum_range' (n := Fintype.card I) deg,map_sum]
  apply sum_eq_zero; intro j hj; rw [map_smul,early j (mem_range.mp hj),smul_zero]

/-- **Finite horizon certificates for all survival readings.** On a finite nonempty state space,
testing the proposed survival ratio at the first state-count transitions suffices for the
geometric identity $S(k)=c^kS(0)$ at every horizon. Two starting laws need only be compared at the
first state-count readings, starting at time zero. Equality of these observations need not mean
that the starting laws are equal. Both tests work algebraically for arbitrary real weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, matrix powers for a finite walk, pp. 35–37; §4.2, surviving walk mass, pp. 96–97. Vadhan
bounds the probability of staying inside a set by restricted matrix products. The exact finite
tests for a common clock and a geometric progression are proved here. -/
theorem certify (P : Matrix I I ℝ) (p q : I → ℝ) (c : ℝ) :
    let S := fun (a : I → ℝ) (k : ℕ) ↦ readMass a (P^k)
    ((∀ k, S p k = c^k*S p 0) ↔ ∀ k < Fintype.card I, S p (k+1) = c*S p k) ∧
      ((∀ k, S p k = S q k) ↔ ∀ k < Fintype.card I, S p k = S q k) := by
  intro S; constructor
  · constructor
    · intro h k _; rw [h (k+1),h k,pow_succ]; ring
    · intro h k; let L := (readMass p).comp (LinearMap.mulRight ℝ P)-c • readMass p
      have step k : L (P^k)=S p (k+1)-c*S p k := by simp [L,S,pow_succ]
      have full := finiteTest P L (fun k hk ↦ by rw [step,h k hk,sub_self])
      induction k with
      | zero => simp
      | succ k ih => have e := full k; rw [step,sub_eq_zero] at e; rw [e,ih,pow_succ]; ring
  · refine ⟨fun h k _ ↦ h k,?_⟩; intro h k
    exact sub_eq_zero.mp (finiteTest P (readMass p-readMass q)
      (fun j hj ↦ sub_eq_zero.mpr (h j hj)) k)

end MathlibExt.Probability.FiniteSurvivalClockCertificate
