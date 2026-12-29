/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fair bits and midpoint branch collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks, pp. 35–36; §6.1.1, extraction, pp. 167–170. Vadhan uses graph-walk
transitions and defines extraction from random sources. The fair orientation bit with abstention on
ties is von Neumann's extractor (Vadhan §6.1.1, p. 167, credited to von Neumann in §6.5). The
midpoint experiment and its exact abstention law are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointWalkFairExtraction
open Finset
variable {I : Type*} [Fintype I]

/-- **Outgoing limb weight.** Starting at one central vertex, multiply the weights
of the successive transitions along a supplied finite limb, with empty product one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks, pp. 35–36; §6.1.1, extraction, pp. 168–170. Vadhan defines the walk
matrix from one-step probabilities. Here a limb records the visited states after its root. -/
noncomputable def limb (P : I → I → ℝ) : (n : ℕ) → I → (Fin n → I) → ℝ
  | 0,_,_ => 1
  | n+1,i,x => P i (x 0)*limb P n (x 0) (fun k ↦ x k.succ)

/-- **Tie recursion and fair bit for a symmetric walk midpoint.** Sample two roots
from a symmetric probability table on a finite vertex set. From each root independently
grow a limb of the same length with stochastic rows. Rank the rooted limbs injectively.
The lower-first and higher-first outcomes each have half the non-tie mass. Abstention has
mass equal to the sum of diagonal midpoint masses times an iterated squared-entry kernel
applied to the all-ones vector. This is entrywise squaring of transitions, not the square
of the transition matrix. No independence of the two roots is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite graph walks, pp. 35–36; §6.1.1, extraction, pp. 167–170. Vadhan studies transition
matrices and weak-source extraction. The fair orientation bit with abstention on ties is von
Neumann's extractor (Vadhan §6.1.1, p. 167, credited to von Neumann in §6.5). The abstention
recursion of the midpoint orientation experiment is proved here. -/
theorem extract (P C : I → I → ℝ) (rows : ∀ i, (∑ j, P i j) = 1)
    (pn : ∀ i j, 0 ≤ P i j) (cn : ∀ i j, 0 ≤ C i j) (total : ∑ i, ∑ j, C i j = 1)
    (sym : ∀ i j, C i j = C j i) (n : ℕ) (rank : I × (Fin n → I) → ℕ)
    (inj : Function.Injective rank) :
    let K := fun (f : I → ℝ) i ↦ ∑ j,(P i j)^2*f j
    let tie := ∑ i,C i i*(K^[n] (fun _ ↦ 1) i)
    let m := fun (u v : I × (Fin n → I)) ↦ C u.1 v.1*limb P n u.1 u.2*limb P n v.1 v.2
    let event := fun (T : ℕ → ℕ → Prop) [DecidableRel T] ↦
      ∑ u,∑ v,if T (rank u) (rank v) then m u v else 0
    (∀ u v,0 ≤ m u v) ∧ event Eq=tie ∧ event (· < ·)=(1-tie)/2 ∧ event (· > ·)=(1-tie)/2 := by
  classical
  intro K tie m event
  have law k i : (∑ x : Fin k → I,limb P k i x)=1 ∧
      (∑ x : Fin k → I,(limb P k i x)^2)=K^[k] (fun _ ↦ 1) i := by
    induction k generalizing i with
    | zero => simp [limb]
    | succ k ih =>
      constructor <;> rw [← Equiv.sum_comp (Fin.consEquiv (fun _ ↦ I)),Fintype.sum_prod_type]
      · simp only [Fin.consEquiv_apply,limb,Fin.cons_zero,Fin.cons_succ,
          ← mul_sum,(ih _).1,mul_one,rows]
      · simp only [Fin.consEquiv_apply,limb,Fin.cons_zero,Fin.cons_succ,mul_pow,← mul_sum,(ih _).2]
        rw [Function.iterate_succ_apply']
  have non k i (x : Fin k → I) : 0≤limb P k i x := by
    induction k generalizing i with
    | zero => simp [limb]
    | succ k ih => exact mul_nonneg (pn ..) (ih ..)
  have norm : (∑ u,∑ v,m u v)=1 := by
    dsimp only [m]; simp_rw [Fintype.sum_prod_type,← mul_sum,(law ..).1,mul_one]
    have pt i (x : Fin n → I) : (∑ j,C i j*limb P n i x)=(∑ j,C i j)*limb P n i x := by rw [sum_mul]
    simp_rw [pt,← mul_sum,(law ..).1,mul_one,total]
  have diag : event Eq=tie := by
    dsimp only [event]; simp_rw [inj.eq_iff]; simp only [sum_ite_eq,mem_univ,ite_true]
    dsimp only [m,tie]; rw [Fintype.sum_prod_type]; simp_rw [mul_assoc,← sq,← mul_sum,(law ..).2]
  have symmetry : event (· < ·)=event (· > ·) := by
    dsimp only [event]; rw [sum_comm]; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _
    change (if rank v<rank u then m v u else 0)=(if rank v<rank u then m u v else 0)
    split_ifs; · dsimp [m]; rw [sym v.1 u.1]; ring
    rfl
  have partition : event (· < ·)+event Eq+event (· > ·)=1 := by
    rw [← norm]; dsimp only [event]; simp_rw [← sum_add_distrib]; apply sum_congr rfl; intro u _
    apply sum_congr rfl; intro v _; split_ifs <;> grind
  exact ⟨fun u v ↦ mul_nonneg (mul_nonneg (cn ..) (non ..)) (non ..),diag,by linarith,by linarith⟩

end MathlibExt.Probability.MidpointWalkFairExtraction
