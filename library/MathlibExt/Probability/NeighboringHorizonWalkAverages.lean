/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adjacent observation horizons in a finite walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.2, iterated walks, pp. 93–95. Vadhan discusses finite
transition matrices and iterated walks. The adjacent uniform-horizon measurements, recovery and
periodic ambiguity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NeighboringHorizonWalkAverages
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Endpoint mass summed over the first possible observation times.** A time chosen
independently of the walk and uniformly from zero up to but not including $k$ gives
the displayed sum divided by $k$ for positive $k$. Retain the known factor to allow
telescoping adjacent horizons.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.2, iterated walks, pp. 93–95. Vadhan represents
iterated transitions by matrix powers. The hidden uniform-horizon readout is defined here. -/
def window (P : Matrix I I ℝ) (k : ℕ) := ∑ r ∈ range k,P^r

/-- **Two neighboring horizon sums identify a walk with a positive terminal power.**
For finite nonempty states and stochastic rows, require the transition matrix at exactly
$k>0$ steps to have all entries positive. The sums through times $k-1$ and $k$ identify
the one-step kernel. At horizon three, opposite rotations of three sites cannot be told
apart by the two sums. Thus unrestricted periodic walks need not be identifiable.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, transition matrices, pp. 35–37; §4.2, iterated walks, pp. 93–95. Vadhan analyzes powers
of walk matrices. The neighboring-horizon inverse and the periodic three-state obstruction are
proved here. -/
theorem recover [Nonempty I] (P Q : Matrix I I ℝ) (k : ℕ) (pk : 0 < k)
    (rows : ∀ i, (∑ j, P i j) = 1) (positive : ∀ i j, 0 < (P ^ k) i j) :
    (window P k=window Q k → window P (k+1)=window Q (k+1) → P=Q) ∧
      ∃ A B : Matrix (Fin 3) (Fin 3) ℝ,A ≠ B ∧ (∀ i j,0 ≤ A i j ∧ 0 ≤ B i j) ∧
        (∀ i,(∑ j,A i j)=1 ∧ (∑ j,B i j)=1) ∧ window A 3=window B 3 ∧ window A 4=window B 4 := by
  classical
  have C (t : ℝ) : P *ᵥ (fun _ ↦ t)=fun _ ↦ t := by
    funext i; change (∑ j,P i j*t)=t; rw [← sum_mul,rows,one_mul]
  have powC t r : (P^r) *ᵥ (fun _ ↦ t)=fun _ ↦ t := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ,← mulVec_mulVec,C,ih]
  constructor
  · intro eq next
    have extendWindow (A : Matrix I I ℝ) : window A (k+1)=window A k+A^k := sum_range_succ ..
    rw [extendWindow,extendWindow,← eq,add_right_inj] at next
    have poweq := next
    have g := geom_sum_mul P k; have h := geom_sum_mul Q k
    change window P k*(P-1)=P^k-1 at g; change window Q k*(Q-1)=Q^k-1 at h
    rw [← eq,← poweq] at h; have zero : window P k*(P-Q)=0 := by
      have e := g.trans h.symm; simp only [mul_sub,mul_one,sub_left_inj] at e
      rw [mul_sub,e,sub_self]
    have kill (v : I → ℝ) (z : window P k *ᵥ v=0) : v=0 := by
      have t := congrArg (fun M : Matrix I I ℝ ↦ M *ᵥ v) (mul_geom_sum P k)
      change ((P-1)*window P k) *ᵥ v=(P^k-1) *ᵥ v at t
      rw [← mulVec_mulVec,z,mulVec_zero,sub_mulVec,one_mulVec] at t
      have fix := sub_eq_zero.mp t.symm
      obtain ⟨i,_,mx⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty v
      have le j : v j ≤ v i := mx ▸ le_sup' v (mem_univ j)
      have sum := (congrFun fix i).trans (congrFun (powC (v i) k) i).symm
      have point := (sum_eq_sum_iff_of_le (s := univ)
        (fun j _ ↦ mul_le_mul_of_nonneg_left (le j) (positive i j).le)).mp sum
      have flat : v=fun _ ↦ v i :=
        funext (fun j ↦ mul_left_cancel₀ (positive i j).ne' (point j (mem_univ j)))
      have zv := congrFun z i; change (∑ j,(window P k) i j*v j)=0 at zv
      simp_rw [congrFun flat] at zv; dsimp only [window] at zv
      simp_rw [Matrix.sum_apply,sum_mul] at zv; rw [sum_comm] at zv
      have fixed r : (∑ j,(P^r) i j*v i)=v i := congrFun (powC _ r) i
      simp_rw [fixed] at zv; rw [sum_const,card_range,nsmul_eq_mul] at zv
      have coordinate := (mul_eq_zero.mp zv).resolve_left (Nat.cast_ne_zero.mpr pk.ne')
      funext j; exact (congrFun flat j).trans coordinate
    ext i j
    have z : window P k *ᵥ (fun i ↦ (P-Q) i j)=0 := funext (fun i ↦ congrFun (congrFun zero i) j)
    exact sub_eq_zero.mp (congrFun (kill _ z) i)
  · let A : Matrix (Fin 3) (Fin 3) ℝ := !![0,1,0;0,0,1;1,0,0]
    let B := A.transpose
    refine ⟨A,B,fun eq ↦ ?_,?_,?_,?_,?_⟩
    · have z := congrFun (congrFun eq 0) 1; norm_num [A,B] at z
    · intro i j; fin_cases i <;> fin_cases j <;> norm_num [A,B]
    · intro i; fin_cases i <;> norm_num [A,B,Fin.sum_univ_three]
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [window,A,B,sum_range_succ,pow_succ,Matrix.mul_apply,Fin.sum_univ_three,
        Matrix.one_apply]

end MathlibExt.Probability.NeighboringHorizonWalkAverages
