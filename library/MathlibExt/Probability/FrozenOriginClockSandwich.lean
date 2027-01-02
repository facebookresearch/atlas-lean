/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Frozen origin shutters on walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan takes powers of a walk transition matrix. Here the shutter is selected once
per observation, including at the two-step horizon.
-/

@[expose] public section
namespace MathlibExt.Probability.FrozenOriginClockSandwich
open Matrix Finset

/-- **Two-tick table of a shuttered walk, expressed through its one-tick drift.**
On a finite state set let $L$ be the measured one-step table minus the identity.
At origin $i$ the shutter opens for the entire reading with probability $1/z_i$
independently of the walk, whose time-homogeneous transition matrix is common to both
horizons; otherwise the endpoint is the origin. The unshuttered one-step table is then
$I+\operatorname{diag}(z)L$. The two-tick expression below removes the shutter
only at the interior state. It does not model a new shutter toss on each tick.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan compares powers of a walk operator. The shutter that freezes a whole
observation at its origin is introduced here. -/
noncomputable def second {I : Type*} [Fintype I] [DecidableEq I]
    (L : Matrix I I ℝ) (z : I → ℝ) := 1+L+L+L*diagonal z*L

/-- **A full centered range calibrates an origin shutter without any visible row mass loss.**
There are finitely many states, at least three, and all reciprocal openings
are at least one in both fits. The common measured drift kills only constant
vectors, and its range contains every vector of mean zero for some strictly
positive state weights. The two-tick table fixes every reciprocal opening and
therefore the ordinary transition table. On two states, even positive stochastic
ordinary kernels with a common one-step reading can have indistinguishable
two-tick tables and unequal shutters.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, p. 36. Vadhan analyzes endpoint probabilities from matrix powers. The calibration
statement uses the range of the observed drift rather than a measured open fraction. -/
theorem recover {I : Type*} [Fintype I] [DecidableEq I] (a b c : I)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (L : Matrix I I ℝ) (w z Z : I → ℝ)
    (live : ∀ i, 0 < w i ∧ 1 ≤ z i ∧ 1 ≤ Z i)
    (ker : ∀ f : I → ℝ,L *ᵥ f=0 → ∀ i j,f i=f j)
    (onto : ∀ v : I → ℝ,(∑ i,w i*v i)=0 → ∃ f,L *ᵥ f=v) :
    let ordinary := fun z : I → ℝ ↦ 1+diagonal z*L
    (1+diagonal (fun i ↦ 1/z i)*((ordinary z)^2-1)=second L z) ∧
    (second L z=second L Z ↔ z=Z ∧ ordinary z=ordinary Z) ∧
    (let K : Matrix Bool Bool ℝ := fun i j ↦ if i=j then -1/8 else 1/8
     let u : Bool → ℝ := fun i ↦ if i then 2 else 3
     let v : Bool → ℝ := fun i ↦ if i then 3 else 2
     u≠v ∧ second K u=second K v ∧ ∀ i j,0<((1:Matrix Bool Bool ℝ)+diagonal u*K) i j ∧
       0<((1:Matrix Bool Bool ℝ)+diagonal v*K) i j) := by
  classical
  intro ordinary
  have nz i : z i≠0 := by have h := (live i).2.1; linarith
  have cancel : diagonal (fun i ↦ 1/z i)*diagonal z=1 := by
    rw [diagonal_mul_diagonal,←diagonal_one]; congr 1; funext i; simp [nz]
  refine ⟨?_,⟨?_,by rintro ⟨rfl,_⟩; rfl⟩,?_⟩
  · let T := diagonal z*L
    have e : (1+T)^2-1=T+T+T*T := by noncomm_ring
    change 1+diagonal (fun i ↦ 1/z i)*((1+T)^2-1)=_
    rw [e]; dsimp only [T,second]; simp only [mul_add,←mul_assoc,cancel,one_mul]; abel
  · intro obs; have h : L*diagonal z*L=L*diagonal Z*L := add_left_cancel obs
    have diff : L*(diagonal z-diagonal Z)*L=0 := by rw [mul_sub,sub_mul,h,sub_self]
    have agree i j k (ij : i≠j) (ik : i≠k) (jk : j≠k) : z i=Z i := by
      let v := fun t ↦ (if t=i then w j else 0)-(if t=j then w i else 0)
      have zero : (∑ t,w t*v t)=0 := by simp [v,mul_sub,sum_sub_distrib,mul_ite,mul_comm]
      obtain ⟨f,p⟩ := onto v zero
      have eq : L *ᵥ ((diagonal z-diagonal Z) *ᵥ v)=0 := by
        rw [←p,mulVec_mulVec,mulVec_mulVec,mul_assoc,←mul_assoc L,diff]; simp
      have d := ker _ eq i k
      change ((diagonal z-diagonal Z) *ᵥ v) i=((diagonal z-diagonal Z) *ᵥ v) k at d
      rw [sub_mulVec] at d; simp only [Pi.sub_apply,mulVec_diagonal] at d
      have vi : v i=w j := by simp [v,ij]
      have vk : v k=0 := by simp [v,Ne.symm ik,Ne.symm jk]
      rw [vi,vk,mul_zero,mul_zero,sub_self] at d
      exact mul_right_cancel₀ (live j).1.ne' (by linear_combination d)
    have all i : z i=Z i := by
      by_cases x : i=a
      · exact agree i b c (x ▸ ab) (x ▸ ac) bc
      by_cases y : i=b
      · exact agree i a c x (y ▸ bc) ac
      exact agree i a b x y ab
    exact ⟨funext all,congrArg ordinary (funext all)⟩
  · intro K u v; refine ⟨?_,?_,?_⟩
    · intro eq; have h := congrFun eq true; norm_num [u,v] at h
    · apply congrArg (fun T : Matrix Bool Bool ℝ ↦ 1+K+K+T); ext i j
      rw [Matrix.mul_apply,Matrix.mul_apply]; simp only [Fintype.sum_bool,mul_diagonal]
      cases i <;> cases j <;> norm_num [K,u,v]
    · intro i j
      change 0<(1:Matrix Bool Bool ℝ) i j+(diagonal u*K) i j ∧ 0<(1:Matrix Bool Bool ℝ) i
          j+(diagonal v*K) i j
      rw [diagonal_mul,diagonal_mul]; cases i <;> cases j <;> norm_num [K,u,v,Matrix.one_apply]

end MathlibExt.Probability.FrozenOriginClockSandwich
