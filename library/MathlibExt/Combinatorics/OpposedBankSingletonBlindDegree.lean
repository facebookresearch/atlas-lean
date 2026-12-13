/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Opposed activation of two key banks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1), p. 126. Vadhan asks about neighbors hit by one member of a set. The model here
records expected singleton hits as the two activation rates vary.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OpposedBankSingletonBlindDegree
open Finset Polynomial

/-- **One-active response of a homogeneous bucket inventory in contrast coordinates.**
Let $u,v$ be the two bank survival probabilities (the chances a key stays
inactive). Conditional on bank membership, distinct keys in each bucket activate mutually
independently with their respective bank probabilities. For buckets of common load $d$,
the total avoidance polynomial is homogeneous of degree $d$. In coordinates $s=u+v,z=u-v$,
write it with
coefficient $c_j$ on $s^{d-j}z^j$. The one-active response applies
$(1-u)\partial_u+(1-v)\partial_v$, or $(2-s)\partial_s-z\partial_z$.
The formula also allows signed real coefficients not arising from counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1), p. 126. Vadhan studies neighbors having one active incident key. Changing two
banks' activation rates independently gives the response polynomial here. -/
noncomputable def report (d : ℕ) (c : ℕ → ℝ) (s z : ℝ) := ∑ j∈range (d+1),
  c j*((2-s)*(d-j:ℕ)*s^(d-j-1)-(j:ℝ)*s^(d-j))*z^j

private noncomputable def line (d : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j∈range (d+1),C (c j*((d:ℝ)-2*j))*X^j
private theorem onLine (d : ℕ) (c : ℕ → ℝ) (z : ℝ) : (line d c).eval z=report d c 1 z := by
  simp only [line,report,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow]
  apply sum_congr rfl
  intro j hj; rw [Nat.cast_sub (by simpa only [mem_range,Nat.lt_succ_iff] using hj)]; ring
private theorem coefficient (d j : ℕ) (c : ℕ → ℝ) (hj : j ≤ d) :
    (line d c).coeff j=c j*((d:ℝ)-2*j) := by
  simp only [line,finsetSum_coeff,coeff_C_mul,coeff_X_pow]; rw [sum_eq_single j]
  · simp
  · intro k _ ne; simp [Ne.symm ne]
  · intro n; exact (n (mem_range.mpr (by omega))).elim

/-- **Complementary bank activations lose just a central coefficient in even degree.**
For any natural common load and any two real contrast-coefficient lists, the
entire complementary sweep agrees precisely when the coefficients through
the load agree except possibly at twice the index equal to the load. Thus
no coefficient is hidden for odd load. At positive even load $2m$, after
such agreement, compare an additional setting with positive survival sum
$s$ and difference $z$. It distinguishes two different middle coefficients
exactly if $s$ is not one and $z$ is not zero. Equal bank rates off the sweep
still do not fix the blind coefficient. The sweep may use all real contrasts
in the algebraic statement, or any degree-determining set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 4.10(1), p. 126. Vadhan poses a unique-neighbor question for a selected set of keys. The
exceptional degree and the criterion for an extra bank setting concern a two-color activation
survey. -/
theorem recover (d : ℕ) (c C : ℕ → ℝ) :
    ((∀ z,report d c 1 z=report d C 1 z) ↔ ∀ j≤d,2*j≠d → c j=C j) ∧
      ∀ m : ℕ,0<m → d=2*m → (∀ z,report d c 1 z=report d C 1 z) → ∀ s z : ℝ,0<s →
        (report d c s z=report d C s z ↔ c m=C m ∨ s=1 ∨ z=0) := by
  have equiv : (∀ z,report d c 1 z=report d C 1 z) ↔ ∀ j≤d,2*j≠d → c j=C j := by
    constructor
    · intro h j hj ne
      have e : line d c=line d C := Polynomial.funext (fun z ↦ by rw [onLine,onLine,h])
      have eq := congrArg (fun p : ℝ[X] ↦ p.coeff j) e
      change (line d c).coeff j=(line d C).coeff j at eq
      rw [coefficient _ _ _ hj,coefficient _ _ _ hj] at eq
      apply mul_right_cancel₀ _ eq
      intro zero
      apply ne
      exact_mod_cast (by linarith only [zero] : (2:ℝ)*j=d)
    · intro h z; rw [←onLine,←onLine]; congr 1; dsimp only [line]; apply sum_congr rfl
      intro j hj; by_cases e : 2*j=d
      · have v : (d:ℝ)=2*j := by exact_mod_cast e.symm
        rw [v,sub_self,mul_zero,mul_zero]
      · rw [h j (by simpa using hj) e]
  refine ⟨equiv,?_⟩; intro m pm dm h s z ps; subst d
  let term := fun j : ℕ ↦ ((2-s)*(2*m-j:ℕ)*s^(2*m-j-1)-(j:ℝ)*s^(2*m-j))*z^j
  have hm : m∈range (2*m+1) := mem_range.mpr (by omega)
  have diff : report (2*m) c s z-report (2*m) C s z=(c m-C m)*term m := by
    unfold report; rw [←sum_sub_distrib, sum_eq_single m]
    · dsimp only [term]; ring
    · intro j hj ne; rw [(equiv.mp h) j (by simpa using hj) (by omega)]; ring
    · exact fun no ↦ (no hm).elim
  have mode : term m=(m:ℝ)*s^(m-1)*2*(1-s)*z^m := by
    have pow : s^m=s^(m-1)*s := by rw [←pow_succ]; congr 1; omega
    dsimp only [term]; rw [show 2*m-m=m by omega,pow]; ring
  rw [←sub_eq_zero,diff,mode]; have M : (m:ℝ)≠0 := by exact_mod_cast pm.ne'
  simp [mul_eq_zero,M,(pow_pos ps (m-1)).ne',sub_eq_zero,pm.ne']; tauto

end MathlibExt.Combinatorics.OpposedBankSingletonBlindDegree
