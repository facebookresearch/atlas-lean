/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Biased midpoint bridges and a diagonal checksum

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes walk steps by a stochastic matrix. Unknown
midpoint visibility and the diagonal-ratio certificate are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointVisibilityDiagonalChecksum
open Finset

/-- **Middle-state histogram for a bridge ending at the reference terminal.**
On a finite state set use a row-stochastic kernel with every entry strictly positive and a
strictly positive visibility vector. A middle visit to $j$ is recorded with relative visibility
$v_j$. For each starting state $i$ the visible paths to terminal $o$ are normalized separately;
no frequency of recording or reaching the terminal is supplied.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan describes evolution by stochastic walk matrices. This
biased middle-state observation conditioned on one common destination is defined here. -/
noncomputable def middle {I : Type*} [Fintype I] (P : I → I → ℝ) (v : I → ℝ) (o i j : I) :=
  P i j*v j*P j o/(∑ k,P i k*v k*P k o)

/-- **Diagonal calibration removes even unknown state-dependent midpoint visibility.**
On a finite state set, match all midpoint histograms for one terminal. Both kernels are
row-stochastic with every entry strictly positive, and both visibility vectors are strictly
positive. The reference is reversible for a positive normalized law $m$; the rival need not be.
The weighted mean of the
reference-to-rival self-transition ratios is at least one. It equals one exactly when the
transition kernels agree and the visibilities differ by a common factor. Thus one scalar check
separates the row and column distortions that biased bridge histograms alone allow, without
absolute bridge frequencies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transitions, p. 36. Vadhan defines walk transitions. The reversible diagonal
inequality and equality statement under unknown midpoint visibility are derived here. -/
theorem checksum {I : Type*} [Fintype I] (o : I) (P Q : I → I → ℝ) (v V m : I → ℝ)
    (pos : ∀ i j, 0 < P i j ∧ 0 < Q i j) (live : ∀ j, 0 < v j ∧ 0 < V j ∧ 0 < m j)
    (row : ∀ i, (∑ j, P i j) = 1 ∧ (∑ j, Q i j) = 1) (unit : (∑ i, m i) = 1)
    (rev : ∀ i j, m i * P i j = m j * P j i)
    (obs : ∀ i j, middle P v o i j = middle Q V o i j) :
    let T := ∑ i,m i*(P i i/Q i i)
    1≤T ∧ (T=1 ↔ Q=P ∧ ∃ c>0,∀ i,V i=c*v i) := by
  classical
  intro T; let n := fun (F : I → I → ℝ) (h : I → ℝ) i ↦ ∑ k,F i k*h k*F k o
  have np i : 0<n P v i :=
    sum_pos (fun k _ ↦ mul_pos (mul_pos (pos i k).1 (live k).1) (pos k o).1)
      ⟨o,mem_univ _⟩
  have nq i : 0<n Q V i :=
    sum_pos (fun k _ ↦ mul_pos (mul_pos (pos i k).2 (live k).2.1) (pos k o).2)
      ⟨o,mem_univ _⟩
  let b := fun j ↦ v j*P j o/(V j*Q j o); let a := fun i ↦ n Q V i/n P v i
  have pb j : 0<b j := div_pos (mul_pos (live j).1 (pos j o).1) (mul_pos (live j).2.1 (pos j o).2)
  have pa i : 0<a i := div_pos (nq i) (np i)
  have scale i j : Q i j=a i*P i j*b j := by
    have e := obs i j; change _/n P v i=_/n Q V i at e; dsimp only [a,b]
    field_simp [(live j).2.1.ne',(pos j o).2.ne',(np i).ne',(nq i).ne'] at e ⊢
    linear_combination -e
  have norm i : a i*(∑ j,P i j*b j)=1 := by
    rw [mul_sum,←(row i).2]; apply sum_congr rfl; intro j _; rw [scale]; ring
  have diag i : P i i/Q i i=(∑ j,P i j*b j)/b i := by
    rw [scale]; field_simp [(pb i).ne',(pos i i).1.ne',(pa i).ne']; linear_combination -(norm i)
  let w := fun i j ↦ m i*P i j
  let E := fun i j ↦ w i j*((b i-b j)^2/(b i*b j))
  have non i j : 0≤E i j := mul_nonneg (mul_pos (live i).2.2 (pos i j).1).le
    (div_nonneg (sq_nonneg _) (mul_pos (pb i) (pb j)).le)
  have total : (∑ i,∑ j,w i j)=1 := by
    dsimp only [w]; simp only [←mul_sum,fun i ↦ (row i).1,mul_one,unit]
  have direct : T=∑ i,∑ j,w i j*(b j/b i) := by
    dsimp only [T]; apply sum_congr rfl; intro i _; rw [diag,sum_div,mul_sum]; apply sum_congr rfl
    intro j _; dsimp only [w]; ring
  have swap : (∑ i,∑ j,w j i*(b i/b j))=T := by rw [sum_comm]; exact direct.symm
  have each i j : E i j=w i j*(b j/b i)+w j i*(b i/b j)-2*w i j := by
    dsimp only [E,w]; rw [←rev]; field_simp [(pb i).ne',(pb j).ne']; ring
  have energy : (∑ i,∑ j,E i j)=2*T-2 := by
    simp_rw [each]; simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,←direct,swap,total]; ring
  have nn i := sum_nonneg (s:=(univ : Finset I)) (fun j _ ↦ non i j)
  have z := sum_nonneg (s:=(univ : Finset I)) (fun i _ ↦ nn i); rw [energy] at z
  refine ⟨by linarith only [z],?_⟩; constructor
  · intro h; rw [h] at energy; norm_num at energy
    have zeros i := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ nn i)).mp energy i (mem_univ _)
    have const i : b i=b o := by
      have q := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ non i j)).mp (zeros i) o (mem_univ _)
      dsimp only [E,w] at q; rcases mul_eq_zero.mp q with eq|eq
      · exact False.elim ((mul_pos (live i).2.2 (pos i o).1).ne' eq)
      · have e := (div_eq_zero_iff.mp eq).resolve_right (mul_pos (pb i) (pb o)).ne'
        nlinarith only [e]
    have ab i : a i*b o=1 := by
      have e := norm i; simpa only [const,←sum_mul,(row i).1,one_mul] using e
    have eq : Q=P := funext fun i ↦ funext fun j ↦ by
      rw [scale,const]; linear_combination P i j*(ab i)
    refine ⟨eq,1/b o,one_div_pos.mpr (pb o),?_⟩; intro j
    have e := const j; change v j*P j o/(V j*Q j o)=b o at e; rw [eq] at e
    have g := (div_eq_iff (mul_pos (live j).2.1 (pos j o).1).ne').mp e
    apply (mul_right_cancel₀ (pos j o).1.ne'); field_simp [(pb o).ne']; linear_combination -g
  · rintro ⟨rfl,_⟩; simpa only [T,fun i ↦ div_self (pos i i).1.ne',mul_one] using unit

end MathlibExt.Probability.MidpointVisibilityDiagonalChecksum
