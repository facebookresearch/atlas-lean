/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three-state reconstruction from unoriented walk observations

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan describes walk transitions and matrix
powers. The inverse from unoriented flows and a single return statistic is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ThreeStateUnorientedLagReadout
open Finset

/-- **Two-step return traffic at state zero.** Sum over the three possible middle
states, dividing by the stationary mass at that middle state. For stationary
time-homogeneous Markov traffic $F$ with positive stationary probabilities $p$, the result is
the joint mass of starting and ending at zero, not conditional return probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan describes powers of walk matrices. This
observation uses stationary transition traffic with the intermediate state hidden. -/
noncomputable def back (p : Fin 3 → ℝ) (F : Fin 3 → Fin 3 → ℝ) := ∑ k,F 0 k*F k 0/p k

/-- **Three-state direction is identifiable up to reversal.** Compare two traffic
tables with the same positive stationary margins on three labelled states. Their
one-step unoriented entries and a single two-step return traffic agree exactly when
the directed arrays coincide or transpose to one another. Diagonal entries, including
self-loops, are allowed. The algebra also holds for signed arrays with these margins.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite transition matrices, pp. 35–37. Vadhan defines finite walk transition matrices and
uses their powers. The inverse from unoriented observations and one return reading is proved
here. -/
theorem identify (p : Fin 3 → ℝ) (pos : ∀ i, 0 < p i) (F G : Fin 3 → Fin 3 → ℝ)
    (rf : ∀ i, (∑ j, F i j) = p i) (cf : ∀ i, (∑ j, F j i) = p i)
    (rg : ∀ i, (∑ j, G i j) = p i) (cg : ∀ i, (∑ j, G j i) = p i) :
    ((∀ i j,F i j+F j i=G i j+G j i) ∧ back p F=back p G) ↔
      F=G ∨ F=(fun i j ↦ G j i) := by
  constructor
  · rintro ⟨sym,ret⟩; let u := F 0 1-F 1 0; let v := G 0 1-G 1 0
    have flow (A : Fin 3 → Fin 3 → ℝ) (r : ∀ i,(∑ j,A i j)=p i) (c : ∀ i,(∑ j,A j i)=p i) i :
        A i 0+A i 1+A i 2=A 0 i+A 1 i+A 2 i := by
      simpa [Fin.sum_univ_three] using (r i).trans (c i).symm
    have f2 : F 0 2-F 2 0= -u := by dsimp [u]; linarith [flow F rf cf 0]
    have g2 : G 0 2-G 2 0= -v := by dsimp [v]; linarith [flow G rg cg 0]
    have diag i : F i i=G i i := by linarith [sym i i]
    have dif (x y a b : ℝ) (h : x+y=a+b) : 4*(x*y-a*b)=(a-b)^2-(x-y)^2 := by
      linear_combination (x+y+a+b)*h
    have d1 : 4*(F 0 1*F 1 0-G 0 1*G 1 0)=v^2-u^2 := dif _ _ _ _ (sym 0 1)
    have d2 := dif _ _ _ _ (sym 0 2); rw [f2,g2] at d2; simp only [even_two.neg_pow] at d2
    dsimp only [back] at ret; rw [Fin.sum_univ_three,Fin.sum_univ_three,diag 0] at ret
    have h : (v^2-u^2)*(p 1+p 2)=0 := by
      field_simp [(pos 0).ne',(pos 1).ne',(pos 2).ne'] at ret
      have t : (F 0 1*F 1 0-G 0 1*G 1 0)*p 2+(F 0 2*F 2 0-G 0 2*G 2 0)*p 1=0 := by
        apply (mul_right_inj' (pos 0).ne').mp; linear_combination ret
      linear_combination 4*t-p 2*d1-p 1*d2
    have sq := (mul_eq_zero.mp h).resolve_right (add_pos (pos 1) (pos 2)).ne'
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp sq) with eq|eq
    · left; funext i j; dsimp [u,v] at eq; fin_cases i <;> fin_cases j <;>
        norm_num [Fin.isValue] at * <;>
        linarith [diag 0,diag 1,diag 2,sym 0 1,sym 0 2,sym 1 2,
          flow F rf cf 0,flow F rf cf 1,flow G rg cg 0,flow G rg cg 1]
    · right; funext i j; dsimp [u,v] at eq; fin_cases i <;> fin_cases j <;>
        norm_num [Fin.isValue] at * <;>
        linarith [diag 0,diag 1,diag 2,sym 0 1,sym 0 2,sym 1 2,
          flow F rf cf 0,flow F rf cf 1,flow G rg cg 0,flow G rg cg 1]
  · rintro (rfl|rfl); · exact ⟨fun _ _ ↦ rfl,rfl⟩
    exact ⟨fun i j ↦ add_comm ..,sum_congr rfl fun i _ ↦ by dsimp; ring⟩

end MathlibExt.Probability.ThreeStateUnorientedLagReadout
