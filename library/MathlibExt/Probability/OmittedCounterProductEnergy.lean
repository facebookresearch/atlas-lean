/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Quadratic product energies after omitting one counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments and sign counters, pp. 75–76. Vadhan studies frequency
moments using random sign counters. The weighted pair energies and their inversion by
single-counter omissions are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.OmittedCounterProductEnergy
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Ordered product energy on retained counters.** The symmetric nonnegative zero-diagonal
measurement weights specify which counter pairs contribute. The positive counter entries
may in particular be the squared frequencies of a sign sketch. Each pair occurs twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments and sign counters, pp. 75–76. Vadhan studies random sign
counters for the second frequency moment. The sparse product-energy observation is defined here.
-/
def energy (w : I → I → ℝ) (x : I → ℝ) (s : Finset I) := ∑ i ∈ s,∑ j ∈ s,w i j*(x i*x j)

/-- **Single omissions identify every measured product of positive counters.**
For a fixed symmetric nonnegative zero-diagonal weight matrix, read the full energy
and its value after each possible counter removal. Equal observations
are equivalent to equality of the individual products on all edges with positive weight.
In particular every counter belonging to a positive triangle is identifiable; a lone pair
instead permits arbitrary positive reciprocal rescaling. The deletion readouts do not
supply individual edge products as input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, frequency moments and sign counters, pp. 75–76. Vadhan considers finite
frequency moments. The inverse from aggregate deletion energies and its triangle identification
consequence are proved here. -/
theorem inverse (w : I → I → ℝ) (sym : ∀ i j, w i j = w j i) (zero : ∀ i, w i i = 0)
    (non : ∀ i j, 0 ≤ w i j) (x y : I → ℝ) (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    let obs := fun z ↦ (energy w z univ,fun i ↦ energy w z (univ.erase i))
    (obs x=obs y ↔ ∀ i j,0 < w i j → x i*x j=y i*y j) ∧
      (obs x=obs y → ∀ i j k,0 < w i j → 0 < w j k → 0 < w k i → x i=y i) ∧
      ∀ a b t : ℝ,0 < t → (a*t)*(b/t)=a*b := by
  classical
  intro obs
  let D := fun i j ↦ w i j*(x i*x j-y i*y j)
  let Z := fun i ↦ Real.log (x i)-Real.log (y i)
  have delta (z : I → ℝ) k : energy w z univ-energy w z (univ.erase k)=2*∑ j,w k j*(z k*z j) := by
    let A := fun i j ↦ w i j*(z i*z j)
    have symA i j : A i j=A j i := by dsimp [A]; rw [sym i j,mul_comm (z i)]
    have row i := sum_erase_add univ (A i) (mem_univ k)
    have cut := sum_erase_add univ (fun i ↦ ∑ j,A i j) (mem_univ k)
    have peel : (∑ i ∈ univ.erase k,∑ j,A i j)=
        (∑ i ∈ univ.erase k,∑ j ∈ univ.erase k,A i j)+∑ i ∈ univ.erase k,A k i := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; rw [symA k i]; exact (row i).symm
    have diag : A k k=0 := by simp [A,zero]
    change (∑ i,∑ j,A i j)-(∑ i ∈ univ.erase k,∑ j ∈ univ.erase k,A i j)=2*∑ j,A k j
    have r := row k; rw [diag,add_zero] at r; linarith only [r,peel,cut]
  have cert i j : 0 ≤ D i j*(Z i+Z j) ∧ (D i j*(Z i+Z j)=0 → 0 < w i j → x i*x j=y i*y j) := by
    have e : Z i+Z j=Real.log (x i*x j)-Real.log (y i*y j) := by
      dsimp [Z]; rw [Real.log_mul (px i).ne' (px j).ne',Real.log_mul (py i).ne' (py j).ne']; ring
    rw [e]; dsimp [D]; rcases lt_trichotomy (x i*x j) (y i*y j) with h|h|h
    · have l := Real.strictMonoOn_log (mul_pos (px i) (px j)) (mul_pos (py i) (py j)) h
      rw [mul_assoc]; have p := mul_pos_of_neg_of_neg (sub_neg.mpr h) (sub_neg.mpr l)
      exact ⟨mul_nonneg (non i j) p.le,fun z pw ↦ (ne_of_gt (mul_pos pw p) z).elim⟩
    · simp [h]
    · have l := Real.strictMonoOn_log (mul_pos (py i) (py j)) (mul_pos (px i) (px j)) h
      rw [mul_assoc]; have p := mul_pos (sub_pos.mpr h) (sub_pos.mpr l)
      exact ⟨mul_nonneg (non i j) p.le,fun z pw ↦ (ne_of_gt (mul_pos pw p) z).elim⟩
  have iff' : obs x=obs y ↔ ∀ i j,0 < w i j → x i*x j=y i*y j := by
    constructor
    · intro e; have rows i : (∑ j,D i j)=0 := by
        have full := congrArg Prod.fst e; have drop := congrFun (congrArg Prod.snd e) i
        change energy w x univ=energy w y univ at full
        dsimp [obs] at drop; have l := delta x i; rw [full,drop,delta] at l
        dsimp [D]; simp_rw [mul_sub,sum_sub_distrib]; linarith only [l]
      have DS i j : D i j=D j i := by dsimp [D]; rw [sym]; ring
      have term : (∑ i,∑ j,D i j*Z i)=0 := by simp_rw [← sum_mul,rows,zero_mul,sum_const_zero]
      have rev : (∑ i,∑ j,D i j*Z j)=0 := by
        rw [sum_comm]; simpa only [DS] using term
      have all : (∑ i,∑ j,D i j*(Z i+Z j))=0 := by simp_rw [mul_add,sum_add_distrib]; linarith
      have zs := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ (cert i j).1))).mp all
      intro i j wpos; apply (cert i j).2 _ wpos
      exact (sum_eq_zero_iff_of_nonneg (fun k _ ↦ (cert i k).1)).mp
        (zs i (mem_univ i)) j (mem_univ j)
    · intro eq; have same (S : Finset I) : energy w x S=energy w y S := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
        rcases (non i j).lt_or_eq with pos|z; · rw [eq i j pos]
        rw [← z,zero_mul,zero_mul]
      exact Prod.ext (same _) (funext (fun _ ↦ same _))
  refine ⟨iff',?_,fun a b t pos ↦ by field_simp⟩
  intro e i j k ij jk ki; have h := iff'.mp e
  have prod := congrArg₂ (· * · : ℝ → ℝ → ℝ) (h i j ij) (h k i ki)
  have sq : (x i)^2*(x j*x k)=(y i)^2*(y j*y k) := by linear_combination prod
  rw [h j k jk] at sq; have eq := mul_right_cancel₀ (mul_pos (py j) (py k)).ne' sq
  nlinarith only [eq,px i,py i,sq_nonneg (x i-y i)]

end MathlibExt.Probability.OmittedCounterProductEnergy
