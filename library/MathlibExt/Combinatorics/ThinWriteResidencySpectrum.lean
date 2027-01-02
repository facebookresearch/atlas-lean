/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Tagged-key load calibration from thinned writes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan describes dictionary storage by hash
address. The retention curve assumes uniform relative write rank and independent thinning; the
inversion for its coefficients and the identification from residency observations are proved
here. -/

@[expose] public section
namespace MathlibExt.Combinatorics.ThinWriteResidencySpectrum
open Finset Polynomial

/-- **Tagged write residency conditional on load.** Of $j$ competing writes in a
uniform ordering, the number later than the tagged key is uniform from zero to $j$.
Given that number, every later competitor must independently miss the write gate. The
argument is the miss probability, so zero means that every competitor writes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan describes dictionary writes at hash
addresses and their collisions. This retention curve averages over order and independent thinning.
-/
noncomputable def live (j : ℕ) (x : ℝ) := (∑ k ∈ range (j+1),x^k)/(j+1:ℕ)

/-- **A finite residency curve identifies the competitor-count distribution.**
Allow any mixture on loads zero through $d$. The degree-$k$ coefficient of the mixed
curve sums each load mass divided by its number of possible write ranks over loads at
least $k$. Successive coefficient differences therefore recover the mass at each load.
Evaluations at more than $d$ distinct miss probabilities identify every load mass,
including the probability of no competitors. The algebra also holds for signed mixtures.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67. Vadhan models hash tables and their
collisions. The order-averaged thinning transform and coefficient inversion for a tagged write are
proved here. -/
theorem identify (d : ℕ) (p q : Fin (d + 1) → ℝ) (S : Finset ℝ) (more : d < S.card) :
    let curve := fun (m : Fin (d+1) → ℝ) x ↦ ∑ j,m j*live j.val x
    let coef := fun (m : Fin (d+1) → ℝ) k ↦ ∑ j,if k≤j.val then m j/(j.val+1:ℕ) else 0
    (∀ m x,curve m x=∑ k ∈ range (d+1),coef m k*x^k) ∧
      (∀ m (j : Fin (d+1)),m j=(j.val+1:ℕ)*(coef m j.val-coef m (j.val+1))) ∧
      ((∀ x ∈ S,curve p x=curve q x) ↔ p=q) := by
  classical
  intro curve coef
  have poly (m : Fin (d+1) → ℝ) x : curve m x=∑ k ∈ range (d+1),coef m k*x^k := by
    dsimp only [curve,live,coef]; simp_rw [sum_mul]; rw [sum_comm]; apply sum_congr rfl; intro j _
    simp_rw [ite_mul,zero_mul,← sum_filter]
    have eq : (range (d+1)).filter (fun k ↦ k≤j.val)=range (j.val+1) := by
      ext k; simp; omega
    rw [eq,← mul_sum]; ring
  have inv (m : Fin (d+1) → ℝ) (j : Fin (d+1)) :
      m j=(j.val+1:ℕ)*(coef m j.val-coef m (j.val+1)) := by
    dsimp only [coef]; rw [← sum_sub_distrib,sum_eq_single j]
    · simp; field_simp
    · intro k _ ne
      have h : j.val≤k.val ↔ j.val+1≤k.val := by have neq := Fin.val_ne_of_ne ne; omega
      simp [h]
    · simp
  let P := fun m : Fin (d+1) → ℝ ↦ ∑ k ∈ range (d+1),C (coef m k)*X^k
  have ev m x : (P m).eval x=curve m x := by simp [P,eval_finsetSum,poly]
  have coeff m (j : ℕ) (hj : j≤d) : (P m).coeff j=coef m j := by simp [P,hj]
  have degree m : (P m).natDegree≤d := by
    apply natDegree_le_iff_coeff_eq_zero.mpr; intro k hk; simp [P,show ¬k<d+1 by omega]
  refine ⟨poly,inv,?_⟩; constructor
  · intro h; have eq : P p=P q := by
      by_contra ne
      have roots : S.val ⊆ (P p-P q).roots := fun i hi ↦ (mem_roots (sub_ne_zero.mpr ne)).mpr
        (by change (P p-P q).eval i=0; rw [eval_sub,ev,ev,h i hi,sub_self])
      have le := (card_le_degree_of_subset_roots roots).trans (natDegree_sub_le ..)
      have dp := degree p; have dq := degree q; omega
    have outside (m : Fin (d+1) → ℝ) : coef m (d+1)=0 := by
      dsimp [coef]; apply sum_eq_zero; intro j _; exact ite_eq_right (by omega)
    have agree k (hk : k≤d+1) : coef p k=coef q k := by
      by_cases small : k≤d; · rw [← coeff p k small,← coeff q k small,eq]
      have same : k=d+1 := by omega
      rw [same,outside,outside]
    funext j; rw [inv p j,inv q j,agree j.val (by omega),agree (j.val+1) (by omega)]
  · rintro rfl _ _; rfl

end MathlibExt.Combinatorics.ThinWriteResidencySpectrum
