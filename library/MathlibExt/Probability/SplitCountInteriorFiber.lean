/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Count ambiguity after unanimous panels are dropped

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan describes independent repetitions for error reduction. The
indistinguishable count laws under censoring are local.
-/

@[expose] public section

namespace MathlibExt.Probability.SplitCountInteriorFiber

open Polynomial Finset Filter
open scoped Topology

/-- **Count polynomial of a panel of independent bits.**
For a finite ordered list of $n$ success probabilities, multiply their linear count
polynomials. Coefficient $j$ is the probability of exactly $j$ successes when the
individual probabilities belong to the unit interval.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan uses independent repetitions. Recording their number of
successes by this polynomial is local notation. -/
noncomputable def count {n : ℕ} (q : Fin n → ℝ) : ℝ[X] :=
  ∏ i, (C (q i)*X + C (1-q i))

private theorem realize {n : ℕ} (P : ℝ[X]) (deg : P.natDegree ≤ n) (one : P.eval 1 = 1)
    (v : Fin n → ℝ) (inj : Function.Injective v) (negative : ∀ i, v i < 0)
    (roots : ∀ i, P.eval (v i) = 0) : P = count (fun i ↦ (1-v i)⁻¹) := by
  classical
  let q := fun i ↦ (1-v i)⁻¹
  let T := univ.image v
  have absent : (1:ℝ) ∉ T := by
    intro e; obtain ⟨i,_,eq⟩ := mem_image.mp e; linarith only [negative i,eq]
  have card : (insert 1 T).card=n+1 := by
    rw [card_insert_of_notMem absent,card_image_of_injective _ inj]; simp
  have deg' : (count q).natDegree ≤ n := by
    apply (natDegree_prod_le ..).trans
    calc
      _ ≤ ∑ _i : Fin n, 1 := by
        apply sum_le_sum; intro i _; apply (natDegree_add_le ..).trans; apply max_le
        · simpa only [pow_one] using natDegree_C_mul_X_pow_le (q i) 1
        · simp
      _ = _ := by simp
  apply eq_of_degrees_lt_of_eval_finset_eq (insert 1 T)
  · apply degree_le_natDegree.trans_lt; rw [card]; exact_mod_cast Nat.lt_succ_of_le deg
  · apply degree_le_natDegree.trans_lt; rw [card]; exact_mod_cast Nat.lt_succ_of_le deg'
  · intro t ht; rcases mem_insert.mp ht with e | e
    · subst t; simp [count,one,eval_prod]
    · obtain ⟨i,_,rfl⟩ := mem_image.mp e; rw [roots,count,eval_prod]
      symm; apply prod_eq_zero (mem_univ i); simp only [eval_add,eval_mul,eval_C,eval_X]
      have nz : 1-v i ≠ 0 := by linarith only [negative i]
      field_simp [nz]; ring

/-- **Censoring unanimous counts leaves a continuum even when the mean is known.**
For at least three trials, take a normalized real count polynomial of degree at most
$n$ with positive single-success mass. Supply $n$ disjoint negative intervals in
increasing order, on each of which its endpoint values have opposite signs. For every
positive multiplier sufficiently close to one there is a panel of independent bits,
one negative count-polynomial root in each original interval, with precisely the same
mean and all intermediate count masses multiplied by that factor. Thus a mean and a
histogram conditioned on nonunanimity cannot determine the unconditional law: different
multipliers give different single-success masses. No perturbation of the given boxes is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011), pp. 1–336,
§2.2.3, Theorem 2.21, p. 22. Vadhan discusses counts of independent successes. The family
invisible to censoring while preserving a known mean is proved here. -/
theorem invisible (n : ℕ) (hn : 3 ≤ n) (P : ℝ[X]) (deg : P.natDegree ≤ n)
    (unit : P.eval 1 = 1) (single : 0 < P.coeff 1) (a b : Fin n → ℝ)
    (boxes : ∀ i, a i < b i ∧ b i < 0) (order : ∀ i j, i < j → b i < a j)
    (changeSign : ∀ i, P.eval (a i) * P.eval (b i) < 0) :
    ∃ ε>0, ∀ t : ℝ, |t-1| < ε → ∃ q : Fin n → ℝ,
      (∀ i, q i ∈ Set.Ioo 0 1 ∧ 1-(q i)⁻¹ ∈ Set.Ioo (a i) (b i)) ∧
      (count q).derivative.eval 1=P.derivative.eval 1 ∧
      (∀ k, 0<k → k<n → (count q).coeff k=t*P.coeff k) ∧
      ((count q).coeff 1=P.coeff 1 ↔ t=1) := by
  classical
  let m := P.derivative.eval 1/(n:ℝ)
  let E : ℝ[X] := C (1-m) + C m*X^n
  let Q := fun t : ℝ ↦ C t*P + C (1-t)*E
  have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  have normE : E.eval 1=1 := by simp [E]
  have meanE : E.derivative.eval 1=P.derivative.eval 1 := by simp [E,derivative_X_pow,m]; field_simp
  have eqv (t s) : (Q t).eval s=t*P.eval s+(1-t)*E.eval s := by simp [Q]
  have event : ∀ᶠ t : ℝ in 𝓝 1, ∀ i, (Q t).eval (a i)*(Q t).eval (b i)<0 := by
    apply eventually_all.mpr; intro i; simp only [eqv]
    apply ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    simpa using changeSign i
  obtain ⟨eps,ep,good⟩ := Metric.eventually_nhds_iff.mp event
  refine ⟨eps,ep,fun t ht ↦ ?_⟩; have signs := good (by simpa [Real.dist_eq] using ht)
  have one : (Q t).eval 1=1 := by rw [eqv,unit,normE]; ring
  have dm : (Q t).derivative.eval 1=P.derivative.eval 1 := by simp [Q,meanE]; ring
  have qi (k : ℕ) (lo : 0<k) (hi : k<n) : (Q t).coeff k=t*P.coeff k := by
    simp only [Q,E,coeff_add,coeff_C_mul,coeff_C,coeff_X_pow]
    simp [lo.ne',hi.ne]
  have root (i) : ∃ z∈Set.Ioo (a i) (b i), (Q t).eval z=0 := by
    rcases mul_neg_iff.mp (signs i) with ⟨pa,pb⟩|⟨pa,pb⟩
    · exact intermediate_value_Ioo' (boxes i).1.le (Q t).continuousOn ⟨pb,pa⟩
    · exact intermediate_value_Ioo (boxes i).1.le (Q t).continuousOn ⟨pa,pb⟩
  choose v hv vr using root
  have neg (i) := (hv i).2.trans (boxes i).2
  have inc : StrictMono v := fun i j h ↦ (hv i).2.trans ((order i j h).trans (hv j).1)
  have dg : (Q t).natDegree≤n := by
    apply (natDegree_add_le ..).trans; apply max_le ((natDegree_C_mul_le ..).trans deg)
    apply (natDegree_C_mul_le ..).trans; apply (natDegree_add_le ..).trans; apply max_le
    · simp
    · exact natDegree_C_mul_X_pow_le _ _
  let q := fun i ↦ (1-v i)⁻¹; have factor := realize (Q t) dg one v inc.injective neg vr
  refine ⟨q,fun i ↦ ?_,?_,?_,?_⟩
  · have plus : 1 < 1-v i := by linarith only [neg i]
    refine ⟨⟨inv_pos.mpr (by linarith), (inv_lt_one₀ (by linarith)).2 plus⟩,?_⟩
    simpa [q] using hv i
  · exact factor ▸ dm
  · exact factor ▸ qi
  · change (count (fun i ↦ (1-v i)⁻¹)).coeff 1=_ ↔ _; rw [← factor,qi 1 (by decide) (by omega)]
    constructor
    · intro e
      have h : (t-1)*P.coeff 1=0 := by linarith only [e]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right single.ne')
    · rintro rfl; ring

end MathlibExt.Probability.SplitCountInteriorFiber
