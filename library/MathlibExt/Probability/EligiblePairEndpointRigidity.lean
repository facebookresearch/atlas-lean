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
# Censored independent pairs observed at one endpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite source laws, pp. 169, 172–173; §6.2.1, independent source copies, p. 180.
Vadhan compares independent copies of finite sources. The symmetric eligibility filter,
one-endpoint observation and rigidity are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.EligiblePairEndpointRigidity
open Finset
variable {I : Type*} [Fintype I]

/-- **Eligible ordered-pair mass before conditioning.** Draw two labels independently
from one law and retain a pair according to a symmetric nonnegative weight. If total accepted
weight is positive, divide each row sum by that total to get the marginal of the first kept
label.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite source laws, pp. 169, 172–173; §6.2.1, independent source copies, p. 180.
Vadhan compares independent copies of a source. This pair-dependent observation scheme is defined
here. -/
noncomputable def mass (K : I → I → ℝ) (p : I → ℝ) (i j : I) := K i j*p i*p j

/-- **Endpoint marginals identify the eligible pair law.** Use one known symmetric
nonnegative eligibility table and two strictly positive source laws, each with positive
accepted mass. Equality of the observed endpoint marginal forces the normalized pair tables
to agree on every edge. Equivalently the products of the pointwise source ratios are constant
on eligible edges, with that constant the ratio of the total accepted masses. On a connected
eligibility graph with a loop, normalized source laws giving the same readout coincide.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1–6.1.2, finite source laws, pp. 169, 172–173; §6.2.1, independent source copies, p. 180.
Vadhan uses independent source copies in a collision calculation. The eligibility filter,
endpoint-only inverse and loop criterion are proved here. -/
theorem rigidity (K : I → I → ℝ) (sym : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) :
    let Z := fun f ↦ ∑ i,∑ j,mass K f i j; let J := fun f i j ↦ mass K f i j/Z f
    let obs := fun f i ↦ ∑ j,J f i j; let a := fun i ↦ p i/q i
    0 < Z p → 0 < Z q → (obs p=obs q ↔ J p=J q) ∧
      (obs p=obs q ↔ ∀ i j,0 < K i j → a i*a j=Z p/Z q) ∧
      (∀ r,0 < K r r → (∀ i,Relation.ReflTransGen (fun i j ↦ 0 < K i j) r i) →
        (∑ i,p i)=1 → (∑ i,q i)=1 → obs p=obs q → p=q) := by
  classical
  intro Z J obs a zp zq; let D := fun i j ↦ J p i j-J q i j
  have sy i j : D i j=D j i := by dsimp [D,J,mass]; rw [sym i j]; ring
  let logR := fun i ↦ Real.log (p i)-Real.log (q i)
  let c := Real.log (Z p)-Real.log (Z q)
  let term := fun i j ↦ D i j*(logR i+logR j-c)
  have cell i j : 0 ≤ term i j ∧ (term i j=0 → D i j=0) := by
    by_cases k : K i j=0
    · have zero : D i j=0 := by dsimp [D,J,mass]; rw [k]; ring
      simp [term,zero]
    have kp := lt_of_le_of_ne (nn i j) (Ne.symm k)
    have posP : 0 < J p i j := div_pos (mul_pos (mul_pos kp (pp i)) (pp j)) zp
    have posQ : 0 < J q i j := div_pos (mul_pos (mul_pos kp (pq i)) (pq j)) zq
    have eq : logR i+logR j-c=Real.log (J p i j)-Real.log (J q i j) := by
      dsimp only [J,mass,logR,c]
      simp only [Real.log_div (mul_ne_zero (mul_ne_zero k (pp i).ne') (pp j).ne') zp.ne',
        Real.log_div (mul_ne_zero (mul_ne_zero k (pq i).ne') (pq j).ne') zq.ne',
        Real.log_mul (mul_ne_zero k (pp i).ne') (pp j).ne',Real.log_mul k (pp i).ne',
        Real.log_mul (mul_ne_zero k (pq i).ne') (pq j).ne',Real.log_mul k (pq i).ne']; ring
    dsimp only [term,D]; rw [eq]
    rcases lt_trichotomy (J p i j) (J q i j) with lt|same|gt
    · have l := Real.strictMonoOn_log posP posQ lt
      have pos := mul_pos_of_neg_of_neg (sub_neg.mpr lt) (sub_neg.mpr l)
      exact ⟨pos.le,fun z ↦ (pos.ne' z).elim⟩
    · simp [same]
    · have l := Real.strictMonoOn_log posQ posP gt
      have pos := mul_pos (sub_pos.mpr gt) (sub_pos.mpr l)
      exact ⟨pos.le,fun z ↦ (pos.ne' z).elim⟩
  have id : obs p=obs q ↔ J p=J q := by
    constructor
    · intro same
      have row i : (∑ j,D i j)=0 := by
        dsimp [D]; rw [sum_sub_distrib]; exact sub_eq_zero.mpr (congrFun same i)
      have col j : (∑ i,D i j)=0 := by simpa only [fun i ↦ sy i j] using row j
      have zero : (∑ i,∑ j,term i j)=0 := by
        have r := fun i ↦ calc (∑ j,D i j*logR i)=(∑ j,D i j)*logR i := (sum_mul ..).symm
                               _ = 0 := by rw [row,zero_mul]
        have k := fun j ↦ calc (∑ i,D i j*logR j)=(∑ i,D i j)*logR j := (sum_mul ..).symm
                               _ = 0 := by rw [col,zero_mul]
        have fix i : (∑ j,D i j*c)=0 := by rw [← sum_mul,row,zero_mul]
        dsimp [term]; simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,r,fix,
          sub_zero,zero_add]; rw [sum_comm]; simp only [k,sum_const_zero]
      funext i j; apply sub_eq_zero.mp; apply (cell i j).2
      have l := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ (cell i j).1))).mp
        zero i (mem_univ _)
      exact (sum_eq_zero_iff_of_nonneg (fun j _ ↦ (cell i j).1)).mp l j (mem_univ _)
    · intro same; funext i; dsimp only [obs]; rw [same]
  have products : J p=J q ↔ ∀ i j,0 < K i j → a i*a j=Z p/Z q := by
    constructor
    · intro h i j k; have e := congrFun (congrFun h i) j
      have v := (div_eq_div_iff zp.ne' zq.ne').mp e
      dsimp [a]; field_simp [(pq i).ne',(pq j).ne',zq.ne']; apply mul_left_cancel₀ k.ne'
      dsimp [mass] at v; linear_combination v
    · intro good; funext i j; by_cases k : K i j=0; · simp [J,mass,k]
      have eq := good i j (lt_of_le_of_ne (nn i j) (Ne.symm k)); dsimp [a] at eq
      field_simp [(pq i).ne',(pq j).ne',zq.ne'] at eq; apply (div_eq_div_iff zp.ne' zq.ne').mpr
      dsimp [mass]; linear_combination K i j*eq
  refine ⟨id,id.trans products,?_⟩; intro r loop path unit one same
  have prod := products.mp (id.mp same); have base := prod r r loop
  have pole : 0 < a r := div_pos (pp _) (pq _)
  have constant i : a i=a r := by
    induction path i with
    | refl => rfl
    | tail walked edge ih =>
      apply mul_left_cancel₀ pole.ne'; have e := prod _ _ edge; rwa [ih,← base] at e
  have eq i : p i=a r*q i := (div_eq_iff (pq i).ne').mp (constant i)
  have total : a r=1 := by
    have h := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ ↦ eq i)
    rw [← mul_sum,unit,one,mul_one] at h; exact h.symm
  funext i; rw [eq,total,one_mul]

end MathlibExt.Probability.EligiblePairEndpointRigidity
