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
# Marginals conditioned on avoiding a collision

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.2, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, entropy measures, pp. 171–173. Vadhan defines
collision probability using two independent samples. The order and partial-mass identities for a
surviving sample are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NoncollisionMarginalFlattening
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **First label after rejecting a repeated pair.** For every real-valued function $p$ on a
finite set of labels, `kept p i` is $p_i(1-p_i)/(1-\sum_j p_j^2)$; it is $0$ when $1-\sum_j
p_j^2 = 0$ (by `div_zero`). If $p_i \ge 0$ for every $i$, $\sum_i p_i = 1$ and $1-\sum_j p_j^2 >
0$, then `kept p i` equals $\bigl(\sum_{j \ne i} p_i p_j\bigr)/(1-\sum_j p_j^2)$ and these
values sum to $1$ over $i$ (by `flatten`).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.2, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, entropy measures, pp. 171–173. Vadhan
defines the collision probability of independent copies. This conditional one-label law is
considered here. -/
noncomputable def kept (p : I → ℝ) (i : I) := p i*(1-p i)/(1-∑ j,(p j)^2)

/-- **The surviving marginal has smaller upper partial masses.** For a finite law
with positive chance of noncollision, conditioning on distinct iid draws preserves weak
probability order. For every set containing only labels at least as likely as each label
outside it, the decrease in its mass equals a nonnegative sum of weighted cross-boundary
differences divided by the noncollision probability. The whole law is unchanged exactly
when all positive probabilities are equal; labels of probability zero cause no exception.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.2, Definition 4.7 and Lemma 4.8, p. 85; §6.1.2, entropy measures, pp. 171–173. Vadhan
defines collision probability and discusses uniformity on the support. The conditional-order,
partial-mass and fixed-law results here are proved here. -/
theorem flatten (p : I → ℝ) (nn : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (pos : 0 < 1 - ∑ i, (p i) ^ 2) :
    let Z := 1-∑ i,(p i)^2; let q := kept p
    (∀ i,(∑ j,if j ≠ i then p i*p j else 0)/Z=q i) ∧ (∑ i,q i)=1 ∧
      (∀ i j,p i ≤ p j → q i ≤ q j) ∧
      (∀ S : Finset I,(∑ i ∈ S,p i)-(∑ i ∈ S,q i)=
        (∑ i ∈ S,∑ j ∈ Sᶜ,p i*p j*(p i-p j))/Z ∧
        ((∀ i ∈ S,∀ j ∉ S,p j ≤ p i) → (∑ i ∈ S,q i) ≤ ∑ i ∈ S,p i)) ∧
      (q=p ↔ ∀ i j,0<p i → 0<p j → p i=p j) := by
  classical
  intro Z q
  have row i : q i=p i*(1-p i)/Z := rfl
  have part (S : Finset I) : (∑ i ∈ S,p i)+(∑ i ∈ Sᶜ,p i)=1 := by rw [sum_add_sum_compl,norm]
  have sqpart (S : Finset I) : (∑ i ∈ S,(p i)^2)+(∑ i ∈ Sᶜ,(p i)^2)=1-Z := by
    rw [sum_add_sum_compl]; dsimp [Z]; ring
  have total : (∑ i,q i)=1 := by
    simp_rw [row,← sum_div,show ∀ i,p i*(1-p i)=p i-(p i)^2 by intro i; ring,sum_sub_distrib,norm]
    exact div_self pos.ne'
  refine ⟨?_,total,?_,?_,?_⟩
  · intro i; rw [row]; congr 1
    have h := sum_erase_add univ p (mem_univ i); rw [norm] at h
    simp_rw [← sum_filter]; have eq : univ.filter (fun j ↦ j ≠ i)=univ.erase i := by ext; simp
    rw [eq,← mul_sum]; congr 1; linarith
  · intro i j le; by_cases eq : i=j; · simp [eq]
    have bound : p i+p j ≤ 1 := by
      have h := single_le_sum (f := p) (s := univ.erase i) (fun a _ ↦ nn a)
        (mem_erase.mpr ⟨Ne.symm eq,mem_univ _⟩)
      linarith [sum_erase_add univ p (mem_univ i)]
    simp_rw [row]; apply div_le_div_of_nonneg_right _ pos.le
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr bound)]
  · intro S; let C := Sᶜ; let P := ∑ i ∈ S,p i; let Q := ∑ i ∈ C,p i
    let A := ∑ i ∈ S,(p i)^2; let B := ∑ i ∈ C,(p i)^2
    have pq : P+Q=1 := part S; have ab : A+B=1-Z := sqpart S
    have cross : (∑ i ∈ S,∑ j ∈ C,p i*p j*(p i-p j))=A*Q-P*B := by
      have term i j : p i*p j*(p i-p j)=(p i)^2*p j-p i*(p j)^2 := by ring
      simp_rw [term,sum_sub_distrib,← mul_sum,← sum_mul]; rfl
    have loss : (∑ i ∈ S,p i)-(∑ i ∈ S,q i)=(∑ i ∈ S,∑ j ∈ C,p i*p j*(p i-p j))/Z := by
      rw [cross]
      simp_rw [row,← sum_div,show ∀ i,p i*(1-p i)=p i-(p i)^2 by intro i; ring,sum_sub_distrib]
      change P-(P-A)/Z=_; field_simp [show Z ≠ 0 from pos.ne']
      nlinarith [congrArg (P*·) ab,congrArg (A*·) pq]
    refine ⟨loss,?_⟩; intro high; have ge : 0 ≤ ∑ i ∈ S,∑ j ∈ C,p i*p j*(p i-p j) :=
      sum_nonneg (fun i hi ↦ sum_nonneg (fun j hj ↦ mul_nonneg (mul_nonneg (nn i) (nn j))
        (sub_nonneg.mpr (high i hi j (mem_compl.mp hj)))))
    linarith [div_nonneg ge pos.le]
  · constructor
    · intro eq i j pi pj; have atom a (pa : 0<p a) : 1-p a=Z := by
        have h := congrFun eq a; rw [row] at h; have e := (div_eq_iff pos.ne').mp h
        exact mul_left_cancel₀ pa.ne' e
      linarith [atom i pi,atom j pj]
    · intro flat; funext i; by_cases z : p i=0; · simp [row,z]
      have each j : (p j)^2=p i*p j := by
        by_cases eq : p j=0; · simp [eq]
        rw [flat i j (lt_of_le_of_ne (nn i) (Ne.symm z)) (lt_of_le_of_ne (nn j) (Ne.symm eq))]; ring
      have same : (∑ j,(p j)^2)=p i := by simp_rw [each,← mul_sum,norm,mul_one]
      rw [row]; apply (div_eq_iff pos.ne').mpr; rw [same]

end MathlibExt.Probability.NoncollisionMarginalFlattening
