/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Marked-class recovery from exits after erasing repeats

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Found. Trends Theor. Comput. Sci.* 7(1–3) (2011), 1–336 (December 2012 version),
§4.2, Theorem 4.17, p. 93. Vadhan studies avoidance of a marked set along walks. The inverse
problem for the repeat-erased walk and its unknown gain is defined here.
-/

@[expose] public section

namespace MathlibExt.Probability.RepeatErasedExitSpectrum
open Polynomial Finset

/-- **A linear readout system for a finite set of poles.** For a finite set $S$ of reals and
reals $b,z,y$, `readout S b z y` says that there are numbers $h_i$ ($i\in S$) with
$\sum_{i\in S}h_i=y$ and $(z-i)h_i=b+zy$ for every $i\in S$. Read probabilistically, it is
meant as the discounted first-exit reading $y$ at discount $z$ of a walk that skips repeated
copies of the current label until it leaves a marked class, with the marked labels of mass
$p_i$ encoded by the poles $a_i=1-1/p_i$, $b$ the outside mass divided by the marked mass, and
$h_i$ the entrance probability of label $i$ times its exit reading; this reading is not
formalized here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Found. Trends Theor. Comput. Sci.* 7(1–3) (2011), 1–336 (December 2012 version),
§4.2, Theorem 4.17, p. 93. Vadhan studies visits to marked vertex sets. These exit equations for
a sampler that skips repeats are defined here. -/
def readout (S : Finset ℝ) (b z y : ℝ) := ∃ h : ℝ → ℝ, (∑ i∈S,h i)=y ∧
  ∀ i∈S,(z-i)*h i=b+z*y

private noncomputable def profile (S : Finset ℝ) := ∏ i∈S,(X-C i : ℝ[X])
private theorem degree (S : Finset ℝ) : (profile S).natDegree=S.card := by
  dsimp [profile]; rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C i)]; simp
private theorem transfer {S : Finset ℝ} {z y b : ℝ} (h : readout S b z y) :
    y*((profile S).eval z-z*(profile S).derivative.eval z)=b*(profile S).derivative.eval z := by
  classical
  obtain ⟨f,tot,eq⟩ := h
  let Q := fun i ↦ ∏ j∈S.erase i,(z-j)
  have der : (profile S).derivative.eval z=∑ i∈S,Q i := by
    dsimp [profile,Q]; rw [derivative_prod_finset,eval_finsetSum]; simp [eval_prod]
  have mass (i) (hi : i∈S) : (profile S).eval z=Q i*(z-i) := by
    dsimp [profile,Q]; simpa [eval_prod] using (prod_erase_mul S (fun j ↦ z-j) hi).symm
  have all : y*(profile S).eval z=(b+z*y)*(profile S).derivative.eval z := by
    rw [←tot,der,sum_mul,mul_sum]; apply sum_congr rfl; intro i hi; rw [mass i hi,tot]
    linear_combination Q i*(eq i hi)
  linarith only [all]

/-- **The readout system identifies its poles and gain.** Let $S,T$ be finite sets of reals of
the same size $m\ge2$, let $a>0$ and $b$ be reals, and let $Z$ be a set of at least $2m$
distinct reals. If for every $z\in Z$ some $y$ satisfies both `readout S a z y` and
`readout T b z y`, then $a=b$ and $S=T$. The hypotheses that the poles are negative and the
discounts lie strictly between zero and one are not used in the proof. Under the reading
described at `readout`, readings at $2m$ discounts determine the gain and the poles of the
marked class, hence its unordered marked masses; that reading is not formalized here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
*Found. Trends Theor. Comput. Sci.* 7(1–3) (2011), 1–336 (December 2012 version),
§4.2, Theorem 4.17, p. 93. Vadhan considers avoidance probabilities for walks. The inverse
problem for repeat-erased first-exit data is proved here. -/
theorem identify (S T Z : Finset ℝ) (m : ℕ) (hm : 2 ≤ m) (s : S.card = m) (t : T.card = m)
    (_neg : ∀ x ∈ S ∪ T, x < 0) (_settings : ∀ z ∈ Z, z ∈ Set.Ioo (0 : ℝ) 1)
    (many : 2 * m ≤ Z.card)
    (a b : ℝ) (pa : 0 < a) (data : ∀ z ∈ Z, ∃ y, readout S a z y ∧ readout T b z y) :
    a=b ∧ S=T := by
  classical
  let P := profile S; let Q := profile T
  have dp : P.natDegree=m := (degree S).trans s
  have dq : Q.natDegree=m := (degree T).trans t
  have monP : P.Monic := monic_prod_X_sub_C _ _; have monQ : Q.Monic := monic_prod_X_sub_C _ _
  have dP : P.derivative.natDegree=m-1 := by rw [natDegree_derivative,dp]
  have dQ : Q.derivative.natDegree=m-1 := by rw [natDegree_derivative,dq]
  let A := P.derivative*Q; let B := Q.derivative*P; let E := X*(P.derivative*Q.derivative)
  have pN : P.derivative≠0 := fun h ↦ by rw [derivative_eq_zero] at h; omega
  have qN : Q.derivative≠0 := fun h ↦ by rw [derivative_eq_zero] at h; omega
  have da : A.natDegree=m-1+m := by
    rw [show A=P.derivative*Q from rfl,natDegree_mul pN monQ.ne_zero,dP,dq]
  have db : B.natDegree=m-1+m := by
    rw [show B=Q.derivative*P from rfl,natDegree_mul qN monP.ne_zero,dQ,dp]
  have de : E.natDegree=m-1+m := by
    dsimp [E]
    rw [natDegree_mul X_ne_zero (mul_ne_zero pN qN),natDegree_X,natDegree_mul pN qN,dP,dQ]
    omega
  let L := C a*A+C b*E; let R := C b*B+C a*E
  have degL : L.natDegree<Z.card := by
    apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt _ _ <;> apply lt_of_le_of_lt (natDegree_C_mul_le ..) <;> omega
  have degR : R.natDegree<Z.card := by
    apply lt_of_le_of_lt (natDegree_add_le ..)
    apply max_lt _ _ <;> apply lt_of_le_of_lt (natDegree_C_mul_le ..) <;> omega
  have id : L=R := by
    apply eq_of_degrees_lt_of_eval_finset_eq Z (degree_le_natDegree.trans_lt (by exact_mod_cast
        degL))
      (degree_le_natDegree.trans_lt (by exact_mod_cast degR)); intro z hz
    obtain ⟨y,h,k⟩ := data z hz; have x := transfer h; have v := transfer k
    change y*(P.eval z-z*P.derivative.eval z)=a*P.derivative.eval z at x
    change y*(Q.eval z-z*Q.derivative.eval z)=b*Q.derivative.eval z at v
    dsimp [L,R,A,B,E]; simp only [eval_add,eval_mul,eval_C,eval_X]
    linear_combination (P.eval z-z*P.derivative.eval z)*v-(Q.eval z-z*Q.derivative.eval z)*x
  let k := m-1+m
  have ga : A.coeff k=(m:ℝ) := by
    rw [← show A.natDegree=k from da,coeff_natDegree]
    simp [A,leadingCoeff_derivative,dp,monP.leadingCoeff,monQ.leadingCoeff]
  have gb : B.coeff k=(m:ℝ) := by
    rw [← show B.natDegree=k from db,coeff_natDegree]
    simp [B,leadingCoeff_derivative,dq,monP.leadingCoeff,monQ.leadingCoeff]
  have ge : E.coeff k=(m:ℝ)*(m:ℝ) := by
    rw [← show E.natDegree=k from de,coeff_natDegree]
    simp [E,leadingCoeff_derivative,dp,dq,monP.leadingCoeff,monQ.leadingCoeff]
  have high := congrArg (fun f : ℝ[X] ↦ f.coeff k) id
  simp only [L,R,coeff_add,coeff_C_mul,ga,gb,ge] at high
  have f : (a-b)*((m:ℝ)*((m:ℝ)-1))=0 := by linarith only [high]
  have mm : 1<(m:ℝ) := by exact_mod_cast (show 1<m by omega)
  have g := sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (mul_ne_zero (by linarith) (by
      linarith)))
  subst b; refine ⟨rfl,?_⟩; dsimp only [L,R] at id
  have wr := mul_left_cancel₀ (show (C a : ℝ[X])≠0 by simp [pa.ne']) (add_right_cancel id)
  suffices pq : P=Q by
    have roots := congrArg Polynomial.roots pq
    change (∏ x∈S,(X-C x)).roots=(∏ x∈T,(X-C x)).roots at roots
    simpa only [roots_prod_X_sub_C,Finset.val_inj] using roots
  by_contra neq; let D := P-Q; have dn : D≠0 := sub_ne_zero.mpr neq
  have deq : P.degree=Q.degree := by
    rw [degree_eq_natDegree monP.ne_zero,degree_eq_natDegree monQ.ne_zero,dp,dq]
  have dr := degree_sub_lt_left deq monP.ne_zero (monP.leadingCoeff.trans monQ.leadingCoeff.symm)
  rw [← show D=P-Q from rfl,degree_eq_natDegree dn,degree_eq_natDegree monP.ne_zero,dp] at dr
  have w : derivative D*Q = D*Q.derivative := by
    dsimp [D]
    rw [derivative_sub]
    dsimp only [A,B] at wr
    linear_combination wr
  have eq := congrArg leadingCoeff w
  simp only [leadingCoeff_mul,leadingCoeff_derivative,monQ.leadingCoeff,mul_one,one_mul,dq] at eq
  have index := mul_left_cancel₀ (leadingCoeff_ne_zero.mpr dn) eq
  exact (show D.natDegree<m by exact_mod_cast dr).ne (by exact_mod_cast index)

end MathlibExt.Probability.RepeatErasedExitSpectrum
