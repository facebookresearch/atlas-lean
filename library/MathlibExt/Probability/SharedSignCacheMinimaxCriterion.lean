/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# Worst-stream covariance from reusing sketch signs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan estimates frequency energy with signed counters. For two squared counters
on the same fixed stream, sample the cache independently of the signs. Use independent fair
signs by key and trial except for reuse on cached keys. This reuse induces the off-diagonal
covariance bill studied here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedSignCacheMinimaxCriterion
open Finset

/-- **Bilinear exposure bill of two sign sketches sharing cached keys.**
For two squared counters on the same fixed stream, sample the cache independently of the signs.
Use independent fair signs by key and trial except for reuse on cached keys. For distinct keys
$i,j$, let $W_{ij}$ be their probability of joint cache inclusion, with zero diagonal.
In the common-sign contribution to covariance
the energy shares enter as products against these exposures. The bill uses
ordered pairs and omits a common multiplier. For a cache of fixed size $k$,
its total exposure is $k(k-1)$, regardless of its design. The algebraic form
also accepts signed weights and two different real input profiles.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan estimates a stream's second frequency moment using signed counters. Reuse of
a selected set of signs between trials is the survey modification here. -/
noncomputable abbrev bill {I : Type*} [Fintype I] (W : I → I → ℝ) (x y : I → ℝ) :=
  dotProduct x (Matrix.mulVec (Matrix.of W) y)

private theorem bill_apply {I : Type*} [Fintype I] (W : I → I → ℝ) (x y : I → ℝ) :
    bill W x y = ∑ i, x i * (∑ j, W i j * y j) := rfl

private theorem move {I : Type*} [Fintype I] (W : I → I → ℝ) (z : I → ℝ) (t : ℝ)
    (sym : ∀ i j, W i j = W j i) :
    bill W (fun i ↦ 1+t*z i) (fun i ↦ 1+t*z i)=bill W 1 1+2*t*bill W z 1+t^2*bill W z z := by
  let r := fun i ↦ ∑ j,W i j
  let v := fun i ↦ ∑ j,W i j*z j
  have row i : (∑ j,W i j*(1+t*z j))=r i+t*v i := by
    dsimp [r,v]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro j _; ring
  have clean : (∑ i,v i)=(∑ i,z i*r i) := by
    dsimp [r,v]; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [mul_sum]
    apply sum_congr rfl; intro i _; rw [sym i j,mul_comm]
  have term i : (1+t*z i)*(r i+t*v i)=r i+t*v i+t*(z i*r i)+t^2*(z i*v i) := by ring
  simp only [bill_apply]; simp only [row,Pi.one_apply,mul_one,one_mul]; change (∑ i,(1+t*z i)*(r i+t*v i))=_
  simp only [term,sum_add_distrib,←mul_sum,clean]; dsimp only [r,v]; ring

private theorem test (L K d : ℝ) (pd : 0 < d) (cap : ∀ s : ℝ, |s| ≤ d → s * L + s ^ 2 * K ≤ 0)
    : L = 0 ∧ K ≤ 0 := by
  have p := cap d (by rw [abs_of_pos pd]); have m := cap (-d) (by rw [abs_neg,abs_of_pos pd])
  have k : K≤0 := by by_contra! h; nlinarith only [p,m,mul_pos (sq_pos_of_pos pd) h]
  have side (a : ℝ) (pa : 0<a) (h : ∀ s,0<s → s≤d → a+s*K≤0) : False := by
    have pw : 0<1-K := by linarith only [k]
    let s := min d (a/(1-K))
    have ps : 0<s := lt_min pd (div_pos pa pw)
    have bound := (le_div_iff₀ pw).mp (min_le_right d (a/(1-K)))
    have neg := h s ps (min_le_left _ _); change s*(1-K)≤a at bound; linarith only [bound,neg,ps]
  refine ⟨?_,k⟩; rcases lt_trichotomy L 0 with neg|eq|pos
  · apply False.elim; apply side (-L) (neg_pos.mpr neg); intro s ps sd
    have h := cap (-s) (by rwa [abs_neg,abs_of_pos ps])
    apply nonpos_of_mul_nonpos_right (a:=s) _ ps
    linear_combination h
  · exact eq
  · apply False.elim; apply side L pos; intro s ps sd; have h := cap s (by rwa [abs_of_pos ps])
    apply nonpos_of_mul_nonpos_right (a:=s) _ ps; linear_combination h

/-- **Uniform energy is worst exactly for balanced rows with nonpositive centered bill.**
On a finite nonempty roster take any symmetric real exposure matrix. Normalize
nonnegative energy profiles to have arithmetic mean one. None exceeds the
uniform profile's bill exactly when all row totals coincide and every real
zero-total direction has nonpositive quadratic bill. Thus at fixed exposure
total the uniform-stream benchmark is attained as a worst bill precisely by
these matrices. A cache selecting one uniform key from each of two two-key
banks, independently between banks, is optimal at its total, despite having
zero within-bank and positive between-bank pair probabilities. Its worst
profiles are exactly those giving both banks the same total energy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, p. 76. Vadhan motivates randomized frequency sketches. The condition here concerns choosing
the dependence between two sketches, not the variance of a single signed counter. -/
theorem criterion {I : Type*} [Fintype I] (o : I) (W : I → I → ℝ) (sym : ∀ i j, W i j = W j i) :
    ((∀ x : I → ℝ,(∀ i,0≤x i) → (∑ i,x i)=Fintype.card I → bill W x x≤bill W 1 1) ↔
      (∀ i,(∑ j,W i j)=∑ j,W o j) ∧ (∀ z : I → ℝ,(∑ i,z i)=0 → bill W z z≤0)) ∧
      (let V := fun (i j : Fin 4) ↦ if (i.val<2) ↔ (j.val<2) then (0:ℝ) else 1/4
       V 0 1=0 ∧ V 0 2=1/4 ∧ ∀ x : Fin 4 → ℝ,(∑ i,x i)=4 →
         bill V x x≤bill V 1 1 ∧ (bill V x x=bill V 1 1 ↔ x 0+x 1=x 2+x 3)) := by
  classical
  constructor
  · constructor
    · intro worst
      have cond (z : I → ℝ) (hz : (∑ i,z i)=0) : 2*bill W z 1=0 ∧ bill W z z≤0 := by
        let M := ∑ i,|z i|; have nn : 0≤M := sum_nonneg fun _ _ ↦ abs_nonneg _
        let d := 1/(1+M)
        have p : 0<1+M := by linarith only [nn]
        have pd : 0<d := one_div_pos.mpr p
        apply test _ _ d pd; intro s hs
        have pos i : 0≤1+s*z i := by
          have le : |z i|≤M := single_le_sum (fun k _ ↦ abs_nonneg (z k)) (mem_univ i)
          have e := mul_le_mul hs le (abs_nonneg _) pd.le
          rw [←abs_mul] at e; have small : d*(1+M)=1 := div_mul_cancel₀ _ p.ne'
          linarith only [neg_le_abs (s*z i),e,small,pd]
        have n := worst (fun i ↦ 1+s*z i) pos (by simp [sum_add_distrib,←mul_sum,hz])
        rw [move W z s sym] at n; linear_combination n
      refine ⟨?_,fun z h ↦ (cond z h).2⟩; intro i
      let z := fun j : I ↦ (if j=i then (1:ℝ) else 0)-(if j=o then 1 else 0)
      have h := (cond z (by simp [z,sum_sub_distrib])).1
      simp [bill_apply,z,sub_mul,ite_mul,sum_sub_distrib] at h; linarith only [h]
    · rintro ⟨rows,neg⟩ x _ norm; let z := fun i ↦ x i-1
      have hz : (∑ i,z i)=0 := by simp [z,sum_sub_distrib,norm]
      have cross : bill W z 1=0 := by
        simp only [bill_apply]
        simp only [Pi.one_apply,mul_one,rows,←sum_mul,hz,zero_mul]
      have eq := move W z 1 sym; have X : (fun i ↦ 1+1*z i)=x := funext fun i ↦ by dsimp [z]; ring
      rw [X,cross] at eq; linarith only [eq,neg z hz]
  · intro V; refine ⟨by norm_num [V],by norm_num [V],?_⟩; intro x norm
    have eq : bill V x x=(x 0+x 1)*(x 2+x 3)/2 := by norm_num [bill_apply,V,Fin.sum_univ_succ]; ring
    have base : bill V 1 1=2 := by norm_num [bill_apply,V,Fin.sum_univ_succ]
    simp only [Fin.sum_univ_four] at norm; rw [eq,base]
    have id : 2-(x 0+x 1)*(x 2+x 3)/2=((x 0+x 1)-(x 2+x 3))^2/8 := by
      linear_combination -((x 0+x 1)+(x 2+x 3)+4)*norm/8
    constructor
    · nlinarith only [id,sq_nonneg ((x 0+x 1)-(x 2+x 3))]
    · constructor
      · intro e; nlinarith only [id,e,sq_nonneg ((x 0+x 1)-(x 2+x 3))]
      · intro e
        rw [e,sub_self,zero_pow (by decide)] at id
        rw [e]; linarith only [id]

end MathlibExt.Probability.SharedSignCacheMinimaxCriterion
