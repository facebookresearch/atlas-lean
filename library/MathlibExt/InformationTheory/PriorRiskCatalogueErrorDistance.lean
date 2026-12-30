/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

open Polynomial Finset

private noncomputable def productAt {I : Type*} [Fintype I] (u : I → ℝ) (t : ℝ) := ∏ i,(t-u i)
private noncomputable def residueWeight {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℝ) (i : I) :=
  ∏ j ∈ univ.erase i,(u i-u j)
private noncomputable def cauchy {I : Type*} [Fintype I] (u a : I → ℝ) (t : ℝ) := ∑ i,a i/(t-u i)

private theorem clearedEval {I : Type*} [Fintype I] [DecidableEq I] (u a : I → ℝ)
    (hu : Function.Injective u) (t : ℝ) (live : ∀ i, t ≠ u i) :
    (Lagrange.interpolate univ u (fun i => a i*residueWeight u i)).eval t=
      productAt u t*cauchy u a t := by
  classical
  rw [Lagrange.interpolate_eq_sum]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  dsimp [cauchy]; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _
  have nz : residueWeight u i≠0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hj).symm)
  have D : productAt u t=(t-u i)*∏ j ∈ univ.erase i,(t-u j) :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  change a i*residueWeight u i/residueWeight u i*_=productAt u t*_
  rw [D]; field_simp [nz,sub_ne_zero.mpr (live i)]

/-- **Prior sets on which two binary experiments with the same likelihood ratios share their
quadratic risks.**
Let $u_1,\dots,u_N$ be distinct real numbers outside $[0,1]$, and let $w_1,\dots,w_N>0$ satisfy
$\sum_i w_i=1$ and $\sum_i w_i(u_i-1)/u_i=1$: a binary experiment on $N$ outputs whose class-zero
law is $w$ and whose likelihood ratio at output $i$ is $(u_i-1)/u_i$. For a real vector $q$ write
$R_q(t)=\sum_i q_i(1-u_i)/(t-u_i)$. For $0<t<1$, the least value over $z\in\mathbb R^N$ of
$\sum_i w_i\bigl((1-t)z_i^2+t\,\frac{u_i-1}{u_i}(1-z_i)^2\bigr)$, the squared-error Bayes risk of
estimating the class index when class one has prior probability $t$, is $t(1-t)R_w(t)$. Let $S$ be a
finite subset of $(0,1)$. If $N\le|S|+2$, every real vector $q$, not necessarily positive, with
$\sum_i q_i=1$, $\sum_i q_i(u_i-1)/u_i=1$ and $R_q(t)=R_w(t)$ for all $t\in S$ equals $w$. If
$|S|+3\le N$, some $q\ne w$ with all $q_i>0$, $\sum_i q_i=1$ and $\sum_i q_i(u_i-1)/u_i=1$ has
$R_q(t)=R_w(t)$, for $0<t<1$, exactly when $t\in S$.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, Exercise VI.7, p. 662, for squared loss in Bernoulli estimation.
Proved here: the risk formula, and synthesis and identification at arbitrary finite menus of
priors from their normalized quadratic risks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem prior_risk_catalogue_error_distance {I : Type*} [Fintype I]
    (u p : I → ℝ) (inj : Function.Injective u) (away : ∀ i, u i ∉ Set.Icc 0 1)
    (pos : ∀ i, 0 < p i) (one : ∑ i, p i = 1) (weighted : ∑ i, p i * ((u i - 1) / u i) = 1)
    (S : Finset ℝ) (inside : ∀ t ∈ S, t ∈ Set.Ioo 0 1) :
    let R := fun (w : I → ℝ) t => ∑ i,w i*(1-u i)/(t-u i)
    (∀ t∈Set.Ioo (0:ℝ) 1,IsLeast {v | ∃ z : I → ℝ,
      v=∑ i,p i*((1-t)*(z i)^2+t*((u i-1)/u i)*(1-z i)^2)} (t*(1-t)*R p t)) ∧
    (Fintype.card I≤S.card+2 → ∀ q : I → ℝ,(∑ i,q i)=1 → (∑ i,q i*((u i-1)/u i))=1 →
      (∀ t∈S,R p t=R q t) → p=q) ∧
    (S.card+3≤Fintype.card I → ∃ q : I → ℝ,(∀ i,0<q i) ∧ (∑ i,q i)=1 ∧
      (∑ i,q i*((u i-1)/u i))=1 ∧ p≠q ∧ ∀ t∈Set.Ioo (0:ℝ) 1,(R p t=R q t ↔ t∈S)) := by
  classical
  let A := insert (0:ℝ) (insert 1 S)
  have z0 : (0:ℝ)∉S := fun h => (inside _ h).1.false
  have z1 : (1:ℝ)∉S := fun h => (inside _ h).2.false
  have card : A.card=S.card+2 := by simp [A,z0,z1,add_assoc]
  have closed (t : ℝ) (h : t∈A) : t ∈ Set.Icc (0:ℝ) 1 := by
    simp only [A,mem_insert] at h; rcases h with rfl|rfl|h
    · exact ⟨le_rfl,by norm_num⟩
    · exact ⟨by norm_num,le_rfl⟩
    · exact ⟨(inside t h).1.le,(inside t h).2.le⟩
  have nz (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) (i : I) : t≠u i := fun e => away i (e ▸ h)
  have n0 := nz 0 (by norm_num : (0:ℝ)∈Set.Icc (0:ℝ) 1)
  have n1 := nz 1 (by norm_num : (1:ℝ)∈Set.Icc (0:ℝ) 1)
  let R := fun (w : I → ℝ) t => ∑ i,w i*(1-u i)/(t-u i)
  have zero (w : I → ℝ) : R w 0=∑ i,w i*((u i-1)/u i) := by
    apply sum_congr rfl; intro i _; ring
  have uno (w : I → ℝ) : R w 1=∑ i,w i := by
    apply sum_congr rfl; intro i _; exact mul_div_cancel_right₀ _ (sub_ne_zero.mpr (n1 i))
  have den (t : ℝ) (tt : t ∈ Set.Icc (0:ℝ) 1) : productAt u t≠0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (nz t tt i)
  have rho (i : I) : residueWeight u i≠0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr (inj.ne (Finset.ne_of_mem_erase hj).symm)
  have physical (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) :
      IsLeast {v | ∃ z : I → ℝ,v=∑ i,p i*((1-t)*(z i)^2+t*((u i-1)/u i)*(1-z i)^2)}
        (t*(1-t)*R p t) := by
    let r := fun i => (u i-1)/u i
    have pr (i) : 0<r i := by
      rcases lt_or_ge (u i) 0 with h|h
      · exact div_pos_of_neg_of_neg (by linarith) h
      · have hi : 1<u i := lt_of_not_ge fun e => away i ⟨h,e⟩
        exact div_pos (sub_pos.mpr hi) (by linarith)
    let m := fun i => 1-t+t*r i
    have pm (i) : 0<m i := add_pos (sub_pos.mpr ht.2) (mul_pos ht.1 (pr i))
    let opt := fun i => t*r i/m i
    have gap (i) (z : ℝ) : (1-t)*z^2+t*r i*(1-z)^2=
        t*(1-t)*((1-u i)/(t-u i))+m i*(z-opt i)^2 := by
      have rel : m i=(u i-t)/u i := by dsimp [m,r]; field_simp [Ne.symm (n0 i)]; ring
      dsimp [opt]; rw [rel]; dsimp [r]; field_simp [Ne.symm (n0 i),
        sub_ne_zero.mpr (nz t ⟨ht.1.le,ht.2.le⟩ i),
        sub_ne_zero.mpr (nz t ⟨ht.1.le,ht.2.le⟩ i).symm]; ring
    have eq (z : I → ℝ) : (∑ i,p i*((1-t)*(z i)^2+t*r i*(1-z i)^2))=
        t*(1-t)*R p t+∑ i,p i*m i*(z i-opt i)^2 := by
      dsimp only [R]; rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [gap]; ring
    constructor
    · refine ⟨opt,?_⟩; simpa using (eq opt).symm
    · rintro v ⟨z,rfl⟩; change _≤∑ i,p i*((1-t)*(z i)^2+t*r i*(1-z i)^2)
      rw [eq]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_pos (pos i) (pm i)).le (sq_nonneg _))
  refine ⟨physical,?_,?_⟩
  · intro size q q1 qw obs
    let a := fun i => (p i-q i)*(1-u i); let v := fun i => a i*residueWeight u i
    let F := Lagrange.interpolate univ u v
    have vanish (t) (h : t∈A) : F.eval t=0 := by
      have same : R p t=R q t := by
        rcases (show t=0 ∨ t=1 ∨ t∈S by simpa [A] using h) with rfl|rfl|h
        · rw [zero,zero,weighted,qw]
        · rw [uno,uno,one,q1]
        · exact obs _ h
      have v0 : cauchy u a t=0 := by
        rw [← sub_eq_zero] at same; dsimp [R] at same; rw [← sum_sub_distrib] at same
        convert same using 1; apply sum_congr rfl; intro i _; dsimp [a]; ring
      change (Lagrange.interpolate univ u (fun i => a i*residueWeight u i)).eval t=0
      rw [clearedEval u a inj t (nz t (closed t h)),v0,mul_zero]
    have deg : F.degree<(Fintype.card I : WithBot ℕ) := by
      simpa [F] using Lagrange.degree_interpolate_lt v (s:=univ) inj.injOn
    have F0 := Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero A
      (lt_of_lt_of_le deg (by exact_mod_cast card ▸ size)) vanish
    funext i
    have vi : F.eval (u i)=v i := Lagrange.eval_interpolate_at_node v inj.injOn (mem_univ i)
    rw [F0,eval_zero] at vi; change 0=((p i-q i)*(1-u i))*residueWeight u i at vi
    exact sub_eq_zero.mp ((mul_eq_zero.mp
        ((mul_eq_zero.mp vi.symm).resolve_right (rho i))).resolve_right
      (sub_ne_zero.mpr (n1 i)))
  · intro size
    let F : ℝ[X] := ∏ t ∈ A,(X-C t)
    have deg : F.degree<(Fintype.card I : WithBot ℕ) := by
      have h : F.natDegree=A.card := by
        dsimp [F]; rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]; simp
      apply lt_of_le_of_lt degree_le_natDegree; rw [h,card]
      exact_mod_cast (show S.card+2<Fintype.card I by omega)
    let v := fun i => F.eval (u i); let a := fun i => v i/residueWeight u i
    have identity (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : F.eval t=productAt u t*cauchy u a t := by
      have h : F=Lagrange.interpolate univ u (fun i => a i*residueWeight u i) := by
        have same : (fun i => a i*residueWeight u i)=v := by
          funext i; exact div_mul_cancel₀ _ (rho i)
        rw [same]; apply Lagrange.eq_interpolate inj.injOn; simpa using deg
      rw [h]; exact clearedEval u a inj t (nz t ht)
    let diff := fun i => a i/(1-u i); let cost := ∑ i,|diff i|/p i
    have c0 : 0≤cost := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (pos i).le
    let e := 1/(1+cost); have pe : 0<e := one_div_pos.mpr (by linarith)
    let q := fun i => p i+e*diff i
    have qp (i) : 0<q i := by
      have bound : |diff i|/p i≤cost := Finset.single_le_sum
        (fun j _ => div_nonneg (abs_nonneg (diff j)) (pos j).le) (mem_univ i)
      have small := ((div_lt_iff₀ (pos i)).mp (show |diff i|/p i<1+cost by linarith))
      have lo : -p i<diff i/(1+cost) := (lt_div_iff₀ (by linarith : 0<1+cost)).mpr (by
        nlinarith only [small,neg_abs_le (diff i)])
      dsimp [q,e]; rw [one_div_mul_eq_div]; linarith only [lo]
    have cmp (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : R p t=R q t ↔ t∈A := by
      have Δ : R q t-R p t=e*cauchy u a t := by
        dsimp [R,cauchy]; rw [← sum_sub_distrib,Finset.mul_sum]; apply sum_congr rfl; intro i _
        dsimp [q,diff]; field_simp [sub_ne_zero.mpr (n1 i),sub_ne_zero.mpr (nz t ht i)]; ring
      have id := identity t ht
      have roots : F.eval t=0 ↔ t∈A := by simp [F,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
      rw [← roots,id,mul_eq_zero]; simp only [den t ht,false_or]; constructor
      · intro h; rw [h,sub_self] at Δ; exact (mul_eq_zero.mp Δ.symm).resolve_left pe.ne'
      · intro h; rw [h,mul_zero] at Δ; exact (sub_eq_zero.mp Δ).symm
    have q1 := (cmp 1 (by norm_num)).mpr (by simp [A]); rw [uno,uno,one] at q1
    have qw := (cmp 0 (by norm_num)).mpr (by simp [A]); rw [zero,zero,weighted] at qw
    refine ⟨q,qp,q1.symm,qw.symm,?_,?_⟩
    · have : Nonempty I := Fintype.card_pos_iff.mp (by omega); let i : I := Classical.arbitrary _
      have vi : v i≠0 := by
        dsimp [v,F]; simp only [eval_prod,eval_sub,eval_X,eval_C]
        exact Finset.prod_ne_zero_iff.mpr fun t ht => sub_ne_zero.mpr (nz t (closed t ht) i).symm
      have d := mul_ne_zero pe.ne' (div_ne_zero (div_ne_zero vi (rho i)) (sub_ne_zero.mpr (n1 i)))
      intro eq; have h := congrFun eq i; change p i=p i+e*diff i at h
      exact d (by linarith only [h])
    · intro t ht; change R p t=R q t ↔ _; rw [cmp t ⟨ht.1.le,ht.2.le⟩]; simp [A,ht.1.ne',ht.2.ne]

end InformationTheory
