/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators Topology

/-- **Universal propriety criterion for singleton and unordered-pair log scores.**
For true label $i$, a positive rate $s_i$ reports the singleton and rate $a_{ij}$
reports the unordered pair $\{i,j\}$, with each row normalized (ordinarily $a_{ii}=0$).
Score a report by the log of its predicted total mass. The true law is the unique
maximizer for every positive categorical law exactly when $a_{ij}=a_{ji}$ on every
pair. Rates may vanish. Equivalently, unnormalized positive predictions may be used,
subtracting the log of their sum; uniqueness then means proportionality.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
universal propriety criterion for logarithmic training on singleton and unordered-pair reports
is proved here. -/
theorem paired_partial_label_propriety {I : Type*} [Fintype I] [Nonempty I]
    (s : I → ℝ) (a : I → I → ℝ) (ps : ∀ i, 0 < s i) (nn : ∀ i j, 0 ≤ a i j)
    (unit : ∀ i, s i + (∑ j, a i j) = 1) :
    let tot := fun p : I → ℝ => ∑ i,p i
    let score := fun (p q : I → ℝ) =>
      (∑ i,p i*(s i*log (q i)+∑ j,a i j*log (q i+q j)))-tot p*log (tot q)
    ((∀ p q : I → ℝ,(∀ i,0<p i) → (∀ i,0<q i) → score p q≤score p p) ↔ ∀ i j,a i j=a j i) ∧
      ((∀ i j,a i j=a j i) → ∀ p q : I → ℝ,(∀ i,0<p i) → (∀ i,0<q i) →
        (score p q=score p p ↔ ∃ t>0,∀ i,q i=t*p i)) := by
  classical
  intro tot score
  have pt p (h : ∀ i,0<p i) : 0<tot p := sum_pos (fun i _ => h i) univ_nonempty
  have avg (K : I → I → ℝ) (sym : ∀ i j,K i j=K j i) (p : I → ℝ) :
      (∑ i,∑ j,(p i+p j)*K i j)=2*∑ i,∑ j,p i*K i j := by
    simp_rw [add_mul,sum_add_distrib]; have h : (∑ i,∑ j,p j*K i j)=∑ i,∑ j,p i*K i j := by
      rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; rw [sym j i]
    rw [h]; ring
  have regret (sym : ∀ i j,a i j=a j i) p q (pp : ∀ i,0<p i) (pq : ∀ i,0<q i) :
      score p q≤score p p ∧ (score p q=score p p ↔ ∃ t>0,∀ i,q i=t*p i) := by
    let z := tot q/tot p; have pz : 0<z := div_pos (pt _ pq) (pt _ pp)
    let f := fun u : ℝ => u-1-log u
    have nf u (h : 0<u) : 0≤f u := by dsimp only [f]; linarith only [log_le_sub_one_of_pos h]
    have zero u (h : 0<u) : f u=0 ↔ u=1 := by
      constructor
      · intro e; by_contra ne; dsimp only [f] at e; linarith only [log_lt_sub_one_of_pos h ne,e]
      · rintro rfl; simp [f]
    let D := fun i => p i*s i*f (q i/(z*p i))
    let P := fun i j => (p i+p j)*a i j*f ((q i+q j)/(z*(p i+p j)))
    have cell x y (px : 0<x) (py : 0<y) : x*f (y/(z*x))=y/z-x-x*(log y-log x-log z) := by
      dsimp only [f]; rw [log_div py.ne' (mul_pos pz px).ne',log_mul pz.ne' px.ne']
      field_simp [px.ne',pz.ne']; ring
    have dk i : D i=s i*(q i/z-p i-p i*(log (q i)-log (p i)-log z)) := by
      dsimp only [D]; rw [mul_comm (p i),mul_assoc,cell _ _ (pp i) (pq i)]
    let K := fun i j => a i j*(log (q i+q j)-log (p i+p j)-log z)
    have pk i j : P i j=a i j*((q i+q j)/z-(p i+p j))-(p i+p j)*K i j := by
      dsimp only [P,K]; rw [mul_comm (p i+p j),mul_assoc,cell _ _ (add_pos (pp i) (pp j))
        (add_pos (pq i) (pq j))]; ring
    have ksym i j : K i j=K j i := by dsimp only [K]; rw [sym i j,add_comm (q i),add_comm (p i)]
    let U := fun i => q i/z-p i
    have sumU : (∑ i,U i)=0 := by
      dsimp only [U]; rw [sum_sub_distrib,←sum_div]; change tot q/z-tot p=0
      dsimp only [z]; field_simp [(pt _ pp).ne',(pt _ pq).ne']; ring
    have shift i j : a i j*((q i+q j)/z-(p i+p j))=(U i+U j)*a i j := by dsimp only [U]; ring
    have pSum : (∑ i,∑ j,P i j)=2*∑ i,(U i*(∑ j,a i j)-p i*(∑ j,K i j)) := by
      simp_rw [pk,shift,sum_sub_distrib,avg _ sym,avg _ ksym,←mul_sum]; ring
    have row i : D i+(U i*(∑ j,a i j)-p i*(∑ j,K i j))=U i+
        p i*(s i*log (p i)+∑ j,a i j*log (p i+p j))-
        p i*(s i*log (q i)+∑ j,a i j*log (q i+q j))+p i*log z := by
      rw [dk]; dsimp only [U,K]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
      linear_combination (q i/z-p i+p i*log z)*(unit i)
    have identity : score p p-score p q=(∑ i,D i)+(∑ i,∑ j,P i j)/2 := by
      rw [pSum]; have e := sum_congr (s₁ := univ) rfl (fun i _ => row i)
      simp_rw [sum_add_distrib,sum_sub_distrib,←sum_mul] at e
      simp only [sum_add_distrib,sumU,zero_add] at e
      dsimp only [score]
      have lg : log z=log (tot q)-log (tot p) := log_div (pt _ pq).ne' (pt _ pp).ne'
      rw [lg] at e; rw [sum_sub_distrib]; dsimp only [tot] at *; linarith only [e]
    have nd i : 0≤D i :=
      mul_nonneg (mul_pos (pp i) (ps i)).le (nf _ (div_pos (pq i) (mul_pos pz (pp i))))
    have np i j : 0≤P i j :=
      mul_nonneg (mul_nonneg (add_pos (pp i) (pp j)).le (nn i j))
        (nf _ (div_pos (add_pos (pq i) (pq j)) (mul_pos pz (add_pos (pp i) (pp j)))))
    have sumP := sum_nonneg (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => np i j))
    refine ⟨by linarith only [identity,sum_nonneg (s := univ) (fun i _ => nd i),sumP],⟨?_,?_⟩⟩
    · intro equal; have e := (sum_eq_zero_iff_of_nonneg (fun i _ => nd i)).mp
          (by linarith only [identity,equal,sumP,sum_nonneg (s := univ) (fun i _ => nd i)] :
            (∑ i,D i)=0)
      refine ⟨z,pz,fun i => ?_⟩
      have zz := (mul_eq_zero.mp (e i (mem_univ i))).resolve_left (mul_pos (pp i) (ps i)).ne'
      exact (div_eq_one_iff_eq (mul_pos pz (pp i)).ne').mp
        ((zero _ (div_pos (pq i) (mul_pos pz (pp i)))).mp zz)
    · rintro ⟨t,ht,eq⟩; have tz : z=t := by
        dsimp only [z,tot]; simp_rw [eq,←mul_sum]; exact mul_div_cancel_right₀ _ (pt _ pp).ne'
      have sing i : D i=0 := by
        dsimp only [D]; rw [eq i,tz,div_self (mul_pos ht (pp i)).ne']; simp [f]
      have pair i j : P i j=0 := by
        dsimp only [P]; rw [eq i,eq j,←mul_add,tz,div_self (mul_pos ht (add_pos (pp i) (pp j))).ne']
        simp [f]
      simp_rw [sing,pair,sum_const_zero,zero_div,add_zero] at identity
      exact (sub_eq_zero.mp identity).symm
  refine ⟨⟨?_,fun sym p q pp pq => (regret sym p q pp pq).1⟩,
    fun sym p q pp pq => (regret sym p q pp pq).2⟩
  intro best
  have scoreEq (p : I → ℝ) (pp : ∀ i,0<p i) k : ∑ j,(a j k-a k j)*p j/(p k+p j)=0 := by
    let q := fun (t : ℝ) i => p i*(1+if i=k then t else 0)
    have max : IsLocalMax (fun t => score p (q t)) 0 := by
      filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
      have hh i : 0<q t i := by
        dsimp only [q]; split_ifs <;> nlinarith only [mul_pos (pp i) (by linarith : 0<1+t),pp i]
      have e := best p (q t) pp hh; simpa [q] using e
    have dq i : HasDerivAt (fun t => q t i) (if i=k then p i else 0) 0 := by
      by_cases h : i=k
      · simp only [q,ite_eq_left h]; simpa only [mul_one,id_eq] using
          ((hasDerivAt_id (0:ℝ)).const_add 1).const_mul (p i)
      · simp only [q,ite_eq_right h,add_zero,mul_one]; exact hasDerivAt_const _ _
    have qt i : q 0 i=p i := by simp [q]
    have dsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => dq i)
    have total := dsum.log (show (∑ i,q 0 i)≠0 by simp_rw [qt]; exact (pt p pp).ne')
    have der i := ((dq i).log (by rw [qt]; exact (pp i).ne')).const_mul (s i)
    have pairs i j := (((dq i).add (dq j)).log
      (by simpa [qt] using (add_pos (pp i) (pp j)).ne')).const_mul (a i j)
    have dd := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => ((der i).add
      (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => pairs i j))).const_mul (p i))).sub
      (total.const_mul (tot p))
    have eq := max.deriv_eq_zero; change HasDerivAt (fun t => score p (q t)) _ 0 at dd
    rw [dd.deriv] at eq; simp only [Pi.add_apply,qt] at eq
    let v := fun i => if i=k then p i else 0
    have split i j : a i j*((v i+v j)/(p i+p j))=
        a i j*v i/(p i+p j)+a i j*v j/(p i+p j) := by ring
    change (∑ i,p i*(s i*(v i/p i)+∑ j,a i j*((v i+v j)/(p i+p j))))-
      tot p*((∑ i,v i)/(∑ i,p i))=0 at eq
    have norm : (∑ i,v i)=p k := by simp [v]
    have totTerm : tot p*((∑ i,v i)/(∑ i,p i))=p k := by
      rw [norm]; change _*(p k/tot p)=_; field_simp [(pt _ pp).ne']
    rw [totTerm] at eq; simp_rw [split,sum_add_distrib,mul_add,sum_add_distrib] at eq
    have one : (∑ i,p i*(s i*(v i/p i)))=p k*s k := by
      rw [sum_eq_single k]; · simp [v,(pp k).ne']
      · intro i _ ne; simp [v,ne]
      · simp
    have lhs : (∑ i,p i*∑ j,a i j*v i/(p i+p j))=p k*∑ j,a k j*p k/(p k+p j) := by
      rw [sum_eq_single k]; · simp [v]
      · intro i _ ne; simp [v,ne]
      · simp
    have rhs i : (∑ j,a i j*v j/(p i+p j))=a i k*p k/(p i+p k) := by
      rw [sum_eq_single k]; · simp [v]
      · intro j _ ne; simp [v,ne]
      · simp
    rw [one,lhs] at eq; simp_rw [rhs] at eq
    have cell j : a k j*p k/(p k+p j)+p j*(a j k/(p j+p k))=
        a k j+(a j k-a k j)*p j/(p k+p j) := by
      rw [add_comm (p j)]; field_simp [(add_pos (pp k) (pp j)).ne']; ring
    have factor i : p i*(a i k*p k/(p i+p k))=p k*(p i*(a i k/(p i+p k))) := by ring
    simp_rw [factor,←mul_sum] at eq
    have z : s k+((∑ j,a k j*p k/(p k+p j))+(∑ j,p j*(a j k/(p j+p k))))=1 := by
      apply mul_left_cancel₀ (pp k).ne'; linarith only [eq]
    rw [←sum_add_distrib] at z; simp_rw [cell,sum_add_distrib] at z; linarith only [z,unit k]
  intro k j; by_cases e : j=k; · rw [e]
  let w := fun i : I => if i=j then (3:ℝ) else 1
  have z := scoreEq (fun _ => (1:ℝ)) (by simp) k
  have h := scoreEq w (fun i => by dsimp only [w]; split_ifs <;> norm_num) k
  let D := fun i => a i k-a k i
  have term i : (a i k-a k i)*w i/(w k+w i)=D i/2+(if i=j then D j/4 else 0) := by
    dsimp only [D,w]; by_cases eq : i=j <;> simp [eq,Ne.symm e] <;> ring
  simp_rw [term,sum_add_distrib] at h; simp only [sum_ite_eq',Finset.mem_univ,ite_true] at h
  norm_num at z; change (∑ i,D i/2)=0 at z; rw [z] at h; dsimp only [D] at h; linarith only [h]

end MathlibExt.Probability
