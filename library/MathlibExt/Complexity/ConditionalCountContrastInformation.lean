/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Polynomial
open scoped BigOperators

private lemma grouping {I : Type*} [Fintype I] (w b : I → ℝ) (pw : ∀ i, 0 < w i) :
    let W := fun s : Finset I => ∏ i∈s,w i
    (∀ k : ℕ,(∑ s∈(univ : Finset I).powersetCard k,W s*(∑ i∈s,b i))=0) ↔
      ∀ t∈univ.image w,(∑ i with w i=t,b i)=0 := by
  classical
  intro W
  let U := (univ : Finset I); let D := U.image w
  let v := fun (s : Finset I) => W s*(∑ i∈s,b i)
  let Z := ∑ s∈U.powerset,C (v s)*X^s.card
  have coeff k : Z.coeff k=∑ s∈U.powersetCard k,v s := by
    dsimp only [Z]; rw [finsetSum_coeff]; simp only [coeff_C_mul_X_pow]; rw [←sum_filter]
    apply sum_congr _ (fun _ _ => rfl); ext s; simp [mem_powersetCard,eq_comm]
  let A := fun i => C (w i)*X; let H := fun (r : ℝ) => 1+C r*X
  let d := fun r => ∑ i∈U with w i=r,b i
  have count (s : Finset I) : (∏ i∈s,A i)=C (W s)*X^s.card := by
    simp [A,W,prod_mul_distrib,map_prod]
  have pull : Z=∑ i∈U,C (b i)*A i*(∏ j∈U.erase i,H (w j)) := by
    have term s : C (v s)*X^s.card=∑ i∈U,if i∈s then C (b i)*(∏ j∈s,A j) else 0 := by
      dsimp only [U,v]; simp only [←sum_filter,filter_mem_eq_inter,univ_inter,
        ←sum_mul,count,map_mul,map_sum]; ring
    dsimp only [Z]; simp_rw [term]; rw [sum_comm]; apply sum_congr rfl; intro i hi
    rw [←insert_erase hi,sum_powerset_insert (notMem_erase i U)]
    have zero : (∑ s∈(U.erase i).powerset,if i∈s then C (b i)*(∏ j∈s,A j) else 0)=0 := by
      apply sum_eq_zero; intro s hs
      rw [ite_eq_right (fun v => notMem_erase i U ((mem_powerset.mp hs) v))]
    rw [zero,zero_add]; have cell s (hs : s∈(U.erase i).powerset) :
        (if i∈insert i s then C (b i)*(∏ j∈insert i s,A j) else 0)=C (b i)*A i*(∏ j∈s,A j) := by
      rw [ite_eq_left (mem_insert_self ..),
        prod_insert (fun v => notMem_erase i U ((mem_powerset.mp hs) v))]; ring
    rw [sum_congr rfl cell,←mul_sum]; congr 1
    simpa [H,A,add_comm] using (prod_one_add (s := U.erase i) (f := A)).symm
  let P := ∏ i∈U,H (w i); let Q := ∏ r∈D,H r
  have nz r : H r≠0 := fun e => by have z := congrArg (Polynomial.eval 0) e; simp [H] at z
  have identity : Q*Z=P*(∑ r∈D,C (d r)*(C r*X)*∏ s∈D.erase r,H s) := by
    rw [pull,mul_sum,mul_sum,←sum_fiberwise_of_maps_to (fun i (hi : i∈U) => mem_image_of_mem w hi)]
    apply sum_congr rfl; intro r hr; dsimp only [d]; rw [map_sum,sum_mul,sum_mul,mul_sum]
    apply sum_congr rfl; intro i hi; obtain ⟨iu,eq⟩ := mem_filter.mp hi
    have p := mul_prod_erase U (fun j => H (w j)) iu; have q := mul_prod_erase D H hr
    change H (w i)*_=P at p; change H r*_=Q at q; rw [←p,←q]; dsimp only [A]; rw [eq]; ring
  constructor
  · intro zero; have z : Z=0 := by ext k; rw [coeff,zero,coeff_zero]
    rw [z,mul_zero] at identity; have v := (mul_eq_zero.mp identity.symm).resolve_left
      (prod_ne_zero_iff.mpr (fun i _ => nz (w i)))
    intro r hr; have pr : 0<r := by obtain ⟨i,_,rfl⟩ := mem_image.mp hr; exact pw i
    let t := -(1/r); have inside s : (H s).eval t=1+s*t := by simp [H]
    have own : (H r).eval t=0 := by rw [inside]; dsimp only [t]; field_simp; ring
    have value := congrArg (Polynomial.eval t) v
    simp only [eval_finsetSum,eval_mul,eval_C,eval_X,eval_prod,eval_zero] at value
    rw [sum_eq_single r] at value
    · have none : (∏ i∈D.erase r,(H i).eval t)≠0 := prod_ne_zero_iff.mpr (fun i hi eq => by
        rw [inside] at eq; dsimp only [t] at eq; field_simp at eq
        exact (mem_erase.mp hi).1 (by linarith))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp value).resolve_right none)).resolve_right
        (mul_ne_zero pr.ne' (neg_ne_zero.mpr (one_div_ne_zero pr.ne')))
    · intro s hs ne; rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hr⟩) own,mul_zero]
    · exact fun h => False.elim (h hr)
  · intro zero; have z r (hr : r∈D) : C (d r)*(C r*X)*(∏ s∈D.erase r,H s)=0 := by
      rw [show d r=0 from zero r hr,map_zero,zero_mul,zero_mul]
    rw [sum_eq_zero z,mul_zero] at identity
    have q := (mul_eq_zero.mp identity).resolve_left (prod_ne_zero_iff.mpr (fun r _ => nz r))
    intro k; rw [←coeff,q,coeff_zero]

/-- **Conditioning out a common intercept loses no contrast information exactly by odds class.** Let
$S$ be the set of successes among finitely many independent bits with positive individual odds
$w_i$, and take the additive score $Y=\sum_{i\in S}b_i$ and the count $K=|S|$. Write $m_k$ for the
conditional mean of $Y$ at count $k$. Adjusting by any affine intercept score $a+dK$ gives squared
error equal to the conditional variance term plus the squared error of fitting that line to $m_K$.
Some affine adjustment preserves the full conditional information exactly when the mean coefficient
is the same in every equal-odds class. The intercept is then zero; when odds are all distinct, only
a constant coefficient profile has this property.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, gives independent Bernoulli coordinates with
individual biases. The conditional information gap and the equality classification across odds
classes are proved here. -/
theorem conditional_count_contrast_information {I : Type*} [Fintype I]
    (w b : I → ℝ) (pw : ∀ i, 0 < w i) :
    let W := fun S : Finset I => ∏ i∈S,w i; let Z := ∑ S,W S
    let E := fun (g : Finset I → ℝ) => (∑ S,W S*g S)/Z
    let Y := fun S : Finset I => ∑ i∈S,b i; let L := fun k => (univ : Finset I).powersetCard k
    let m := fun k => (∑ S∈L k,W S*Y S)/(∑ S∈L k,W S)
    let V := E (fun S => (Y S-m S.card)^2)
    let risk := fun a d => E (fun S => (Y S-(a+d*(S.card:ℝ)))^2)
    (∀ a d,risk a d=V+E (fun S => (m S.card-(a+d*(S.card:ℝ)))^2)) ∧
      ∀ a d,risk a d=V ↔ a=0 ∧ ∀ t∈univ.image w,(∑ i with w i=t,b i)=
        ((univ.filter fun i => w i=t).card:ℝ)*d := by
  classical
  intro W Z E Y L m V risk
  have pos S : 0<W S := prod_pos fun i _ => pw i
  have pZ : 0<Z := sum_pos (fun i _ => pos i) univ_nonempty
  have fiber k : (univ.filter (fun S : Finset I => S.card=k))=L k := by ext S; simp [L]
  have orth (g : ℕ → ℝ) : (∑ S,W S*((Y S-m S.card)*g S.card))=0 := by
    rw [←sum_fiberwise_of_maps_to (t := range (Fintype.card I+1)) (g := Finset.card)
      (fun S _ => mem_range.mpr (Nat.lt_succ_of_le S.card_le_univ))]; apply sum_eq_zero
    intro k _; rw [fiber]; have e S (hs : S∈L k) : W S*((Y S-m S.card)*g S.card)=
        (W S*Y S-W S*m k)*g k := by rw [(mem_powersetCard.mp hs).2]; ring
    rw [sum_congr rfl e,←sum_mul,sum_sub_distrib,←sum_mul]; dsimp only [m]
    by_cases non : (L k).Nonempty
    · have den := sum_pos (fun S _ => pos S) non; field_simp; ring
    · simp [not_nonempty_iff_eq_empty.mp non]
  have split a d : risk a d=V+E (fun S => (m S.card-(a+d*(S.card:ℝ)))^2) := by
    have term S : W S*(Y S-(a+d*(S.card:ℝ)))^2=W S*(Y S-m S.card)^2+
        W S*(m S.card-(a+d*(S.card:ℝ)))^2+
        2*(W S*((Y S-m S.card)*(m S.card-(a+d*(S.card:ℝ))))) := by ring
    dsimp only [risk,V,E]
    simp_rw [term,sum_add_distrib,←mul_sum,orth (fun k => m k-(a+d*(k:ℝ)))]; ring
  refine ⟨split,?_⟩; intro a d
  have characterize : risk a d=V ↔ ∀ S : Finset I,m S.card=a+d*(S.card:ℝ) := by
    rw [split,add_eq_left]; dsimp only [E]; rw [div_eq_zero_iff]; simp only [pZ.ne',or_false]
    rw [sum_eq_zero_iff_of_nonneg (fun S _ => mul_nonneg (pos S).le (sq_nonneg _))]
    simp [mul_eq_zero,(pos _).ne',sub_eq_zero]
  have zero : m 0=0 := by simp [m,L,Y,W]
  have sums k : (∑ S∈L k,W S*(∑ i∈S,(b i-d)))=(∑ S∈L k,W S*Y S)-(∑ S∈L k,W S)*(d*k) := by
    simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sub,sum_sub_distrib]; congr 1
    rw [sum_mul]; apply sum_congr rfl; intro S hs; rw [(mem_powersetCard.mp hs).2]; ring
  have cond := grouping w (fun i => b i-d) pw
  have classes t : (∑ i with w i=t,(b i-d))=0 ↔ (∑ i with w i=t,b i)=
      ((univ.filter fun i => w i=t).card:ℝ)*d := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_eq_zero]
  rw [characterize]; constructor
  · intro all; have e := all ∅; simp only [card_empty,Nat.cast_zero,mul_zero,add_zero,zero] at e
    refine ⟨e.symm,?_⟩; intro t ht; apply (classes t).mp; apply cond.mp _ t ht
    intro k; rw [sums]; by_cases h : (L k).Nonempty
    · obtain ⟨S,hs⟩ := h; have pk := sum_pos (fun S _ => pos S) ⟨S,hs⟩
      have v := all S; rw [(mem_powersetCard.mp hs).2,←e,zero_add] at v
      exact sub_eq_zero.mpr (by linarith only [(div_eq_iff pk.ne').mp v])
    · simp [not_nonempty_iff_eq_empty.mp h]
  · rintro ⟨rfl,h⟩ S; rw [zero_add]
    have pk := sum_pos (fun S _ => pos S) (show (L S.card).Nonempty from
      ⟨S,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩)
    apply (div_eq_iff pk.ne').mpr; have v := cond.mpr (fun t ht => (classes t).mpr (h t ht)) S.card
    rw [sums,sub_eq_zero] at v; linarith only [v]

end MathlibExt.Probability
