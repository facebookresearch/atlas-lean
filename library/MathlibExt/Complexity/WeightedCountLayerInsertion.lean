/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **One random insertion couples adjacent product-weighted count layers.**
On a finite ground set give each item a positive weight. Within a layer of fixed size,
weight a subset by the product of its item weights. Draw independent subsets $S,T$ from
the layers of sizes $k,k+1$, then insert into $S$ a uniformly chosen element of $T\setminus S$.
The resulting subset has exactly the size-$(k+1)$ layer law. This gives an inclusion coupling
and orders the conditional expectations of every increasing score, including the two
boundary transitions. The weights can be the odds of independent nondegenerate bits.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about uniform permutation paths and count
layers. The adjacent-layer coupling with unequal positive odds is proved here. -/
theorem weighted_count_layer_insertion {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (pos : ∀ i, 0 < w i) (k : ℕ) (small : k < Fintype.card I) :
    let L := fun n => (univ : Finset I).powersetCard n; let W := fun s => ∏ i∈s,w i
    let Z := fun n => ∑ s∈L n,W s; let E := fun n (f : Finset I → ℝ) => (∑ s∈L n,W s*f s)/Z n
    let C := fun (f : Finset I → Finset I → ℝ) =>
      (∑ s∈L k,∑ t∈L (k+1),W s*W t*((∑ i∈t\s,f s (insert i s))/((t\s).card:ℝ)))/(Z k*Z (k+1))
    (∀ f,C (fun s _ => f s)=E k f ∧ C (fun _ t => f t)=E (k+1) f) ∧
      ∀ f : Finset I → ℝ,Monotone f → E k f≤E (k+1) f := by
  classical
  intro L W Z E C
  have card n (s : Finset I) : s∈L n ↔ s.card=n := by simp [L]
  have pz n (hn : n≤Fintype.card I) : 0<Z n := by
    apply sum_pos (fun s _ => prod_pos fun i _ => pos i)
    obtain ⟨s,_,size⟩ := exists_subset_card_eq (show n≤(univ : Finset I).card by simpa using hn)
    exact ⟨s,(card ..).mpr size⟩
  have p1 := pz k small.le; have p2 := pz (k+1) small
  have diff s (hs : s∈L k) t (ht : t∈L (k+1)) : 0<(t\s).card := by
    have a := (card ..).mp hs; have b := (card ..).mp ht
    by_contra! z
    have sub := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero z))
    have le := card_le_card sub; omega
  let pair := L k ×ˢ L (k+1)
  let wgt := fun (p : Finset I × Finset I) => W p.1*W p.2/((p.2\p.1).card:ℝ)
  have flatten f : C f=(∑ i,∑ p∈pair.filter (fun p => i∈p.2\p.1),
      wgt p*f p.1 (insert i p.1))/(Z k*Z (k+1)) := by
    dsimp only [C]; congr 1; simp_rw [sum_filter]
    conv_rhs => rw [sum_comm]; dsimp only [pair]; rw [sum_product]
    apply sum_congr rfl; intro s _; apply sum_congr rfl; intro t _
    rw [←sum_filter,←mul_sum]; simp only [filter_mem_eq_inter,univ_inter]
    dsimp only [wgt]; ring
  have exchange (f : Finset I → ℝ) i :
      (∑ p∈pair.filter (fun p => i∈p.2\p.1),wgt p*f (insert i p.1))=
        ∑ p∈pair.filter (fun p => i∈p.2\p.1),wgt p*f p.2 := by
    let A := pair.filter (fun p => i∈p.2\p.1)
    let flip := fun (p : Finset I × Finset I) => (p.2.erase i,insert i p.1)
    have data p (hp : p∈A) : p.1.card=k ∧ p.2.card=k+1 ∧ i∈p.2 ∧ i∉p.1 := by
      obtain ⟨b,c⟩ := mem_filter.mp hp
      exact ⟨(card ..).mp (mem_product.mp b).1,(card ..).mp (mem_product.mp b).2,mem_sdiff.mp c⟩
    have maps p (hp : p∈A) : flip p∈A := by
      obtain ⟨s,t,a,b⟩ := data p hp; exact mem_filter.mpr ⟨mem_product.mpr
        ⟨(card ..).mpr (by simp [flip,card_erase_of_mem a,t]),(card ..).mpr (by simp [flip,b,s])⟩,
        mem_sdiff.mpr ⟨mem_insert_self ..,notMem_erase i p.2⟩⟩
    have invol p (hp : p∈A) : flip (flip p)=p := by
      obtain ⟨_,_,a,b⟩ := data p hp; simp [flip,b,insert_erase a]
    apply sum_bij' (fun p _ => flip p) (fun p _ => flip p) maps maps invol invol
    intro p hp; obtain ⟨hs,ht,a,b⟩ := data p hp
    have denom : ((insert i p.1)\(p.2.erase i)).card=(p.2\p.1).card := by
      have set : (insert i p.1)\(p.2.erase i)=insert i (p.1\p.2) := by
        ext x; by_cases e : x=i <;> simp [e]
      rw [set,card_insert_of_notMem (fun h => b (mem_sdiff.mp h).1)]
      have l := card_sdiff_add_card_inter p.1 p.2; have r := card_sdiff_add_card_inter p.2 p.1
      rw [inter_comm] at r; omega
    have mass : W p.1*W p.2=W (p.2.erase i)*W (insert i p.1) := by
      have z := mul_prod_erase p.2 w a; change w i*W (p.2.erase i)=W p.2 at z
      rw [←z,show W (insert i p.1)=w i*W p.1 from prod_insert b]; ring
    dsimp only [flip,wgt]; rw [denom,mass]
  have first f : C (fun s _ => f s)=E k f := by
    dsimp only [C,E]; apply (div_eq_iff (mul_pos p1 p2).ne').mpr
    calc _ = ∑ s∈L k,∑ t∈L (k+1),W s*W t*f s := by
           apply sum_congr rfl; intro s hs; apply sum_congr rfl; intro t ht
           rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _
             (Nat.cast_pos.mpr (diff s hs t ht)).ne']
         _ = _ := by
           simp_rw [mul_right_comm (W _) (W _) (f _),←mul_sum,←sum_mul]
           dsimp only [Z] at p1 p2 ⊢; field_simp [p1.ne',p2.ne']
  have second f : C (fun _ t => f t)=E (k+1) f := by
    rw [flatten]; simp_rw [exchange f,sum_filter]; rw [sum_comm]
    dsimp only [pair]; rw [sum_product]
    apply (div_eq_iff (mul_pos p1 p2).ne').mpr
    calc _ = ∑ s∈L k,∑ t∈L (k+1),W s*(W t*f t) := by
           apply sum_congr rfl; intro s hs; apply sum_congr rfl; intro t ht
           rw [←sum_filter,sum_const,nsmul_eq_mul]; simp only [filter_mem_eq_inter,univ_inter]
           dsimp only [wgt]; field_simp [(Nat.cast_pos.mpr (diff s hs t ht)).ne']
         _ = _ := by
           simp_rw [←mul_sum,←sum_mul]; dsimp only [Z,E] at p1 p2 ⊢; field_simp [p1.ne',p2.ne']
  refine ⟨fun f => ⟨first f,second f⟩,?_⟩; intro f mon; rw [←first f,←second f]; simp only [flatten]
  apply div_le_div_of_nonneg_right _ (mul_pos p1 p2).le
  apply sum_le_sum; intro i _; apply sum_le_sum
  intro p _; apply mul_le_mul_of_nonneg_left (mon (subset_insert ..)); dsimp only [wgt,W]
  exact div_nonneg (mul_nonneg (prod_nonneg fun j _ => (pos j).le)
    (prod_nonneg fun j _ => (pos j).le))
    (Nat.cast_nonneg _)

end MathlibExt.Probability
