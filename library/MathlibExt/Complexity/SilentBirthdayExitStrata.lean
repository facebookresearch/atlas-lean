/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Polynomial Finset
open scoped BigOperators

private theorem recoverPoles (s t : Finset ℝ) (w : ℝ → ℝ) (pos : ∀ a ∈ s, 0 < a)
    (nonneg : ∀ x ∈ t, 0 ≤ x) (many : s.card ≤ t.card)
    (obs : ∀ x ∈ t, (∑ a ∈ s, w a / (1 + x * a)) = 0) : ∀ a ∈ s,w a=0 := by
  classical
  let L := fun a : ℝ => 1+X*C a
  let H : ℝ[X] := ∑ a∈s,C (w a)*∏ j∈s.erase a,L j
  have ev a x : (L a).eval x=1+x*a := by simp only [L,eval_add,eval_one,eval_mul,eval_X,eval_C]
  have link x (hx : x∈t) : H.eval x=0 := by
    have zz := congrArg (· * ∏ j∈s,(1+x*j)) (obs x hx)
    rw [zero_mul,sum_mul] at zz
    dsimp only [H]; rw [eval_finsetSum,←zz]; apply sum_congr rfl; intro a ha
    rw [eval_mul,eval_C,eval_prod]; simp only [ev]; rw [←prod_erase_mul s (fun j => 1+x*j) ha]
    have ne : 1+x*a≠0 := by positivity [nonneg x hx,pos a ha]
    field_simp [ne]
  intro a ha; have ps := card_pos.mpr ⟨a,ha⟩
  have deg : H.natDegree≤s.card-1 := natDegree_sum_le_of_forall_le _ _ (fun b hb => by
    apply (natDegree_mul_le ..).trans; rw [natDegree_C,zero_add]
    apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _∈s.erase b,1 := sum_le_sum fun j _ => by dsimp only [L]; compute_degree
      _ = _ := by simp [card_erase_of_mem hb])
  have zero : H=0 := by
    by_contra nz
    have roots : t.val⊆H.roots := fun x hx => (mem_roots nz).mpr (link x hx)
    have le := card_le_degree_of_subset_roots roots; omega
  let x := -1/a; have ax : 1+x*a=0 := by dsimp [x]; field_simp [(pos a ha).ne']; norm_num
  have val := congrArg (eval x) zero; dsimp only [H] at val
  simp only [eval_finsetSum,eval_mul,eval_C,eval_prod,ev,eval_zero] at val
  rw [sum_eq_single a] at val
  · apply (mul_eq_zero.mp val).resolve_right
    apply prod_ne_zero_iff.mpr; intro j hj e; apply (ne_of_mem_erase hj)
    dsimp only [x] at e; field_simp [(pos a ha).ne'] at e; linarith only [e]
  · intro b hb ba; rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm ba,ha⟩) ax,mul_zero]
  · intro bad; exact (bad ha).elim

/-- **Silent exits in a birthday scan distinguish exactly its continuation levels.**
Draw iid labels from a positive normalized law on a finite alphabet of at least two labels.
Conditional on the complete past and the current new label $i$, the scan continues with
probability $c_i\in(0,1]$, using fresh randomness independent of the iid label stream; otherwise
it exits silently. The first repeated label stops the scan and its named counter has a strictly
positive private gain.
Write $z_i$ for source mass times continuation probability and $h_i$ for gain times source
mass. The named repeat counters at draws two and three determine every $z_i,h_i$. Now use
unlabelled silent-exit depths: at $t$ weight an exit after $k$ continuations by $t^k/k!$ and
divide by the known product of $1+t z_i$. At as many distinct nonnegative settings as there
are distinct $z_i$, counting the free setting zero if desired, these readings identify the
source mass summed over each equal-$z$ class. Those group totals and the named quantities
are also sufficient for equality of all the stated readings. No individual mass inside a
repeated level is required to agree. The conclusion also holds for arbitrary positive $h_i$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes finite product sampling. The censored
first-repeat and silent-exit calibration is derived here. -/
theorem silent_birthday_exit_strata {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (p q z Z h H : I → ℝ) (pos : ∀ i, 0 < z i ∧ z i ≤ p i ∧ 0 < Z i ∧ Z i ≤ q i ∧
      0 < h i ∧ 0 < H i) (norm : ∑ i, p i = 1) (normQ : ∑ i, q i = 1)
    (T : Finset ℝ) (nn : ∀ t ∈ T, 0 ≤ t) (size : (univ.image z).card ≤ T.card) :
    let grp := fun (p z : I → ℝ) a => ∑ i∈univ.filter (fun i => z i=a),p i
    let hit := fun (z h : I → ℝ) i => (h i*z i,2*(h i*z i)*∑ j∈univ.erase i,z j)
    let exit := fun (p z : I → ℝ) t => ∑ i,(p i-z i)/(1+t*z i)
    ((∀ i,hit z h i=hit Z H i) ∧ (∀ t∈T,t≠0 → exit p z t=exit q Z t)) ↔
      z=Z ∧ h=H ∧ ∀ a∈univ.image z,grp p z a=grp q Z a := by
  classical
  intro grp hit exit
  have combine (z : I → ℝ) x : exit p z x-exit q z x=
      ∑ a∈univ.image z,(grp p z a-grp q z a)/(1+x*a) := by
    dsimp only [exit]; rw [←sum_sub_distrib]
    rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ.image z) (g:=z)
      (fun i hi => mem_image_of_mem z hi)]
    apply sum_congr rfl; intro a _; dsimp only [grp]; rw [←sum_sub_distrib,sum_div]
    apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]; ring
  constructor
  · rintro ⟨pairs,reads⟩
    have first i := congrArg Prod.fst (pairs i)
    change ∀ i,h i*z i=H i*Z i at first
    have rest i : ∑ j∈univ.erase i,z j=∑ j∈univ.erase i,Z j := by
      have e := congrArg Prod.snd (pairs i)
      change 2*(h i*z i)*_=2*(H i*Z i)*_ at e; rw [←first] at e
      exact mul_left_cancel₀ (by positivity [(pos i).1,(pos i).2.2.2.2.1]) e
    let d := (∑ i,z i)-(∑ i,Z i)
    have offset i : z i-Z i=d := by
      dsimp only [d]
      rw [←sum_erase_add _ z (mem_univ i),←sum_erase_add _ Z (mem_univ i),rest]; ring
    have big : 1<(Fintype.card I:ℝ) := by exact_mod_cast Fintype.one_lt_card
    have e := sum_congr (s₁:=univ) rfl fun i _ => offset i
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at e
    change d=(Fintype.card I:ℝ)*d at e
    have zd : ((Fintype.card I:ℝ)-1)*d=0 := by linear_combination -e
    have dd := (mul_eq_zero.mp zd).resolve_left (sub_ne_zero.mpr big.ne')
    have names : z=Z := funext fun i => sub_eq_zero.mp ((offset i).trans dd)
    subst Z; have gains := funext fun i => mul_right_cancel₀ (pos i).1.ne' (first i)
    refine ⟨rfl,gains,?_⟩; intro a ha
    apply sub_eq_zero.mp
    apply recoverPoles (univ.image z) T (fun a => grp p z a-grp q z a) _ nn size _ a ha
    · intro b hb; obtain ⟨i,_,rfl⟩ := mem_image.mp hb; exact (pos i).1
    · intro x hx; rw [←combine]; apply sub_eq_zero.mpr; by_cases eq : x=0
      · subst x; simp [exit,sum_sub_distrib,norm,normQ]
      · exact reads x hx eq
  · rintro ⟨rfl,rfl,classes⟩; refine ⟨fun _ => rfl,?_⟩
    intro t _ _; apply sub_eq_zero.mp; rw [combine]; apply sum_eq_zero
    intro a ha; rw [classes a ha,sub_self,zero_div]

end MathlibExt.Probability
