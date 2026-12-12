/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Optimal private identification with an arbitrary finite prior.**
Let labels have nonnegative prior masses summing to one. A channel guesses a label on
observing the true one; each output probability in one row is at most $L>1$ times that
in any other row. For a subset $S$, write $p(S)$ for its mass. The largest probability
of a correct guess is the maximum of $L p(S)/(L-1+|S|)$ over all subsets. An optimal
nonempty subset contains no label lighter than an omitted label. On it, randomized
response attains the bound. If the true label belongs to the subset, give it weight $L$ and every
other label of the subset weight one, then normalize; if it does not, guess uniformly on the
subset.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up finite product laws. The optimal
finite-label private guessing rule and its value are proved here. -/
theorem private_prior_guessing {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (p : I → ℝ) (np : ∀ i, 0 ≤ p i) (one : (∑ i, p i) = 1) (L : ℝ) (large : 1 < L) :
    let val := fun S : Finset I => L*(∑ i∈S,p i)/(L-1+S.card)
    let ok := fun (K : I → I → ℝ) => (∀ i j,0≤K i j) ∧ (∀ i,(∑ j,K i j)=1) ∧
      ∀ i h j,K i j≤L*K h j
    let acc := fun (K : I → I → ℝ) => ∑ i,p i*K i i
    ∃ S : Finset I,S.Nonempty ∧ (∀ i∈S,∀ j∉S,p j≤p i) ∧ (∀ B,val B≤val S) ∧
      let K := fun i j => if j∉S then 0 else if i∈S then
        (if i=j then L else 1)/(L-1+S.card) else 1/(S.card:ℝ)
      ok K ∧ acc K=val S ∧ val S≤1 ∧ ∀ T,ok T → acc T≤val S := by
  classical
  intro val ok acc
  have pl := zero_lt_one.trans large
  have den (S : Finset I) : 0<L-1+S.card := by linarith only [large,Nat.cast_nonneg (α := ℝ) S.card]
  obtain ⟨S,_,best⟩ := exists_max_image univ val univ_nonempty
  have top B : val B≤val S := best B (mem_univ _)
  have full : 0<val univ := by dsimp only [val]; rw [one,mul_one]; exact div_pos pl (den _)
  have pv := full.trans_le (top _)
  have ns : S.Nonempty := by by_contra! bad; rw [bad] at pv; simp [val] at pv
  have pc : (0:ℝ)<S.card := Nat.cast_pos.mpr (card_pos.mpr ns)
  have weight B : L*(∑ i∈B,p i)≤val S*(L-1+B.card) := (div_le_iff₀ (den B)).mp (top B)
  have ord i (hi : i∈S) j (hj : j∉S) : p j≤p i := by
    let B := insert j (S.erase i); have ni : j∉S.erase i := fun h => hj (mem_of_mem_erase h)
    have card : B.card=S.card := by rw [card_insert_of_notMem ni,card_erase_add_one hi]
    have h := weight B; rw [card,(div_mul_cancel₀ _ (den S).ne' : val S*(L-1+S.card)=_)] at h
    dsimp only [B] at h; rw [sum_insert ni] at h; have sum := sum_erase_add _ p hi
    apply le_of_mul_le_mul_left (a := L) _ pl; linarith only [h,congrArg (L*·) sum]
  refine ⟨S,ns,ord,top,?_⟩; intro K
  let D := L-1+S.card
  have low : 1/D≤1/(S.card:ℝ) := one_div_le_one_div_of_le pc (by dsimp [D]; linarith)
  have high : 1/(S.card:ℝ)≤L/D := (div_le_div_iff₀ pc (den S)).mpr (by
    have m : (1:ℝ)≤S.card := by exact_mod_cast card_pos.mpr ns
    nlinarith only [mul_nonneg (sub_nonneg.mpr large.le) (sub_nonneg.mpr m)])
  have bounds i j (hj : j∈S) : 1/D≤K i j ∧ K i j≤L/D := by
    dsimp only [K]; simp only [hj,not_true_eq_false,ite_false]
    split_ifs <;> first | exact ⟨low,high⟩ | exact ⟨le_rfl,
      div_le_div_of_nonneg_right large.le (den S).le⟩ | exact ⟨div_le_div_of_nonneg_right large.le
      (den S).le,le_rfl⟩
  have row i : (∑ j,K i j)=1 := by
    have eql : (∑ j,K i j)=∑ j∈S,K i j := (sum_subset (subset_univ _) (fun j _ h => by simp [K,
      h])).symm
    rw [eql]; by_cases hi : i∈S
    · have cell j (hj : j∈S) : K i j=(1+(if i=j then L-1 else 0))/D := by
        dsimp only [K,D]; by_cases eq : i=j <;> simp [hi,hj,eq]
      rw [sum_congr rfl cell,←sum_div,sum_add_distrib]; simp [hi,D]; field_simp; ring
    · simp [K,hi,pc.ne']
  have diag i : K i i=if i∈S then L/D else 0 := by by_cases m : i∈S <;> simp [K,D,m]
  refine ⟨⟨fun i j => ?_,row,fun i h j => ?_⟩,?_,?_,?_⟩
  · by_cases m : j∈S; · exact (one_div_pos.mpr (den S)).le.trans (bounds i j m).1
    simp [K,m]
  · by_cases m : j∈S
    · exact (bounds i j m).2.trans ((show L/D=L*(1/D) by ring) ▸ mul_le_mul_of_nonneg_left (bounds
      h j m).1 pl.le)
    simp [K,m]
  · dsimp only [acc,val]
    simp_rw [diag,mul_ite,mul_zero,←sum_filter,filter_mem_eq_inter,univ_inter,←sum_mul]
    dsimp only [D]; ring
  · have s1 : (∑ i∈S,
      p i)≤1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => np i)).trans_eq one
    have sz : (1:ℝ)≤S.card := by exact_mod_cast card_pos.mpr ns
    apply (div_le_one (den S)).mpr; linarith only [sz,mul_le_mul_of_nonneg_left s1 pl.le]
  · intro T h; obtain ⟨a,_,mx⟩ := exists_max_image univ (fun i => T i i) univ_nonempty
    let m := T a a; have budget : (∑ i,T i i)+(L-1)*m≤L := by
      have q : (∑ i∈univ.erase a,T i i)≤∑ i∈univ.erase a,
        L*T a i := sum_le_sum (fun i _ => h.2.2 i a i)
      rw [←mul_sum] at q; have v := sum_erase_add univ (fun i => T i i) (mem_univ a)
      have r := sum_erase_add univ (T a) (mem_univ a); rw [h.2.1] at r
      dsimp only [m]; linarith only [q,v,congrArg (L*·) r]
    let B := univ.filter (fun i => val S<L*p i)
    have each i : (L*p i-val S)*T i i≤(if i∈B then (L*p i-val S)*m else 0) := by
      by_cases yes : i∈B
      · rw [ite_eq_left yes]
        exact mul_le_mul_of_nonneg_left (mx i (mem_univ i)) (sub_nonneg.mpr (mem_filter.mp
          yes).2.le)
      · rw [ite_eq_right yes]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp (fun v => yes
          (mem_filter.mpr ⟨mem_univ _,v⟩)))) (h.1 i i)
    have total := sum_le_sum (s := univ) (fun i _ => each i)
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_mul] at total
    have left : (∑ i,(L*p i-val S)*T i i)=L*acc T-val S*(∑ i,T i i) := by
      dsimp only [acc]; simp_rw [sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    rw [left,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at total
    apply le_of_mul_le_mul_left (a := L) _ pl
    nlinarith only [total,mul_le_mul_of_nonneg_right (weight B) (h.1 a a),
      mul_le_mul_of_nonneg_left budget pv.le]

end MathlibExt.Probability
