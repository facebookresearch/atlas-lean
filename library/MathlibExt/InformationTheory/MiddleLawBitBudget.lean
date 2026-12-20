/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Option
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

/-!
# Endpoint separation with a constrained middle-source reading

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference by event
probabilities. The sharp separation formula with an additional midpoint constraint is local.
-/

@[expose] public section

namespace MathlibExt.InformationTheory.MiddleLawBitBudget
open Finset

private theorem cut {I : Type*} [Fintype I] [Nonempty I] (z w : I → ℝ) (nw : ∀ i, 0 ≤ w i) :
    ∃ j, let lo := ∑ i,if z i<z j then w i else 0
         let hi := ∑ i,if z j<z i then w i else 0
         2*lo ≤ ∑ i,w i ∧ 2*hi ≤ ∑ i,w i := by
  classical
  let T := ∑ i,w i; let F := fun t ↦ ∑ i,if z i≤t then w i else 0
  let S := univ.filter (fun i ↦ T≤2*F (z i))
  obtain ⟨k,_,big⟩ := exists_max_image univ z univ_nonempty
  have m : k∈S := by
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩; simp [F,fun i ↦ big i (mem_univ _),T]
    linarith only [sum_nonneg (s := univ) (fun i _ ↦ nw i)]
  obtain ⟨j,hj,minimal⟩ := exists_min_image S z ⟨k,m⟩
  refine ⟨j,?_,?_⟩
  · let L := univ.filter (fun i ↦ z i<z j)
    by_cases ne : L.Nonempty
    · obtain ⟨k,hk,kl⟩ := exists_max_image L z ne
      have eq (i) : z i<z j ↔ z i≤z k := ⟨fun h ↦ kl i (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun h ↦ h.trans_lt (mem_filter.mp hk).2⟩
      simp only [eq]; by_contra! low
      have ks : k∈S := mem_filter.mpr ⟨mem_univ _,low.le⟩
      exact (mem_filter.mp hk).2.not_ge (minimal k ks)
    · have empty (i) : ¬z i<z j := fun h ↦ ne ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simpa only [ite_eq_right (empty _),sum_const_zero,mul_zero] using
        (sum_nonneg (s := univ) (fun i _ ↦ nw i))
  · have mass : F (z j)+(∑ i,if z j<z i then w i else 0)=T := by
      dsimp [F,T]; rw [←sum_add_distrib]; apply sum_congr rfl; intro i _; split_ifs <;> grind
    have h := (mem_filter.mp hj).2; change _≤T; linarith

private theorem kernel {I : Type*} [Fintype I] [Nonempty I] (a b : I → ℝ) :
    ∃ j : I, ∃ u : I → ℝ, (∀ i,|u i|≤1) ∧ (∑ i,b i*u i)=0 ∧
      ∑ i,a i*u i=∑ i,|a i-(a j/b j)*b i| := by
  classical
  let z := fun i ↦ a i/b i; let w := fun i ↦ |b i|
  obtain ⟨j,med⟩ := cut z w (fun i ↦ abs_nonneg _); let t := z j
  let L := ∑ i,if z i<t then w i else 0; let H := ∑ i,if t<z i then w i else 0
  let E := ∑ i,if z i=t then w i else 0
  have mass : L+H+E=∑ i,w i := by
    dsimp only [L,H,E]; rw [←sum_add_distrib,←sum_add_distrib]; apply sum_congr rfl
    intro i _; split_ifs <;> grind
  change 2*L≤_ ∧ 2*H≤_ at med
  have ep : 0≤E := sum_nonneg (fun i _ ↦ by split_ifs <;> first | exact le_rfl | exact abs_nonneg _)
  let c := (L-H)/E
  have lim : |c|≤1 ∧ E*c=L-H := by
    by_cases zero : E=0
    · simp [c,zero]; linarith only [mass,med.1,med.2,zero]
    · have pe := lt_of_le_of_ne ep (Ne.symm zero)
      exact ⟨abs_le.mpr ⟨(le_div_iff₀ pe).2 (by linarith only [mass,med.1,med.2]),
        (div_le_iff₀ pe).2 (by linarith only [mass,med.1,med.2])⟩,by dsimp [c]; field_simp⟩
  let v := fun i ↦ if z i<t then (-1:ℝ) else if t<z i then 1 else c
  let u := fun i ↦ if b i=0 then Real.sign (a i) else Real.sign (b i)*v i
  have bounded (i) : |u i|≤1 := by
    dsimp [u,v,Real.sign]; split_ifs <;> simp_all
  have cost (i) : b i*u i=w i*v i := by
    by_cases zero : b i=0
    · simp [u,w,zero]
    · rcases lt_or_gt_of_ne zero with neg|pos
      · simp [u,w,Real.sign_of_neg neg,zero,abs_of_neg neg]
      · simp [u,w,Real.sign_of_pos pos,zero,abs_of_pos pos]
  have balance : ∑ i,b i*u i=0 := by
    simp only [cost]; have pts (i) : w i*v i= -(if z i<t then w i else 0)+
        (if t<z i then w i else 0)+(if z i=t then w i else 0)*c := by
      dsimp [v]; split_ifs <;> grind
    simp only [pts,sum_add_distrib,sum_neg_distrib,←sum_mul]; change -L+H+E*c=0; rw [lim.2]; ring
  have gain (i) : (a i-t*b i)*u i=|a i-t*b i| := by
    by_cases zero : b i=0
    · simp only [u,zero,ite_true,mul_zero,sub_zero]
      dsimp [Real.sign]
      split_ifs <;> grind [abs_of_pos,abs_of_neg]
    · have e : a i-t*b i=(z i-t)*b i := by dsimp [z]; field_simp
      rw [e,mul_assoc,cost,abs_mul]; dsimp [v,w]; split_ifs with h k
      · rw [abs_of_neg (sub_neg.mpr h)]; ring
      · rw [abs_of_pos (sub_pos.mpr k)]; ring
      · have eq : z i=t := by linarith
        rw [eq,sub_self,abs_zero,zero_mul,zero_mul]
  refine ⟨j,u,bounded,balance,?_⟩
  calc
    _ = (∑ i,(a i-t*b i)*u i)+t*(∑ i,b i*u i) := by
      rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro _ _; ring
    _ = _ := by simp only [gain,balance,mul_zero,add_zero]; rfl

/-- **Sharp binary separation of two endpoints when a third source must read near their midpoint.**
Three laws $p,r,q$ on a finite labeled alphabet share one randomized sign reader. Its
conditional mean $f_i$ may be any number from minus one to one. Write $a=p-q$ and
$b=2r-p-q$. The middle reading may differ from the average of the endpoint readings
by at most $e/2$, where $e>0$. The greatest signed endpoint gap is the minimum, over
real prices $t$, of the sum of $|a_i-tb_i|$ plus $e|t|$. Both extrema are attained,
and a minimizing price can be chosen among zero and the finitely many $a_i/b_i$ for
nonzero $b_i$. The formulas also apply to unnormalized real rows. This is a single
shared reader, not a separately chosen binary comparison for each source pair.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
Foundations and Trends in Theoretical Computer Science 7(1–3) (2011), 1–336,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan defines statistical difference by event
probabilities. The common binary reader with a middle-source tolerance is optimized here. -/
theorem frontier {I : Type*} [Fintype I] (p r q : I → ℝ) (e : ℝ) (ep : 0 < e) :
    let a := fun i ↦ p i-q i; let b := fun i ↦ 2*r i-p i-q i
    let cost := fun t ↦ (∑ i,|a i-t*b i|)+e*|t|
    let fits := fun (f : I → ℝ) ↦ (∀ i,|f i|≤1) ∧ |∑ i,b i*f i|≤e
    ∃ t : ℝ, (t=0 ∨ ∃ i,b i≠0 ∧ t=a i/b i) ∧ (∀ s,cost t≤cost s) ∧
      ∃ f, fits f ∧ (∑ i,a i*f i)=cost t ∧ ∀ g,fits g → (∑ i,a i*g i)≤cost t := by
  classical
  intro a b cost fits
  let A : Option I → ℝ := Option.elim' 0 a; let B : Option I → ℝ := Option.elim' e b
  obtain ⟨j,u,bound,bal,gain⟩ := kernel A B; let t := A j/B j
  let f := fun i ↦ u (some i)
  have use : fits f := by
    refine ⟨fun i ↦ bound (some i),?_⟩; rw [Fintype.sum_option] at bal
    change e*u none+(∑ i,b i*f i)=0 at bal
    rw [show (∑ i,b i*f i)= -(e*u none) by linarith only [bal],abs_neg,abs_mul,abs_of_pos ep]
    nlinarith [mul_le_mul_of_nonneg_left (bound none) ep.le]
  have val : (∑ i,a i*f i)=cost t := by
    rw [Fintype.sum_option,Fintype.sum_option] at gain
    change 0*u none+(∑ i,a i*f i)=|0-t*e|+∑ i,|a i-t*b i| at gain
    simpa [cost,abs_mul,abs_of_pos ep,mul_comm,add_comm] using gain
  have dual (g) (ok : fits g) (s : ℝ) : (∑ i,a i*g i)≤cost s := by
    have cell (i) : (a i-s*b i)*g i≤|a i-s*b i| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (ok.1 i))
    have extra : s*(∑ i,b i*g i)≤e*|s| := (le_abs_self _).trans (by
      rw [abs_mul,mul_comm e]; exact mul_le_mul_of_nonneg_left ok.2 (abs_nonneg _))
    calc
      _ = (∑ i,(a i-s*b i)*g i)+s*(∑ i,b i*g i) := by
        rw [mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro _ _
        ring
      _ ≤ _ := add_le_add (sum_le_sum (fun i _ ↦ cell i)) extra
  refine ⟨t,?_,fun s ↦ val ▸ dual f use s,f,use,val,fun g ok ↦ dual g ok t⟩
  cases j with
  | none => left; simp [t,A,B]
  | some i => by_cases z : b i=0
              · left; simp [t,A,B,z]
              · exact Or.inr ⟨i,z,rfl⟩

end MathlibExt.InformationTheory.MiddleLawBitBudget
