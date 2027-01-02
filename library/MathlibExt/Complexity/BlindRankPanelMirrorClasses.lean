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

private theorem extractRankAtom {I : Type} [Fintype I] (a b d : I → ℝ) (i : I)
    (h : ∀ k < 2 * Fintype.card I, (∑ j, d j * ((a j) ^ k + (b j) ^ k)) = 0) :
    (∑ j, if a j = a i then d j else 0) + (∑ j, if b j = a i then d j else 0) = 0 := by
  classical
  let T : Finset ℝ := univ.image a ∪ univ.image b; let t := a i
  have atA j : a j∈T := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have atB j : b j∈T := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have card : T.card≤2*Fintype.card I := by
    have ha : ((univ : Finset I).image a).card≤Fintype.card I := card_image_le
    have hb : ((univ : Finset I).image b).card≤Fintype.card I := card_image_le
    exact (card_union_le ..).trans (by simpa only [two_mul] using add_le_add ha hb)
  let P := fun (S : Finset ℝ) (x : ℝ) => ∏ v∈S,(x-v)
  have go (S : Finset ℝ) k (le : k+S.card<2*Fintype.card I) :
      (∑ j,d j*((a j)^k*P S (a j)+(b j)^k*P S (b j)))=0 := by
    induction S using Finset.induction_on generalizing k with
    | empty => simpa [P] using h _ (by simpa using le)
    | insert c S nc ih =>
      rw [card_insert_of_notMem nc] at le
      have expand j : d j*((a j)^k*P (insert c S) (a j)+(b j)^k*P (insert c S) (b j))=
          d j*((a j)^(k+1)*P S (a j)+(b j)^(k+1)*P S (b j))-
            c*(d j*((a j)^k*P S (a j)+(b j)^k*P S (b j))) := by
        simp only [P,prod_insert nc,pow_succ]; ring
      simp_rw [expand]; rw [sum_sub_distrib,←mul_sum,ih _ (by omega),ih _ (by omega)]; ring
  let S := T.erase t; have size : S.card<T.card := card_erase_lt_of_mem (atA i)
  have eval (x : ℝ) (hx : x∈T) : P S x=if x=t then P S t else 0 := by
    split_ifs with eq; · rw [eq]
    exact prod_eq_zero (mem_erase.mpr ⟨eq,hx⟩) (sub_self x)
  have nz : P S t≠0 := prod_ne_zero_iff.mpr fun v hv => sub_ne_zero.mpr (mem_erase.mp hv).1.symm
  have eq := go S 0 (by omega); simp only [pow_zero,one_mul] at eq
  have one j (x : ℝ) (hx : x∈T) : d j*P S x=(if x=t then d j else 0)*P S t := by
    rw [eval _ hx]; split_ifs <;> ring
  simp_rw [mul_add,one _ _ (atA _),one _ _ (atB _)] at eq
  rw [sum_add_distrib,←sum_mul,←sum_mul,←add_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_right nz

/-- **Outside-rank readings hide a challenger transfer only between whole mirror cells.**
For a finite ordered set of challenger cells, let $a_i$ be the chance that a rival is strictly
lower and $b_i$ the chance it is strictly higher. The first array increases strictly and the
second decreases strictly. Given challenger cell $i$, draw rivals independently with the
stated lower and upper probabilities $a_i,b_i$. Keep only whether the challenger is outside
their entire range, forgetting on which side. Include twice the total mass at size zero.
Two challenger profiles agree through sizes below twice the cell count exactly when every
changed weight has an opposite change in a cell with both endpoint readings interchanged.
Reflection of just one endpoint does not suffice. The equivalence applies to arbitrary real
weight and endpoint arrays with those strict orderings, including probability laws.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, specifies independent sampling on a finite
positive alphabet. The direction-blind challenger identification is proved here. -/
theorem blind_rank_panel_mirror_classes {I : Type} [LinearOrder I] [Fintype I]
    (a b : I → ℝ) (inc : StrictMono a) (dec : StrictAnti b) (p q : I → ℝ) :
    let R := fun (w : I → ℝ) (k : ℕ) => ∑ i,w i*((a i)^k+(b i)^k)
    (∀ k<2*Fintype.card I,R p k=R q k) ↔
      ∀ i,p i=q i ∨ ∃ j,b j=a i ∧ a j=b i ∧ p i+p j=q i+q j := by
  classical
  intro R; let d := fun i => p i-q i
  constructor
  · intro same
    have mom k (hk : k<2*Fintype.card I) : (∑ i,d i*((a i)^k+(b i)^k))=0 := by
      dsimp only [d]; simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr (same _ hk)
    have mate i (live : d i≠0) : ∃ j,b j=a i ∧ d j= -d i := by
      have eq := extractRankAtom a b d i mom
      simp only [inc.injective.eq_iff, sum_ite_eq', mem_univ, ite_true] at eq
      by_cases hit : ∃ j,b j=a i
      · obtain ⟨j,hj⟩ := hit; refine ⟨j,hj,?_⟩
        have t : (∑ u,if b u=a i then d u else 0)=d j := by simp [←hj,dec.injective.eq_iff]
        rw [t] at eq; linarith only [eq]
      · have t : (∑ u,if b u=a i then d u else 0)=0 := sum_eq_zero fun u _ => ite_eq_right
          (fun h => hit ⟨u,h⟩)
        rw [t,add_zero] at eq; exact (live eq).elim
    let S := {i : I // d i≠0}
    let f : S → S := fun i => ⟨Classical.choose (mate i.val i.property),by
      rw [(Classical.choose_spec (mate i.val i.property)).2]; exact neg_ne_zero.mpr i.property⟩
    have step (i : S) : b (f i).val=a i.val ∧ d (f i).val= -d i.val := Classical.choose_spec
      (mate i.val i.property)
    have anti : StrictAnti f := by
      intro i j ij; by_contra! le; have e : b (f j).val≤b (f i).val := dec.antitone le
      rw [(step i).1,(step j).1] at e; exact (inc ij).not_ge e
    have id (i : S) : f (f i)=i := congrFun (anti.comp anti).eq_id i
    intro i; by_cases eq : d i=0; · exact Or.inl (sub_eq_zero.mp eq)
    let x : S := ⟨i,eq⟩; have both := (step (f x)).1; rw [id] at both
    refine Or.inr ⟨(f x).val,(step x).1,both.symm,?_⟩
    have h := (step x).2; change p (f x).val-q (f x).val= -(p i-q i) at h; linarith only [h]
  · intro same k _
    have mate i (h : d i≠0) : ∃ j,b j=a i ∧ a j=b i ∧ d j= -d i := by
      obtain ⟨j,one,two,sum⟩ := (same i).resolve_left (fun e => h (sub_eq_zero.mpr e))
      exact ⟨j,one,two,by dsimp only [d]; linarith only [sum]⟩
    let f := fun i => if h : d i=0 then i else Classical.choose (mate i h)
    have flip i (hi : d i≠0) : b (f i)=a i ∧ a (f i)=b i ∧ d (f i)= -d i := by
      dsimp only [f]; rw [dite_eq_right hi]; exact Classical.choose_spec (mate i hi)
    have inv : Function.Involutive f := by
      intro i; by_cases hi : d i=0
      · have e : f i=i := dite_eq_left hi; rw [e,e]
      · have spec := flip i hi; have hj : d (f i)≠0 := spec.2.2 ▸ neg_ne_zero.mpr hi
        apply inc.injective; exact (flip (f i) hj).2.1.trans spec.1
    let E := inv.toPerm f; let g := fun i => d i*((a i)^k+(b i)^k)
    have opposite i : g (E i)= -g i := by
      by_cases hi : d i=0
      · change g (f i)= -g i; rw [show f i=i from dite_eq_left hi]; simp [g,hi]
      · obtain ⟨u,v,z⟩ := flip i hi; change d (f i)*((a (f i))^k+(b (f i))^k)= -g i
        rw [u,v,z]; dsimp only [g]; ring
    have zero := Equiv.sum_comp E g; simp_rw [opposite] at zero; rw [sum_neg_distrib] at zero
    have m : (∑ i,g i)=0 := by linarith only [zero]
    apply sub_eq_zero.mp; dsimp only [g,d] at m; simp_rw [sub_mul,sum_sub_distrib] at m; exact m

end MathlibExt.Probability
