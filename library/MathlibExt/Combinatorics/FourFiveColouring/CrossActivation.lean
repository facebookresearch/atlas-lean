/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GroupedMoment
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A pair of *distinct* activations, one on each side of a row. Membership of a label
on both sides is permitted; the diagonal is explicitly removed before taking moments. -/

@[expose] public section

namespace FourFiveColouring

namespace CrossActivation

open Finset GroupedMoment

/-- **Distinct hits from two sets.** Take all unordered pairs $\{x,y\}$ with $x\in A$, $y\in B$
and $x\ne y$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def pairs {E : Type*} [DecidableEq E] (A B : Finset E) : Finset (Finset E) :=
  ((A ×ˢ B).filter fun p => p.1 ≠ p.2).image fun p => {p.1, p.2}

/-- **Membership of a cross-activation pair.** A set $S$ belongs to the cross-pair family exactly
when $S=\{x,y\}$ for some $x\in A$, $y\in B$ with $x\ne y$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mem_pairs {E : Type*} [DecidableEq E] {A B S : Finset E} :
    S ∈ pairs A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ≠ y ∧ {x,y} = S := by
  simp only [pairs,mem_image,mem_filter,mem_product,Prod.exists]
  aesop

private theorem at_one {E : Type*} [DecidableEq E] (A B : Finset E) (x : E) :
    ((pairs A B).filter (fun S => x ∈ S)).card ≤
      (if x ∈ A then B.card else 0) + (if x ∈ B then A.card else 0) := by
  let l := if x ∈ A then B.image (fun z => ({x,z} : Finset E)) else ∅
  let r := if x ∈ B then A.image (fun z => ({z,x} : Finset E)) else ∅
  have sub : (pairs A B).filter (fun S => x ∈ S) ⊆ l ∪ r := by
    intro S h
    obtain ⟨hf,hx⟩ := mem_filter.mp h
    obtain ⟨g,hg,b,hb,_,rfl⟩ := mem_pairs.mp hf
    rcases mem_insert.mp hx with h | h
    · subst x
      exact mem_union_left _ (by
        simpa [l,hg] using mem_image_of_mem (fun z => ({g,z} : Finset E)) hb)
    · have eq : x = b := mem_singleton.mp h
      subst x
      exact mem_union_right _ (by
        simpa [r,hb] using mem_image_of_mem (fun z => ({z,b} : Finset E)) hg)
  refine (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ?_ ?_))
  · by_cases h : x ∈ A <;> simp only [l,h,ite_true,ite_false,card_empty] <;>
      first | exact card_image_le | rfl
  · by_cases h : x ∈ B <;> simp only [r,h,ite_true,ite_false,card_empty] <;>
      first | exact card_image_le | rfl

/-- **Upper tail for activations in two families.** Suppose paired rows $A_i,B_i$ have sizes at
most $m,d$ and column counts at most $G,P$ respectively. Under a nonnegative finite law with
inclusion masses $q^{|T|}$, $q\geq0$, the total number of activated cross-pairs over the rows
exceeds or equals the degree-two cutoff with budgets $|J|mdq^2$ and $q(dG+mP)+2G$ with mass at
most $4^{-r}$ at order $r$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {E ι Ω : Type*} [DecidableEq E] [Fintype Ω] (J : Finset ι) (A B : ι → Finset E)
    {m d G P : ℕ} (hA : ∀ i ∈ J, (A i).card ≤ m) (hB : ∀ i ∈ J, (B i).card ≤ d)
    (hG : ∀ x, (J.filter (fun i => x ∈ A i)).card ≤ G)
    (hP : ∀ x, (J.filter (fun i => x ∈ B i)).card ≤ P)
    (X : Ω → Finset E) (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q)
    (law : ∀ T : Finset E, (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card) (r : ℕ) :
    let F := fun i => pairs (A i) (B i)
    (∑ ω, if cutoff 2 r (J.card * (m : ℝ) * d * q ^ 2)
        (q * ((d*G + m*P : ℕ) : ℝ) + 2 * G) ≤ count J F (fun _ => 1) (X ω) then w ω else 0) ≤
      (1 / 4 : ℝ) ^ r := by
  classical
  intro F
  have uni (i : ι) (_ : i ∈ J) (S : Finset E) (hs : S ∈ F i) : S.card = 2 := by
    obtain ⟨x,_,y,_,hne,rfl⟩ := mem_pairs.mp hs
    exact card_pair hne
  have nn : 0 ≤ q * ((d*G + m*P : ℕ) : ℝ) := mul_nonneg hq (Nat.cast_nonneg _)
  apply GroupedMoment.tail J F _ (fun _ _ => zero_le_one) uni X w hw hq (by positivity)
    (by positivity) law
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [linkMass,empty_subset,filter_true,one_mul]
    have h (i : ι) (hi : i ∈ J) : (F i).card ≤ m*d :=
      (card_image_le.trans (card_filter_le ..)).trans ((card_product ..).le.trans
        (Nat.mul_le_mul (hA i hi) (hB i hi)))
    have hh := sum_le_sum h
    simp only [sum_const,smul_eq_mul] at hh
    exact_mod_cast hh.trans_eq (Nat.mul_assoc ..).symm
  · intro T ht h2
    have hpos := card_pos.mpr ht
    rcases (show T.card = 1 ∨ T.card = 2 by omega) with h | h
    · obtain ⟨x,rfl⟩ := card_eq_one.mp h
      simp only [linkMass,singleton_subset_iff,one_mul,card_singleton,Nat.reduceSub,pow_one]
      have h (i : ι) (hi : i ∈ J) : ((F i).filter (x ∈ ·)).card ≤
          (if x ∈ A i then d else 0) + (if x ∈ B i then m else 0) := by
        refine (at_one _ _ _).trans (Nat.add_le_add ?_ ?_)
        · split <;> first | exact hB i hi | rfl
        · split <;> first | exact hA i hi | rfl
      have sum := sum_le_sum h
      simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at sum
      have total := sum.trans (Nat.add_le_add (Nat.mul_le_mul_right d (hG x))
        (Nat.mul_le_mul_right m (hP x)))
      have tr : (∑ i ∈ J, (((F i).filter (x ∈ ·)).card : ℝ)) ≤ ((d*G + m*P : ℕ) : ℝ) := by
        exact_mod_cast total.trans_eq (by ring)
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left tr hq).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp h
      have row (i : ι) (hi : i ∈ J) : ((F i).filter ({x,y} ⊆ ·)).card ≤
          (if x ∈ A i then 1 else 0) + (if y ∈ A i then 1 else 0) := by
        let L := (F i).filter ({x,y} ⊆ ·)
        by_cases hh : L.Nonempty
        · obtain ⟨S,hs⟩ := hh
          have eq {U : Finset E} (hh : U ∈ L) : U = {x,y} :=
            (eq_of_subset_of_card_le (mem_filter.mp hh).2
              (by rw [uni _ hi _ (mem_filter.mp hh).1,card_pair ne])).symm
          have sz : L.card ≤ 1 := card_le_one.mpr (fun a ha b hb => (eq ha).trans (eq hb).symm)
          obtain ⟨g,hg,b,_,_,heq⟩ := mem_pairs.mp (mem_filter.mp hs).1
          have hg' : g ∈ ({x,y} : Finset E) := (heq.trans (eq hs)) ▸ mem_insert_self ..
          apply sz.trans
          rcases mem_insert.mp hg' with hgx | hgy
          · have hx : x ∈ A i := hgx ▸ hg
            simp [hx]
          · have hy : y ∈ A i := mem_singleton.mp hgy ▸ hg
            simp [hy]
        · change L.card ≤ _
          rw [not_nonempty_iff_eq_empty.mp hh,card_empty]; exact Nat.zero_le _
      have hh := sum_le_sum row
      simp only [sum_add_distrib,sum_boole,Nat.cast_id] at hh
      have total := hh.trans (Nat.add_le_add (hG x) (hG y))
      simp only [linkMass,one_mul,card_pair ne,Nat.sub_self,pow_zero,mul_one]
      exact (show (∑ i ∈ J, (((F i).filter ({x,y} ⊆ ·)).card : ℝ)) ≤ 2 * (G : ℝ) by
        exact_mod_cast total.trans_eq (two_mul G).symm).trans (le_add_of_nonneg_left nn)

end CrossActivation

attribute [inherit_doc CrossActivation.pairs] CrossActivation.pairs.eq_1

end FourFiveColouring
