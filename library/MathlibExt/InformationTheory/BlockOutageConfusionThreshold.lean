/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Block outages and residual symbol errors

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, p. 133, and Proposition 5.5 with its proof, p. 134; §5.5, Problem 5.2,
pp. 159–160. Vadhan defines Hamming decoding and asks about concatenating two codes; the counting
argument in the proof of Proposition 5.5 gives the confusion criterion on the surviving positions.
The worst-mask characterization is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BlockOutageConfusionThreshold
open Finset
variable {I J A : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq A]

/-- **Surviving mismatch positions.** In two finite rectangular words ignore all
positions in erased blocks and retain those where the surviving symbols differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, p. 133; §5.5, Problem 5.2, pp. 159–160. Vadhan defines relative
Hamming distance and concatenated words. Here surviving differences are counted without
normalizing. -/
def mismatch (x y : I × J → A) (E : Finset I) :=
  univ.filter fun z ↦ z.1 ∉ E ∧ x z ≠ y z

/-- **Sharp mixed outage and substitution threshold.** Fix any two finite words of
blocks on a common alphabet, and a symbol budget $e$ for each possible sender. For a
known outage mask $E$, a report fits both senders exactly when the surviving distance
is at most $2e$. At fixed outage count, a mask minimizes the surviving distance exactly
when every erased block has at least as many mismatches as every retained block. Ties
may be resolved arbitrarily. Thus the threshold accounts for individual block distances,
not just a uniform inner-code distance bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, p. 133, and Proposition 5.5 with its proof, p. 134; §5.5, Problem 5.2,
pp. 159–160. Vadhan asks for distance bounds under concatenation; the counting argument in the
proof of Proposition 5.5 gives the confusion criterion (the first conjunct) on the surviving
positions. The worst-mask criterion is proved here. -/
theorem threshold (x y : I × J → A) (e : ℕ) :
    let d := fun i ↦ #{j : J | x (i,j) ≠ y (i,j)}
    (∀ E,(∃ r,(mismatch x r E).card≤e ∧ (mismatch y r E).card≤e) ↔
      (mismatch x y E).card≤2*e) ∧ ∀ E : Finset I,
      (∀ T : Finset I,T.card=E.card → (mismatch x y E).card≤(mismatch x y T).card) ↔
        ∀ i ∈ E,∀ j ∉ E,d j ≤ d i := by
  classical
  intro d
  have mass E : (mismatch x y E).card=∑ i ∈ Eᶜ,d i := by
    dsimp only [mismatch,d]; rw [card_filter,Fintype.sum_prod_type]
    rw [show Eᶜ=univ.filter (· ∉ E) by ext; simp,sum_filter]
    apply sum_congr rfl; intro i _; by_cases z : i ∈ E
    · simp [z]
    · rw [ite_eq_left z,card_filter]; apply sum_congr rfl; intro j _
      simp [z]
  constructor
  · intro E; constructor
    · rintro ⟨r,hr,hs⟩
      have sub : mismatch x y E ⊆ mismatch x r E ∪ mismatch y r E := by
        intro z hz; simp only [mismatch,mem_filter,mem_univ,true_and,mem_union] at *; grind
      have bd := (card_le_card sub).trans (card_union_le ..); omega
    · intro size; let S := mismatch x y E
      obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (s := S) (min_le_left S.card e)
      let r := fun z ↦ if z ∈ U then y z else x z
      have left : mismatch x r E=U := by
        ext z; have h (hz : z ∈ U) := mem_filter.mp (sub hz)
        simp only [mismatch,mem_filter,mem_univ,true_and,r]; split_ifs <;> grind
      have right : mismatch y r E=S \ U := by
        ext z; simp only [mismatch,S,mem_filter,mem_univ,true_and,r,mem_sdiff]
        split_ifs <;> grind
      refine ⟨r,?_,?_⟩
      · rw [left,sz]; exact min_le_right ..
      · rw [right,card_sdiff_of_subset sub,sz]; change S.card≤2*e at size; omega
  · intro E; simp_rw [mass]; constructor
    · intro best i hi j hj; let T := insert j (E.erase i)
      have jt : j ∉ E.erase i := fun z ↦ hj (mem_of_mem_erase z)
      have size : T.card=E.card := by dsimp [T]; rw [card_insert_of_notMem jt,card_erase_add_one hi]
      have eq : Tᶜ=insert i (Eᶜ.erase j) := by ext k; simp [T]; grind
      have bound := best T size; rw [eq,sum_insert (by simp [hi])] at bound
      have sum := sum_erase_add (Eᶜ) d (mem_compl.mpr hj); omega
    · intro sorted T equal
      let U := T \ E; let V := E \ T
      have card : U.card=V.card := by
        rw [show U=T \ (T ∩ E) by ext; simp [U],show V=E \ (T ∩ E) by ext; simp [V]]
        rw [card_sdiff_of_subset inter_subset_left,card_sdiff_of_subset inter_subset_right,equal]
      have le : ∑ i ∈ U,d i ≤ ∑ i ∈ V,d i := by
        by_cases empty : V.Nonempty
        · obtain ⟨v,hv,least⟩ := exists_min_image V d empty
          have up := sum_le_sum (s := U)
            (fun u hu ↦ sorted v (mem_sdiff.mp hv).1 u (mem_sdiff.mp hu).2)
          have lo := sum_le_sum (s := V) (fun a ha ↦ least a ha)
          simp only [sum_const,smul_eq_mul,card] at up lo; omega
        · have z := not_nonempty_iff_eq_empty.mp empty
          have u : U=∅ := card_eq_zero.mp (card.trans (z ▸ card_empty))
          simp [z,u]
      let W := Eᶜ ∩ Tᶜ
      have a : Eᶜ=W ∪ U := by ext; simp [W,U]; grind
      have b : Tᶜ=W ∪ V := by ext; simp [W,V]; grind
      have sepU : Disjoint W U := by simp [W,U,disjoint_left]; grind
      have sepV : Disjoint W V := by simp [W,V,disjoint_left]; grind
      rw [a,b,sum_union sepU,sum_union sepV]; omega

end MathlibExt.InformationTheory.BlockOutageConfusionThreshold
