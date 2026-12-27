/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Guessing power of a bounded disclosure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173; §6.4, Problem 6.7, pp. 206–207. Vadhan asks about average
min-entropy. This optimum over arbitrary bounded-alphabet disclosures is derived here as a
one-guess statement, not as a fixed-channel entropy identity.
-/

@[expose] public section
namespace MathlibExt.Probability.BoundedLabelGuessingFrontier
open Finset
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I]

/-- **Success after randomized disclosure.** For a hidden atom $i$, a disclosure table
gives probabilities of each finite label. Decode one guess per label and add the joint mass
of correct guesses. No posterior normalization is needed for labels of mass zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173; §6.4, Problem 6.7, pp. 206–207. Vadhan asks about conditional
min-entropy and guessing an atom. This notation makes the disclosure alphabet a design parameter.
-/
noncomputable def success (p : I → ℝ) (q : I → L → ℝ) (d : L → I) :=
  ∑ i, p i*∑ l, if d l=i then q i l else 0

/-- **The decoder image bounds success, with a sharp equality test.** For finite hidden
atoms and labels, nonnegative atom weights and a row-stochastic disclosure table, guessing
can succeed only on atoms named by the decoder. It captures the whole image mass exactly
when each positive-weight atom in that image always emits labels decoded back to itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173; §6.4, Problem 6.7, pp. 206–207. The source poses average
min-entropy questions for given observations. This fixed-decoder image certificate is derived
here. -/
theorem imageBound (p : I → ℝ) (q : I → L → ℝ) (d : L → I) (hp : ∀ i, 0 ≤ p i)
    (nn : ∀ i l, 0 ≤ q i l) (row : ∀ i, ∑ l, q i l = 1) :
    let U := univ.image d; let hit := fun i ↦ ∑ l, if d l=i then q i l else 0
    success p q d ≤ ∑ i ∈ U,p i ∧ (success p q d = ∑ i ∈ U,p i ↔ ∀ i ∈ U, 0 < p i → hit i=1) := by
  classical
  intro U hit
  have le i : hit i ≤ 1 := by rw [← row i]; apply sum_le_sum; intro l _; split_ifs <;> simp [nn]
  have miss i (hi : i ∉ U) : hit i=0 := by
    apply sum_eq_zero; intro l _; exact ite_eq_right fun e ↦ hi (mem_image.mpr ⟨l,mem_univ _,e⟩)
  have eq : success p q d=∑ i ∈ U,p i*hit i := by
    unfold success; symm; exact sum_subset (subset_univ _) fun i _ hi ↦ by
      change p i*hit i=0; rw [miss i hi,mul_zero]
  rw [eq]; have bound i (_ : i ∈ U) : p i*hit i ≤ p i := mul_le_of_le_one_right (hp i) (le i)
  refine ⟨sum_le_sum bound,?_⟩; rw [sum_eq_sum_iff_of_le bound]; constructor
  · intro h i hi pos; exact (mul_left_cancel₀ pos.ne') (by simpa using h i hi : p i*hit i=p i*1)
  · intro h i hi; by_cases z : p i=0
    · simp [z]
    · rw [h i hi ((hp i).lt_of_ne (Ne.symm z)),mul_one]

/-- **Exact power of a bounded label.** With nonempty finite atom and label alphabets and
nonnegative atom weights, maximize total correct-guess mass over all disclosures and one-guess
decoders. The optimum equals the mass of a heaviest atom subset having at most as many
members as there are labels. A deterministic encoding and decoding attains it, hence private
randomness in the disclosure cannot improve the optimum. Unit total weight gives the usual
probability reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173; §6.4, Problem 6.7, pp. 206–207. Problem 6.7 treats guessing with
side information. The optimal value when the releasing channel may be designed is derived here.
-/
theorem frontier [Nonempty I] [Nonempty L] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ T : Finset I, T.card ≤ Fintype.card L ∧
      (∀ U : Finset I, U.card ≤ Fintype.card L → (∑ i ∈ U,p i) ≤ ∑ i ∈ T,p i) ∧
      (∀ (q : I → L → ℝ) (d : L → I), (∀ i l, 0 ≤ q i l) → (∀ i, ∑ l,q i l=1) →
        success p q d ≤ ∑ i ∈ T,p i) ∧
      ∃ (enc : I → L) (dec : L → I), (∑ i, if dec (enc i)=i then p i else 0) = ∑ i ∈ T,p i := by
  classical
  let C := univ.filter (fun t : Finset I ↦ t.card ≤ Fintype.card L)
  obtain ⟨T,ht,mx⟩ := C.exists_max_image (fun t ↦ ∑ i ∈ t,p i) ⟨∅,by simp [C]⟩
  have cap := (mem_filter.mp ht).2
  have top U (h : U.card ≤ Fintype.card L) := mx U (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨T,cap,top,?_,?_⟩
  · intro q d nn row
    exact (imageBound p q d hp nn row).1.trans (top _
      (by simpa using card_image_le (s := univ) (f := d)))
  · obtain ⟨e : T ↪ L⟩ :=
      (Function.Embedding.nonempty_iff_card_le (α := ↥T) (β := L)).mpr (by simpa using cap)
    let enc i := if hi : i ∈ T then e ⟨i,hi⟩ else Classical.arbitrary L
    let dec l := if h : ∃ t, e t=l then (Classical.choose h).val else Classical.arbitrary I
    have good i (hi : i ∈ T) : dec (enc i)=i := by
      have a : ∃ t, e t=e ⟨i,hi⟩ := ⟨_,rfl⟩; simp only [dec,enc,dite_eq_left hi,dite_eq_left a]
      exact congrArg Subtype.val (e.injective (Classical.choose_spec a))
    let U := univ.filter fun i ↦ dec (enc i)=i
    have sub : T ⊆ U := fun i h ↦ mem_filter.mpr ⟨mem_univ _,good i h⟩
    have name : U ⊆ univ.image dec := fun i h ↦ mem_image.mpr ⟨enc i,mem_univ _,(mem_filter.mp h).2⟩
    refine ⟨enc,dec,?_⟩; rw [← sum_filter]
    exact le_antisymm (top U ((card_le_card name).trans
      (by simpa using card_image_le (s := univ) (f := dec))))
      (sum_le_sum_of_subset_of_nonneg sub fun i _ _ ↦ hp i)

end MathlibExt.Probability.BoundedLabelGuessingFrontier
