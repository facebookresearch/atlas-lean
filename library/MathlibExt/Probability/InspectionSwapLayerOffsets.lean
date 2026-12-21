/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Priority-swap contrasts in early-stop inspection

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, ordered first-witness events, pp. 29–30; §2.3.1, sampling, p. 24. Vadhan uses ordered
first witnesses and finite expectations. This file defines the inspection bill and characterizes
the differences between tables with the same swap contrasts.
-/

@[expose] public section
namespace MathlibExt.Probability.InspectionSwapLayerOffsets
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Remaining mean inspection cost after a specified prefix.** The table $F(S)$
is the chance that all labels in $S$ pass. Inspect the remaining labels in the supplied order
at unit cost until a failure occurs. Each inspected position costs its prefix survival mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, ordered first-witness events, pp. 29–30; §2.3.1, sampling, p. 24. Vadhan uses ordered
first-witness events. The early-stop inspection cost is defined here. -/
def bill (F : Finset I → ℝ) (S : Finset I) : List I → ℝ
  | [] => 0
  | i::l => F S+bill F (insert i S) l

private theorem exchange (d : Finset I → ℝ)
    (adj : ∀ S a b, a ∉ S → b ∉ S → a ≠ b → d (insert a S) = d (insert b S))
    (A B : Finset I) (size : A.card = B.card) : d A=d B := by
  classical
  have go k : ∀ X : Finset I,(X\B).card=k → X.card=B.card → d X=d B := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro X num same; by_cases eq : X=B; · rw [eq]
      have nx : ¬X⊆B := fun sub ↦ eq (eq_of_subset_of_card_le sub same.ge)
      have nb : ¬B⊆X := fun sub ↦ eq (eq_of_subset_of_card_le sub same.le).symm
      obtain ⟨a,ax,ab⟩ := not_subset.mp nx; obtain ⟨b,bb,bx⟩ := not_subset.mp nb
      let Y := insert b (X.erase a); have ne : a ≠ b := fun h ↦ bx (h ▸ ax)
      have be : b∉X.erase a := fun h ↦ bx (mem_of_mem_erase h)
      have si : Y.card=B.card := by
        dsimp [Y]; rw [card_insert_of_notMem be,card_erase_of_mem ax]
        have := card_pos.mpr ⟨a,ax⟩; omega
      have diff : Y\B=(X\B).erase a := by ext i; simp [Y]; grind
      have less : (Y\B).card < k := by
        rw [diff,card_erase_of_mem (mem_sdiff.mpr ⟨ax,ab⟩),← num]
        have := card_pos.mpr ⟨a,mem_sdiff.mpr ⟨ax,ab⟩⟩; omega
      have move := adj (X.erase a) a b (by simp) be ne
      rw [insert_erase ax] at move; exact move.trans (ih _ less Y rfl si)
  exact go _ A rfl size

/-- **Swap contrasts identify joint survival up to one offset on each size layer.**
Take two survival tables on a finite inspection alphabet. For every earlier set and two
new, distinct labels, measure the difference of the bills with their order reversed. It
does not depend on the common suffix. Equal contrasts are equivalent to equal differences
between tables at any two sets of equal size. Equivalently their difference is a function
only of cardinality. Absolute readings on one representative per size remove this ambiguity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, ordered first-witness events, pp. 29–30; §2.3.1, sampling, p. 24. Vadhan uses the order
of clauses to choose a witness. The priority-cost contrasts and the exact layer ambiguity are
proved here. -/
theorem fibers [Fintype I] (F G : Finset I → ℝ) :
    let swapCost := fun H S a b l ↦ bill H S (a::b::l)-bill H S (b::a::l)
    (∀ S a b l,swapCost F S a b l=F (insert a S)-F (insert b S)) ∧
      ((∀ S a b l,a∉S → b∉S → a≠b → swapCost F S a b l=swapCost G S a b l) ↔
        ∃ h : ℕ → ℝ,∀ S,F S-G S=h S.card) ∧
      (∀ h : ℕ → ℝ,(∀ S,F S-G S=h S.card) →
        (∀ k,k ≤ Fintype.card I → ∃ S : Finset I,S.card=k ∧ F S=G S) → F=G) := by
  classical
  intro swapCost
  have formula H S a b l : swapCost H S a b l=H (insert a S)-H (insert b S) := by
    dsimp [swapCost,bill]; rw [insert_comm b a S]; ring
  refine ⟨formula F,⟨?_,?_⟩,?_⟩
  · intro same; let d := fun S ↦ F S-G S
    have adj S a b (na : a∉S) (nb : b∉S) (ne : a≠b) : d (insert a S)=d (insert b S) := by
      have h := same S a b [] na nb ne; rw [formula,formula] at h; dsimp [d]; linarith
    let rep := fun k ↦ if h : ∃ S : Finset I,S.card=k then h.choose else ∅
    refine ⟨fun k ↦ d (rep k),?_⟩; intro S; apply exchange d adj
    have h : ∃ T : Finset I,T.card=S.card := ⟨S,rfl⟩
    dsimp only [rep]; rw [dite_eq_left h]; exact h.choose_spec.symm
  · rintro ⟨h,layer⟩ S a b l na nb _; rw [formula,formula]
    have u := layer (insert a S); have v := layer (insert b S)
    rw [card_insert_of_notMem na] at u; rw [card_insert_of_notMem nb] at v; linarith only [u,v]
  · intro h layer abs; funext S; obtain ⟨T,card,eq⟩ := abs S.card (card_le_univ _)
    have a := layer S; have b := layer T; rw [card,eq,sub_self] at b; linarith only [a,b]

end MathlibExt.Probability.InspectionSwapLayerOffsets
