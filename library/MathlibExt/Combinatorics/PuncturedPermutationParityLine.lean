/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Finite permutation laws with two inputs hidden

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, restrictions to several inputs, pp. 72–73; §2.1.1, matchings, pp. 15–16. Vadhan studies
specified input restrictions and bipartite matchings. The incomplete-permutation measurement and
parity classification are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PuncturedPermutationParityLine
open Equiv Equiv.Perm
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Mass of an assignment with the images of two distinct inputs hidden.**
The displayed assignment can be completed directly or by swapping the two missing images.
The labels of the omitted inputs remain known; the unobserved images are not ordered.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, restrictions to several inputs, pp. 72–73; §2.1.1, matchings, p. 15. Vadhan considers
restrictions of maps at specified inputs. This punctured permutation readout is defined here. -/
def readout (w : Perm I → ℝ) (a b : I) (f : Perm I) := w f+w (f*swap a b)

/-- **Hiding two positions leaves just the permutation-sign direction.** On a
finite input set, observing each possible two-position omission identifies a weight table
up to a single scalar times sign. A nonnegative candidate must add a scalar no smaller
than the negative weight of any even assignment and no larger than the weight of any odd
assignment. These bounds suffice. One identity-assignment mass pins down the scalar.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, restrictions to several inputs, pp. 72–73; §2.1.1, matchings, p. 15. Vadhan discusses
partial observations of functions. The permutation completion, parity kernel and nonnegativity
interval are proved here. -/
theorem fibers (u v : Perm I → ℝ) :
    let sg := fun f : Perm I ↦ (((sign f : ℤˣ) : ℤ) : ℝ)
    let eq := ∀ a b,a ≠ b → readout u a b=readout v a b
    (∀ (a b : I) (f g : Perm I),a ≠ b →
      ((∀ i,i ≠ a → i ≠ b → g i=f i) ↔ g=f ∨ g=f*swap a b)) ∧
      (eq ↔ ∃ t : ℝ,∀ f,v f=u f+t*sg f) ∧
      (∀ t : ℝ,(∀ f,0 ≤ u f+t*sg f) ↔
        (∀ f,sign f=1 → -u f ≤ t) ∧ ∀ f,sign f= -1 → t ≤ u f) ∧
      (eq → u 1=v 1 → u=v) := by
  classical
  intro sg eq
  have odd f (a b : I) (ne : a ≠ b) : sg (f*swap a b)= -sg f := by
    simp [sg,map_mul,sign_swap ne]
  have kernel : eq ↔ ∃ t : ℝ,∀ f,v f=u f+t*sg f := by
    constructor
    · intro same; refine ⟨v 1-u 1,?_⟩; intro f
      induction f using swap_induction_on' with
      | one => simp [sg]
      | mul_swap f a b ne ih =>
        have e := congrFun (same a b ne) f; dsimp only [readout] at e; rw [odd _ _ _ ne]
        linarith only [e,ih]
    · rintro ⟨t,h⟩ a b ne; funext f; dsimp [readout]; rw [h,h,odd _ _ _ ne]; ring
  refine ⟨?_,kernel,?_,?_⟩
  · intro a b f g ne; constructor
    · intro obs
      have pair i (mem : i=a ∨ i=b) : g i=f a ∨ g i=f b := by
        let j := f.symm (g i); have hit : f j=g i := f.apply_symm_apply _
        by_cases l : j=a; · left; rw [← hit,l]
        by_cases r : j=b; · right; rw [← hit,r]
        have ji := g.injective ((obs j l r).trans hit); rcases mem with e|e <;> grind
      rcases pair a (Or.inl rfl) with h|h
      · left; ext i; by_cases ia : i=a; · simpa [ia] using h
        by_cases ib : i=b
        · subst i; rcases pair b (Or.inr rfl) with z|z
          · exact (ne (g.injective (h.trans z.symm))).elim
          · exact z
        exact obs i ia ib
      · right; ext i; by_cases ia : i=a; · subst i; simpa using h
        by_cases ib : i=b; · subst i; rcases pair b (Or.inr rfl) with z|z; · simpa using z
                             exact (ne (g.injective (h.trans z.symm))).elim
        simpa [swap_apply_of_ne_of_ne ia ib] using obs i ia ib
    · rintro (rfl|rfl) i ia ib; · rfl
      simp [swap_apply_of_ne_of_ne ia ib]
  · intro t; constructor
    · intro h; constructor <;> intro f e <;> have k := h f <;> simp [sg,e] at k <;> linarith
    · rintro ⟨p,n⟩ f; rcases Int.units_eq_one_or (sign f) with e|e
      · have z := p f e; simp [sg,e]; linarith
      · have z := n f e; simp [sg,e]; linarith
  · intro h id; obtain ⟨t,vv⟩ := kernel.mp h
    have z : v 1=u 1+t := by simpa [sg] using vv 1
    have zero : t=0 := by linarith only [z,id]
    funext f; simpa [zero] using (vv f).symm

end MathlibExt.Combinatorics.PuncturedPermutationParityLine
