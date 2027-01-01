/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifying an unequal mixture of two cuts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts and crossing probabilities, pp. 31–32. Vadhan uses random colorings to score
cut edges. Identification of two latent cuts from pairwise crossing rates is proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.UnequalTwoCutMixtureFibers

/-- **Pair separation in a mixture of two binary colorings.** The first cut is sampled
with probability $r$ and the second with probability $1-r$. A run chooses one coloring
for all vertices, and reports only whether the named endpoints are separated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts and crossing probabilities, pp. 31–32. Vadhan evaluates crossing
probabilities under random colorings. The two-cut mixture readout is defined here. -/
def crossing {I : Type*} (r : ℝ) (a b : I → Bool) (i j : I) :=
  (if a i=a j then 0 else r)+(if b i=b j then 0 else 1-r)

/-- **An unequal two-cut mixture has independent color complements as its only ambiguity.**
Both model weights lie strictly between zero and one half for the first cut. Assume the
reference realizes an edge on which just that cut changes (in particular, four realized
membership patterns suffice). The complete crossing table identifies the light weight and
the two colorings up to flipping each whole coloring. A balanced mixture on the full square
is unchanged on swapping axes even though the first coloring is not a complement or a copy
of the second.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, random cuts and crossing probabilities, pp. 31–32. Vadhan measures cut contributions
using separation events. The exact two-cut recovery and balanced ambiguity are proved here. -/
theorem fibers {I : Type*} (a b A B : I → Bool) (r s : ℝ) (hr : 0 < r ∧ r < 1 / 2)
    (hs : 0 < s ∧ s < 1 / 2) (i j : I) (light : a i ≠ a j) (same : b i = b j) :
    ((∀ k l,crossing r a b k l=crossing s A B k l) ↔ r=s ∧
      ∃ f g : Bool,(∀ k,A k=xor (a k) f) ∧ ∀ k,B k=xor (b k) g) ∧
      (let x := fun p : Bool × Bool ↦ p.1; let y := fun p : Bool × Bool ↦ p.2
       (∀ i j,crossing (1/2) x y i j=crossing (1/2) y x i j) ∧
       ¬∃ f : Bool,∀ i,y i=xor (x i) f) := by
  refine ⟨?_,?_⟩
  · constructor
    · intro h; have e := h i j; dsimp only [crossing] at e
      rw [ite_eq_right light,ite_eq_left same,add_zero] at e
      have rs : r=s := by split_ifs at e <;> linarith [hr.1,hr.2,hs.1,hs.2]
      refine ⟨rs,?_⟩; subst s
      have pairs k l : (a k=a l ↔ A k=A l) ∧ (b k=b l ↔ B k=B l) := by
        have z := h k l; dsimp only [crossing] at z
        split_ifs at z <;> first | (constructor <;> tauto) | (exfalso; linarith [hr.1,hr.2])
      have bit (x y X Y : Bool) : (x=X ↔ y=Y) → y=xor x (xor X Y) := by
        cases x <;> cases y <;> cases X <;> cases Y <;> decide
      have flip (x y : I → Bool) (eq : ∀ k,x k=x i ↔ y k=y i) :
          ∀ k,y k=xor (x k) (xor (x i) (y i)) := fun k ↦ bit _ _ _ _ (eq k)
      exact ⟨_,_,flip _ _ (fun k ↦ (pairs k i).1),flip _ _ (fun k ↦ (pairs k i).2)⟩
    · rintro ⟨rfl,f,g,x,y⟩ k l; have cancel (a b t : Bool) : (xor a t=xor b t) ↔ a=b := by
                                   cases a <;> cases b <;> cases t <;> decide
      simp only [crossing,x,y,cancel]
  · intro x y; constructor
    · intro i j; unfold crossing; dsimp only [x,y]; split_ifs <;> norm_num
    · rintro ⟨f,h⟩; have u := h (false,false); have v := h (false,true); cases f <;> simp_all [x,y]

end MathlibExt.Combinatorics.UnequalTwoCutMixtureFibers
