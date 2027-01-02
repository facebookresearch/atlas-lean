/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Reconstructing neighborhood degrees under two palette dilutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, neighbor maps, pp. 151–152. Vadhan uses bipartite
neighborhoods and indexed neighbor maps. The monochrome readout under dilution and its polynomial
inverse are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DilutedPaletteDegreeReadout
open Polynomial

/-- **Anonymous monochrome-neighborhood polynomial.** For $0\le t\le c\le 1$,
independently for each right vertex, color it red with probability $t$, blue with probability
$c-t$, and blank otherwise. For $d>0$ distinct neighbors, the probability of all red or all
blue is $t^d+(c-t)^d$. Sum these over neighborhoods
using the inventory polynomial whose coefficient counts vertices of that degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, neighbor maps, pp. 151–152. Vadhan measures
neighborhoods in bipartite graphs. The palette experiment and its reflected readout are defined
here. -/
noncomputable def curve (p : ℝ[X]) (c : ℝ) := p+p.comp (C c-X)

/-- **Two palette dilutions identify the full degree inventory.** Equality of
the monochrome curves at two distinct total colored masses determines the original
polynomial, although neither curve distinguishes which color produced a monochrome
neighborhood. The polynomial identity holds for arbitrary real totals; for probability
experiments use positive totals at most one. At full coloring alone, three degree-two
neighborhoods give exactly the same curve as one of degree one and two of degree three.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, bipartite neighborhoods, pp. 81–83; §5.3, neighbor maps, pp. 151–152. Vadhan describes
bipartite vertex expansion. The two-reflection inverse and the three-neighborhood ambiguity are
proved here. -/
theorem identify (p q : ℝ[X]) (a b : ℝ) (ne : a ≠ b) :
    (curve p a=curve q a ∧ curve p b=curve q b ↔ p=q) ∧
      (let U : ℝ[X] := 3*X^2; let V : ℝ[X] := X+2*X^3
       U≠V ∧ curve U 1=curve V 1 ∧ U.eval 1=3 ∧ V.eval 1=3) := by
  constructor
  · constructor
    · rintro ⟨one,two⟩; let D := p-q
      have reflect c (h : curve p c=curve q c) (t : ℝ) : D.eval (c-t)= -D.eval t := by
        have z := congrArg (fun P : ℝ[X] ↦ P.eval t) h
        dsimp only [curve] at z; simp only [eval_add,eval_comp,eval_sub,eval_C,eval_X] at z
        dsimp only [D]; rw [eval_sub,eval_sub]; linarith only [z]
      have step t : D.eval (t+(b-a))=D.eval t := by
        rw [show t+(b-a)=b-(a-t) by ring,reflect _ two,reflect _ one,neg_neg]
      let f := fun n : ℕ ↦ a/2+n*(b-a)
      have base : D.eval (a/2)=0 := by
        have e := reflect _ one (a/2); rw [show a-a/2=a/2 by ring] at e; linarith
      have root n : D.eval (f n)=0 := by
        induction n with
        | zero => simpa [f] using base
        | succ n ih => rw [show f (n+1)=f n+(b-a) by dsimp [f]; push_cast; ring,step,ih]
      have inj : Function.Injective f := by
        intro m n eq; dsimp [f] at eq; apply Nat.cast_injective (R := ℝ)
        exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm ne)) (add_left_cancel eq)
      apply sub_eq_zero.mp; apply Polynomial.eq_of_infinite_eval_eq D 0
      apply (Set.infinite_range_of_injective inj).mono; rintro t ⟨n,rfl⟩; simp [root]
    · rintro rfl; exact ⟨rfl,rfl⟩
  · intro U V; refine ⟨?_,?_,?_,?_⟩
    · intro e; have z := congrArg (fun P : ℝ[X] ↦ P.eval 2) e; norm_num [U,V] at z
    · dsimp only [U,V,curve]
      norm_num [add_comp,mul_comp,pow_comp,X_comp,Polynomial.ofNat_comp]; ring
    · norm_num [U]
    · norm_num [V]

end MathlibExt.Combinatorics.DilutedPaletteDegreeReadout
