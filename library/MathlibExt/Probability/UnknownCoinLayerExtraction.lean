/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bias-independent extraction by Hamming layers

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, p. 168 and Definition 6.2, p. 169. Vadhan discusses independent biased
bits and defines deterministic extraction. The exact conditional fair-bit criterion with an abort
outcome for a common unknown bias is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.UnknownCoinLayerExtraction
open Finset Polynomial
variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- **Output count in a layer.** Group the finite input records by an integer statistic
such as the number of heads in a fixed block. For each layer count the records with the
specified label. The third label, none, denotes an abort.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, p. 168 and Definition 6.2, p. 169. Vadhan defines extraction without an
abort outcome. Here equal weights within a layer allow counts to decide fairness. -/
def tally (k : Ω → Fin (n + 1)) (d : Ω → Option Bool) (j : Fin (n + 1)) (b : Option Bool) :=
  #{x | k x=j ∧ d x=b}

/-- **Odds-weighted mass.** Add the unnormalized weights of inputs returning a particular
bit. With $n$ independent flips of the same unknown head probability $p$ strictly between
zero and one, every specific word with $j$ heads has mass proportional to $r^j$ for positive
odds $r=p/(1-p)$. Thus a comparison of the two bit masses needs no normalizing denominator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, p. 168 and Definition 6.2, p. 169. The book discusses biased independent
bits. The odds parameterization for a common bias and a partial output rule is local. -/
noncomputable def mass (k : Ω → Fin (n + 1)) (d : Ω → Option Bool) (r : ℝ) (b : Bool) :=
  ∑ x, if d x=some b then r^(k x).val else 0

/-- **Fairness for every bias is layerwise balance.** A finite rule with two bit labels
and an abort label has equal output masses at every positive odds value iff its false and
true counts agree on every statistic layer. In particular each odd layer must have an odd
number of aborts; equality of the total false and true counts at odds one alone is weaker.
Conditional fairness only has a probability interpretation when the acceptance mass is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.1, p. 168 and Definition 6.2, p. 169. Vadhan formulates deterministic
extraction for a class of sources. The coefficient test and parity obstruction for exact partial
extraction are derived here. -/
theorem certificate (k : Ω → Fin (n + 1)) (d : Ω → Option Bool) :
    ((∀ r : ℝ, 0 < r → mass k d r false = mass k d r true) ↔
      ∀ j, tally k d j (some false)=tally k d j (some true)) ∧
      ((∀ r : ℝ, 0 < r → mass k d r false = mass k d r true) →
        ∀ j, (#{x | k x=j})%2 = (tally k d j none)%2) := by
  classical
  let P := fun b : Bool ↦ ∑ j : Fin (n + 1), monomial j.val (tally k d j (some b) : ℝ)
  have eval (b : Bool) (r : ℝ) : (P b).eval r = mass k d r b := by
    unfold mass; rw [← sum_fiberwise univ k]; dsimp only [P]; rw [eval_finsetSum]
    apply sum_congr rfl; intro j _; rw [eval_monomial]
    have eq : (univ.filter (fun x ↦ k x=j)).filter (fun x ↦ d x=some b) =
        univ.filter (fun x ↦ k x=j ∧ d x=some b) := by ext; simp
    calc
      _ = ∑ x ∈ univ.filter (fun x ↦ k x=j), if d x=some b then r^j.val else 0 := by
        rw [← sum_filter,eq,sum_const,nsmul_eq_mul]; rfl
      _ = _ := sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]
  have coeff (j : Fin (n + 1)) (b : Bool) : (P b).coeff j.val = tally k d j (some b) := by
    simp only [P,finsetSum_coeff,coeff_monomial]; simp [Finsupp.single_apply,← Fin.ext_iff]
  have iff : (∀ r : ℝ, 0 < r → mass k d r false = mass k d r true) ↔
      ∀ j, tally k d j (some false)=tally k d j (some true) := by
    constructor
    · intro h j; have eq : P false=P true := eq_of_infinite_eval_eq _ _
        ((Set.Ioi_infinite (0:ℝ)).mono fun r hr ↦ by rw [Set.mem_ofPred_eq,eval,eval]; exact h r hr)
      have z := congrArg (fun p : ℝ[X] ↦ p.coeff j.val) eq; simpa only [coeff,Nat.cast_inj] using z
    · intro h r _; rw [← eval,← eval]; congr 1; unfold P; simp_rw [h]
  refine ⟨iff,?_⟩; intro fair j
  have partition : #{x | k x=j} = tally k d j none +
      tally k d j (some false) + tally k d j (some true) := by
    simp only [tally,card_filter,← sum_add_distrib]; apply sum_congr rfl; intro x _
    cases e : d x with
    | none => simp
    | some v => cases v <;> simp
  rw [partition,iff.mp fair j]; omega

end MathlibExt.Probability.UnknownCoinLayerExtraction
