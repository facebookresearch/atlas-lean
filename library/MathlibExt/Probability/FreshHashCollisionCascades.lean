/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First collision across successive hash stages

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. Vadhan defines pairwise uniform
outputs and suggests composing two function families in an exercise. The off-diagonal recursion
and multi-stage product laws are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.FreshHashCollisionCascades
open Finset
variable {I R : Type*} [DecidableEq I] [Fintype R]

/-- **One fresh hash stage.** Choose a seed with the given nonnegative unit-mass law, then
apply the same chosen function to both inputs. Different stages draw fresh seeds; the seed
law and evaluation rule need not be the same from one stage to another.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. Vadhan defines random function
families. The stage structure records arbitrary finite seed weights for independent composition.
-/
structure Stage (I R : Type*) [Fintype R] where
  weight : R → ℝ
  map : R → I → I
  positive : ∀ r, 0 ≤ weight r
  total : ∑ r, weight r = 1

/-- **Probability of one collision.** Starting at the two specified keys, sum the mass of
those seeds whose images agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. The source's collision criterion
is for a single random function; this notation extends to nonuniform finite seeds. -/
noncomputable def hazard (s : Stage I R) (i j : I) :=
  ∑ r, if s.map r i = s.map r j then s.weight r else 0

/-- **Survival without a collision.** For a finite list of independent stages return the
probability that the two keys are still distinct. Equal keys are never separated by a common
hash. The empty list returns the original distinctness indicator.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. Problem 3.4 suggests composing
two families. This recursion accounts for arbitrary stage-dependent collisions. -/
noncomputable def survive : List (Stage I R) → I → I → ℝ
  | [],i,j => if i=j then 0 else 1
  | s::L,i,j => ∑ r, s.weight r * survive L (s.map r i) (s.map r j)

private lemma diagonal (L : List (Stage I R)) (i : I) : survive L i i = 0 := by
  induction L generalizing i with
  | nil => simp [survive]
  | cons s L ih => simp [survive,ih]

private lemma off (s : Stage I R) (i j : I) :
    (∑ r, if s.map r i=s.map r j then 0 else s.weight r) = 1 - hazard s i j := by
  unfold hazard; rw [← s.total,← sum_sub_distrib]; apply sum_congr rfl; intro r _
  split_ifs <;> ring

/-- **Uniform conditional collision caps multiply as survival factors.** For independent
finite stages, suppose each stage's collision probability for every distinct incoming pair
is at most its listed cap in $[0,1]$. The probability of finishing with distinct images is
at least the product of the complementary caps for distinct starting keys. If the actual
probability equals the specified rate on every distinct pair, the product is exact.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. The book uses composition in an
almost-independence exercise. The multi-stage survival estimate and exact-hazard case are derived
here. -/
theorem product (L : List (Stage I R × ℝ)) (h : ∀ z ∈ L, 0 ≤ z.2 ∧ z.2 ≤ 1 ∧
    ∀ i j, i ≠ j → hazard z.1 i j ≤ z.2) (i j : I) (ne : i ≠ j) :
    let P := (L.map (fun z ↦ 1-z.2)).prod
    P ≤ survive (L.map Prod.fst) i j ∧
      ((∀ z ∈ L, ∀ a b, a ≠ b → hazard z.1 a b = z.2) → P = survive (L.map Prod.fst) i j) := by
  induction L generalizing i j with
  | nil => simp [survive,ne]
  | cons z L ih =>
    let t := (L.map (fun z ↦ 1-z.2)).prod
    have tail := fun v hv ↦ h v (List.mem_cons_of_mem z hv)
    have pos : 0 ≤ t := List.prod_nonneg fun v hv ↦ by
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv; exact sub_nonneg.mpr (tail w hw).2.1
    have eq : ∑ r, (if z.1.map r i = z.1.map r j then 0 else z.1.weight r*t) =
        (1-hazard z.1 i j)*t := by
      rw [← off,sum_mul]; apply sum_congr rfl; intro r _; split_ifs <;> ring
    have top := (h z (by simp)).2.2 i j ne
    change (1-z.2)*t ≤ _ ∧ _
    constructor
    · calc (1-z.2)*t ≤ (1-hazard z.1 i j)*t := mul_le_mul_of_nonneg_right (by linarith) pos
           _ = _ := eq.symm
           _ ≤ survive (z.1 :: L.map Prod.fst) i j := by
             apply sum_le_sum; intro r _; split_ifs with e
             · rw [e,diagonal,mul_zero]
             · exact mul_le_mul_of_nonneg_left (ih tail _ _ e).1 (z.1.positive r)
    · intro he; have here := he z (by simp) i j ne
      change (1-z.2)*t = ∑ r, z.1.weight r * survive (L.map Prod.fst) (z.1.map r i) (z.1.map r j)
      rw [← here,← eq]; apply sum_congr rfl; intro r _; split_ifs with e
      · rw [e,diagonal,mul_zero]
      · exact congrArg (z.1.weight r * ·) ((ih tail _ _ e).2
          (fun w hw ↦ he w (List.mem_cons_of_mem z hw)))

/-- **First collision at the next stage.** For a stage $s$ and a list $L$ of earlier stages,
`first s L i j` is the next-stage collision probability averaged over the prefix $L$ and taken
only over pairs still distinct: with no earlier stages it is $0$ if $i = j$ and the collision
probability of $s$ at $(i, j)$ otherwise; for a list starting with a stage $u$ it is the
average, over the seeds of $u$, of `first s` for the rest of the list at the two images.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. The source does not give a
first-collision time law for a hash cascade. The exact difference of consecutive survival
probabilities is derived here. -/
noncomputable def first (s : Stage I R) : List (Stage I R) → I → I → ℝ
  | [],i,j => if i=j then 0 else hazard s i j
  | u::L,i,j => ∑ r, u.weight r * first s L (u.map r i) (u.map r j)

/-- **Difference of successive survival probabilities.** For finite fresh seed laws the
drop after appending one stage is the probability of the first collision at that stage, even
when earlier collisions have positive probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2, Definition 3.21, p. 64; §3.6, Problem 3.4(1), pp. 74–75. The telescoping first-collision
identity for independent composition is derived here, beyond the source's static definition. -/
theorem drop (L : List (Stage I R)) (s : Stage I R) (i j : I) :
    survive L i j - survive (L ++ [s]) i j = first s L i j := by
  induction L generalizing i j with
  | nil => by_cases e : i=j
           · subst j; simp [diagonal,survive,first]
           · have v := off s i j; simp only [survive,List.nil_append,first,e,ite_false]
             simp_rw [mul_ite,mul_zero,mul_one]; linarith
  | cons u L ih => simp only [List.cons_append,survive,first,← sum_sub_distrib,← mul_sub,ih]

end MathlibExt.Probability.FreshHashCollisionCascades
