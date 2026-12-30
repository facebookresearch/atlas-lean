/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Neighborhood moments of uniform fixed-size inputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan requires expansion for every small source set.
These exact averages and deviation counts randomize the left set in a fixed graph; an average is
not a worst-case expansion guarantee.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.FixedSizeNeighborhoodMoments
open Finset
variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R]

/-- **Missed right vertices.** Given the left neighbors of each right vertex and a
chosen set of left vertices, count the right vertices with no neighbor in the set. This
uses distinct neighbors, not edge multiplicities. The full neighborhood size is the total
number of right vertices minus the missed count.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan measures a bipartite neighborhood by its
number of distinct vertices. Here we count its complement in a fixed finite graph. -/
def missed (N : R → Finset L) (S : Finset L) := #{b : R | Disjoint S (N b)}

/-- **Exact first and second moments over a uniform fixed-size input.** For a finite
bipartite graph choose a left subset of cardinality $k$. Summed over all such subsets,
the missed count is the sum of binomial coefficients on individual neighborhood complements.
Its square uses complements of unions for ordered right-vertex pairs, including equal
pairs. The formula still counts correctly if $k$ exceeds the population, although no
uniform law on that empty layer is defined.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. The book defines vertex expansion for all small sets.
These layer sums for a fixed graph need no expansion hypothesis and allow overlapping or empty
neighborhoods. -/
theorem counts (N : R → Finset L) (k : ℕ) :
    let layer := (univ : Finset L).powersetCard k
    let W := fun A : Finset L ↦ (Fintype.card L-A.card).choose k
    (∑ S ∈ layer,missed N S)=∑ b,W (N b) ∧
      (∑ S ∈ layer,(missed N S)^2)=∑ b,∑ c,W (N b ∪ N c) := by
  classical
  intro layer W
  have avoid (a : Finset L) : (∑ S ∈ layer,if Disjoint S a then 1 else 0)=W a := by
    rw [← card_filter]; have e : layer.filter (fun S ↦ Disjoint S a)=(univ \ a).powersetCard k := by
      ext S; simp only [mem_filter,layer,mem_powersetCard,subset_univ,true_and]
      constructor
      · rintro ⟨sz,d⟩; refine ⟨?_,sz⟩; intro i hi
        exact mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp d hi⟩
      · rintro ⟨sub,sz⟩; exact ⟨sz,disjoint_left.mpr (fun i hi ↦ (mem_sdiff.mp (sub hi)).2)⟩
    rw [e,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ]
  have scalar (S : Finset L) : missed N S=∑ b : R,if Disjoint S (N b) then 1 else 0 :=
    card_filter _ _
  constructor
  · simp_rw [scalar]; rw [sum_comm]; exact sum_congr rfl fun b _ ↦ avoid _
  · have cross S b c : (if Disjoint S (N b) then 1 else 0)*(if Disjoint S (N c) then 1 else 0)=
        if Disjoint S (N b ∪ N c) then (1:ℕ) else 0 := by
      by_cases l : Disjoint S (N b) <;> by_cases r : Disjoint S (N c) <;> simp [l,r]
    simp_rw [scalar,sq,sum_mul,mul_sum,cross]; rw [sum_comm]; apply sum_congr rfl; intro b _
    rw [sum_comm]; exact sum_congr rfl fun c _ ↦ avoid _

/-- **How many left sets can deviate from mean coverage?** Let each right vertex $b$ have a
finite set $N(b)$ of left neighbors, let $k \le |L|$, and let $t > 0$ be real. For a left set
$S$ let $X(S)$ be the number of right vertices with no neighbor in $S$. Let $Z = \binom{|L|}{k}$
be the number of $k$-subsets of $L$, $A = \sum_b \binom{|L| - |N(b)|}{k}$ and
$B = \sum_{b,c} \binom{|L| - |N(b) \cup N(c)|}{k}$ (by `counts`, the sums of $X$ and $X^2$ over
these subsets). Then the number of $k$-subsets $S$ with $|X(S) - A/Z| \ge t$, multiplied by
$t^2$, is at most $B - A^2/Z$. The coverage events of different right vertices need not be
independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Vadhan asks for worst-set expansion. This is a finite
exception-count certificate rather than a worst-set lower bound. -/
theorem exceptional (N : R → Finset L) (k : ℕ) (hk : k ≤ Fintype.card L) (t : ℝ) (ht : 0 < t) :
    let F := (univ : Finset L).powersetCard k; let Z := (F.card:ℝ)
    let W := fun A : Finset L ↦ ((Fintype.card L-A.card).choose k:ℝ)
    let A := ∑ b,W (N b); let B := ∑ b,∑ c,W (N b ∪ N c); let μ := A/Z
    (#{S ∈ F | t ≤ |(missed N S:ℝ)-μ|}:ℝ)*t^2 ≤ B-A^2/Z := by
  classical
  intro F Z W A B μ; have raw := counts N k
  have first : (∑ S ∈ F,(missed N S:ℝ))=A := by dsimp [A,W,F]; exact_mod_cast raw.1
  have second : (∑ S ∈ F,(missed N S:ℝ)^2)=B := by dsimp [B,W,F]; exact_mod_cast raw.2
  have pos : 0 < Z := by
    dsimp [Z,F]; rw [card_powersetCard,card_univ]; exact_mod_cast Nat.choose_pos hk
  have total : (∑ S ∈ F,((missed N S:ℝ)-μ)^2)=B-A^2/Z := by
    have pt (x : ℝ) : (x-μ)^2=x^2-2*μ*x+μ^2 := by ring
    simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,first,second,sum_const,nsmul_eq_mul]
    change B-2*μ*A+Z*μ^2=_; dsimp [μ]; field_simp [pos.ne']; ring
  rw [← total,card_filter]; push_cast; rw [sum_mul]; apply sum_le_sum; intro S _
  split_ifs with h
  · simp only [one_mul]; exact (pow_le_pow_left₀ ht.le h 2).trans_eq (sq_abs _)
  · simp [sq_nonneg]

end MathlibExt.Combinatorics.FixedSizeNeighborhoodMoments
