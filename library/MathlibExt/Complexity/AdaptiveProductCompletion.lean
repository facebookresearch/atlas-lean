/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adaptive coordinate exposure under a product law

A record is a set of queried coordinates with their answers. The first three theorems concern a
single record: the product-law mass of the words consistent with it, the conditional law of
the unqueried coordinates given it, and the effect of one more query at a fresh coordinate.
`adaptive_product_completion` assumes that the records partition the complete words and
recombines them.

The reachable leaves of a terminating deterministic coordinate-query tree give such a
partition: a word that agrees with the answers recorded along a leaf's path follows that
path to that leaf, and every word reaches exactly one leaf.

O'Donnell's Exercise 8.42 asks for the law of the word that a decision tree generates when its
missing coordinates are filled independently. The local single-record formulas, the
conditional law and the treatment of different marginals at each coordinate are derived here.
-/

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **Mass of a cylinder under a product law.** For each coordinate `i` of a finite index type,
let `p i` be a real vector on a finite alphabet whose entries sum to one. For a finite set `S` of
coordinates and a word `v`, the sum of $\prod_i p_i(x_i)$ over the words `x` that agree with `v`
on `S` equals $\prod_{j\in S} p_j(v_j)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.42, p. 242, asks for the law of the word a decision tree
generates; this formula for a single record is derived here. -/
theorem record_mass {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
    (p : ι → A → ℝ) (total : ∀ i, ∑ a, p i a = 1) (S : Finset ι) (v : ι → A) :
    (∑ x ∈ (univ : Finset (ι → A)) with ∀ j ∈ S, x j = v j, ∏ i, p i (x i)) =
      ∏ j ∈ S, p j (v j) := by
  let w (i : ι) (a : A) := if i∈S then (if a=v i then p i a else 0) else p i a
  have e (x : ι → A) : (if ∀ j∈S,x j=v j then ∏ i, p i (x i) else 0) = ∏ i,w i (x i) := by
    by_cases h : ∀ j∈S,x j=v j
    · rw [ite_eq_left h]; exact prod_congr rfl fun i _ => by
        by_cases hi : i∈S <;> simp [w,hi,h i]
    · rw [ite_eq_right h]; symm; push Not at h; obtain ⟨i,hi,ne⟩ := h
      exact prod_eq_zero (mem_univ i) (by simp [w,hi,ne])
  rw [sum_filter]; simp_rw [e]; rw [← Fintype.prod_sum]
  have vals i : (∑ a,w i a)=if i∈S then p i (v i) else 1 := by
    by_cases h : i∈S <;> simp [w,h,total]
  simp_rw [vals]; simp

/-- **Conditional law of the unqueried coordinates.** For each coordinate `i` of a finite index
type, let `p i` be a real-valued function on an alphabet. Fix a finite set `S` of coordinates
and a word `v` with $m=\prod_{j\in S} p_j(v_j)>0$. For every word `x` that agrees with `v` on
`S`, $\prod_i p_i(x_i)/m=\prod_{i\notin S} p_i(x_i)$; for every other word, the statement
takes the numerator and the right side to be zero.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.42, p. 242, asks for the law of the word a decision tree
generates; this conditional formula for a single record is derived here. -/
theorem record_conditional {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (p : ι → A → ℝ) (S : Finset ι) (v : ι → A) (pos : 0 < ∏ j ∈ S, p j (v j)) (x : ι → A) :
    (if ∀ j ∈ S, x j = v j then ∏ i, p i (x i) else 0) / ∏ j ∈ S, p j (v j) =
      if ∀ j ∈ S, x j = v j then ∏ i ∈ Sᶜ, p i (x i) else 0 := by
  split_ifs with h
  · rw [div_eq_iff pos.ne', ← prod_mul_prod_compl S, mul_comm,
      prod_congr rfl (fun i hi => congrArg (p i) (h i hi))]
  · simp

/-- **One more query at a fresh coordinate.** For each coordinate `i` of a finite index type,
let `p i` be a real vector on a finite alphabet whose entries sum to one. For a finite set `S`
of coordinates, a word `v`, a coordinate `i` not in `S` and an answer `a`, the sum of
$\prod_k p_k(x_k)$ over the words `x` that agree with `v` on `S` and have $x_i=a$ equals
$\prod_{j\in S} p_j(v_j)\cdot p_i(a)$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.42, p. 242, asks for the law of the word a decision tree
generates; this formula for a single record is derived here. -/
theorem record_fresh_query {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] (p : ι → A → ℝ) (total : ∀ i, ∑ a, p i a = 1) (S : Finset ι) (v : ι → A)
    (i : ι) (hi : i ∉ S) (a : A) :
    (∑ x ∈ (univ : Finset (ι → A)) with (∀ j ∈ S, x j = v j) ∧ x i = a,
      ∏ k, p k (x k)) =
      (∏ j ∈ S, p j (v j)) * p i a := by
  let u := Function.update v i a
  have same j (hj : j ∈ S) : u j = v j := by
    have ne : j≠i := by rintro rfl; exact hi hj
    simp [u,ne]
  have pred (x : ι → A) : ((∀ j ∈ S, x j = v j) ∧ x i=a) ↔ ∀ j ∈ insert i S,x j=u j := by
    rw [forall_mem_insert]; simp only [u,Function.update_self]; constructor
    · rintro ⟨h,e⟩; exact ⟨e,fun j hj => (h j hj).trans (same j hj).symm⟩
    · rintro ⟨e,h⟩; exact ⟨fun j hj => (h j hj).trans (same j hj),e⟩
  simp_rw [pred]
  rw [record_mass p total,prod_insert hi,prod_congr rfl (fun j hj => congrArg (p j) (same j hj))]
  simp [u,mul_comm]

/-- **An adaptively stopped word has the product law after its missing coordinates are sampled.**
A leaf records a set of queried coordinates and their answers. Assume these records
partition all complete words: each word is consistent with exactly one leaf. With
independent finite-alphabet marginals, the leaf probability is the product of the masses
of its recorded answers. Filling unqueried positions independently recovers the original
word probabilities. Conditional on any positive-mass leaf, the chance of a specified
completion is precisely the product over its unqueried coordinates. One more query at
a fresh coordinate multiplies the leaf mass by that answer’s marginal probability.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.42, p. 242, referring to the decision-tree sampling process
in Definition 8.70, pp. 234–235. It asks for the original product law of the generated word.
The statement here, for any records that partition the words, with the leaf factorization,
the conditional law of the unqueried coordinates, the fresh-query formula and different
finite-alphabet marginals at each coordinate, is derived here. -/
theorem adaptive_product_completion {ι A L : Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
    [DecidableEq A] [Fintype L] (p : ι → A → ℝ) (nn : ∀ i a, 0 ≤ p i a)
    (total : ∀ i, ∑ a, p i a = 1) (seen : L → Finset ι) (answer : L → ι → A) :
    let hit := fun l (x : ι → A) => ∀ i ∈ seen l, x i = answer l i
    (∀ x, ∃! l, hit l x) →
      let mass := fun l => ∏ i ∈ seen l, p i (answer l i)
      let word := fun (x : ι → A) => ∏ i, p i (x i)
      let fill := fun l (x : ι → A) => if hit l x then ∏ i ∈ (seen l)ᶜ, p i (x i) else 0
      (∀ l, 0 ≤ mass l) ∧ (∀ l, (∑ x with hit l x, word x) = mass l) ∧ (∑ l, mass l) = 1 ∧
        (∀ x, (∑ l, mass l * fill l x) = word x) ∧
        (∀ l, 0 < mass l → ∀ x, (if hit l x then word x else 0)/mass l = fill l x) ∧
        ∀ l i, i ∉ seen l → ∀ a, (∑ x with hit l x ∧ x i = a, word x) = mass l * p i a := by
  intro hit part mass word fill
  have point l x : mass l*fill l x = if hit l x then word x else 0 := by
    dsimp only [fill]; split_ifs with h
    · dsimp only [mass,word]; rw [prod_congr rfl (fun i hi => congrArg (p i) (h i hi).symm)]
      exact prod_mul_prod_compl ..
    · ring
  have marginal l : (∑ x with hit l x,word x)=mass l := record_mass p total (seen l) (answer l)
  have mix x : (∑ l,mass l*fill l x)=word x := by
    simp_rw [point]; obtain ⟨l,hl,uniq⟩ := part x
    rw [sum_eq_single l,ite_eq_left hl]; · intro j _ ne; exact ite_eq_right (fun h => ne (uniq _ h))
    · simp
  have law : (∑ x,word x)=1 := by dsimp [word]; rw [← Fintype.prod_sum]; simp [total]
  refine ⟨fun l => prod_nonneg (fun i _ => nn i _),marginal,?_,mix,?_,?_⟩
  · simp_rw [← marginal,sum_filter]; rw [sum_comm,← law]; apply sum_congr rfl; intro x _
    simpa only [point] using mix x
  · intro l pos x; exact record_conditional p (seen l) (answer l) pos x
  · intro l i hi a; exact record_fresh_query p total (seen l) (answer l) i hi a

end MathlibExt.Complexity
