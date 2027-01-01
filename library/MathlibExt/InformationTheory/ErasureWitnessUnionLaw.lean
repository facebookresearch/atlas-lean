/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Exact reliability of erasure ambiguity witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan discusses Hamming ambiguity
under substitutions. The finite union formula here is for independent coordinate erasures and
arbitrary, possibly overlapping, disagreement supports.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.ErasureWitnessUnionLaw
open Finset
variable {I R : Type*} [Fintype I] [DecidableEq I]

/-- **Probability of an erasure pattern.** For each finite coordinate choose erasure
independently with its own probability. A Boolean mask records erased positions by true.
The product formula is algebraic; the probability interpretation uses rates between zero
and one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan defines received words with
substitutions. This product law instead models independent erasures. It is the product weight
`RandomBernoulliMatrices.wWeight` of a Boolean vector. -/
noncomputable abbrev mass (p : I → ℝ) (x : I → Bool) :=
  MathlibExt.Probability.RandomBernoulliMatrices.wWeight p x

/-- **A competitor survives.** Its discrepancy positions must all be erased. For a
transmitted word and one distinct candidate use the set of their unequal coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 relates decoding to
compatible codewords. This witness predicate is the erasure-only variant. -/
def covered (x : I → Bool) (S : Finset I) := ∀ i ∈ S,x i=true

open Classical in
/-- **Mass of the erasure patterns that cover no witness support.** Let $p$ be any real
function on a finite coordinate set $I$, let $W$ assign a finite support $W_r\subseteq I$ to each
index $r$, and let $G$ be a finite set of indices. The sum of `mass p x` over the Boolean patterns
$x$ on $I$ for which no support $W_r$ with $r\in G$ is covered (all its coordinates true) equals
$\sum_{T\subseteq G}(-1)^{|T|}\prod_{i\in\bigcup_{r\in T}W_r}p_i$, the sum running over all
subfamilies $T$ of $G$, the empty one (whose term is $1$) included. Only when every $p_i$ lies in
$[0,1]$, so that `mass p` is the law of independent erasures of the coordinates with rates $p_i$,
is this the probability that no support is entirely erased. Moreover, if $H\subseteq G$ and every
$W_r$ with $r\in G$ contains some $W_h$ with $h\in H$, then for every pattern $x$, some $W_r$
with $r\in G$ is covered by $x$ if and only if some $W_h$ with $h\in H$ is.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan gives a fixed-word ambiguity
condition under substitutions. The alternating sum is the inclusion–exclusion principle (compare
Mathlib's `Finset.inclusion_exclusion_sum_inf_compl`) applied to the events that every coordinate
of a support is erased. The mass of the intersection for a chosen subfamily is the product
of `p i` over the union of its supports. The pruning rule is derived here. -/
theorem reliability (p : I → ℝ) (W : R → Finset I) (G : Finset R) :
    (∑ x : I → Bool, if ¬∃ r ∈ G,covered x (W r) then mass p x else 0) =
        ∑ T ∈ G.powerset,(-1:ℝ)^T.card*∏ i ∈ T.biUnion W,p i ∧
      ∀ H ⊆ G, (∀ r ∈ G, ∃ h ∈ H,W h ⊆ W r) →
        ∀ x, (∃ r ∈ G,covered x (W r)) ↔ ∃ h ∈ H,covered x (W h) := by
  classical
  have event (S : Finset I) :
      (∑ x : I → Bool, if covered x S then mass p x else 0) = ∏ i ∈ S,p i := by
    let w := fun i (v : Bool) ↦ if i ∈ S ∧ v=false then 0 else if v then p i else 1-p i
    have eq x : (∏ i,w i (x i))=if covered x S then mass p x else 0 := by
      by_cases h : covered x S
      · rw [ite_eq_left h]; apply prod_congr rfl; intro i _; dsimp [w]
        by_cases m : i ∈ S
        · rw [h i m]; simp
        · simp [m]
      · rw [ite_eq_right h]; unfold covered at h; push Not at h; obtain ⟨i,hi,b⟩ := h
        apply prod_eq_zero (mem_univ i); cases z : x i <;> simp_all [w]
    simp_rw [← eq]; rw [← Fintype.prod_sum w]
    have row i : (∑ v : Bool,w i v)=if i ∈ S then p i else 1 := by
      by_cases h : i ∈ S <;> simp [w,h]
    simp_rw [row]; simp
  let v := fun (x : I → Bool) r ↦ if covered x (W r) then (-1:ℝ) else 0
  have pass (x : I → Bool) :
      (∏ r ∈ G, (1+v x r))=if ¬∃ r ∈ G,covered x (W r) then (1:ℝ) else 0 := by
    by_cases h : ∃ r ∈ G,covered x (W r)
    · rw [ite_eq_right (not_not.mpr h)]; obtain ⟨r,hr,yes⟩ := h
      apply prod_eq_zero hr; simp [v,yes]
    · rw [ite_eq_left h]; apply prod_eq_one; intro r hr
      have no : ¬covered x (W r) := fun e ↦ h ⟨r,hr,e⟩; simp [v,no]
  have meet (T : Finset R) (x : I → Bool) : (∏ r ∈ T,v x r)=
      if covered x (T.biUnion W) then (-1:ℝ)^T.card else 0 := by
    have all : covered x (T.biUnion W) ↔ ∀ r ∈ T,covered x (W r) := by simp [covered]; grind
    rw [all]; split_ifs with h
    · rw [prod_congr rfl (fun r hr ↦ show v x r = -1 by simp [v,h r hr]),prod_const]
    · push Not at h; obtain ⟨r,hr,no⟩ := h; exact prod_eq_zero hr (by simp [v,no])
  constructor
  · have row x : (if ¬∃ r ∈ G,covered x (W r) then mass p x else 0) =
        ∑ T ∈ G.powerset,mass p x*(∏ r ∈ T,v x r) := by
      rw [← mul_sum,← prod_one_add,pass]; split_ifs <;> ring
    simp_rw [row]; rw [sum_comm]; apply sum_congr rfl; intro T _
    rw [← event]; simp_rw [meet]; rw [mul_sum]; apply sum_congr rfl; intro x _; split_ifs <;> ring
  · intro H sub dominates x; constructor
    · rintro ⟨r,hr,h⟩; obtain ⟨s,hs,inc⟩ := dominates r hr; exact ⟨s,hs,fun i hi ↦ h i (inc hi)⟩
    · rintro ⟨r,hr,h⟩; exact ⟨r,sub hr,h⟩

end MathlibExt.InformationTheory.ErasureWitnessUnionLaw
