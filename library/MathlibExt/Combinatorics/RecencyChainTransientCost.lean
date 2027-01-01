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
# Transient cost of move-to-front chains

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary hashing, pp. 66–67; §2.4.2, finite walk evolution, p. 36. Vadhan
describes static address collisions and finite Markov evolution. The self-organizing chains and
their finite-time cost are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.RecencyChainTransientCost
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq I] [DecidableEq B]

/-- **Weighted pair recurrence for repeated move-to-front updates.** Start from a table of pair
values. A request to the first key puts it ahead, one to the second puts it behind, and a request to
any other key preserves their relative order. For two distinct keys, valid initial order indicators
and independent requests with one common probability law $p$, the value is the expected precedence
of the first key over the second. Only distinct keys sharing a bucket matter for successful lookup
cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary hashing, pp. 66–67; §2.4.2, finite walk evolution, p. 36. Vadhan
discusses hashing for dictionaries. Here a collision chain is updated on every request. -/
noncomputable def front (p : I → ℝ) (init : I → I → ℝ) : ℕ → I → I → ℝ
  | 0,i,j => init i j
  | n+1,i,j => ∑ k,p k*(if k=i then 1 else if k=j then 0 else front p init n i j)

/-- **Transient lookup premium of a recency chain.** For a finite hash table, let independent
requests have one common law $p$, with nonnegative masses summing to one. After $n$ updates the
expected cost of the next successful search is one plus the expected number of earlier keys in its
bucket. For each competing pair the initial order survives with factor $(1-p_i-p_j)^n$; the
remaining contribution is a finite geometric sum, valid even for zero request masses. Comparing two
initial orders cancels that sum. In particular let $a$ and $b$ be initially adjacent keys in a
bucket. In expectation, starting with $a$ before $b$ costs $p_b-p_a$ times that same factor more
than starting with $b$ before $a$, assuming other pair orders are unchanged.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static dictionary hashing, pp. 66–67; §2.4.2, finite walk evolution, p. 36. Vadhan
describes dictionary hash collisions. The recency-update cost and its finite-horizon sensitivity
to the initial order are proved here. -/
theorem cost (p : I → ℝ) (h : I → B) (init alt : I → I → ℝ) (norm : ∑ i, p i = 1) (n : ℕ) :
    let t := fun i j ↦ 1-p i-p j; let geom := fun i j ↦ ∑ k ∈ range n,(t i j)^k
    let charge := fun o : I → I → ℝ ↦ 1+∑ i,∑ j,if i≠j ∧ h i=h j then p j*front p o n i j else 0
    let delta := fun i j ↦ if i≠j ∧ h i=h j then p j*(t i j)^n*(init i j-alt i j) else 0
    (∀ i j,i≠j → front p init n i j=(t i j)^n*init i j+p i*geom i j) ∧
      charge init-charge alt=(∑ i,∑ j,delta i j) ∧ ∀ a b,a≠b → h a=h b →
        (∀ i j,init i j-alt i j=if (i,j)=(a,b) then 1 else if (i,j)=(b,a) then -1 else 0) →
        charge init-charge alt=(p b-p a)*(t a b)^n := by
  classical
  intro t geom charge delta
  have advance (o : I → I → ℝ) k i j (ne : i≠j) :
      front p o (k+1) i j=p i+t i j*front p o k i j := by
    let f := front p o k i j
    have pt u : p u*(if u=i then 1 else if u=j then 0 else f)=
        p u*f+(if u=i then p i*(1-f) else 0)-(if u=j then p j*f else 0) := by
      by_cases a : u=i <;> by_cases b : u=j <;> simp_all; ring
    dsimp only [front]; change (∑ u,p u*(if u=i then 1 else if u=j then 0 else f))=_
    simp_rw [pt,sum_sub_distrib,sum_add_distrib,← sum_mul,norm,one_mul]; simp [t,f]; ring
  have form (o : I → I → ℝ) k i j (ne : i≠j) : front p o k i j=
      (t i j)^k*o i j+p i*(∑ s ∈ range k,(t i j)^s) := by
    induction k with
    | zero => simp [front]
    | succ k ih => rw [advance o k i j ne,ih,pow_succ,sum_range_succ']
                   simp_rw [pow_succ,← sum_mul]; ring
  have dif : charge init-charge alt=∑ i,∑ j,delta i j := by
    dsimp only [charge,delta]; rw [add_sub_add_left_eq_sub,← sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _; split_ifs with c
    · rw [form _ _ _ _ c.1,form _ _ _ _ c.1]; ring
    · ring
  refine ⟨form init n,dif,?_⟩; intro a b ne same swap
  have sym : t b a=t a b := by dsimp [t]; ring
  have cell i j : delta i j=(if i=a ∧ j=b then p b*(t a b)^n else 0)-
      (if i=b ∧ j=a then p a*(t a b)^n else 0) := by
    dsimp only [delta]; rw [swap]; simp only [Prod.mk.injEq]; split_ifs <;> simp_all
  rw [dif]; simp_rw [cell,sum_sub_distrib]; have pt (u v : I) (s : ℝ) :
      (∑ i,∑ j,if i=u ∧ j=v then s else 0)=s := by
    simp only [ite_and]; simp_rw [sum_ite_irrel]; simp
  rw [pt,pt]; ring

end MathlibExt.Combinatorics.RecencyChainTransientCost
