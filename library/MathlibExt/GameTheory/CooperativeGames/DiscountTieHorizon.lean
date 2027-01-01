/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! # Payment calendars tied at multiple discount factors -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DiscountTieHorizon
open Finset Polynomial

/-- **Discounted value of a dated payment calendar.** Pay $f_i$ at each integer
date from zero through the final date $n$. At a constant discount factor $z$ the
value at signing weights date $i$ by $z^i$. At one this is the nominal total.
Only the first $n+1$ entries are used, regardless of later values of the function.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares available
allocations. The dating of payments and the discount experiment are specified here. -/
def value (n : ℕ) (f : ℕ → ℝ) (z : ℝ) := ∑ i ∈ range (n + 1), f i * z ^ i

/-- **Each prescribed patience switch requires another payment date.** Specify a
finite set $S$ of distinct discount factors strictly between zero and one. With
final date $|S|+1$ there are two nonnegative payment calendars with the same nominal
total whose value difference at every real $z$ is $(z-1)$ times the product of
$z-t$ over $t$ in $S$. The interior indifferences are exactly those prescribed and
preference changes sign at every one. The calendars differ at the final date.
Conversely any two calendars ending no later than $|S|$ that tie at all prescribed
factors and have the same nominal total agree payment by payment through that date,
even if signed payments are allowed. Thus the final date is minimal, not just an
upper bound from one construction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns joint
allocations. The sharp horizon and the switch pattern are derived here. -/
theorem horizon (S : Finset ℝ) (inside : ∀ t ∈ S, t ∈ Set.Ioo (0 : ℝ) 1) :
    let n := S.card + 1
    (∃ f g : ℕ → ℝ, (∀ i, 0≤f i ∧ 0≤g i) ∧ f n≠g n ∧ value n f 1=value n g 1 ∧
      ∀ z, value n f z - value n g z=(z - 1)*∏ t ∈ S, (z - t)) ∧
      ∀ m≤S.card,∀ a b : ℕ → ℝ, value m a 1=value m b 1 →
        (∀ t ∈ S, value m a t=value m b t) → ∀ i≤m, a i=b i := by
  classical
  intro n; let T := insert (1 : ℝ) S
  have out : (1 : ℝ) ∉ S := fun t => (inside 1 t).2.false
  have size : T.card=n := card_insert_of_notMem out
  let P : ℝ[X] := ∏ t ∈ T, (X - C t)
  have mon : P.Monic := monic_prod_X_sub_C id T
  have deg : P.natDegree=n := by
    dsimp [P]; rw [natDegree_prod_of_monic _ _ (fun t _ => monic_X_sub_C t)]
    simpa using size
  have rep z : value n P.coeff z=P.eval z := by
    rw [eval_eq_sum_range' (by omega : P.natDegree<n + 1)]; rfl
  have form z : P.eval z=(z - 1)*∏ t ∈ S, (z - t) := by simp [P, T, out, eval_prod]
  let f := fun i => max 0 (P.coeff i); let g := fun i => max 0 (-P.coeff i)
  have diff i : f i - g i=P.coeff i := by
    dsimp [f, g]; rcases le_total 0 (P.coeff i) with l|r
    · rw [max_eq_right l, max_eq_left (by linarith)]; ring
    · rw [max_eq_left r, max_eq_right (by linarith)]; ring
  have vals z : value n f z - value n g z=(z - 1)*∏ t ∈ S, (z - t) := by
    rw [← form,← rep]; dsimp [value]; rw [← sum_sub_distrib]; apply sum_congr rfl
    intro i _; rw [← sub_mul, diff]
  refine ⟨⟨f, g, fun i => ⟨le_max_left .., le_max_left ..⟩, ?_, ?_, vals⟩, ?_⟩
  · intro eq; have z := diff n; rw [eq, sub_self,← deg] at z
    have lead := mon.coeff_natDegree; linarith
  · have z := vals 1; rw [sub_self, zero_mul] at z; linarith
  · intro m hm a b same ties i hi
    let poly := fun a : ℕ → ℝ => ∑ k ∈ range (m + 1), monomial k (a k)
    have eval a z : (poly a).eval z=value m a z := by simp [poly, value, eval_finsetSum]
    have degree a : (poly a).natDegree≤m := by
      apply natDegree_sum_le_of_forall_le; intro j hj
      exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
    have eq : poly a=poly b := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ T
      · intro z hz; rw [eval, eval]; rcases mem_insert.mp hz with rfl|t
        exacts [same, ties z t]
      · rw [size]; dsimp [n]; exact Nat.lt_succ_of_le ((max_le (degree a) (degree b)).trans hm)
    have coeff a : (poly a).coeff i=a i := by
      simp only [poly, finsetSum_coeff, coeff_monomial_apply]
      simp [Nat.lt_succ_of_le hi]
    rw [← coeff a, eq, coeff b]

end MathlibExt.GameTheory.DiscountTieHorizon
