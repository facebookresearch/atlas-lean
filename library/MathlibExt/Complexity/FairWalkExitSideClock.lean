/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset
open scoped BigOperators

/-- **The exit side of a fair symmetric walk is balanced at every selected set of exit times.**
Start at zero and take $N$ independent uniform steps in $\{-1,1\}$. The first time the
walk hits $-a$ or $a$ is the exit time, for an integer $a>0$. Restrict to any set of
times through $N$ and optionally any path event invariant under negating every step.
Among the retained exiting paths, the upper and lower exit counts are identical. Thus
conditioning on a nonempty retained set gives either side probability $1/2$ exactly.
Paths not exiting by the horizon are not assigned a side.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, The proof of Bobkov’s Two-Point Inequality after Claim 11.54, p. 348,
which states the equal exit probabilities and unchanged conditional clock law for the symmetric
fair walk. The finite-horizon joint counting law, including path events unchanged by sign
reversal, is proved here. The unbounded stopping-time expectation is not claimed. -/
theorem fair_walk_exit_side_clock (N : ℕ) (a : ℤ) (ha : 0 < a) (times : Finset (Fin (N + 1)))
    (E : (Fin N → Bool) → Prop) [DecidablePred E] (reflect : ∀ x, E (fun i => !(x i)) ↔ E x) :
    let pos := fun (x : Fin N → Bool) (k : Fin (N+1)) =>
      ∑ i : Fin N, if i.val < k.val then (if x i then (1:ℤ) else -1) else 0
    let hits := fun b x => E x ∧ ∃ k ∈ times,
      pos x k = b ∧ ∀ j < k, |pos x j| < a
    let up := univ.filter (hits a); let dn := univ.filter (hits (-a))
    up.card = dn.card ∧ Disjoint up dn ∧ (up ∪ dn).card = 2*up.card ∧
      (0 < (up ∪ dn).card → (up.card:ℚ)/(up ∪ dn).card = 1/2) := by
  intro pos hits up dn; classical
  let neg (x : Fin N → Bool) := fun i => !(x i)
  have inv : Function.Involutive neg := by intro x; funext i; simp [neg]
  have opp x k : pos (neg x) k = -pos x k := by
    dsimp only [pos]; rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
    by_cases h : i.val<k.val <;> cases e : x i <;> simp [h,e,neg]
  have swap b x : hits (-b) (neg x) ↔ hits b x := by
    dsimp only [hits]; rw [show E (neg x) ↔ E x from reflect x]; simp only [opp,abs_neg,neg_inj]
  have card : up.card=dn.card := by
    apply le_antisymm
    · apply card_le_card_of_injOn neg _ inv.injective.injOn
      intro x hx; exact mem_filter.mpr ⟨mem_univ _,(swap a x).mpr (mem_filter.mp hx).2⟩
    · apply card_le_card_of_injOn neg _ inv.injective.injOn
      intro x hx; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      simpa using (swap (-a) x).mpr (mem_filter.mp hx).2
  have disj : Disjoint up dn := by
    apply disjoint_left.mpr; intro x hx hy
    obtain ⟨k,_,hk,pre⟩ := (mem_filter.mp hx).2.2
    obtain ⟨j,_,hj,prj⟩ := (mem_filter.mp hy).2.2
    rcases lt_trichotomy k j with lt|eq|gt
    · have h := prj k lt; rw [hk,abs_of_pos ha] at h; exact (lt_irrefl _ h)
    · subst j; linarith
    · have h := pre j gt; rw [hj,abs_neg,abs_of_pos ha] at h; exact (lt_irrefl _ h)
  have count := card_union_of_disjoint disj; rw [← card] at count
  refine ⟨card,disj,by omega,?_⟩; intro h
  have nz : ((up ∪ dn).card:ℚ) ≠ 0 := by positivity
  apply (div_eq_iff nz).mpr
  have eq : (2:ℚ)*up.card=(up∪dn).card := by exact_mod_cast (by omega : 2*up.card=(up∪dn).card)
  linarith

end MathlibExt.Complexity
