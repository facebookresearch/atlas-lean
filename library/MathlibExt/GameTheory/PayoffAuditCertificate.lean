/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Least-cost payoff disclosures certifying a pure equilibrium -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PayoffAuditCertificate

open Finset

/-- **Robust pure-equilibrium audit.** A fixed profile gives player $i$ payoff $a_i$, and a
unilateral deviation $j$ by player $o(j)$ gives that player $b_j$. The public intervals
$[l_i,u_i]$ and $[L_j,U_j]$ constrain the candidate completions. Whether the actual values $a_i$
and $b_j$ lie in them is not part of the definition, which holds vacuously when a disclosed value
does not. A single query of the incumbent profile reveals its entire payoff vector; each deviation
query reveals that deviator's payoff. All undisclosed cells vary independently within their
intervals. A certificate rules out every profitable unilateral deviation in every completion. It
is not a model of the players' information.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the pure Nash
condition. The independent-interval audit model is defined here. -/
def Safe {I J : Type*} (o : J → I) (l u a : I → ℝ) (L U b : J → ℝ)
    (readAll : Bool) (Q : Finset J) := ∀ (x : I → ℝ) (y : J → ℝ),
  (∀ i, x i ∈ Set.Icc (l i) (u i)) → (∀ j, y j ∈ Set.Icc (L j) (U j)) →
  (readAll=true → x=a) → (∀ j ∈ Q, y j=b j) → ∀ j, y j ≤ x (o j)

/-- **Mandatory deviation queries for either incumbent-query decision.** Fix all true
payoffs within their stated intervals. Let $s_i$ be $a_i$ if the incumbent vector is queried
and $l_i$ otherwise. Certification is possible for that decision exactly when every true
deviation payoff is at most $s_{o(j)}$. When possible, a set of deviation queries suffices
precisely when it includes every $j$ whose public upper endpoint exceeds $s_{o(j)}$. Equality
requires no query because the equilibrium test allows ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, permits ties between
best replies. The necessary and sufficient disclosure set is proved here. -/
theorem required {I J : Type*} [Fintype J] (o : J → I) (l u a : I → ℝ)
    (L U b : J → ℝ) (ha : ∀ i, a i ∈ Set.Icc (l i) (u i)) (hb : ∀ j, b j ∈ Set.Icc (L j) (U j))
    (v : Bool) (Q : Finset J) : let s := fun i => if v then a i else l i
    Safe o l u a L U b v Q ↔ (∀ j, b j ≤ s (o j)) ∧ (univ.filter fun j => s (o j)<U j) ⊆ Q := by
  classical
  intro s
  let Y := fun j => if j ∈ Q then b j else U j
  have sx i : s i ∈ Set.Icc (l i) (u i) := by cases v <;> simp_all [s, Set.mem_Icc]; grind
  have sy j : Y j ∈ Set.Icc (L j) (U j) := by dsimp [Y]; split_ifs <;> grind
  constructor
  · intro cert; have w := cert s Y sx sy (by cases v <;> simp [s])
      (fun j hj => by simp [Y, hj])
    constructor
    · intro j; by_cases h : j ∈ Q
      · simpa [Y, h] using w j
      · exact (hb j).2.trans (by simpa [Y, h] using w j)
    · intro j hj; by_contra h; have ub : U j ≤ s (o j) := by simpa [Y, h] using w j
      exact (not_lt_of_ge ub) (mem_filter.mp hj).2
  · rintro ⟨ok, needed⟩ x y box up hx hq j
    have lower : s (o j) ≤ x (o j) := by cases v <;> simp_all [s, Set.mem_Icc]
    by_cases asked : j ∈ Q
    · rw [hq j asked]; exact (ok j).trans lower
    · have cap : U j ≤ s (o j) := le_of_not_gt fun bad => asked (needed (by simpa using bad))
      exact (up j).2.trans (cap.trans lower)

/-- **Minimum cost of a public equilibrium certificate.** Suppose the true profile is a pure
equilibrium and all true payoffs lie in their intervals, $a_i\in[l_i,u_i]$ and $b_j\in[L_j,U_j]$.
The fee for revealing the incumbent vector is arbitrary; the fees for individual deviations are
nonnegative. One feasible plan pays the incumbent fee and audits precisely the deviations whose
upper endpoints exceed the true incumbent payoff for their player. If all true deviation payoffs
are already below or equal to their players' incumbent lower bounds, a second plan omits the
incumbent query but must audit every deviation threatening a lower bound. The minimum cost is the
lesser feasible plan cost. Otherwise the first plan cost is necessary and sufficient. Zero fees
and an empty deviation set are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
payoffs at a fixed profile. The shared-query audit optimum is proved here. -/
theorem minimum {I J : Type*} [Fintype J] (o : J → I) (l u a : I → ℝ)
    (L U b : J → ℝ) (ha : ∀ i, a i ∈ Set.Icc (l i) (u i)) (hb : ∀ j, b j ∈ Set.Icc (L j) (U j))
    (eqm : ∀ j, b j ≤ a (o j)) (K : ℝ) (fee : J → ℝ) (nn : ∀ j, 0 ≤ fee j) :
    let sumFee := fun S : Finset J => ∑ j ∈ S, fee j
    let cheap := sumFee (univ.filter fun j => l (o j)<U j)
    let shared := K + sumFee (univ.filter fun j => a (o j)<U j)
    IsLeast {z : ℝ | ∃ (v : Bool) (Q : Finset J), Safe o l u a L U b v Q ∧
      z=(if v then K else 0) + sumFee Q}
      (if ∀ j, b j ≤ l (o j) then min cheap shared else shared) := by
  classical
  intro sumFee cheap shared
  let X := univ.filter fun j => a (o j)<U j; let Y := univ.filter fun j => l (o j)<U j
  let V := {z : ℝ | ∃ (v : Bool) (Q : Finset J), Safe o l u a L U b v Q ∧
    z=(if v then K else 0) + sumFee Q}
  have A : shared ∈ V := ⟨true, X, (required o l u a L U b ha hb true X).2 ⟨eqm, Subset.rfl⟩, rfl⟩
  have B (ok : ∀ j, b j ≤ l (o j)) : cheap ∈ V :=
    ⟨false, Y, (required o l u a L U b ha hb false Y).2 ⟨ok, Subset.rfl⟩, by simp [cheap, Y]⟩
  have mono {S T : Finset J} (h : S ⊆ T) : sumFee S ≤ sumFee T :=
    sum_le_sum_of_subset_of_nonneg h fun j _ _ => nn j
  refine ⟨?_, ?_⟩
  · split_ifs with ok
    · rcases le_total cheap shared with h | h
      · rw [min_eq_left h]; exact B ok
      · rw [min_eq_right h]; exact A
    · exact A
  · rintro z ⟨v, Q, cert, rfl⟩; have info := (required o l u a L U b ha hb v Q).1 cert; cases v
    · obtain ⟨ok, sub⟩ := info; change ∀ j, b j ≤ l (o j) at ok
      rw [ite_eq_left ok]; simpa using (min_le_left cheap shared).trans (mono sub)
    · have cost : shared ≤ K + sumFee Q := add_le_add_right (mono info.2) K
      split_ifs <;> simp_all [min_le_iff]

end MathlibExt.GameTheory.PayoffAuditCertificate
