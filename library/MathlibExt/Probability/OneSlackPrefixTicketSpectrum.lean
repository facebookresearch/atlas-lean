/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-!
# Integral ticket retention under next-bit constraints

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Definition 7.15, p. 227. Vadhan measures predictability of the next bit from a prefix. The
finite integer imbalance constraints and retention spectrum are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.OneSlackPrefixTicketSpectrum

/-- **Integer ticket constraints on a full binary prefix tree.** A leaf carries lower
and upper occupancy bounds. A fork carries a target difference of its two child counts
and the two subtrees. For ticket populations use nonnegative leaf lower bounds. Signed
leaf quotas are also allowed in the algebraic formulation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Definition 7.15, p. 227. Vadhan conditions next-bit predictions on prefixes. This integer
prefix-quota tree is defined here. -/
inductive Tree where
  | leaf (lo hi : ℤ)
  | fork (target : ℤ) (left right : Tree)

/-- **Attainability with a one-ticket tolerance in each next-bit split.** Child totals
must add to the parent total. Their difference, left minus right, may be one below the
specified target, equal to it, or one above it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Definition 7.15, p. 227. Vadhan studies the next bit given earlier outputs. The integral
one-ticket constraint is defined here. -/
def admits : Tree → ℤ → Prop
  | .leaf a b, n => a≤n ∧ n≤b
  | .fork t L R, n => ∃ x y, admits L x ∧ admits R y ∧ x+y=n ∧ t-1≤x-y ∧ x-y≤t+1

/-- **Inclusive endpoints of the retained-count spectrum.** An inverted interval is
empty. A fork with a feasible child on both sides combines lower and upper limits on
the total with those forced by the allowed child-count difference.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Definition 7.15, p. 227. Vadhan motivates next-bit tests. This bottom-up count
calculation is derived here. -/
def limits : Tree → ℤ × ℤ
  | .leaf a b => (a,b)
  | .fork t L R =>
    let (a,b) := limits L; let (c,d) := limits R
    if a≤b ∧ c≤d then (max (a+c) (max (2*a-t-1) (2*c+t-1)),
      min (b+d) (min (2*b-t+1) (2*d+t+1))) else (1,0)

/-- **One ticket of local slack prevents holes in the attainable root counts.** For
any finite binary quota tree the feasible integer totals are precisely the inclusive
interval between the computed limits. No rounding constraint from a deeper level is
needed. For comparison, a zero-slack fork with target difference zero and two child
capacities from zero to one can attain exactly zero and two tickets, not one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.3.2, Definition 7.15, p. 227. Vadhan formulates next-bit unpredictability. The exact integer
retention interval and the zero-slack obstruction are proved here. -/
theorem spectrum (T : Tree) :
    (∀ n, admits T n ↔ (limits T).1≤n ∧ n≤(limits T).2) ∧
      ∀ n : ℤ,(∃ x y : ℤ,0≤x ∧ x≤1 ∧ 0≤y ∧ y≤1 ∧ x=y ∧ x+y=n) ↔ n=0 ∨ n=2 := by
  have holes (n : ℤ) : (∃ x y : ℤ,0≤x ∧ x≤1 ∧ 0≤y ∧ y≤1 ∧ x=y ∧ x+y=n) ↔ n=0 ∨ n=2 := by
    constructor
    · rintro ⟨x,y,h,k,l,m,e,s⟩; omega
    · rintro (rfl|rfl)
      · exact ⟨0,0,by decide⟩
      · exact ⟨1,1,by decide⟩
  refine ⟨?_,holes⟩
  induction T with
  | leaf a b => intro n; rfl
  | fork t L R ih jh =>
    intro n; obtain ⟨a,b,e⟩ : ∃ a b,limits L=(a,b) := ⟨_,_,rfl⟩
    obtain ⟨c,d,f⟩ : ∃ c d,limits R=(c,d) := ⟨_,_,rfl⟩
    simp only [e] at ih; simp only [f] at jh
    simp only [limits,e,f,admits,ih,jh]; by_cases ok : a≤b ∧ c≤d
    · simp only [ite_eq_left ok,max_le_iff,le_min_iff]; constructor
      · rintro ⟨x,y,⟨_,_⟩,⟨_,_⟩,_,_,_⟩; omega
      · rintro ⟨⟨_,_,_⟩,_,_,_⟩; let x := max a (max (n-d) ((n+t)/2))
        refine ⟨x,n-x,?_⟩; dsimp only [x]; omega
    · simp only [ite_eq_right ok]; constructor
      · rintro ⟨x,y,⟨_,_⟩,⟨_,_⟩,_,_,_⟩; omega
      · omega

end MathlibExt.Probability.OneSlackPrefixTicketSpectrum
