/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Counting continuation plans at a binary subgame -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SubgamePlanMultiplicity

open Finset

/-- **Full equilibrium plans at a binary decision.** Let $L,R$ be the finite sets of pure
subgame-perfect continuation plans on the two branches. Each plan specifies its terminal
outcome, and the deciding player values that outcome by $u$. A full plan chooses both
continuations, including the one off the realized path, and one maximizing root action.
Count each distinct action and pair of continuations separately. A tie therefore admits
two root actions, even if both branches produce exactly the same terminal outcome.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.1.2 and following discussion,
p. 115, describe extensive form and subgame perfection. This finite plan count is defined here. -/
def plans {L R Z : Type*} [Fintype L] [Fintype R] (l : L → Z) (r : R → Z) (u : Z → ℝ) :=
  univ.filter (fun a : Bool × L × R => if a.1 then u (r a.2.2) ≤ u (l a.2.1)
    else u (l a.2.1) ≤ u (r a.2.2))

/-- **Number of full plans realizing an outcome.** For each left continuation producing
$z$, count every right continuation whose payoff is no greater than $u(z)$, and add the
opposite-branch count. Equivalently the multiplicity is the number of left continuations
producing $z$ times the cumulative count on the right, plus the number producing $z$ on
the right times the cumulative count on the left. This counts plans, not distinct reachable
outcomes. It applies recursively with the continuation plans of each child as inputs.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.1, p. 115, discusses backward induction.
The pure-plan multiplicity formula is proved here. -/
theorem histogram {L R Z : Type*} [Fintype L] [Fintype R] [DecidableEq Z]
    (l : L → Z) (r : R → Z) (u : Z → ℝ) (z : Z) :
    ((plans l r u).filter (fun a => (if a.1 then l a.2.1 else r a.2.2)=z)).card =
      (univ.filter fun i => l i=z).card * (univ.filter fun j => u (r j) ≤ u z).card+
      (univ.filter fun i => u (l i) ≤ u z).card * (univ.filter fun j => r j=z).card := by
  classical
  let left := ((univ.filter fun i => l i=z) ×ˢ (univ.filter fun j => u (r j) ≤ u z))
  let right := ((univ.filter fun i => u (l i) ≤ u z) ×ˢ (univ.filter fun j => r j=z))
  let S := ({true} : Finset Bool) ×ˢ left
  let T := ({false} : Finset Bool) ×ˢ right
  have eq : (plans l r u).filter (fun a => (if a.1 then l a.2.1 else r a.2.2)=z) = S ∪ T := by
    ext ⟨b, i, j⟩; cases b <;> simp [plans, S, T, left, right] <;> aesop
  have dis : Disjoint S T := by rw [disjoint_left]; rintro ⟨b, i, j⟩ hs ht; simp_all [S, T]
  rw [eq, card_union_of_disjoint dis]; simp [S, T, left, right]

/-- **Bias from uniformly sampling full plans.** Compare two sampling rules at a binary
node. One draws a full maximizing plan uniformly. The other draws each pair of child plans
uniformly, choosing a maximizing root action and splitting ties equally. If $a,b,t$ are
the counts of strictly left-winning, strictly right-winning, and tied pairs, and
$N=a+b+t>0$, then the first left probability minus the second is
$t(b-a)/(2N(N+t))$. The rules agree on the left probability exactly when ties are absent
or the two strict counts agree. Both continuation sets are assumed nonempty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.1, p. 115, compares continuations by their
payoffs. The difference between the two sampling conventions is proved here. -/
theorem sampling {L R Z : Type*} [Fintype L] [Fintype R] [Nonempty L] [Nonempty R]
    (l : L → Z) (r : R → Z) (u : Z → ℝ) : let P := plans l r u
    let a := (univ.filter (fun s : L × R => u (r s.2)<u (l s.1))).card
    let b := (univ.filter (fun s : L × R => u (l s.1)<u (r s.2))).card
    let t := (univ.filter (fun s : L × R => u (l s.1)=u (r s.2))).card
    let N := Fintype.card (L × R); let full := ((P.filter fun s => s.1=true).card : ℝ) / P.card
    let localProb := ((a : ℝ) + t / 2) / N
    P.card=N + t ∧ full - localProb = (t : ℝ) * (b - a) / (2 * N * (N + t)) ∧
      (full=localProb ↔ t=0 ∨ a=b) := by
  classical
  intro P a b t N full localProb
  let A := univ.filter (fun s : L × R => u (r s.2)<u (l s.1))
  let B := univ.filter (fun s : L × R => u (l s.1)<u (r s.2))
  let E := univ.filter (fun s : L × R => u (l s.1)=u (r s.2))
  have raw : A.card + B.card + E.card=N := by
    simp only [A, B, E, card_filter,← sum_add_distrib]; change _=Fintype.card (L × R)
    calc _ = ∑ _ : L × R, (1 : ℕ) := sum_congr rfl fun _ _ => by split_ifs <;> grind
         _ = _ := by simp
  have leftCount : (P.filter fun s => s.1=true).card=a + t := by
    change ((plans l r u).filter _).card=A.card + E.card
    have H : (plans l r u).filter (fun s => s.1=true) = ({true}:Finset Bool) ×ˢ (A ∪ E) := by
      ext ⟨v, i, j⟩; cases v <;> simp [plans, A, E]; grind
    have dis : Disjoint A E := by rw [disjoint_left]; intro x; simp [A, E]; grind
    rw [H, card_product, card_singleton, one_mul, card_union_of_disjoint dis]
  have rightCount : (P.filter fun s => ¬s.1=true).card=b + t := by
    change ((plans l r u).filter _).card=B.card + E.card
    have H : (plans l r u).filter (fun s => ¬s.1=true) = ({false}:Finset Bool) ×ˢ (B ∪ E) := by
      ext ⟨v, i, j⟩; cases v <;> simp [plans, B, E]; grind
    have dis : Disjoint B E := by rw [disjoint_left]; intro x; simp [B, E]; grind
    rw [H, card_product, card_singleton, one_mul, card_union_of_disjoint dis]
  have split := card_filter_add_card_filter_not (s := P) (fun s => s.1=true)
  change a + b + t=N at raw
  have size : P.card=N + t := by omega
  have nn : (0 : ℝ)<N := by exact_mod_cast (Fintype.card_pos (α := L × R))
  have nnt : (0 : ℝ)<N + t := by positivity
  have delta : full - localProb=(t : ℝ) * (b - a) / (2 * N * (N + t)) := by
    dsimp only [full, localProb]; rw [leftCount, size]; push_cast
    have n : (a : ℝ) + b + t=N := by exact_mod_cast raw
    field_simp; rw [← n]; ring
  refine ⟨size, delta, ?_⟩; rw [← sub_eq_zero, delta, div_eq_zero_iff, mul_eq_zero];
  simp only [ne_of_gt nn, ne_of_gt nnt, mul_eq_zero, sub_eq_zero, Nat.cast_eq_zero,
    Nat.cast_inj, OfNat.ofNat_ne_zero, or_false]; tauto

end MathlibExt.GameTheory.SubgamePlanMultiplicity
