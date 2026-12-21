/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Greedy.MatroidGreedy
public import Mathlib.Basic.Real.Basic

/-!
# Matroid greedy with nonnegative real weights

CLRS (third edition, §16.4, Theorem 16.11) states that GREEDY returns an optimal subset of a
weighted matroid for every positive weight function, with no integrality restriction.
`matroidGreedy_optimal` (`CSLibExt.Algorithms.Lean.Greedy.MatroidGreedy`) covers weights in `ℕ`
and `matroidGreedy_int_optimal` (`CSLibExt.Algorithms.Lean.Greedy.GreedyAudit`) weights in `ℤ`
that are nonnegative on the ground set. This file proves the theorem for weights in any linearly
ordered additive monoid, in particular `ℝ`, that are nonnegative on the ground set.

* `card_filter_le_le_matroidGreedy`: for every threshold `r`, an independent set has at most as
  many elements of weight at least `r` as the greedy result. It applies
  `card_filter_le_matroidGreedy` to the `0`/`1` weight `x ↦ if r ≤ w x then 1 else 0`.
* `sum_le_sum_of_forall_card_filter_le`: if `B` has nonnegative weights and, at every threshold,
  at least as many elements of `B` as of `A` weigh at least the threshold, then `A` weighs at
  most `B`. The proof removes a heaviest element from each set and inducts on `A`.
* `matroidGreedy_optimal_of_nonneg`: with a listing of the ground set in nonincreasing weight
  order and weights nonnegative on the ground set, greedy returns a base that weighs at least as
  much as every finite independent set.
* `matroidGreedy_real_optimal`: the same statement for `w : α → ℝ`.
-/

public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM

universe u v

/-! ## Comparing sums through threshold counts -/

/-- **Threshold counts bound sums.** Let $\iota$ be a type, let $\beta$ be a linearly ordered
additive commutative monoid, let $w : \iota \to \beta$ and let $A$ and $B$ be finite subsets of
$\iota$ with $w(x) \ge 0$ for every $x \in B$. If for every $r \in \beta$ the number of
$x \in A$ with $r \le w(x)$ is at most the number of $x \in B$ with $r \le w(x)$, then
$\sum_{x \in A} w(x) \le \sum_{x \in B} w(x)$. -/
theorem sum_le_sum_of_forall_card_filter_le {ι : Type u} {β : Type v} [AddCommMonoid β]
    [LinearOrder β] [IsOrderedAddMonoid β] (w : ι → β) :
    ∀ A B : Finset ι, (∀ x ∈ B, 0 ≤ w x) →
      (∀ r, (A.filter fun x => r ≤ w x).card ≤ (B.filter fun x => r ≤ w x).card) →
      ∑ x ∈ A, w x ≤ ∑ x ∈ B, w x := by
  classical
  intro A
  induction A using Finset.strongInduction with
  | _ A ih =>
    intro B hB hcard
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simpa using Finset.sum_nonneg hB
    obtain ⟨a, ha, hamax⟩ := A.exists_max_image w hA
    have hpos : 0 < (B.filter fun x => w a ≤ w x).card :=
      have haA : a ∈ A.filter fun x => w a ≤ w x := Finset.mem_filter.2 ⟨ha, le_refl (w a)⟩
      lt_of_lt_of_le (Finset.card_pos.2 ⟨a, haA⟩) (hcard (w a))
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at hb₀
    obtain ⟨b, hb, hbmax⟩ := B.exists_max_image w ⟨b₀, hb₀.1⟩
    have hab : w a ≤ w b := hb₀.2.trans (hbmax b₀ hb₀.1)
    have hrest : ∑ x ∈ A.erase a, w x ≤ ∑ x ∈ B.erase b, w x := by
      refine ih (A.erase a) (Finset.erase_ssubset ha) (B.erase b)
        (fun x hx => hB x (Finset.mem_of_mem_erase hx)) fun r => ?_
      by_cases hr : r ≤ w a
      · rw [Finset.filter_erase, Finset.filter_erase,
          Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ha, hr⟩),
          Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hb, hr.trans hab⟩)]
        exact Nat.sub_le_sub_right (hcard r) 1
      · have hempty : ((A.erase a).filter fun x => r ≤ w x) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          exact fun x hx hrx => hr (hrx.trans (hamax x (Finset.mem_of_mem_erase hx)))
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _
    rw [← Finset.add_sum_erase A w ha, ← Finset.add_sum_erase B w hb]
    exact add_le_add hab hrest

/-! ## Greedy with weights in a linear order -/

variable {α : Type u} [DecidableEq α] {M : Matroid α} {indep : Finset α → Bool}

/-- **Greedy wins at every threshold.** Let $M$ be a matroid on a type $\alpha$, let $O$ be an
oracle that accepts a finite set $A \subseteq \alpha$ exactly when $A$ is independent in $M$,
let $\beta$ be a linear order, let $w : \alpha \to \beta$ and let $L$ be a list in nonincreasing
order of $w$. Let $G$ be the set returned by the greedy algorithm with oracle $O$ on $L$. Then
for every finite independent set $I$ of $M$ whose elements all occur in $L$ and every
$r \in \beta$, the number of $x \in I$ with $r \le w(x)$ is at most the number of $x \in G$ with
$r \le w(x)$. -/
theorem card_filter_le_le_matroidGreedy {β : Type v} [LinearOrder β]
    (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → β) {es : List α}
    (hsorted : es.Pairwise fun a b => w b ≤ w a) {I : Finset α} (hI : M.Indep ↑I)
    (hIes : ∀ x ∈ I, x ∈ es) (r : β) :
    (I.filter fun x => r ≤ w x).card ≤
      ((matroidGreedy indep es).ret.filter fun x => r ≤ w x).card := by
  have hsorted' : es.Pairwise fun a b =>
      (if r ≤ w b then 1 else 0 : ℕ) ≤ if r ≤ w a then 1 else 0 :=
    hsorted.imp @fun a b hab => by
      by_cases hb : r ≤ w b
      · simp [hb, hb.trans hab]
      · simp [hb]
  have h := card_filter_le_matroidGreedy hind (fun x => if r ≤ w x then 1 else 0) hsorted' hI
    hIes 0
  have hc : ∀ S : Finset α, (S.filter fun x => 0 < (if r ≤ w x then 1 else 0 : ℕ)) =
      S.filter fun x => r ≤ w x := fun S =>
    Finset.filter_congr fun x _ => by by_cases hx : r ≤ w x <;> simp [hx]
  simpa only [hc] using h

/-- **Greedy returns a maximum-weight base for nonnegative weights.** Let $M$ be a matroid on a
type $\alpha$ with ground set $E$, let $O$ be an oracle that accepts a finite set
$A \subseteq \alpha$ exactly when $A$ is independent in $M$, let $\beta$ be a linearly ordered
additive commutative monoid and let $w : \alpha \to \beta$ satisfy $w(x) \ge 0$ for every
$x \in E$. Let $L$ be a list in which an element of $\alpha$ occurs if and only if it lies in
$E$, in nonincreasing order of $w$, and let $G$ be the set returned by the greedy algorithm with
oracle $O$ on $L$. Then $G$ is a base of $M$, and every finite independent set $I$ of $M$
satisfies $\sum_{x \in I} w(x) \le \sum_{x \in G} w(x)$.

Source: CLRS, third edition, Theorem 16.11. -/
theorem matroidGreedy_optimal_of_nonneg {β : Type v} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedAddMonoid β] (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → β)
    (hw : ∀ x ∈ M.E, 0 ≤ w x) {es : List α} (hground : ∀ x, x ∈ M.E ↔ x ∈ es)
    (hsorted : es.Pairwise fun a b => w b ≤ w a) :
    M.IsBase ↑(matroidGreedy indep es).ret ∧
      ∀ I : Finset α, M.Indep ↑I → ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x := by
  refine ⟨matroidGreedy_isBase hind es hground, fun I hI => ?_⟩
  have hIes : ∀ x ∈ I, x ∈ es := fun x hx =>
    (hground x).1 (hI.subset_ground (Finset.mem_coe.2 hx))
  exact sum_le_sum_of_forall_card_filter_le w I _
    (fun x hx => hw x ((hground x).2 ((matroidGreedy_indep hind es).2 x hx)))
    (card_filter_le_le_matroidGreedy hind w hsorted hI hIes)

/-- **Greedy returns a maximum-weight base for nonnegative real weights.** Let $M$ be a matroid on
a type $\alpha$ with ground set $E$, let $O$ be an oracle that accepts a finite set
$A \subseteq \alpha$ exactly when $A$ is independent in $M$, and let $w : \alpha \to \mathbb{R}$
satisfy $w(x) \ge 0$ for every $x \in E$. Let $L$ be a list in which an element of $\alpha$
occurs if and only if it lies in $E$, in nonincreasing order of $w$, and let $G$ be the set
returned by the greedy algorithm with oracle $O$ on $L$. Then $G$ is a base of $M$, and every
finite independent set $I$ of $M$ satisfies $\sum_{x \in I} w(x) \le \sum_{x \in G} w(x)$.

Source: CLRS, third edition, Theorem 16.11. -/
theorem matroidGreedy_real_optimal (hind : ∀ S, indep S = true ↔ M.Indep ↑S) (w : α → ℝ)
    (hw : ∀ x ∈ M.E, 0 ≤ w x) {es : List α} (hground : ∀ x, x ∈ M.E ↔ x ∈ es)
    (hsorted : es.Pairwise fun a b => w b ≤ w a) :
    M.IsBase ↑(matroidGreedy indep es).ret ∧
      ∀ I : Finset α, M.Indep ↑I → ∑ x ∈ I, w x ≤ ∑ x ∈ (matroidGreedy indep es).ret, w x :=
  matroidGreedy_optimal_of_nonneg hind w hw hground hsorted

end Cslib.Algorithms.Lean.TimeM
