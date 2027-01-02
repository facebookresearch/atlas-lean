/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.GridTauTwo

/-!
# The modal grid formula τ

The modal grid formula $\tau$ of the page, in the basic unimodal language `Cslib.Modal.Formula`,
over $45$ letters $P_{ij}$, $A_{ij}$ and $E^k_{ij}$ ($i, j, k < 3$).

The letters, the index shift `Cslib.Modal.GridTauTwo.succ3`, the finite conjunction and
disjunction `Cslib.Modal.GridTauTwo.conjoin` and `Cslib.Modal.GridTauTwo.disjoin` of a list, and
the formula `Cslib.Modal.GridTauTwo.followedBy` (*$P$ is followed by $Q_1, \ldots, Q_m$*) are
those of the larger formula $\tau_2$ in `CSLibExt.Logics.Modal.GridTauTwo`, whose letter type
also has letters $B_{ij}$, $F_{ij}$ and $G^\ell_{ij}$ that do not occur in $\tau$. The second and
fourth clauses of $\tau$ are the clauses `Cslib.Modal.GridTauTwo.clauseP` and
`Cslib.Modal.GridTauTwo.clauseE` of $\tau_2$. The first and third clauses differ from those of
$\tau_2$: the first ranges over the $45$ letters only (`exactlyOneTau`, over `tauLabels` and
`tauLabelPairs`), and the third has no letter $F_{ij}$ (`clauseATau`). The finite conjunctions
and disjunctions are grouped to the right; a list of one formula gives that formula, so the
nonempty lists used here produce no $\top$ or $\bot$.

The lemmas `satisfies_conjoin`, `satisfies_disjoin`, `satisfies_followedBy` and
`valid_followedBy_iff` compute the meaning of these formulas in a Kripke model.
-/

@[expose] public section

namespace Cslib.Modal.GridTau

open Cslib.Modal Cslib.Modal.GridTauTwo

/-- **The 45 letters of τ.** The list of the propositional letters $P_{ij}$, $A_{ij}$,
$E^0_{ij}$, $E^1_{ij}$ and $E^2_{ij}$ for $i, j \in \{0, 1, 2\}$, with the pairs $(i, j)$ in
increasing lexicographic order and, for each pair, the five letters in this order. It has $45$
entries, all distinct.

Source: derived here. -/
def tauLabels : List GridLabel :=
  allFin3.flatMap fun i =>
    allFin3.flatMap fun j =>
      [GridLabel.P i j, GridLabel.A i j] ++ allFin3.map fun k => GridLabel.E i j k

/-- **Ordered pairs of distinct letters of τ.** The list of the ordered pairs $(Q, Q')$ of
distinct letters among the $45$ letters of $\tau$, with $Q$ running through the list of letters
in order and, for each $Q$, the letter $Q'$ running through the other letters in order. Both
$(Q, Q')$ and $(Q', Q)$ occur.

Source: derived here. -/
def tauLabelPairs : List (GridLabel × GridLabel) :=
  tauLabels.flatMap fun Q =>
    tauLabels.filterMap fun R => if Q = R then none else some (Q, R)

/-- **The first clause of τ.** The conjunction of two formulas: the disjunction of the $45$
letters of $\tau$, in the order of their list, and the conjunction of the formulas
$\neg(Q \wedge Q')$ over all ordered pairs $(Q, Q')$ of distinct letters among them, in the order
of their list. Both lists are nonempty, and the conjunctions and disjunctions are grouped to the
right.

Source: derived here. -/
def exactlyOneTau : Formula GridLabel :=
  Formula.and (disjoin (tauLabels.map Formula.atom))
    (conjoin (tauLabelPairs.map fun p => Formula.neg (Formula.and (.atom p.1) (.atom p.2))))

/-- **The third clause of τ.** The conjunction, over the pairs $(i, j)$ with
$i, j \in \{0, 1, 2\}$ in increasing lexicographic order and grouped to the right, of the
formulas: $A_{ij}$ is followed by $P_{i^+j^+}, E^0_{ij}, E^1_{ij}, E^2_{ij}$, where
$i^+ = (i + 1) \bmod 3$ and $j^+ = (j + 1) \bmod 3$.

Source: derived here. -/
def clauseATau : Formula GridLabel :=
  conjoin (allFin3.flatMap fun i =>
    allFin3.map fun j =>
      followedBy (GridLabel.A i j)
        (GridLabel.P (succ3 i) (succ3 j) :: allFin3.map fun k => GridLabel.E i j k))

/-- **The modal grid formula τ.** In the basic unimodal language, take the $45$ distinct
propositional letters $P_{ij}$, $A_{ij}$ and $E^k_{ij}$, with $i, j, k \in \{0, 1, 2\}$, and
write $i^+ = (i + 1) \bmod 3$ and $j^+ = (j + 1) \bmod 3$. For letters $P, Q_1, \ldots, Q_m$
with $m \ge 1$, the formula *$P$ is followed by $Q_1, \ldots, Q_m$* is

$$
P \to \Big(\bigwedge_{a=1}^{m} \Diamond Q_a \wedge \Box \bigvee_{a=1}^{m} Q_a\Big),
$$

whose conjunction and disjunction have exactly the $m$ listed members, grouped to the right. It
holds at every world of a model exactly when every world where $P$ holds has, for each $a$, a
successor where $Q_a$ holds, and every successor of such a world satisfies
$Q_1 \vee \cdots \vee Q_m$. The formula $\tau$ is the conjunction, in this order and grouped to
the right, of the following four formulas:

1. the conjunction of the disjunction of the $45$ letters with the conjunction of the formulas
   $\neg(Q \wedge Q')$ over all ordered pairs of distinct letters $Q, Q'$ among them, the letters
   and the pairs taken in a fixed order and grouped to the right, so that every world carries
   exactly one of the $45$ letters;
2. the conjunction over all $i, j$ of the formulas: $P_{ij}$ is followed by
   $P_{i^+j}, P_{ij^+}, A_{ij}$;
3. the conjunction over all $i, j$ of the formulas: $A_{ij}$ is followed by
   $P_{i^+j^+}, E^0_{ij}, E^1_{ij}, E^2_{ij}$;
4. the conjunction over all $i, j, k$ of the formulas: $E^k_{ij}$ is followed by $A_{ij}$.

The conjunctions over the indices take the index tuples in increasing lexicographic order and
are grouped to the right, and the first conjunct of $\tau$ is the formula of item 1. Here $\neg$,
$\wedge$, $\vee$ and $\Diamond = \neg\Box\neg$ are the abbreviations of the modal syntax, and no
other propositional letter occurs in $\tau$.

Source: [J. Michaliszyn, J. Otop and P. Witkowski, *Satisfiability vs. Finite Satisfiability in
Elementary Modal Logics* (Section 3, p. 145, the letters, the definition of followed by and
conditions (i) and (ii); p. 146, conditions (iii) and (iv))][michaliszyn2012satisfiability]
(not read; unverified). -/
def modalGridTau : Formula GridLabel :=
  conjoin [exactlyOneTau, clauseP, clauseATau, clauseE]

universe u

variable {World : Type u}

/-- **Satisfaction of a finite conjunction.** In a Kripke model, a world satisfies the
conjunction of a list of formulas, grouped to the right, with the formula itself for a list of
one formula and $\top$ for the empty list, exactly when it satisfies every formula of the list.

Source: derived here. -/
theorem satisfies_conjoin (M : KripkeModel World GridLabel) (w : World) :
    ∀ L : List (Formula GridLabel), M.Satisfies w (conjoin L) ↔ ∀ φ ∈ L, M.Satisfies w φ
  | [] => by simp [conjoin]
  | [p] => by simp [conjoin]
  | p :: q :: ps => by
    show M.Satisfies w (Formula.and p (conjoin (q :: ps))) ↔ _
    rw [KripkeModel.satisfies_and, satisfies_conjoin M w (q :: ps)]
    simp only [List.forall_mem_cons]

/-- **Satisfaction of a finite disjunction.** In a Kripke model, a world satisfies the
disjunction of a list of formulas, grouped to the right, with the formula itself for a list of
one formula and $\bot$ for the empty list, exactly when it satisfies some formula of the list.

Source: derived here. -/
theorem satisfies_disjoin (M : KripkeModel World GridLabel) (w : World) :
    ∀ L : List (Formula GridLabel), M.Satisfies w (disjoin L) ↔ ∃ φ ∈ L, M.Satisfies w φ
  | [] => by simp [disjoin]
  | [p] => by simp [disjoin]
  | p :: q :: ps => by
    show M.Satisfies w (Formula.or p (disjoin (q :: ps))) ↔ _
    rw [KripkeModel.satisfies_or, satisfies_disjoin M w (q :: ps)]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]

/-- **Satisfaction of a followed-by formula.** In a Kripke model, a world $w$ satisfies
the formula *$P$ is followed by $Q_1, \ldots, Q_m$* exactly when, if $P$ holds at $w$, then for
each $a$ some successor of $w$ satisfies $Q_a$, and every successor of $w$ satisfies one of
$Q_1, \ldots, Q_m$. This holds for every $m$, including $m = 0$.

Source: derived here. -/
theorem satisfies_followedBy (M : KripkeModel World GridLabel) (w : World) (P : GridLabel)
    (Qs : List GridLabel) :
    M.Satisfies w (followedBy P Qs) ↔
      (M.valuation w P →
        (∀ Q ∈ Qs, ∃ v, M.rel w v ∧ M.valuation v Q) ∧
          ∀ v, M.rel w v → ∃ Q ∈ Qs, M.valuation v Q) := by
  have hex (v : World) : (∃ φ ∈ Qs.map Formula.atom, M.Satisfies v φ) ↔
      ∃ Q ∈ Qs, M.valuation v Q := by
    constructor
    · rintro ⟨φ, hφ, hv⟩
      obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hφ
      exact ⟨Q, hQ, hv⟩
    · rintro ⟨Q, hQ, hv⟩
      exact ⟨Formula.atom Q, List.mem_map.mpr ⟨Q, hQ, rfl⟩, hv⟩
  simp only [followedBy, KripkeModel.satisfies_imp, KripkeModel.satisfies_atom,
    KripkeModel.satisfies_and, satisfies_conjoin, satisfies_disjoin, List.forall_mem_map,
    KripkeModel.satisfies_dia, KripkeModel.satisfies_box, hex]

/-- **When a followed-by formula holds everywhere.** The formula *$P$ is followed by
$Q_1, \ldots, Q_m$* holds at every world of a Kripke model exactly when every world where $P$
holds has, for each $a$, a successor where $Q_a$ holds, and every successor of such a world
satisfies one of $Q_1, \ldots, Q_m$.

Source: derived here. -/
theorem valid_followedBy_iff (M : KripkeModel World GridLabel) (P : GridLabel)
    (Qs : List GridLabel) :
    M.Valid (followedBy P Qs) ↔
      ∀ w, M.valuation w P →
        (∀ Q ∈ Qs, ∃ v, M.rel w v ∧ M.valuation v Q) ∧
          ∀ v, M.rel w v → ∃ Q ∈ Qs, M.valuation v Q :=
  forall_congr' fun w => satisfies_followedBy M w P Qs

end Cslib.Modal.GridTau
