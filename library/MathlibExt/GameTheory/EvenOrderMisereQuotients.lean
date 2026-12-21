/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.NumberTheory.DivisorCountParity

/-!
# Even order of finite misère quotients

Positions have finite option sets and a decreasing rank. The sum rule specifies moves in
exactly one summand. Indistinguishability compares recursively computed outcomes after adding
each context in the chosen universe; no outcome identities are part of the game structure.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MisereQuotient

variable (G : Type*) [AddCommMonoid G]

/-- **Finite impartial positions with disjunctive sum.** The commutative monoid $G$ represents
games, with $0$ the unique terminal position. Each option set is finite; a natural rank
decreases on every move. The options of $x+y$ are exactly the results of moving in one
component and leaving the other unchanged. The carrier need not be finite.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lectures 1 and 4; structural presentation for
Propositions 4.5–4.7 and Corollary 4.8. -/
structure Rules where
  /-- Legal one-move successors, the same for either player. -/
  options : G → Finset G
  /-- A bound that strictly decreases on moves. -/
  rank : G → ℕ
  /-- Each option has smaller rank than its parent. -/
  lt_rank : ∀ {x y}, y ∈ options x → rank y < rank x
  /-- Exactly the position $0$ has no options. -/
  terminal : ∀ x, options x = ∅ ↔ x = 0
  /-- A disjunctive move chooses either the left or the right summand. -/
  move_add : ∀ {x y z}, z ∈ options (x + y) ↔
    (∃ t ∈ options x, z = t + y) ∨ ∃ t ∈ options y, z = x + t

variable {G} (R : Rules G)

/-- **Misère P-position.** The player on turn loses at $x$ when a move is available but every
legal move gives the opponent a winning position. A player with no move wins under the
last-move-loses rule.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 1, misère outcome convention. -/
def Rules.Loses (R : Rules G) (x : G) : Prop :=
  (R.options x).Nonempty ∧ ∀ y, (h : y ∈ R.options x) → ¬ Rules.Loses R y
termination_by R.rank x
decreasing_by exact R.lt_rank h

/-- **One-step misère outcome rule.** A position $x$ in the ranked impartial rules $R$ is
losing if it offers at least one option and none of its options is losing. In particular the
terminal position is not losing.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 1; unfolding of the misère recursion. -/
theorem loses_iff (x : G) : R.Loses x ↔
    (R.options x).Nonempty ∧ ∀ y ∈ R.options x, ¬ R.Loses y := by rw [Rules.Loses]

private lemma zero_wins : ¬ R.Loses 0 := by
  rw [loses_iff, (R.terminal 0).mpr rfl]
  simp

private lemma star_loses {s : G} (hs : R.options s = {0}) : R.Loses s := by
  simp [loses_iff R s, hs, zero_wins R]

private lemma star_move {s : G} (hs : R.options s = {0}) (x : G) : x ∈ R.options (x + s) :=
  R.move_add.mpr (.inr ⟨0, hs ▸ Finset.mem_singleton_self _, (add_zero x).symm⟩)

private lemma not_loses_star {s : G} (hs : R.options s = {0}) {x : G} (hx : R.Loses x) :
    ¬ R.Loses (x + s) := fun h => (loses_iff R _).mp h |>.2 x (star_move R hs x) hx

private lemma star_options {s : G} (hs : R.options s = {0}) (x z : G) :
    z ∈ R.options (x + s) ↔ (∃ t ∈ R.options x, z = t + s) ∨ z = x := by
  rw [R.move_add, hs]; simp

/-- **Two stars cancel against arbitrary play.** Let $s$ have just one move, to the terminal
position. For any game $x$, including any sum already containing a context, adding two copies
of $s$ preserves the misère outcome.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 4, Corollary 4.8; the cancellation used for
the involution is proved here directly from the move rule. -/
theorem loses_add_two_stars {s : G} (hs : R.options s = {0}) (x : G) :
    R.Loses (x + s + s) ↔ R.Loses x := by
  constructor
  · intro h
    have hno := ((loses_iff R _).mp h).2
    refine (loses_iff R x).mpr ⟨?_, fun y hy hPy => ?_⟩
    · by_contra hn
      have hx := (R.terminal x).mp (Finset.not_nonempty_iff_eq_empty.mp hn)
      have := hno (x + s) (star_move R hs _) (by simpa [hx] using star_loses R hs)
      exact this
    · exact hno (y + s + s) (R.move_add.mpr (.inl ⟨y + s,
        R.move_add.mpr (.inl ⟨y, hy, rfl⟩), rfl⟩)) ((loses_add_two_stars hs y).mpr hPy)
  · intro h
    refine (loses_iff R _).mpr ⟨⟨_, star_move R hs _⟩, fun z hz => ?_⟩
    rcases (star_options R hs _ _).mp hz with ⟨t, ht, rfl⟩ | rfl
    · rcases (star_options R hs _ _).mp ht with ⟨y, hy, rfl⟩ | rfl
      · exact fun hP => ((loses_iff R x).mp h).2 y hy ((loses_add_two_stars hs y).mp hP)
      · exact not_loses_star R hs h
    · exact not_loses_star R hs h
termination_by R.rank x
decreasing_by all_goals exact R.lt_rank hy

variable (U : AddSubmonoid G)

/-- **Hereditary universe.** An additive submonoid $U$ contains the terminal game and is
closed under forming sums. It is hereditary if every immediate follower of a member also
belongs to $U$.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 3, Definition 3.1. -/
def Hereditary : Prop := ∀ x ∈ U, ∀ y ∈ R.options x, y ∈ U

private theorem reach_star (hU : Hereditary R U) (x : G) (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ s ∈ U, R.options s = {0} := by
  classical
  by_cases h : ∃ y ∈ R.options x, y ≠ 0
  · obtain ⟨y, hy, hn'⟩ := h
    exact reach_star hU y (hU x hx y hy) hn'
  · obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr (mt (R.terminal x).mp hn)
    have only (t) (ht : t ∈ R.options x) : t = 0 := by_contra fun e => h ⟨t, ht, e⟩
    exact ⟨x, hx, Finset.eq_singleton_iff_unique_mem.mpr ⟨only y hy ▸ hy, only⟩⟩
termination_by R.rank x
decreasing_by exact R.lt_rank hy

private lemma exists_star [Nontrivial U] (hU : Hereditary R U) :
    ∃ s : U, R.options s.val = {0} := by
  obtain ⟨x, hx⟩ := exists_ne (0 : U)
  obtain ⟨s, hs, hm⟩ := reach_star R U hU x x.property (fun h => hx (Subtype.ext h))
  exact ⟨⟨s, hs⟩, hm⟩

/-- **Misère quotient congruence.** Games $x,y$ in an additive universe $U$ are identified if
the outcomes of $x+h$ and $y+h$ agree for every context $h$ in $U$. Its quotient is the
monoid of these indistinguishability classes.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lectures 2–3, misère quotient construction. -/
def outcomeCongruence : AddCon U where
  r x y := ∀ h : U, R.Loses (x.val + h.val) ↔ R.Loses (y.val + h.val)
  iseqv := ⟨fun _ _ => Iff.rfl, fun e h => (e h).symm, fun e e' h => (e h).trans (e' h)⟩
  add' := by
    intro a b c d hab hcd h
    change R.Loses ((a.val + c.val) + h.val) ↔ R.Loses ((b.val + d.val) + h.val)
    exact (by simpa only [AddSubmonoid.coe_add, add_assoc] using hab (c + h) :
      R.Loses ((a.val + c.val) + h.val) ↔ R.Loses ((b.val + c.val) + h.val)).trans (by
        simpa only [AddSubmonoid.coe_add, add_left_comm, add_comm, add_assoc] using hcd (b + h))

/-- **Losing classes.** A class of the misère quotient belongs to the P-portion if its
representative loses. The zero context makes this independent of the representative.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lectures 2–3, the P-portion of the quotient. -/
def losingClass : (outcomeCongruence R U).Quotient → Prop :=
  Quotient.lift (fun x : U => R.Loses x.val) (fun _ _ h => propext (by simpa using h (0 : U)))

private theorem complement_rep [Nontrivial U] (hU : Hereditary R U) (x : U) :
    ∃ y : U, R.Loses (x.val + y.val) := by
  obtain ⟨s, hs⟩ := exists_star R U hU
  by_cases hx : x.val = 0
  · exact ⟨s, by simpa [hx] using star_loses R hs⟩
  have hm := Finset.nonempty_iff_ne_empty.mpr (mt (R.terminal x.val).mp hx)
  by_cases hP : R.Loses (x.val + x.val)
  · exact ⟨x, hP⟩
  obtain ⟨t, ht⟩ := hm
  have hsum : (R.options (x.val + x.val)).Nonempty := ⟨_, R.move_add.mpr (.inl ⟨t, ht, rfl⟩)⟩
  rw [loses_iff] at hP
  obtain ⟨q, hq, hlose⟩ : ∃ q ∈ R.options (x.val + x.val), R.Loses q := by
    by_contra! hn
    exact hP ⟨hsum, hn⟩
  rcases R.move_add.mp hq with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · exact ⟨⟨a, hU _ x.property _ ha⟩, by simpa only [add_comm] using hlose⟩
  · exact ⟨⟨a, hU _ x.property _ ha⟩, hlose⟩

/-- **P-complements exist.** In a hereditary additive universe containing a nonzero game,
each quotient class $x$ admits a class $y$ such that their sum is losing under misère play.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 4, Proposition 4.5. -/
theorem exists_losingClass_add [Nontrivial U] (hU : Hereditary R U)
    (x : (outcomeCongruence R U).Quotient) : ∃ y, losingClass R U (x + y) := by
  induction x using AddCon.induction_on with
  | H x =>
    obtain ⟨y, hy⟩ := complement_rep R U hU x
    exact ⟨(outcomeCongruence R U).mk' y, hy⟩

/-- **An option changes the quotient class.** In a nontrivial hereditary additive universe
$U$, a legal move $x\to y$ separates the classes of $x$ and $y$ under misère play.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 4, Proposition 4.6. -/
theorem class_ne_of_move [Nontrivial U] (hU : Hereditary R U) (x y : U)
    (hy : y.val ∈ R.options x.val) :
    (outcomeCongruence R U).mk' x ≠ (outcomeCongruence R U).mk' y := by
  obtain ⟨h, hh⟩ := complement_rep R U hU y
  intro he
  have e := (outcomeCongruence R U).eq.mp he h
  exact ((loses_iff R _).mp (e.mpr hh)).2 _ (R.move_add.mpr (.inl ⟨y.val, hy, rfl⟩)) hh

/-- **Star distinguishes every class from its translate.** In a nontrivial hereditary additive
universe, adding a position $s$ whose only option is zero changes each quotient class $x$.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 4, Proposition 4.7. -/
theorem add_star_ne [Nontrivial U] (hU : Hereditary R U) (s : U) (hs : R.options s.val = {0})
    (x : (outcomeCongruence R U).Quotient) : x + (outcomeCongruence R U).mk' s ≠ x := by
  induction x using AddCon.induction_on with
  | H x => exact class_ne_of_move R U hU (x + s) x (star_move R hs x.val)

/-- **Even order of the finite misère quotient.** For finite-option, rank-decreasing impartial
games with the disjunctive sum, take an additive universe $U$ closed under followers. If its
quotient by agreement in every $U$-context is finite and nontrivial, its cardinality is even.

Source: Aaron N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616),
arXiv:math/0612616v2, 21 December 2006, Lecture 4, Corollary 4.8. -/
theorem even_card_quotient (hU : Hereditary R U) [Finite (outcomeCongruence R U).Quotient]
    [Nontrivial (outcomeCongruence R U).Quotient] :
    Even (Nat.card (outcomeCongruence R U).Quotient) := by
  classical
  let C := outcomeCongruence R U
  have sur : Function.Surjective C.mk' := Quotient.mk_surjective
  have : Nontrivial U := sur.nontrivial
  let := Fintype.ofFinite C.Quotient
  obtain ⟨s, hs⟩ := exists_star R U hU
  let flip (x : C.Quotient) := x + C.mk' s
  have inv (x : C.Quotient) : flip (flip x) = x := by
    induction x using AddCon.induction_on with
    | H x =>
      apply (C.eq (a := x + s + s) (b := x)).mpr
      intro h
      simpa only [AddSubmonoid.coe_add, add_assoc, add_left_comm, add_comm] using
        loses_add_two_stars R hs (x.val + h.val)
  have he := Finset.even_card_of_involution (s := (Finset.univ : Finset C.Quotient)) (f := flip)
    (fun _ _ => Finset.mem_univ _) (fun x _ => inv x) (fun x _ => add_star_ne R U hU s hs x)
  simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using he

end MathlibExt.GameTheory.MisereQuotient
