/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundy
public import MathlibExt.NumberTheory.NumericalSemigroup.Basic
import MathlibExt.NumberTheory.NumericalSemigroup.PseudoFrobenius
import Mathlib.Tactic

/-!
# Chomp on a symmetric numerical semigroup

The infinite initial board is an additive submonoid of the naturals. Choosing a site deletes
its translates by the semigroup. We represent the continuation after the opening as a finite
impartial game with only nonpoison moves: when zero is all that remains, the player to move
loses. No bound on the choice of opening is imposed.

Source: Ignacio García-Marco and Kolja Knauer, [*Chomp on numerical semigroups*](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
*Algebraic Combinatorics* 1 (2018), no. 3, 371–394. Locators below refer to the author copy.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SemigroupChomp

open Finset MetaMathlibExt.SpragueGrundy

/-- **Divisibility order by translation.** For an additive submonoid $S$ of the naturals, a
site $x$ lies below $y$ if adding an element of $S$ to $x$ gives $y$. Only sites belonging to
$S$ are used on the initial board.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §1, p. 1. -/
def Below (S : AddSubmonoid ℕ) (x y : ℕ) : Prop := ∃ d ∈ S, y = x + d

private theorem below_refl (S : AddSubmonoid ℕ) (x : ℕ) : Below S x x :=
  ⟨0, S.zero_mem, (Nat.add_zero x).symm⟩

private theorem below_trans {S : AddSubmonoid ℕ} {x y z : ℕ} :
    Below S x y → Below S y z → Below S x z := by
  rintro ⟨d, hd, rfl⟩ ⟨e, he, rfl⟩
  exact ⟨d+e, S.add_mem hd he, Nat.add_assoc ..⟩

/-- **Apéry sites for an opening.** For a numerical semigroup $S$ and positive $a\in S$,
these are the sites $x\in S$ for which the integer difference $x-a$ is outside $S$. With
natural subtraction interpreted as $\max(x-a,0)$, the separate case $x<a$ records all negative
differences rather than identifying them with zero.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §2, p. 3, definition preceding Proposition 2.1. -/
def apery (S : AddSubmonoid ℕ) (a : ℕ) : Set ℕ := {x | x ∈ S ∧ (x < a ∨ x - a ∉ S)}

/-- **Finite board after the first bite.** With $S$ a cofinite additive submonoid of the
naturals, selecting a positive site $a\in S$ deletes $a$ and all its translates by $S$.
The finite board lists the sites not deleted, including the poisoned zero. The cutoff in its
representation uses an eventual membership bound for $S$, not a bound on the opening $a$.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §2, Remark 2.3, p. 3. Sufficiency of the stated cutoff is proved here. -/
noncomputable def afterOpening {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (a : ℕ) :
    Finset ℕ := by
  classical
  exact (range (a + hS.gapBound)).filter (fun x => x ∈ S ∧ ¬ Below S a x)

private theorem opening_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (a x : ℕ) :
    x ∈ afterOpening hS a ↔ x ∈ S ∧ ¬ Below S a x := by
  classical
  simp only [afterOpening, mem_filter, mem_range, and_iff_right_iff_imp]
  rintro ⟨_, h⟩
  by_contra! hn
  exact h ⟨x-a, hS.mem_of_gapBound_le (by omega), by omega⟩

/-- **The actual remainder is the Apéry set.** For a cofinite additive submonoid $S$ and a
positive opening $a\in S$, exactly the elements of $S$ outside $a+S$ survive. This is the
finite set of $x\in S$ with $x<a$ or $\max(x-a,0)\notin S$. Here the first alternative covers
a negative integer difference.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §2, Remark 2.3, p. 3. The identity for arbitrary natural shifts is proved here. -/
theorem afterOpening_eq_apery {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (a : ℕ) :
    (afterOpening hS a : Set ℕ) = apery S a := by
  ext x
  change x ∈ afterOpening hS a ↔ x ∈ S ∧ (x < a ∨ x-a ∉ S)
  rw [opening_mem]
  apply and_congr_right; intro _
  constructor
  · intro h; by_cases hlt : x < a
    · exact Or.inl hlt
    · exact Or.inr fun hx => h ⟨x-a, hx, by omega⟩
  · rintro h ⟨d, hd, rfl⟩; simp [hd] at h

/-- **Greatest site after a symmetric-semigroup opening.** Suppose $S\subseteq\mathbb N$ is an
additive submonoid with finite complement and greatest natural gap $F$. Assume each gap $u$
reflects into $S$ at $F-u$ (for naturals, $\max(F-u,0)$). For every positive $a\in S$, $F+a$
survives and is above every survivor in the semigroup order: the difference from any such site
to $F+a$ belongs to $S$. In particular this greatest site is not poison.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §2, Proposition 2.1, Corollary 2.2 and Theorem 2.4, p. 3. The explicit greatest-site
formula under the natural-gap hypothesis is proved here. -/
theorem greatest_afterOpening {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {F : ℕ}
    (hF : FrobeniusNumber F (S : Set ℕ)) (hsym : ∀ u : ℕ, u ∉ S → F-u ∈ S)
    {a : ℕ} (ha : a ∈ S) (ha0 : 0 < a) :
    F+a ∈ afterOpening hS a ∧ 0 < F+a ∧ ∀ x ∈ afterOpening hS a, Below S x (F+a) := by
  have hFa := hF.isPseudoFrobenius.2 a ha ha0.ne'
  rw [frobeniusNumber_iff, AddSubmonoid.closure_eq] at hF
  refine ⟨(opening_mem _ _ _).2 ⟨hFa, ?_⟩, by omega, ?_⟩
  · rintro ⟨d, hd, he⟩; exact hF.1 ((show d = F by omega) ▸ hd)
  · intro x hx
    have hxA : x ∈ apery S a := afterOpening_eq_apery hS a ▸ hx
    rcases hxA.2 with hlt | hg
    · exact ⟨F+a-x, hF.2 _ (by omega), by omega⟩
    · have hle : x-a ≤ F := le_of_not_gt (fun h => hg (hF.2 _ h))
      have hxa : a ≤ x := le_of_not_gt fun h => hg (by simp [Nat.sub_eq_zero_of_le h.le])
      exact ⟨F-(x-a), hsym _ hg, by omega⟩

/-- **Delete an upper set from a finite Chomp board.** For an additive submonoid $S$ of the
naturals, a finite board $B$, and a chosen site $x\in B$, remove every $y\in B$ of the form
$x+d$ with $d\in S$. Safe moves require $x\ne0$; zero is the poison.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §1, p. 1. -/
noncomputable def bite (S : AddSubmonoid ℕ) (B : Finset ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact B.filter (fun y => ¬ Below S x y)

/-- **Every safe bite decreases the board size.** On a finite board of sites in an additive
submonoid $S$ of the naturals, selecting a present site deletes at least that site. The strict
cardinality inequality holds even if the selected site is zero.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §1, p. 1; the cardinality bound for the finite-board game is proved here. -/
theorem card_bite_lt {S : AddSubmonoid ℕ} {B : Finset ℕ} {x : ℕ} (hx : x ∈ B) :
    (bite S B x).card < B.card := by
  classical
  exact card_lt_card (filter_ssubset.mpr ⟨x, hx, fun h => h (below_refl S x)⟩)

/-- **Finite continuation of poisoned Chomp.** On a finite board $B$ of semigroup sites
containing zero, choose any remaining nonzero site and delete its upper set in the order by
translation. Choosing zero would lose immediately, so it is omitted from the options. With no
safe site left, the player to move loses in the normal-play impartial game.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §1, p. 1 and §2, Remark 2.3, p. 3. -/
noncomputable def game (S : AddSubmonoid ℕ) (B : Finset ℕ) : ImpartialGame where
  Pos := Finset ℕ
  eqDec := inferInstance
  moves := fun C => (C.erase 0).image (bite S C)
  rank := Finset.card
  rank_lt := by
    rintro C D h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact card_bite_lt (mem_of_mem_erase hx)
  start := B

private theorem losing_iff (S : AddSubmonoid ℕ) (B : Finset ℕ) :
    IsP (game S B) B ↔ ∀ x ∈ B, x ≠ 0 → ¬ IsP (game S (bite S B x)) (bite S B x) := by
  refine (isP_iff (game S B) B).trans ?_
  change (∀ C ∈ (B.erase 0).image (bite S B), ¬ IsP (game S B) C) ↔ _
  constructor
  · intro h x hx hn
    exact h _ (mem_image_of_mem _ (mem_erase.mpr ⟨hn, hx⟩))
  · intro h C hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    exact h x (mem_of_mem_erase hx) (mem_erase.mp hx).1

private theorem exists_reply {S : AddSubmonoid ℕ} {B : Finset ℕ} {t : ℕ}
    (ht : t ∈ B) (ht0 : t ≠ 0) (hgreat : ∀ x ∈ B, Below S x t) :
    ∃ x ∈ B, x ≠ 0 ∧ IsP (game S (bite S B x)) (bite S B x) := by
  classical
  let C := bite S B t
  by_cases hC : IsP (game S C) C
  · exact ⟨t, ht, ht0, hC⟩
  · rw [losing_iff] at hC
    push Not at hC
    obtain ⟨x, hx, hn, hwin⟩ := hC
    have hxB := (mem_filter.mp hx).1
    have he : bite S C x = bite S B x := by
      ext y
      simp only [C, bite, mem_filter]
      exact ⟨fun ⟨⟨hy, _⟩, hxy⟩ => ⟨hy, hxy⟩, fun ⟨hy, hxy⟩ =>
        ⟨⟨hy, fun hty => hxy (below_trans (hgreat x hxB) hty)⟩, hxy⟩⟩
    exact ⟨x, hxB, hn, he ▸ hwin⟩

/-- **Second-player win on a proper symmetric numerical semigroup.** Let $S$ be an additive
submonoid of the naturals with finite complement. Suppose $F$ is its greatest natural gap and
each gap $u$ has reflection $F-u\in S$ (natural subtraction means $\max(F-u,0)$). Play Chomp
on all of $S$, removing the translates of each chosen site by $S$; choosing zero loses. For
every safe opening $a$ the second player has a safe reply leaving a losing normal-play board
for the opener. No claim of an explicit winning move is made. A natural gap excludes $S=\mathbb N$.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §2, Theorem 2.4, p. 3 and §1, Remark 1.1, p. 1. The explicit properness restriction and
statement in terms of legal replies are proved here. -/
theorem second_player_wins {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {F : ℕ}
    (hF : FrobeniusNumber F (S : Set ℕ)) (hsym : ∀ u : ℕ, u ∉ S → F-u ∈ S) :
    ∀ a ∈ S, 0 < a → ∃ x ∈ afterOpening hS a, x ≠ 0 ∧
      IsP (game S (bite S (afterOpening hS a) x)) (bite S (afterOpening hS a) x) := by
  intro a ha ha0
  obtain ⟨ht, ht0, hgreat⟩ := greatest_afterOpening hS hF hsym ha ha0
  exact exists_reply ht ht0.ne' hgreat

/-- **The gap-free boundary is a first-player win.** On the full additive monoid of the naturals,
the opening at one is safe and leaves just the poisoned zero. Its finite continuation is a
losing normal-play position for the second player.

Source: García-Marco and Knauer, [author copy](https://www.ub.edu/comb/koljaknauer/GarciaKnauerChompOnSemigroupsArXiv.pdf),
2018, §1 (poison convention) and §2, Remark 2.3, pp. 1, 3. This boundary case for Theorem 2.4
is proved here. -/
theorem full_opening_one (hN : (⊤ : AddSubmonoid ℕ).IsNumericalSemigroup) :
    afterOpening hN 1 = {0} ∧ IsP (game ⊤ (afterOpening hN 1)) (afterOpening hN 1) := by
  have h : afterOpening hN 1 = {0} := by
    ext x
    rw [← Finset.mem_coe, afterOpening_eq_apery]
    change (x ∈ (⊤ : AddSubmonoid ℕ) ∧ (x < 1 ∨ x-1 ∉ (⊤ : AddSubmonoid ℕ))) ↔ _
    simp
  refine ⟨h, ?_⟩
  rw [h]
  exact (losing_iff _ _).2 (by simp)

end MathlibExt.GameTheory.SemigroupChomp
