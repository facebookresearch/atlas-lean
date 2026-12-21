/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Surveying hidden runs by normal-play outcomes -/

@[expose] public section
namespace MathlibExt.GameTheory.FourRunEndRemoval

/-- **The given table of marked end pairs.** For indices $l$, $h$, an orientation flag `up` and
an end pair $(i,j)$, the pair is marked exactly when either $i=j$ lies outside the closed
interval from $l$ to $h$, or $l\le i<h$ and $j=i+1$ when `up` is true, or $l\le j<h$ and $i=j+1$
when `up` is false.

Read as a game: in the game where a move shortens either end run of an alternating word of four
runs without crossing a color change, and taking the last token wins, with lengths indexed by
length minus one and hidden middle indices $l<h$, this table is intended to be the set of
losing end pairs; that identification is not proved here, and the theorems below concern the
table as given.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, describes normal-play
outcomes. The four-run reply table is an input to the observation question here. -/
def cold (l h : ℕ) (up : Bool) (i j : ℕ) :=
  (i=j ∧ (i<l ∨ h < i)) ∨ (up=true ∧ l ≤ i ∧ i<h ∧ j=i + 1) ∨
    (up=false ∧ l≤j ∧ j<h ∧ i=j + 1)

/-- **One adaptive probe can replace a survey that must cover every hidden gap.** Suppose the two
distinct middle indices are at most $N$ and differ by at least $d≥1$. The diagonal entries of `cold`
determine the unordered pair of middle indices; the entry at the smaller index and its successor, in
that order, then determines the orientation. A fixed collection of additional ordered end pairs
works for every admissible pair if and only if every length-$d$ window of adjacent steps inside
$[0,N]$ contains a step probed in at least one direction. Probes farther from the diagonal are
useless for orientation. This includes vacuous survey requirements when no pair of the promised
separation fits.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 1.1.4, p. 14, gives the outcome
context. The adaptive and advance survey criteria are established here. -/
theorem surveys (N d : ℕ) (gap : 0 < d) (P : ℕ → ℕ → Prop) :
    let legal := fun l h : ℕ => l + d≤h ∧ h≤N
    let diag := fun l h s L H S => ∀ i, cold l h s i i ↔ cold L H S i i
    let agree := fun l h s L H S => diag l h s L H S ∧
      ∀ i j, P i j → (cold l h s i j ↔ cold L H S i j)
    (∀ l h s L H S, legal l h → legal L H → (diag l h s L H S ↔ l=L ∧ h=H)) ∧
      (∀ l h s, legal l h → (cold l h s l (l + 1) ↔ s=true)) ∧
      ((∀ l h s L H S, legal l h → legal L H → agree l h s L H S → l=L ∧ h=H ∧ s=S) ↔
        ∀ a, a + d≤N → ∃ k, a≤k ∧ k<a + d ∧ (P k (k + 1) ∨ P (k + 1) k)) := by
  intro legal diag agree
  have axis l h s i : cold l h s i i ↔ i<l ∨ h < i := by unfold cold; omega
  have boundary l h s L H S (one : legal l h) (two : legal L H) : diag l h s L H S ↔ l=L ∧ h=H := by
    dsimp [legal] at one two; constructor
    · intro eq; have cut i : (i<l ∨ h < i) ↔ i<L ∨ H < i := by
        rw [← axis l h s,← axis L H S]; exact eq i
      have a := cut l; have b := cut h; have c := cut L; have e := cut H; constructor <;> omega
    · rintro ⟨rfl, rfl⟩ i; rw [axis, axis]
  have up l h s k (a : l≤k) (b : k<h) : cold l h s k (k + 1) ↔ s=true := by
    cases s <;> simp [cold] <;> omega
  have down l h s k (a : l≤k) (b : k<h) : cold l h s (k + 1) k ↔ s=false := by
    cases s <;> simp [cold] <;> omega
  refine ⟨boundary, fun l h s ok => up l h s l le_rfl (by obtain ⟨hh, _⟩ := ok; omega), ?_, ?_⟩
  · intro recovers a room; by_contra! missed
    have ok : legal a (a + d) := ⟨le_rfl, room⟩
    have eq : agree a (a + d) true a (a + d) false := by
      refine ⟨(boundary _ _ _ _ _ _ ok ok).2 ⟨rfl, rfl⟩, ?_⟩; intro i j queried
      by_cases forward : j=i + 1
      · subst j; by_cases ins : a ≤ i ∧ i<a + d
        · exact False.elim ((missed i ins.1 ins.2).1 queried)
        · unfold cold; simp; omega
      · by_cases backward : i=j + 1
        · subst i; by_cases ins : a≤j ∧ j<a + d
          · exact False.elim ((missed j ins.1 ins.2).2 queried)
          · unfold cold; simp; omega
        · unfold cold; simp [forward, backward]
    have impossible := (recovers _ _ _ _ _ _ ok ok eq).2.2; contradiction
  · intro hits l h s L H S one two ok
    obtain ⟨same, other⟩ := (boundary l h s L H S one two).1 ok.1
    subst L; subst H; refine ⟨rfl, rfl, ?_⟩; obtain ⟨space, top⟩ := one
    obtain ⟨k, a, b, pick⟩ := hits l (space.trans top); have inside := b.trans_le space
    rcases pick with left|right
    · have e := ok.2 _ _ left; rw [up _ _ _ _ a inside, up _ _ _ _ a inside] at e
      cases s <;> cases S <;> simp_all
    · have e := ok.2 _ _ right; rw [down _ _ _ _ a inside, down _ _ _ _ a inside] at e
      cases s <;> cases S <;> simp_all

end MathlibExt.GameTheory.FourRunEndRemoval
