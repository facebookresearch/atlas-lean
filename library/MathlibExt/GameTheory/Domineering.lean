/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Tauto

/-! # Horizontal wins Domineering on rectangles tiled by pairs of squares -/

@[expose] public section

namespace MathlibExt.GameTheory.Domineering

variable {h w : ℕ}

/-- **Domino orientations on a rectangular grid.**
Let $h,w$ be nonnegative integers. A cell has a row in $0,\ldots,h-1$ and a column in
$0,\ldots,w-1$; there are no cells if either dimension is zero. Given two cells and an
orientation flag, true requires the same row and columns differing by one, and false requires
the same column and rows differing by one. Either ordering of the two cells is allowed.
This describes the geometry only; a placement also requires both cells to be free.

Source: G. C. Drummond-Cole,
[arXiv:1305.3257v2](https://arxiv.org/pdf/1305.3257v2), 15 May 2013, §1, p. 1;
published in *INTEGERS* 14 (2014), G3. The grid convention here includes empty rectangles. -/
def Domino (horizontal : Bool) (u v : Fin h × Fin w) : Prop :=
  if horizontal then u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)
  else u.2 = v.2 ∧ (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val)

/-- **A forced win for Horizontal in Domineering.**
Fix a finite rectangle of height $h$ and width $w$, both nonnegative integers, a set of free
cells, and the next player (true for Horizontal, false for Vertical). The players alternate.
Horizontal covers two free cells consecutive in one row; Vertical covers two consecutive in one
column. Covered cells are unavailable thereafter. The player unable to place a domino loses.
On Horizontal's turn, a forced win requires a legal placement leaving a win against Vertical.
On Vertical's turn, every legal placement must leave Horizontal a win. After each placement
both covered cells are removed and play passes to the opponent.

Source: G. C. Drummond-Cole,
[arXiv:1305.3257v2](https://arxiv.org/pdf/1305.3257v2), 15 May 2013, §1, p. 1;
published in *INTEGERS* 14 (2014), G3. This predicate describes wins, not game values. -/
inductive HorizontalWins : Bool → Finset (Fin h × Fin w) → Prop where
  | place {s u v} : u ∈ s → v ∈ s → Domino true u v →
      HorizontalWins false ((s.erase u).erase v) → HorizontalWins true s
  | reply {s} : (∀ u ∈ s, ∀ v ∈ s, Domino false u v →
      HorizontalWins true ((s.erase u).erase v)) → HorizontalWins false s

-- Each vertical move has a disjoint legal horizontal image. Removing both dominoes
-- restores symmetry of the free cells; the board strictly shrinks after every reply.
private theorem wins_by_replies (f : Fin h × Fin w → Fin h × Fin w) (hf : Function.Involutive f)
    (separate : ∀ z, (f z).2 ≠ z.2) (turn : ∀ u v, Domino false u v → Domino true (f u) (f v))
    (s : Finset (Fin h × Fin w)) (hs : ∀ z, z ∈ s ↔ f z ∈ s) : HorizontalWins false s := by
  apply HorizontalWins.reply
  intro u hu v hv hd
  have col : u.2 = v.2 := hd.1
  have diff (x y : Fin h × Fin w) (e : x.2 = y.2) : f x ≠ y :=
    fun eq => separate x ((congrArg Prod.snd eq).trans e.symm)
  apply HorizontalWins.place (u := f u) (v := f v)
  · exact Finset.mem_erase.mpr ⟨diff u v col, Finset.mem_erase.mpr ⟨diff u u rfl, (hs u).mp hu⟩⟩
  · exact Finset.mem_erase.mpr ⟨diff v v rfl,
      Finset.mem_erase.mpr ⟨diff v u col.symm, (hs v).mp hv⟩⟩
  · exact turn u v hd
  · apply wins_by_replies f hf separate turn
    intro z
    simp only [Finset.mem_erase, ne_eq, hf.injective.eq_iff, hf.eq_iff (x := z) (y := u),
      hf.eq_iff (x := z) (y := v), ← hs z]
    tauto
termination_by s.card
decreasing_by
  exact (Finset.card_erase_le.trans (Finset.card_erase_le.trans Finset.card_erase_le)).trans_lt
    (Finset.card_erase_lt_of_mem hu)

variable {n k : ℕ}

-- Each of the k blocks has two ordinary n-by-n squares. Packing columns is an
-- equivalence onto the full interval, not a board model with forbidden seams.
private def leftCol (t : Fin k) (j : Fin n) : Fin (k * (n + n)) :=
  finProdFinEquiv (t, finSumFinEquiv (Sum.inl j))

private def rightCol (t : Fin k) (j : Fin n) : Fin (k * (n + n)) :=
  finProdFinEquiv (t, finSumFinEquiv (Sum.inr j))

private theorem col_cases (c : Fin (k * (n + n))) :
    ∃ (t : Fin k) (j : Fin n), c = leftCol t j ∨ c = rightCol t j := by
  obtain ⟨⟨t, z⟩, rfl⟩ := finProdFinEquiv.surjective c
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective z
  · exact ⟨t, j, Or.inl rfl⟩
  · exact ⟨t, j, Or.inr rfl⟩

private theorem distinct_cols (t : Fin k) (x y : Fin n) : leftCol t x ≠ rightCol t y := by
  intro e
  have eq : (Sum.inl x : Fin n ⊕ Fin n) = Sum.inr y :=
    finSumFinEquiv.injective (congrArg Prod.snd (finProdFinEquiv.injective e))
  cases eq

private abbrev Cell (n k : ℕ) := Fin n × Fin (k * (n + n))

private def mirror (p : Cell n k) : Cell n k :=
  let (t, z) := finProdFinEquiv.symm p.2
  match finSumFinEquiv.symm z with
  | Sum.inl j => (j.rev, rightCol t p.1)
  | Sum.inr j => (j, leftCol t p.1.rev)

private theorem mirror_left (r : Fin n) (t : Fin k) (j : Fin n) :
    mirror (r, leftCol t j) = (j.rev, rightCol t r) := by simp [mirror, leftCol]

private theorem mirror_right (r : Fin n) (t : Fin k) (j : Fin n) :
    mirror (r, rightCol t j) = (j, leftCol t r.rev) := by
  simp only [mirror, rightCol, Equiv.symm_apply_apply]

private theorem mirror_twice : Function.Involutive (mirror : Cell n k → _) := by
  rintro ⟨r, c⟩
  obtain ⟨t, j, rfl | rfl⟩ := col_cases c <;> simp [mirror_left, mirror_right]

private theorem mirror_other_col (p : Cell n k) : (mirror p).2 ≠ p.2 := by
  obtain ⟨r, c⟩ := p
  obtain ⟨t, j, rfl | rfl⟩ := col_cases c
  · rw [mirror_left]; exact (distinct_cols t j r).symm
  · rw [mirror_right]; exact distinct_cols t r.rev j

private theorem mirror_domino (u v : Cell n k) (d : Domino false u v) :
    Domino true (mirror u) (mirror v) := by
  obtain ⟨r, c⟩ := u
  obtain ⟨s, e⟩ := v
  obtain ⟨ce, near⟩ := d
  change c = e at ce
  subst e
  change r.val + 1 = s.val ∨ s.val + 1 = r.val at near
  obtain ⟨t, j, rfl | rfl⟩ := col_cases c
  · rw [mirror_left, mirror_left]
    refine ⟨rfl, ?_⟩
    change (n + r.val + (n + n) * t.val) + 1 = _ ∨ (n + s.val + (n + n) * t.val) + 1 = _
    change _ = n + s.val + (n + n) * t.val ∨ _ = n + r.val + (n + n) * t.val
    omega
  · rw [mirror_right, mirror_right]
    refine ⟨rfl, ?_⟩
    change r.rev.val + (n + n) * t.val + 1 = s.rev.val + (n + n) * t.val ∨
      s.rev.val + (n + n) * t.val + 1 = r.rev.val + (n + n) * t.val
    simp only [Fin.val_rev]
    have := r.isLt
    have := s.isLt
    omega

private theorem paired_board (hn : 0 < n) (hk : 0 < k) :
    HorizontalWins true (Finset.univ : Finset (Cell n k)) ∧
    HorizontalWins false (Finset.univ : Finset (Cell n k)) := by
  let o : Fin n := ⟨0, hn⟩
  let t : Fin k := ⟨0, hk⟩
  let a : Cell n k := (o, leftCol t o.rev)
  have opening : Domino true a (mirror a) := by
    change Domino true (o, leftCol t o.rev) (mirror (o, leftCol t o.rev))
    rw [mirror_left, Fin.rev_rev]
    refine ⟨rfl, Or.inl ?_⟩
    change o.rev.val + (n + n) * t.val + 1 = n + o.val + (n + n) * t.val
    simp [Fin.val_rev, o, t]; omega
  constructor
  · apply HorizontalWins.place (Finset.mem_univ a) (Finset.mem_univ (mirror a)) opening
    apply wins_by_replies mirror mirror_twice mirror_other_col mirror_domino
    intro z
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, mirror_twice.injective.eq_iff,
      mirror_twice.eq_iff (x := z) (y := a)]
    tauto
  · apply wins_by_replies mirror mirror_twice mirror_other_col mirror_domino
    simp

/-- **Horizontal wins on every rectangle of width an even multiple of its height.**
For any positive integers $n,k$, start with all cells free on a rectangle with $n$ rows and
$2nk$ columns. Horizontal and Vertical take turns placing one domino on two unused neighboring
cells, in one row for Horizontal and in one column for Vertical. There is no wrapping at the
edges or restriction on interior seams. A player without a legal placement loses. Horizontal
can force a win both when playing first and when playing second; the assertion is about the
winner, not a numerical game value.

Source: G. C. Drummond-Cole,
[arXiv:1305.3257v2](https://arxiv.org/pdf/1305.3257v2), 15 May 2013, Proposition 6, pp. 5–6;
*INTEGERS* 14 (2014), G3, Proposition 11, p. 9. This is the rectangular-board outcome result. -/
theorem horizontalWins_even_multiple (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    HorizontalWins true (Finset.univ : Finset (Fin n × Fin (2 * n * k))) ∧
      HorizontalWins false (Finset.univ : Finset (Fin n × Fin (2 * n * k))) := by
  rw [Nat.mul_comm (2 * n) k, Nat.two_mul]
  exact paired_board hn hk

end MathlibExt.GameTheory.Domineering
