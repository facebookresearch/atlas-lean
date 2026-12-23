/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.NumberTheory.MallowsRepresentationDefs
import Mathlib.Tactic.Linarith

/-!
# Parity and side of Stern–Brocot fractions

One or two Stern–Brocot moves make one Mallows move. We track the intermediate gap
as well as the gap at the start of each move. To recognize the side in *any* label,
we separate the three subtrees by the two fractions inserted at their parent.

## References

* [T. Hida, *The Mallows Representation of the Irrational Numbers*
  (Proposition 6)][hida2025mallows].
-/

namespace MetaMathlibExt

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

private def OrderedGap (I : Gap) : Prop :=
  0 < I.1.2 ∧ 0 < I.2.2 ∧ natPairToReal I.1 < natPairToReal I.2

-- The three child gaps have strictly ordered endpoints, by cross multiplication.
private lemma OrderedGap.child {I : Gap} (h : OrderedGap I) (d : MallowsLetter) :
    OrderedGap (mallowsChild I d) := by
  obtain ⟨ha, hb, hab⟩ := h
  unfold natPairToReal at hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hab
  cases d <;> simp only [OrderedGap, mallowsChild, mallowsInsert, natPairToReal] <;>
    split <;> dsimp only <;> refine ⟨by omega, by omega, ?_⟩ <;>
    push_cast <;> rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;> linarith

-- Allow a common prefix of two paths to be absorbed into the starting gap.
private def labelFrom (I : Gap) (w : List MallowsLetter) : Gap :=
  let J := w.foldl mallowsChild I
  mallowsInsert J.1 J.2

private lemma labelFrom_bounds {I : Gap} (h : OrderedGap I) (w : List MallowsLetter) :
    natPairToReal I.1 < natPairToReal (labelFrom I w).1 ∧
    natPairToReal (labelFrom I w).1 < natPairToReal (labelFrom I w).2 ∧
    natPairToReal (labelFrom I w).2 < natPairToReal I.2 := by
  induction w generalizing I with
  | nil => exact ⟨(h.child .L).2.2, (h.child .M).2.2, (h.child .R).2.2⟩
  | cons d w ih =>
    obtain ⟨ha, hpq, hb⟩ := ih (h.child d)
    refine ⟨?_, hpq, ?_⟩
    · exact lt_of_le_of_lt (by
        cases d
        · exact le_rfl
        · exact (h.child .L).2.2.le
        · exact ((h.child .L).2.2.trans (h.child .M).2.2).le) ha
    · exact lt_of_lt_of_le hb (by
        cases d
        · exact ((h.child .M).2.2.trans (h.child .R).2.2).le
        · exact (h.child .R).2.2.le
        · exact le_rfl)

-- Once two paths diverge, their labels are in disjoint open intervals. A path
-- ending at the divergence has its label on the boundaries of those intervals.
private lemma labelFrom_left_ne_right {I : Gap} (h : OrderedGap I) (u v : List MallowsLetter) :
    natPairToReal (labelFrom I u).1 ≠ natPairToReal (labelFrom I v).2 := by
  induction u generalizing I v with
  | nil =>
    have hpq : natPairToReal (labelFrom I []).1 < natPairToReal (labelFrom I []).2 :=
      (h.child .M).2.2
    cases v with
    | nil => exact hpq.ne
    | cons b v =>
      obtain ⟨hl, hm, hr⟩ := labelFrom_bounds (h.child b) v
      cases b
      · exact hr.ne'
      · exact (hl.trans hm).ne
      · exact (hpq.trans (hl.trans hm)).ne
  | cons a u ih =>
    have hpq : natPairToReal (labelFrom I []).1 < natPairToReal (labelFrom I []).2 :=
      (h.child .M).2.2
    obtain ⟨hl, hm, hr⟩ := labelFrom_bounds (h.child a) u
    cases v with
    | nil =>
      cases a
      · exact ((hm.trans hr).trans hpq).ne
      · exact (hm.trans hr).ne
      · exact hl.ne'
    | cons b v =>
      obtain ⟨hl', hm', hr'⟩ := labelFrom_bounds (h.child b) v
      cases a <;> cases b
      · exact ih (h.child .L) v
      · exact ((hm.trans hr).trans (hl'.trans hm')).ne
      · exact ((hm.trans hr).trans (hpq.trans (hl'.trans hm'))).ne
      · exact (hr'.trans hl).ne'
      · exact ih (h.child .M) v
      · exact ((hm.trans hr).trans (hl'.trans hm')).ne
      · exact (hr'.trans (hpq.trans hl)).ne'
      · exact (hr'.trans hl).ne'
      · exact ih (h.child .R) v

-- An odd letter means we are at a Mallows gap. For an even letter, we are one
-- binary move into the same gap, about to see the other member of its label.
private def MatchesMallows (I : Gap) (q : MallowsParityLetter) : Prop :=
  ∃ w : List MallowsLetter,
    let J := mallowsNode w
    match q with
    | .OL => J.1.1 % 2 = 0 ∧ J.2.1 % 2 = 1 ∧ I = J
    | .ER => J.1.1 % 2 = 0 ∧ J.2.1 % 2 = 1 ∧ I = sternBrocotChild J .R
    | .OR => J.1.1 % 2 = 1 ∧ J.2.1 % 2 = 0 ∧ I = J
    | .EL => J.1.1 % 2 = 1 ∧ J.2.1 % 2 = 0 ∧ I = sternBrocotChild J .L

private lemma MatchesMallows.step {I : Gap} {q : MallowsParityLetter} (h : MatchesMallows I q)
    (d : SternBrocotLetter) : MatchesMallows (sternBrocotChild I d) (mallowsQStep q d) := by
  obtain ⟨w, hw⟩ := h
  have next (a : MallowsLetter) : mallowsNode (w ++ [a]) = mallowsChild (mallowsNode w) a := by
    simp [mallowsNode]
  refine ⟨match q, d with
    | .OL, .R | .OR, .L => w
    | .OL, .L | .EL, .L => w ++ [.L]
    | .ER, .L | .EL, .R => w ++ [.M]
    | .ER, .R | .OR, .R => w ++ [.R], ?_⟩
  cases q <;> obtain ⟨hl, hr, rfl⟩ := hw <;> cases d <;>
    simp [next, mallowsChild, mallowsInsert, mallowsQStep, sternBrocotChild, gapMediant, hl] <;>
    omega

-- Track strict containment as in Hida's path construction: the initial gap
-- contains α by hypothesis, and irrationality excludes ties at every mediant.
private lemma path_matches (α : ℝ) (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α) (j : ℕ) :
    α ∈ Set.Ioo (natPairToReal (sternBrocotInterval α j).1)
      (natPairToReal (sternBrocotInterval α j).2) ∧
    MatchesMallows (sternBrocotInterval α j) (mallowsQ (sternBrocotRep α) j) := by
  induction j with
  | zero => exact ⟨by simpa [sternBrocotInterval, natPairToReal] using hα, [], rfl, rfl, rfl⟩
  | succ j ih =>
    rw [sternBrocotInterval, mallowsQ]
    refine ⟨?_, ih.2.step _⟩
    have hne : α ≠ natPairToReal (gapMediant (sternBrocotInterval α j)) := by
      simpa [natPairToReal] using hirr.ne_rat
        ((gapMediant (sternBrocotInterval α j)).1 / (gapMediant (sternBrocotInterval α j)).2 : ℚ)
    unfold sternBrocotChoose
    split <;> rename_i h
    · exact ⟨ih.1.1, h⟩
    · exact ⟨lt_of_le_of_ne (not_lt.mp h) hne.symm, ih.1.2⟩

private lemma MatchesMallows.label {I : Gap} {q : MallowsParityLetter} (h : MatchesMallows I q) :
    (Odd (gapMediant I).1 ↔ q = .OL ∨ q = .OR) ∧
    ∃ w : List MallowsLetter,
      (gapMediant I = (mallowsLabel w).1 ∧ (q = .OL ∨ q = .EL)) ∨
      (gapMediant I = (mallowsLabel w).2 ∧ (q = .OR ∨ q = .ER)) := by
  obtain ⟨w, hw⟩ := h
  cases q <;> obtain ⟨hl, hr, rfl⟩ := hw <;> refine ⟨?_, w, ?_⟩ <;>
    simp [Nat.odd_iff, sternBrocotChild, gapMediant, mallowsLabel, mallowsInsert, hl] <;> omega

/-- **Parity and side of the Stern–Brocot fractions.** Let $\alpha \in (0, 1)$ be irrational,
let $f_1(\alpha), f_2(\alpha), \dots$ be the fractions on its Stern–Brocot path, and let
$SB(\alpha) = \langle SB_1, SB_2, \dots \rangle$ be its Stern–Brocot representation. Let
$Q(SB(\alpha)) = \langle Q_1, Q_2, \dots \rangle$ be the sequence over
$\{O_L, E_R, O_R, E_L\}$ with $Q_1 = O_L$ in which $Q_{j+1}$ is determined by $Q_j$ and $SB_j$
as follows: from $O_L$, $L \mapsto O_L$ and $R \mapsto E_R$; from $E_R$, $L \mapsto O_R$ and
$R \mapsto O_L$; from $O_R$, $L \mapsto E_L$ and $R \mapsto O_R$; from $E_L$, $L \mapsto O_R$
and $R \mapsto O_L$. Then for every $j \ge 1$: (i) the numerator of $f_j(\alpha)$ is odd if
and only if $Q_j \in \{O_L, O_R\}$; (ii) $f_j(\alpha)$ is the left or the right element of the
label of some vertex of the Mallows tree; (iii) for every vertex of the Mallows tree, if
$f_j(\alpha)$ is the left element of its label then $Q_j \in \{O_L, E_L\}$, and if it is the
right element then $Q_j \in \{O_R, E_R\}$.

Since every fraction is an element of at most one Mallows label (Proposition 3), (ii) and
(iii) give the paper's equivalence: $f_j(\alpha)$ is the left (resp. right) element of its
Mallows label if and only if $Q_j \in \{O_L, E_L\}$ (resp. $\{O_R, E_R\}$).

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 6 (`integers-2025-A78-prop-6`). -/
public theorem sternBrocotFrac_parity_side (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α)
    (j : ℕ) :
    (Odd (sternBrocotFrac α j).1 ↔
      mallowsQ (sternBrocotRep α) j = .OL ∨ mallowsQ (sternBrocotRep α) j = .OR) ∧
    (∃ w : List MallowsLetter,
      sternBrocotFrac α j = (mallowsLabel w).1 ∨ sternBrocotFrac α j = (mallowsLabel w).2) ∧
    ∀ w : List MallowsLetter,
      (sternBrocotFrac α j = (mallowsLabel w).1 →
        mallowsQ (sternBrocotRep α) j = .OL ∨ mallowsQ (sternBrocotRep α) j = .EL) ∧
      (sternBrocotFrac α j = (mallowsLabel w).2 →
        mallowsQ (sternBrocotRep α) j = .OR ∨ mallowsQ (sternBrocotRep α) j = .ER) := by
  have root : OrderedGap ((0, 1), (1, 1)) := by simp [OrderedGap, natPairToReal]
  have disjoint (u v : List MallowsLetter) : (mallowsLabel u).1 ≠ (mallowsLabel v).2 :=
    fun he => labelFrom_left_ne_right root u v (congrArg natPairToReal he)
  obtain ⟨hodd, u, hu⟩ := (path_matches α hα hirr j).2.label
  refine ⟨hodd, ?_⟩
  rcases hu with ⟨he, hq⟩ | ⟨he, hq⟩
  · exact ⟨⟨u, Or.inl he⟩, fun v => ⟨fun _ => hq, fun hv =>
      (disjoint u v (he.symm.trans hv)).elim⟩⟩
  · exact ⟨⟨u, Or.inr he⟩, fun v => ⟨fun hv =>
      (disjoint v u (hv.symm.trans he)).elim, fun _ => hq⟩⟩

end MetaMathlibExt
