/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pivotal tender quantities and the retained-stake price effect -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThresholdTenderBlock

/-- **Block proceeds after a successful tender.** Out of $n$ divisible claims a holder
owns $m$ and tenders $y$; other holders tender $x$. The common tender price is $p$ and
the post-deal asset value before paying tenders is $V$. Retained claims divide the
remaining assets equally. A failed conditional tender is cancelled and restores value
$u$ per claim. A positive quantity of outside claims remains untendered in the
comparison below.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns a group of
stockholders. The conditional tender and residual proceeds are specified here. -/
def cash (n m x V p y : ℝ) := p * y + (m - y) * (V - p * (x + y)) / (n - x - y)

/-- **A pivotal block's price sensitivity can have either sign.** Let the other tenders
$x$ fall short of threshold $K$; the positive gap $Y=K-x$ is at most block size $m$ and
$x+m<n$. Suppose $np<V$. The least successful tender $Y$ strictly beats any
larger one, with a gap proportional to both the outside retained stake and $V-np$.
Against cancelling for $mu$, completing is weakly preferred precisely when
$p(nY-Km)+(m-Y)V≥mu(n-K)$. The change in best successful proceeds when the price moves
from $p$ to another admissible quote $q$ equals $(q-p)(nY-Km)/(n-K)$: raising the quote
hurts a block tendering a smaller fraction than the overall deal. Equality leaves the
block indifferent between those quotes, not necessarily between completion and failure.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes share
ownership. The partial-tender comparison and retained-stake price effect are derived here. -/
theorem response (n m x K V u p : ℝ) (outside : 0 ≤ x) (short : x < K) (able : K - x ≤ m)
    (remain : x + m < n) (surplus : n * p < V) :
    let Y := K - x; let D := n - K; let G := n * Y - K * m
    let yes := cash n m x V p Y
    let pay := fun y : ℝ => if K ≤ x + y then cash n m x V p y else m * u
    (∀ y ∈ Set.Icc Y m, yes - cash n m x V p y=
        (V - n * p) * (n - x - m) * (y - Y) / (D * (n - x - y)) ∧ (cash n m x V p y=yes ↔ y=Y)) ∧
      (IsGreatest (pay '' Set.Icc 0 m) yes ↔ m * u * D ≤ p * G + (m - Y) * V) ∧
      (∀ q, cash n m x V q Y - yes=(q - p) * G / D) ∧
      ∀ q > p, n * q < V → (cash n m x V q Y < yes ↔ Y / m < K / n) ∧
        (cash n m x V q Y=yes ↔ Y / m=K / n) := by
  intro Y D G yes pay
  have yp : 0 < Y := sub_pos.mpr short; have mp := yp.trans_le able
  have np : 0 < n := (add_pos_of_nonneg_of_pos outside mp).trans remain
  have den : 0 < D := by dsimp [D]; linarith only [remain, able]
  have dy : n - x - Y=D := by dsimp [Y, D]; ring
  have diff y (hi : y ≤ m) : yes - cash n m x V p y=
      (V - n * p) * (n - x - m) * (y - Y) / (D * (n - x - y)) := by
    have hy : 0 < n - x - y := by linarith only [remain, hi]
    dsimp [yes, cash]; rw [dy]; field_simp [den.ne', hy.ne']; dsimp [Y, D]; ring
  have sign y (h : y ∈ Set.Icc Y m) : cash n m x V p y ≤ yes ∧
      (cash n m x V p y=yes ↔ y=Y) := by
    have hy : 0 < n - x - y := by linarith only [remain, h.2]
    have w : 0 < (V - n * p) * (n - x - m) / (D * (n - x - y)) :=
      div_pos (mul_pos (sub_pos.mpr surplus) (by linarith only [remain])) (mul_pos den hy)
    have e : yes - cash n m x V p y=((V - n * p) * (n - x - m) / (D * (n - x - y))) * (y - Y) := by
      rw [diff y h.2]; ring
    refine ⟨by linarith only [e, mul_nonneg w.le (sub_nonneg.mpr h.1)],⟨?_, ?_⟩⟩
    · intro eq; rcases lt_or_eq_of_le h.1 with l|l
      · linarith only [e, eq, mul_pos w (sub_pos.mpr l)]
      · exact l.symm
    · rintro rfl; rfl
  have val : yes * D=p * G + (m - Y) * V := by
    dsimp [yes, cash]; rw [dy]; field_simp [den.ne']; dsimp [D, G, Y]; ring
  have cmp : m * u ≤ yes ↔ m * u * D ≤ p * G + (m - Y) * V := by
    rw [← val]; exact (mul_le_mul_iff_left₀ den).symm
  have move q : cash n m x V q Y - yes=(q - p) * G / D := by
    dsimp [yes, cash]; rw [dy]; field_simp [den.ne']; dsimp [D, G, Y]; ring
  refine ⟨fun y h => ⟨diff y h.2, (sign y h).2⟩, ?_, move, ?_⟩
  · rw [← cmp]; constructor
    · intro st; have z : pay 0 ≤ yes := st.2 ⟨0,⟨le_rfl, mp.le⟩, rfl⟩
      simpa [pay, not_le.mpr short] using z
    · intro c; refine ⟨⟨Y,⟨yp.le, able⟩, ?_⟩, ?_⟩
      · dsimp [pay]; split_ifs with ok
        · rfl
        · exfalso; apply ok; dsimp [Y]; linarith
      · rintro _ ⟨y, hy, rfl⟩; dsimp [pay]; split_ifs with enough
        · exact (sign y ⟨by dsimp [Y]; linarith only [enough], hy.2⟩).1
        · exact c
  · intro q rise _; have e := move q
    have rate : 0 < (q - p) / D := div_pos (sub_pos.mpr rise) den
    have mult : cash n m x V q Y - yes=((q - p) / D) * G := by rw [e]; ring
    have iffneg : cash n m x V q Y < yes ↔ G < 0 := by
      constructor
      · intro l; by_contra! opposite; linarith only [mult, mul_nonneg rate.le opposite, l]
      · intro l; linarith only [mult, mul_neg_of_pos_of_neg rate l]
    constructor
    · rw [iffneg, div_lt_div_iff₀ mp np]; dsimp [G]; constructor <;> intro h <;> linarith only [h]
    · rw [div_eq_div_iff mp.ne' np.ne']; constructor
      · intro eq; rw [eq, sub_self, eq_comm] at mult
        have z := (mul_eq_zero.mp mult).resolve_left rate.ne'; dsimp [G] at z; linarith only [z]
      · intro eq; have z : G=0 := by dsimp [G]; linarith only [eq]
        rw [z, mul_zero] at mult; exact sub_eq_zero.mp mult

end MathlibExt.GameTheory.ThresholdTenderBlock
