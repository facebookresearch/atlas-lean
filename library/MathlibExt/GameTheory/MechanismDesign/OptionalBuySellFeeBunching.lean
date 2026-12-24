/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Bunching in a buy-or-sell mechanism with the right to abstain -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.OptionalBuySellFeeBunching

/-- **Proposer's expected change of payoff at a dissolution quote.** Two equal
owners can retain their stakes. Quote $x$ for the whole asset. The responder's
public use value is drawn uniformly on the unit interval after the quote. Buying
the proposer's half or selling its own half costs the responder an additional
$d/2$ either way. It buys above $x+d$, sells below $x-d$ and otherwise abstains.
For proposer use value $v$ the expression gives twice the expected payoff change
from the status quo, for feasible $0≤x≤1$ and $0≤d<1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares possible
payoffs. The charge, abstention and uniform value draw are specified here. -/
def proceeds (v d x : ℝ) := (x - v) * (max 0 (1 - x - d) - max 0 (x - d))

/-- **Optional buyouts concentrate quotes most strongly at an interior trading charge.**
Let the proposer have $0≤v<1/2$, the responder's uniform value and charge be as
above, and $0≤d<1/2$. The sole best whole-asset quote is the larger of
$(1/2+v)/2$ and the smaller of $d,(1-d+v)/2$. The quote is exactly $d$ for the
entire proposer-value interval from $\max(0,3d-1)$ through $2d-1/2$, empty if its
upper endpoint is smaller. Its length never exceeds one sixth; equality occurs
only at $d=1/3$. Thus a higher transaction cost can shrink, not just enlarge,
the set of owners quoting the point at which the responder starts selling.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the unilateral
choice comparison. The quote and bunching interval are derived here. -/
theorem prices (v d : ℝ) (vv : v ∈ Set.Ico 0 (1 / 2)) (fee : d ∈ Set.Ico 0 (1 / 2)) :
    let Q := (1 / 2 + v) / 2; let P := (1 - d + v) / 2; let T := max Q (min d P)
    let I := Set.Icc (0 : ℝ) 1; let W := max 0 (2 * d - 1 / 2 - max 0 (3 * d - 1))
    T ∈ I ∧ (∀ x ∈ I, proceeds v d x≤proceeds v d T ∧ (proceeds v d x=proceeds v d T ↔ x=T)) ∧
      (T=d ↔ max 0 (3 * d - 1)≤v ∧ v≤2 * d - 1 / 2) ∧ W≤1 / 6 ∧ (W=1 / 6 ↔ d=1 / 3) := by
  intro Q P T I W; have vn := vv.1; have vu := vv.2; have dn := fee.1; have du := fee.2
  have qv : v<Q := by dsimp [Q]; linarith
  have qq : Q<1 / 2 := by dsimp [Q]; linarith
  have qp : Q<P := by dsimp [P, Q]; linarith
  have vt : v<T := qv.trans_le (le_max_left ..)
  have th : T<1 / 2 := max_lt qq ((min_le_left d P).trans_lt du)
  let L := fun x => (x - v) * (1 - d - x); let H := fun x => (x - v) * (1 - 2 * x)
  have piece x (xh : x≤1 / 2) : proceeds v d x=if x≤d then L x else H x := by
    dsimp [proceeds, L, H]; rw [max_eq_right (show 0≤1 - x - d by linarith)]
    split_ifs with e
    · rw [max_eq_left (sub_nonpos.mpr e)]; ring
    · rw [max_eq_right (by linarith)]; ring
  have positive : 0<proceeds v d T := by
    rw [piece _ th.le]; split_ifs <;> dsimp [L, H] <;> apply mul_pos (sub_pos.mpr vt) <;> linarith
  have lh : L d=H d := by dsimp [L, H]; ring
  have squareL x : L P - L x=(x - P) ^ 2 := by dsimp [P, L]; ring
  have squareH x : H Q - H x=2 * (x - Q) ^ 2 := by dsimp [Q, H]; ring
  have strict x (ne : x≠T) : proceeds v d x<proceeds v d T := by
    by_cases high : 1 / 2≤x
    · have m : max 0 (1 - x - d)≤max 0 (x - d) := max_le_max_left _ (by linarith)
      apply lt_of_le_of_lt _ positive
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr m)
    have xh := le_of_lt (lt_of_not_ge high)
    by_cases lv : x≤v
    · rw [piece _ xh]; split_ifs <;> dsimp only [L, H] <;>
        apply lt_of_le_of_lt _ positive <;>
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lv) (by linarith)
    have xx : 0≤x - v := by linarith
    have lbound : proceeds v d x≤L x := by
      rw [piece _ xh]; split_ifs with h
      · rfl
      · dsimp [L, H]; nlinarith only [mul_nonneg xx (show 0≤x - d by linarith)]
    have hbound : proceeds v d x≤H x := by
      rw [piece _ xh]; split_ifs with h
      · dsimp [L, H]; nlinarith only [mul_nonneg xx (sub_nonneg.mpr h)]
      · rfl
    rcases le_total d Q with low|mid
    · have t : T=Q := max_eq_left ((min_le_left ..).trans low)
      rw [t] at ne ⊢; rw [piece _ qq.le]; split_ifs with opposite
      · have e := le_antisymm low opposite
        rw [show L Q=H Q by simpa only [e] using lh]
        nlinarith only [hbound, squareH x, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · nlinarith only [hbound, squareH x, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rcases le_total P d with past|inside
      · have t : T=P := by dsimp only [T]; rw [min_eq_right past, max_eq_right qp.le]
        rw [t] at ne ⊢; rw [piece _ (past.trans du.le), ite_eq_left past]
        nlinarith only [lbound, squareL x, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
      · have t : T=d := by dsimp only [T]; rw [min_eq_left inside, max_eq_right mid]
        rw [t] at ne ⊢; rw [piece _ du.le, ite_eq_left le_rfl]
        rcases lt_or_gt_of_ne ne with lt|gt
        · apply lt_of_le_of_lt lbound; dsimp [L]; dsimp [P] at inside
          nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1 - d + v - x - d by linarith)]
        · rw [lh]; apply lt_of_le_of_lt hbound; dsimp [H]; dsimp [Q] at mid
          nlinarith only [mul_pos (sub_pos.mpr gt) (show 0<2 * (x + d) - (1 + 2 * v) by linarith)]
  refine ⟨⟨vn.trans vt.le, by linarith⟩, ?_, ?_, ?_, ?_⟩
  · intro x xi; by_cases eq : x=T
    · rw [eq]; exact ⟨le_rfl, iff_of_true rfl rfl⟩
    · exact ⟨(strict _ eq).le, iff_of_false (strict _ eq).ne eq⟩
  · dsimp [T, P, Q]; simp only [min_def, max_def]; split_ifs <;> constructor <;> intro e <;> first
      | rcases e with ⟨l, r⟩; linarith
      | constructor <;> linarith
  · dsimp [W]; simp only [max_def]; split_ifs <;> linarith
  · dsimp [W]; simp only [max_def]; split_ifs <;> constructor <;> intro e <;> linarith

end MathlibExt.GameTheory.OptionalBuySellFeeBunching
