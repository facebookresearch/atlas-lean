/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # How the value of an outstanding claim changes during a debt tender -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TenderRecoverySignWindows

/-- **Recovery on a unit of debt left outstanding after a cash tender.** Initial face
is one. A guaranteed offer redeems fraction $1-y$ at half of face, for $0<y≤1$.
That payment is senior to remaining debt. From terminal asset value $A$ the residual
claim receives what remains per unit of outstanding face, floored at zero and capped
at one. A marginal creditor may instead tender for one half.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, sets out an estate
and its claims. The tender and senior cash outlay are specified here. -/
def recovery (y A : ℝ) := min 1 (max 0 ((A - (1 - y) / 2) / y))

/-- **A reversal of a balanced debt tender's appeal first needs four shock magnitudes.**
Write public asset states as $(1±d)/2$, $0≤d≤1$. Assume neutral mean assets and
equal probability above and below the offer. For three ordered positive magnitudes
$l<m<r≤1$ write $U,V,W$ for the excess probability on the upper side at each size.
Their sum and magnitude-weighted sum vanish. The per-claim holding premium cannot
have opposite signs at any two positive remaining face fractions. A state at the
offer contributes zero. With four sizes the public asset values $3/5,3/10,4/5,1/10$
in proportions $1:3:3:1$ retain both balance conditions yet strictly reverse the
marginal creditor's preference between remaining face fractions $2/5$ and $3/5$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes the
bankruptcy data. The participation comparison and the four-size example are derived here. -/
theorem reversal (l m r U V W : ℝ) (lp : 0 < l) (lm : l < m) (mr : m < r) (ru : r ≤ 1)
    (balance : U + V + W = 0) (mean : U * l + V * m + W * r = 0) :
    let I := Set.Ioc (0 : ℝ) 1
    let premium := fun y =>
      U * (recovery y ((1 + l) / 2) - 1 / 2) + V * (recovery y ((1 + m) / 2) - 1 / 2)
      +W * (recovery y ((1 + r) / 2) - 1 / 2)
    let four := fun y =>
      (recovery y (3 / 5) + 3 * recovery y (3 / 10) + 3 * recovery y (4 / 5)
      +recovery y (1 / 10)) / 8
    (∀ d ∈ Set.Icc (0 : ℝ) 1,∀ y ∈ I,
      recovery y ((1 + d) / 2) - 1 / 2=min d y / (2 * y) ∧
        recovery y ((1 - d) / 2) - 1 / 2= -(min d y / (2 * y))) ∧
      (∀ y ∈ I,∀ z ∈ I, 0≤premium y * premium z) ∧ four (2 / 5)<1 / 2 ∧ 1 / 2<four (3 / 5) := by
  intro I premium four
  have atom d (hd : d ∈ Set.Icc (0 : ℝ) 1) y (hy : y ∈ I) :
      recovery y ((1 + d) / 2) - 1 / 2=min d y / (2 * y) ∧
        recovery y ((1 - d) / 2) - 1 / 2= -(min d y / (2 * y)) := by
    have pos := hy.1; have nn := hd.1
    let h := ((1 + d) / 2 - (1 - y) / 2) / y; let k := ((1 - d) / 2 - (1 - y) / 2) / y
    have e : h * y=(1 + d) / 2 - (1 - y) / 2 := div_mul_cancel₀ _ pos.ne'
    have f : k * y=(1 - d) / 2 - (1 - y) / 2 := div_mul_cancel₀ _ pos.ne'
    have hn : 0≤h := div_nonneg (by linarith) pos.le
    change min 1 (max 0 h) - 1 / 2=_ ∧ min 1 (max 0 k) - 1 / 2=_
    rw [max_eq_right hn]; have yn : 2 * y≠0 := by positivity
    rcases le_total d y with a|a
    · have hl : h≤1 := (div_le_iff₀ pos).2 (by linarith)
      have kl : k≤1 := (div_le_iff₀ pos).2 (by linarith)
      have kp : 0≤k := div_nonneg (by linarith) pos.le
      rw [min_eq_left a, min_eq_right hl, max_eq_right kp, min_eq_right kl]; constructor
      · apply (eq_div_iff yn).2; linarith only [e]
      · rw [← neg_div]; apply (eq_div_iff yn).2; linarith only [f]
    · have hl : 1≤h := (le_div_iff₀ pos).2 (by linarith)
      have kl : k≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le
      rw [min_eq_right a, min_eq_left hl, max_eq_left kl]; norm_num; field_simp
  let g := fun (a b c y : ℝ) => a * min l y + b * min m y + c * min r y
  have neg a b c (sys : a + b + c=0) (tot : a * l + b * m + c * r=0) (sign : 0≤a) y :
      g a b c y≤0 := by
    have link : a * (m - l)=c * (r - m) := by nlinarith only [tot, congrArg (m*·) sys]
    have cp : 0≤c := by
      by_contra! bad; nlinarith only [link, mul_nonneg sign (sub_nonneg.mpr lm.le),
        mul_neg_of_neg_of_pos bad (sub_pos.mpr mr)]
    dsimp [g]; rcases le_total y l with h | h
    · rw [min_eq_right h, min_eq_right (h.trans lm.le), min_eq_right ((h.trans lm.le).trans mr.le)]
      nlinarith only [congrArg (y*·) sys]
    · rw [min_eq_left h]; rcases le_total y m with k|k
      · rw [min_eq_right k, min_eq_right (k.trans mr.le)]
        nlinarith only [congrArg (y*·) sys, mul_nonneg sign (sub_nonneg.mpr h)]
      · rw [min_eq_left k]; rcases le_total y r with v|v
        · rw [min_eq_right v]; nlinarith only [tot, mul_nonneg cp (sub_nonneg.mpr v)]
        · rw [min_eq_left v, tot]
  have convert y (hy : y ∈ I) : premium y=g U V W y / (2 * y) := by
    dsimp [premium, g]; rw [(atom l ⟨lp.le, ((lm.le.trans mr.le).trans ru)⟩ y hy).1,
      (atom m ⟨(lp.trans lm).le, mr.le.trans ru⟩ y hy).1,
      (atom r ⟨((lp.trans lm).trans mr).le, ru⟩ y hy).1]
    ring
  refine ⟨atom, ?_, by norm_num [four, recovery], by norm_num [four, recovery]⟩
  intro y hy z hz; rw [convert y hy, convert z hz, div_mul_div_comm]
  apply div_nonneg _ (by positivity [hy.1, hz.1]); rcases le_total 0 U with s|s
  · exact mul_nonneg_of_nonpos_of_nonpos (neg U V W balance mean s y) (neg U V W balance mean s z)
  · have h i : 0≤g U V W i := by
      have e := neg (-U) (-V) (-W) (by linarith) (by linarith) (by linarith) i
      dsimp [g] at e ⊢; linarith only [e]
    exact mul_nonneg (h _) (h _)

end MathlibExt.GameTheory.TenderRecoverySignWindows
