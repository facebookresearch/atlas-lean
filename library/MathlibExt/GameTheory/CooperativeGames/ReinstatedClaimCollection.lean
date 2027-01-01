/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Marginal collection costs when recalling a prepayment reinstates its claim -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ReinstatedClaimCollection
open Real

/-- **Unrelated creditors' receipts after a prepayment return.** The unpaid claims
initially total $F>0$ against assets $A<F$. The unrelated creditors' combined claim
is $d>0$. Returning amount $x$ adds $x$ to the assets and reinstates the same amount
of the recipient's claim. Distribution is proportional to outstanding claims. The
unrelated creditors pay collection cost $kx$ outside the estate. A fixed opening fee,
when present, is paid only if collection is attempted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, introduces claims,
assets and proportional division. The reinstatement and collection costs are defined here. -/
def net (F A d k x : ℝ) := d * (A + x) / (F + x) - k * x

/-- **Net recoveries have two distinct collection-price thresholds.** Assume
$0≤A<F$, $0<d≤F$, $P>0$ available to recall and cost rate $k>0$. Put $H=d(F-A)$.
The unique best recall is $K=\max(0,\min(P,\sqrt{H/k}-F))$. No return is best if
$k≥H/F^2$; full return is best if $k≤H/(F+P)^2$. At an interior best return, the
increase over doing nothing equals $kK^2/F$. An opening fee can be covered by a
positive recall exactly when the best recall is positive and its increase covers the
fee, for positive fees. Full repayment of a dollar need not accrue to the unrelated
claims: their gross increment per returned dollar is strictly less than one for $x>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, describes a
proportional distribution. The reinstated claim and collection cutoffs are derived here. -/
theorem collect (F A d P k : ℝ) (assets : 0 ≤ A) (short : A < F) (claim : 0 < d)
    (other : d ≤ F) (available : 0 < P) (cost : 0 < k) :
    let H := d * (F - A); let s := sqrt (H / k); let K := max 0 (min P (s - F))
    let gain := fun x => net F A d k x - net F A d k 0
    K ∈ Set.Icc 0 P ∧ (K=0 ↔ H / F ^ 2 ≤ k) ∧ (K=P ↔ k ≤ H / (F + P) ^ 2) ∧
      (∀ x ∈ Set.Icc 0 P, gain x ≤ gain K ∧ (gain x=gain K ↔ x=K)) ∧
      (0 < K → K < P → gain K=k * K ^ 2 / F) ∧
      (∀ fee > 0, (∃ x ∈ Set.Ioc 0 P, fee ≤ gain x) ↔ 0 < K ∧ fee ≤ gain K) ∧
      ∀ x > 0, gain x + k * x < x := by
  intro H s K gain
  have fp := assets.trans_lt short
  have hp : 0 < H := mul_pos claim (sub_pos.mpr short)
  have sp : 0 < s := sqrt_pos.mpr (div_pos hp cost)
  have square : k * s ^ 2=H := by dsimp [s]; rw [sq_sqrt (div_pos hp cost).le]; field_simp
  have box : K ∈ Set.Icc 0 P := ⟨le_max_left .., max_le available.le (min_le_left ..)⟩
  have delta x y (xn : 0 ≤ x) (yn : 0 ≤ y) : gain y - gain x=
      (y - x) * (H / ((F + x) * (F + y)) - k) := by
    have dx := add_pos_of_pos_of_nonneg fp xn; have dy := add_pos_of_pos_of_nonneg fp yn
    dsimp [gain, net, H]; field_simp; ring
  have up x y (xn : 0 ≤ x) (xy : x < y) (endp : y ≤ s - F) : gain x < gain y := by
    have xp := add_pos_of_pos_of_nonneg fp xn
    have yp := add_pos_of_pos_of_nonneg fp (xn.trans xy.le)
    have gap : (F + x) * (F + y) < s ^ 2 := by
      rw [pow_two]
      calc (F + x) * (F + y) < s * (F + y) := mul_lt_mul_of_pos_right (by linarith) yp
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) sp.le
    have h : k < H / ((F + x) * (F + y)) := (lt_div_iff₀ (mul_pos xp yp)).2
      (by linarith only [square, mul_lt_mul_of_pos_left gap cost])
    linarith only [delta x y xn (xn.trans xy.le), mul_pos (sub_pos.mpr xy) (sub_pos.mpr h)]
  have down x y (xn : 0 ≤ x) (xy : x < y) (beg : s - F ≤ x) : gain y < gain x := by
    have xp := add_pos_of_pos_of_nonneg fp xn
    have yp := add_pos_of_pos_of_nonneg fp (xn.trans xy.le)
    have gap : s ^ 2 < (F + x) * (F + y) := by
      rw [pow_two]; calc s * s ≤ (F + x) * s := mul_le_mul_of_nonneg_right (by linarith) sp.le
                         _ < _ := mul_lt_mul_of_pos_left (by linarith) xp
    have h : H / ((F + x) * (F + y)) < k := (div_lt_iff₀ (mul_pos xp yp)).2
      (by linarith only [square, mul_lt_mul_of_pos_left gap cost])
    have neg := mul_neg_of_pos_of_neg (sub_pos.mpr xy) (sub_neg.mpr h)
    linarith only [delta x y xn (xn.trans xy.le), neg]
  have best x (hx : x ∈ Set.Icc 0 P) : gain x ≤ gain K ∧ (gain x=gain K ↔ x=K) := by
    rcases lt_trichotomy x K with l|e|l
    · have e : K ≤ s - F := by
        dsimp [K] at l ⊢; rcases le_or_gt (s - F) 0 with neg|gt
        · rw [max_eq_left ((min_le_right ..).trans neg)] at l; linarith [hx.1]
        · exact max_le gt.le (min_le_right ..)
      have v := up x K hx.1 l e; exact ⟨v.le, iff_of_false v.ne l.ne⟩
    · subst x; simp
    · have e : s - F ≤ K := by
        rcases le_or_gt (s - F) P with lo|hi
        · dsimp [K]; rw [min_eq_right lo]; exact le_max_right ..
        · dsimp [K] at l; rw [min_eq_left hi.le, max_eq_right available.le] at l; linarith [hx.2]
      have v := down K x box.1 l e; exact ⟨v.le, iff_of_false v.ne l.ne'⟩
  have eq0 : K=0 ↔ s ≤ F := by
    constructor
    · intro e; by_contra! gt
      have z : 0 < K := lt_max_of_lt_right (lt_min available (sub_pos.mpr gt))
      linarith only [e, z]
    · intro e; exact max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr e))
  have eqP : K=P ↔ F + P ≤ s := by
    constructor
    · intro eq; by_contra! lt; have h : s - F < P := by linarith only [lt]
      have z : K < P := max_lt available ((min_le_right ..).trans_lt h); linarith only [eq, z]
    · intro e; dsimp [K]; rw [min_eq_left (by linarith only [e]), max_eq_right available.le]
  have at0 : gain 0=0 := sub_self _
  refine ⟨box, ?_, ?_, best, ?_, ?_, ?_⟩
  · rw [eq0, div_le_iff₀ (sq_pos_of_pos fp),← square, mul_le_mul_iff_right₀ cost,
      sq_le_sq₀ sp.le fp.le]
  · rw [eqP, le_div_iff₀ (sq_pos_of_pos (add_pos fp available)),← square,
      mul_le_mul_iff_right₀ cost,
      sq_le_sq₀ (add_pos fp available).le sp.le]
  · intro active partial'; have atK : K=s - F := by
      rcases le_or_gt (s - F) 0 with neg|pos
      · have z := eq0.2 (by linarith only [neg]); linarith only [active, z]
      · rcases le_or_gt P (s - F) with hi|lo
        · have z := eqP.2 (by linarith only [hi]); linarith only [partial', z]
        · dsimp [K]; rw [min_eq_right lo.le, max_eq_right pos.le]
    have plus := add_pos_of_pos_of_nonneg fp box.1
    have val : H=k * (F + K) ^ 2 := by rw [atK]; convert square.symm using 1; ring
    have e := delta 0 K le_rfl box.1; rw [at0, sub_zero, sub_zero, add_zero, val] at e
    rw [e]; field_simp; ring
  · intro fee positive; constructor
    · rintro ⟨x, h, f⟩; have win := f.trans (best x ⟨h.1.le, h.2⟩).1
      refine ⟨lt_of_le_of_ne box.1 ?_, win⟩; rintro zero; rw [← zero, at0] at win; linarith
    · rintro ⟨h, fee⟩; exact ⟨K,⟨h, box.2⟩, fee⟩
  · intro x positive; have e := delta 0 x le_rfl positive.le
    rw [at0, sub_zero, sub_zero, add_zero] at e; rw [e]; have dn := mul_pos fp (add_pos fp positive)
    have h : H / (F * (F + x)) < 1 := (div_lt_one dn).2 (by
      dsimp [H]; have le := mul_le_mul_of_nonneg_right other (sub_pos.mpr short).le
      nlinarith only [le, mul_nonneg fp.le assets, mul_pos fp positive])
    nlinarith only [mul_lt_mul_of_pos_left h positive]

end MathlibExt.GameTheory.ReinstatedClaimCollection
