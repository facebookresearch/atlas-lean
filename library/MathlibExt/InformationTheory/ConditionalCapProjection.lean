/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Clipping conditional atoms without changing the first marginal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192; Problem 6.1, pp. 202–203. Vadhan gives an existence bound for the
min-entropy of two blocks within a specified error; the problem asks for its proof. The exact
fixed-marginal optimum, attaining repair and sharp feasibility criterion are proved here.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.ConditionalCapProjection

open Finset
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

variable {X Y : Type*} [Fintype Y]

/-- **First marginal.** Sum a joint mass table along its second coordinate, without dividing
by the row mass. The definition therefore includes absent first-coordinate values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, splits a binary source into two blocks; this definition uses
arbitrary finite second alphabets. -/
noncomputable def row (v : X × Y → ℝ) (x : X) : ℝ := ∑ y, v (x, y)

/-- **A cap with a prescribed marginal.**
On a finite second alphabet, a repair has nonnegative entries, preserves each row sum, and has
entry at most the old row mass times the requested conditional atom cap. Thus on a positive row
its conditional probabilities are bounded, and a null row stays identically zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, states proximity to a block source. Fixing the original marginal
throughout the optimization is an additional constraint here. -/
def Admissible (v : X × Y → ℝ) (cap : ℝ) (w : X × Y → ℝ) : Prop :=
  (∀ z, 0 ≤ w z) ∧ (∀ x, row w x = row v x) ∧ ∀ x y, w (x, y) ≤ row v x * cap

/-- **Mass that exceeds the conditional cap.**
On finite alphabets, sum just the excess of the offending atoms, using joint rather than
conditional probabilities. No mass from an entire row is charged simply because one of its atoms
is too large.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.1(2)–(3), p. 203, asks for exceptional probability and block-source closeness. This
particular surplus functional is defined here. -/
noncomputable def surplus [Fintype X] (v : X × Y → ℝ) (cap : ℝ) : ℝ :=
  ∑ z, max (v z - row v z.1 * cap) 0

/-- **Proportional refill after clipping.**
Within a row over a finite second alphabet, clip each entry to the row cap, then divide the
removed mass among entries in proportion to their remaining capacities. When the total remaining
capacity is zero the quotient is taken as zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, gives an existence bound rather than an optimal transport rule. This
explicit row-preserving repair is constructed here. -/
noncomputable def repair (v : X × Y → ℝ) (cap : ℝ) (z : X × Y) : ℝ :=
  let ceiling := row v z.1 * cap
  let clipped y := min (v (z.1, y)) ceiling
  let weight := (row v z.1 - ∑ y, clipped y) / (∑ y, (ceiling - clipped y))
  clipped z.2 + weight * (ceiling - clipped z.2)

private theorem row_spec (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z) {cap : ℝ}
    (ht : 0 ≤ cap) (hcap : 1 ≤ Fintype.card Y * cap) (x : X) :
    row (repair v cap) x = row v x ∧ ∀ y, 0 ≤ repair v cap (x, y) ∧
      repair v cap (x, y) ≤ row v x * cap ∧
        max (v (x, y) - repair v cap (x, y)) 0 = max (v (x, y) - row v x * cap) 0 := by
  let r := row v x
  let c := r * cap
  let a y := min (v (x, y)) c
  let loss := r - ∑ y, a y
  let room := ∑ y, (c - a y)
  have hr : 0 ≤ r := sum_nonneg fun y _ ↦ hv (x, y)
  have ha y : 0 ≤ a y := le_min (hv _) (mul_nonneg hr ht)
  have hca y : a y ≤ c := min_le_right ..
  have hl : 0 ≤ loss := sub_nonneg.mpr (sum_le_sum fun y _ ↦ min_le_left ..)
  have hsum : room = (Fintype.card Y : ℝ) * c - ∑ y, a y := by simp [room, sum_sub_distrib]
  have hlr : loss ≤ room := by
    rw [hsum]; dsimp only [loss, c]; nlinarith [mul_le_mul_of_nonneg_right hcap hr]
  have hroom := hl.trans hlr
  have hw : 0 ≤ loss / room := div_nonneg hl hroom
  have hw' : loss / room ≤ 1 := div_le_one_of_le₀ hlr hroom
  have hmul : loss / room * room = loss := by
    by_cases he : room = 0
    · rw [he, mul_zero]; exact hl.antisymm (hlr.trans_eq he)
    · exact div_mul_cancel₀ _ he
  have he y : repair v cap (x, y) = a y + loss / room * (c - a y) := rfl
  constructor
  · simp only [row, he, sum_add_distrib, ← mul_sum]; change (∑ y, a y) + loss / room * room = r
    rw [hmul]; dsimp only [loss]; ring
  · intro y; rw [he]; have hd := sub_nonneg.mpr (hca y)
    have hb := mul_le_mul_of_nonneg_right hw' hd
    refine ⟨add_nonneg (ha y) (mul_nonneg hw hd), ?_, ?_⟩
    · change _ ≤ c; linarith
    · change max _ 0 = max (v (x, y) - c) 0
      rcases le_total (v (x, y)) c with h | h
      · have hay : a y = v (x, y) := min_eq_left h
        rw [max_eq_right (by linarith [mul_nonneg hw hd] : v (x, y) - _ ≤ 0),
          max_eq_right (sub_nonpos.mpr h)]
      · have hay : a y = c := min_eq_right h
        simp only [hay, sub_self, mul_zero, add_zero]

private theorem sum_rows [Fintype X] (v : X × Y → ℝ) : (∑ x, row v x) = ∑ z, v z :=
  (Fintype.sum_prod_type v).symm

private theorem tv_positive [Fintype X] (v w : X × Y → ℝ) (hm : ∀ x, row w x = row v x) :
    tvDist v w = ∑ z, max (v z - w z) 0 := by
  have he : ∑ z, (v z - w z) = 0 := by
    rw [sum_sub_distrib, ← sum_rows v, ← sum_rows w]; simp only [hm, sub_self]
  have h z : |v z - w z| = 2 * max (v z - w z) 0 - (v z - w z) := by
    rcases le_total (v z - w z) 0 with h | h <;> simp [abs_of_nonpos, abs_of_nonneg, *]; ring
  rw [tvDist_eq_sum_abs_sub_div_two]; simp_rw [h]; rw [sum_sub_distrib, ← mul_sum, he]; ring

/-- **The surplus event certifies the lower bound.**
For finite alphabets, on the event consisting precisely of the atoms above their original row
cap, the mass lost to every admissible competitor is at least the clipped surplus. The event
discrepancy in turn is bounded by total variation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.1(1), p. 202, asks for the general test characterization of TV. The event tailored to
the conditional-cap optimization is identified here. -/
theorem event_bound [Fintype X] (v w : X × Y → ℝ) {cap : ℝ} (hw : Admissible v cap w) :
    let over := univ.filter (fun z ↦ row v z.1 * cap < v z)
    surplus v cap ≤ ∑ z ∈ over, (v z - w z) ∧ (∑ z ∈ over, (v z - w z)) ≤ tvDist v w := by
  classical
  dsimp only; rw [tv_positive v w hw.2.1, surplus, sum_filter]
  constructor <;> apply sum_le_sum <;> intro z _ <;> split_ifs with h
  · exact (max_eq_left (sub_nonneg.mpr h.le)).symm ▸ sub_le_sub_left (hw.2.2 z.1 z.2) _
  · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  · exact le_max_left ..
  · exact le_max_right ..

/-- **Feasibility at a fixed first marginal.**
For any nonnegative normalized joint law on finite alphabets and any real cap, a joint law
admissible at that cap exists exactly when the second alphabet can hold a full row at that cap,
that is, when $1\le|Y|\cdot\mathrm{cap}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, and Problem 6.1(3), p. 203, give and ask for a splitting estimate.
The feasibility equivalence is proved here. -/
theorem projection [Fintype X] (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z) (hone : ∑ z, v z = 1)
    (cap : ℝ) : (∃ w, Admissible v cap w) ↔ 1 ≤ Fintype.card Y * cap := by
  constructor
  · rintro ⟨w, hw⟩
    have hs x : row v x ≤ row v x * ((Fintype.card Y : ℝ) * cap) := by
      calc
        _ = row w x := (hw.2.1 x).symm
        _ ≤ ∑ _y : Y, row v x * cap := sum_le_sum fun y _ ↦ hw.2.2 x y
        _ = _ := by simp; ring
    have hh := sum_le_sum (s := univ) fun x _ ↦ hs x
    rw [← sum_mul, sum_rows, hone, one_mul] at hh; exact hh
  · intro hcap
    have ht : 0 ≤ cap := by
      by_contra! hn
      have hh := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (Fintype.card Y)) hn.le
      linarith
    refine ⟨repair v cap, fun z ↦ ((row_spec v hv ht hcap z.1).2 z.2).1,
      fun x ↦ (row_spec v hv ht hcap x).1, fun x y ↦ ((row_spec v hv ht hcap x).2 y).2.1⟩

/-- **The refill attains the least TV distance.**
On finite alphabets, for a nonnegative input table and a nonnegative cap such that the second
alphabet has enough capacity ($1\le|Y|\cdot\mathrm{cap}$), the stated surplus is an attained minimum
among all feasible joint laws at the original first marginal. The proof works even if some
first-coordinate values have zero probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, gives an upper bound only. The explicit optimizer and equality for
each input table are proved here. -/
theorem optimal [Fintype X] (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z) {cap : ℝ}
    (ht : 0 ≤ cap) (hc : 1 ≤ Fintype.card Y * cap) :
    Admissible v cap (repair v cap) ∧ tvDist v (repair v cap) = surplus v cap ∧
      ∀ w, Admissible v cap w → surplus v cap ≤ tvDist v w := by
  have h := row_spec v hv ht hc
  refine ⟨⟨fun z ↦ ((h z.1).2 z.2).1, fun x ↦ (h x).1, fun x y ↦ ((h x).2 y).2.1⟩,
    ?_, fun w hw ↦ (event_bound v w hw).1.trans (event_bound v w hw).2⟩
  rw [tv_positive v _ (fun x ↦ (h x).1)]; exact sum_congr rfl fun z _ ↦ ((h z.1).2 z.2).2.2

/-- **Fixed-marginal smoothing criterion.**
On finite alphabets, at a feasible cap a law can be smoothed within budget $e$ exactly when the
clipped surplus is at most $e$. The first marginal is unchanged, so this criterion can be
combined with any known upper bound on the first-block atoms.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, gives a sufficient splitting estimate; the converse test at an
arbitrary fixed marginal is established here. -/
theorem smooth_iff [Fintype X] (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z) {cap budget : ℝ}
    (ht : 0 ≤ cap) (hc : 1 ≤ Fintype.card Y * cap) :
    (∃ w, Admissible v cap w ∧ tvDist v w ≤ budget) ↔ surplus v cap ≤ budget := by
  obtain ⟨hw,he,hl⟩ := optimal v hv ht hc
  exact ⟨fun ⟨w,ha,hd⟩ ↦ (hl w ha).trans hd, fun h ↦ ⟨_, hw, he.le.trans h⟩⟩

/-- **Splitting estimate from a joint atom bound.** For a nonnegative table, suppose every joint
atom is at most $a$, and $a$ is at most the product of a nonnegative row threshold and a
nonnegative conditional cap. Only rows lighter than the threshold can contribute surplus. Their
whole mass bounds the clipped surplus `surplus v cap` from above, and is at most the threshold
times the size of the first alphabet. Each first-block atom is bounded by $|Y|a$ independently of
any smoothing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.1(2)–(3), p. 203, asks for a conditional min-entropy bound outside a small exceptional
set and for block-source splitting. The comparison to the exact clipped surplus, for finite
alphabets and real atom caps, is made here. -/
theorem joint_bound [Fintype X] (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z) {atom threshold cap : ℝ}
    (ha : ∀ z, v z ≤ atom) (hb : atom ≤ threshold * cap) (ht : 0 ≤ cap) (hs : 0 ≤ threshold) :
    let light := univ.filter (fun x ↦ row v x < threshold)
    (∀ x, row v x ≤ Fintype.card Y * atom) ∧ surplus v cap ≤ ∑ x ∈ light, row v x ∧
      (∑ x ∈ light, row v x) ≤ Fintype.card X * threshold := by
  classical
  dsimp only; rw [sum_filter]; refine ⟨?_, ?_, ?_⟩
  · intro x; simpa [row] using sum_le_sum (s := univ) fun y _ ↦ ha (x, y)
  · rw [surplus, Fintype.sum_prod_type]; apply sum_le_sum; intro x _
    have hr : 0 ≤ row v x := sum_nonneg fun y _ ↦ hv (x, y)
    split_ifs with h
    · exact sum_le_sum fun y _ ↦ max_le (by linarith [mul_nonneg hr ht]) (hv (x, y))
    · have hb' := hb.trans (mul_le_mul_of_nonneg_right (le_of_not_gt h) ht)
      simp only [max_eq_right (sub_nonpos.mpr ((ha _).trans hb')), sum_const_zero, le_refl]
  · calc
      _ ≤ ∑ _x : X, threshold := sum_le_sum fun x _ ↦ by split_ifs with h <;> linarith
      _ = _ := by simp

/-- **Deficiency form of two-block source splitting.** A normalized source on $M$ by $N$
points has joint atoms at most $D/(MN)$, where $D\ge1$. At accuracy $0<e\le1$ the proportional
refill `repair v cap`, whose distance equals the clipped surplus, has first atoms at most $D/M$,
conditional atoms at most $D/(Ne)$ on every positive row, and TV at most $e$. On binary blocks
set $M=2^{n_1}$, $N=2^{n_2}$ and $D=2^\Delta$: these caps give $n_1-\Delta$ and
$n_2-\Delta-\log_2(1/e)$ bits respectively.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, states binary block-source closeness, with proof requested in Problem
6.1(3), p. 203. Here $e\le1$ ensures a feasible conditional cap, and the first marginal and exact
distance of the supplied repair are certified. -/
theorem splitting [Fintype X] [Nonempty X] [Nonempty Y] (v : X × Y → ℝ) (hv : ∀ z, 0 ≤ v z)
    (hone : ∑ z, v z = 1) {factor error : ℝ} (hf : 1 ≤ factor) (he : 0 < error)
    (he' : error ≤ 1) (ha : ∀ z, v z ≤ factor / (Fintype.card X * Fintype.card Y)) :
    let cap := factor / (Fintype.card Y * error)
    let w := repair v cap
    Admissible v cap w ∧ (∑ z, w z) = 1 ∧ (∀ x, row w x ≤ factor / Fintype.card X) ∧
      (∀ x, 0 < row w x → ∀ y, w (x, y) / row w x ≤ cap) ∧
      tvDist v w = surplus v cap ∧ tvDist v w ≤ error := by
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  let cap := factor / (Fintype.card Y * error)
  have ht : 0 ≤ cap := div_nonneg (by linarith) (mul_nonneg hY.le he.le)
  have hc : 1 ≤ Fintype.card Y * cap := by
    dsimp [cap]; rw [← mul_div_assoc, le_div_iff₀ (mul_pos hY he)]
    nlinarith [mul_le_mul_of_nonneg_left (he'.trans hf) hY.le]
  have hscale : factor / (Fintype.card X * Fintype.card Y) = (error / Fintype.card X) * cap := by
    dsimp [cap]; field_simp
  obtain ⟨hrow,hlight,htotal⟩ := joint_bound v hv ha hscale.le ht (div_nonneg he.le hX.le)
  obtain ⟨hw,hd,_⟩ := optimal v hv ht hc
  refine ⟨hw, ?_, ?_, ?_, hd, hd.le.trans ((hlight.trans htotal).trans ?_)⟩
  · rw [← sum_rows, show (∑ x, row (repair v cap) x) = ∑ x, row v x from sum_congr rfl
        fun x _ ↦ hw.2.1 x, sum_rows, hone]
  · intro x; rw [hw.2.1]; apply (hrow x).trans; apply le_of_eq; field_simp
  · intro x hx y; apply (div_le_iff₀ hx).mpr
    change repair v cap (x, y) ≤ cap * row (repair v cap) x
    rw [hw.2.1, mul_comm]; exact hw.2.2 x y
  · exact le_of_eq (by field_simp)

/-- **Binary splitting in min-entropy bits.** For blocks of $a,b$ bits, assume joint
min-entropy at least $a+b-\Delta$. At error $2^{-s}$ with $s\ge0$, the first block keeps its
original law with min-entropy at least $a-\Delta$; given any positive-mass first block, the
second block has min-entropy at least $b-\Delta-s$ in the repaired law. The second assertion
is written without division, so it also enforces zero mass on absent rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.3.2, Lemma 6.31, p. 192, and Problem 6.1(3), p. 203, give and ask for these entropy bounds
with $s=\log_2(1/\varepsilon)$. Here the first marginal is fixed and the repaired law is the
proportional refill `repair v cap`. -/
theorem binary (a b : ℕ) (v : (Fin a → Bool) × (Fin b → Bool) → ℝ) (hv : ∀ z, 0 ≤ v z)
    (hone : ∑ z, v z = 1) {deficit slack : ℝ} (hD : 0 ≤ deficit) (hs : 0 ≤ slack)
    (ha : ∀ z, v z ≤ (2 : ℝ) ^ (deficit - (a + b : ℕ))) :
    let cap := (2 : ℝ) ^ (deficit + slack - b)
    let w := repair v cap
    Admissible v cap w ∧ (∑ z, w z) = 1 ∧ (∀ x, row w x ≤ (2 : ℝ) ^ (deficit - a)) ∧
      tvDist v w ≤ (2 : ℝ) ^ (-slack) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hA z := ha z
  simp only [Real.rpow_sub htwo, Real.rpow_natCast, pow_add] at hA
  have h := splitting v hv hone (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hD)
    (Real.rpow_pos_of_pos htwo (-slack))
    (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hs))
    (fun z ↦ by simpa using hA z)
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h
  have he : (2 : ℝ) ^ deficit / (2 ^ b * (2 : ℝ) ^ (-slack)) = 2 ^ (deficit + slack - b) := by
    rw [Real.rpow_sub htwo, Real.rpow_add htwo, Real.rpow_natCast, Real.rpow_neg htwo.le]
    field_simp
  rw [he] at h
  exact ⟨h.1, h.2.1, fun x ↦ by simpa only [Real.rpow_sub htwo, Real.rpow_natCast] using h.2.2.1 x,
    h.2.2.2.2.2⟩

end MathlibExt.InformationTheory.ConditionalCapProjection
