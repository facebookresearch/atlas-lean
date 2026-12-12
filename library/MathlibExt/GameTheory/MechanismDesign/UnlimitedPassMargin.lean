/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Operating margins of an unlimited travel pass -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnlimitedPassMargin

/-- **Extra pass margin relative to per-ride sales.** Rider values $t$ have unit density
on $[0,V]$. Gross benefit for $q$ rides is $tq-q^2/2$. The ride fare is $p$; with a
pass the marginal fare is zero. A pass priced at the willingness to pay of cutoff rider
$x$ therefore sells above $x$. Each buyer now consumes $t$ rides rather than the positive
part of $t-p$. The account below subtracts lost ticket receipts and charges cost $c$ on
extra rides. Equivalently subtract $c$ times aggregate new rides plus $p-c$ times
aggregate old rides of those buyers. This account assumes $0<p$, $0\le c$, $V\ge 2p$ and
$0\le x\le V$. Boundary buyers have zero mass.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 14.6.5, p. 247, discusses ticket
pricing. The unlimited-pass margin with endogenous ride demand is defined here. -/
def margin (V p c x : ℝ) :=
  (V - x) * (x ^ 2 - (max 0 (x - p)) ^ 2) / 2 - c * (V ^ 2 - x ^ 2) / 2
    -(p - c) * ((V - p) ^ 2 - (max 0 (x - p)) ^ 2) / 2

/-- **The pass pays only when price exceeds twice the cost of an extra ride.** Assume
$p>0$, $c≥0$, and $V≥2p$. Relative to the per-ride fare, willingness to pay for a pass
is $(t^2-\max(0,t-p)^2)/2$, strictly increasing for nonnegative $t$. Among cutoff prices
indexed by $0≤x≤V$, profit is positive exactly when uptake $y=V-x$ satisfies
$0<y<p-2c$. Optimal uptake is the positive part of $p-2c$, divided by two; it is unique.
Maximum extra profit is $p\max(0,p-2c)^2/8$. If no sales are optimal, prices above the
top rider's willingness also give no sales; uniqueness is about uptake. Ridership is
continuously divisible, and there is no cost of issuing the pass itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 14.6.5, p. 247, concerns ticket sales.
The pass demand, entry threshold and best uptake are derived here. -/
theorem pass (V p c : ℝ) (fare : 0 < p) (cost : 0 ≤ c) (wide : 2 * p ≤ V) :
    let pay := fun t : ℝ => (t ^ 2 - (max 0 (t - p)) ^ 2) / 2
    let y := max 0 (p - 2 * c) / 2; let X := V - y; let best := p * (max 0 (p - 2 * c)) ^ 2 / 8
    StrictMonoOn pay (Set.Ici 0) ∧ X ∈ Set.Icc p V ∧ margin V p c X=best ∧
      (∀ x ∈ Set.Icc 0 V, (0 < margin V p c x ↔ 0 < V - x ∧ V - x < p - 2 * c) ∧
        margin V p c x ≤ best ∧ (margin V p c x=best ↔ x=X)) ∧
      (0 < best ↔ 2 * c < p) := by
  intro pay y X best
  have Qlo t (h : t ≤ p) : pay t=t ^ 2 / 2 := by
    dsimp [pay]; rw [max_eq_left (sub_nonpos.mpr h)]; ring
  have Qhi t (h : p ≤ t) : pay t=p * t - p ^ 2 / 2 := by
    dsimp [pay]; rw [max_eq_right (sub_nonneg.mpr h)]; ring
  have mono : StrictMonoOn pay (Set.Ici 0) := by
    intro a ha b hb ab; rcases le_or_gt b p with h | h
    · rw [Qlo _ h, Qlo _ (ab.le.trans h)]
      nlinarith only [pow_lt_pow_left₀ ab (show 0 ≤ a from ha) (by decide : 2 ≠ 0)]
    · rcases le_or_gt p a with z|z
      · rw [Qhi _ z, Qhi _ h.le]; nlinarith only [mul_pos fare (sub_pos.mpr ab)]
      · rw [Qlo _ z.le, Qhi _ h.le]; nlinarith only [mul_pos fare (sub_pos.mpr h),
          sq_le_sq₀ (show 0 ≤ a from ha) fare.le |>.2 z.le]
  have high x (h : p ≤ x) : margin V p c x=p / 2 * (V - x) * (p - 2 * c - (V - x)) := by
    dsimp [margin]; rw [max_eq_right (sub_nonneg.mpr h)]; ring
  have low x (h : 0 ≤ x) (xp : x < p) : margin V p c x < margin V p c p := by
    have e : margin V p c p - margin V p c x=
        (p - x) / 2 * ((V + c) * (p + x) - (p ^ 2 + p * x + x ^ 2)) := by
      dsimp [margin]; rw [max_eq_left (sub_nonpos.mpr xp.le)]; simp; ring
    have factor : 0 < (V + c) * (p + x) - (p ^ 2 + p * x + x ^ 2) := by
      nlinarith only [mul_nonneg (show 0 ≤ V + c - 2 * p by linarith) (add_nonneg fare.le h),
        mul_pos (sub_pos.mpr xp) (add_pos_of_pos_of_nonneg fare h), mul_nonneg fare.le h]
    linarith only [e, mul_pos (show 0 < (p - x) / 2 by linarith) factor]
  have loY : 0 ≤ y := div_nonneg (le_max_left ..) (by norm_num)
  have boundY : y ≤ p / 2 := by
    dsimp [y]; apply div_le_div_of_nonneg_right (max_le fare.le (by linarith)) (by norm_num)
  have box : X ∈ Set.Icc p V := ⟨by dsimp [X]; linarith, by dsimp [X]; linarith⟩
  have attain : margin V p c X=best := by
    rw [high X box.1]; dsimp [X, y, best]; rcases le_total 0 (p - 2 * c) with s|s
    · rw [max_eq_right s]; ring
    · rw [max_eq_left s]; ring
  have nn : 0 ≤ best := by dsimp [best]; positivity
  have mp : margin V p c p ≤ 0 := by
    rw [high p le_rfl]; apply mul_nonpos_of_nonneg_of_nonpos
    · exact mul_nonneg (by linarith) (by linarith)
    · linarith
  refine ⟨mono, box, attain, ?_, ?_⟩
  · intro x hx; rcases le_or_gt p x with hi|lt
    · rw [high x hi]; have neg : 0 ≤ V - x := sub_nonneg.mpr hx.2
      have diff : (0 < p / 2 * (V - x) * (p - 2 * c - (V - x)) ↔
          0 < V - x ∧ V - x < p - 2 * c) := by
        have fp : 0 < p / 2 := by linarith
        rw [mul_assoc, mul_pos_iff_of_pos_left fp, mul_pos_iff]; constructor
        · rintro (⟨a, b⟩|⟨a, b⟩) <;> constructor <;> linarith
        · rintro ⟨a, b⟩; exact Or.inl ⟨a, sub_pos.mpr b⟩
      refine ⟨diff, ?_⟩; rcases le_or_gt 0 (p - 2 * c) with h | h
      · have e : best - p / 2 * (V - x) * (p - 2 * c - (V - x))=p / 2 * (x - X) ^ 2 := by
          dsimp [best, X, y]; rw [max_eq_right h]; ring
        have gap := mul_nonneg (by linarith : 0 ≤ p / 2) (sq_nonneg (x - X))
        refine ⟨by linarith,⟨?_, ?_⟩⟩
        · intro eq; have z : p / 2 * (x - X) ^ 2=0 := by linarith only [eq, e]
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (by positivity)))
        · rintro rfl; linarith only [e, show p / 2 * (X - X) ^ 2=0 by ring]
      · have be : best=0 := by simp [best, max_eq_left h.le]
        have ex : X=V := by simp [X, y, max_eq_left h.le]
        rw [be, ex]; by_cases zero : x=V
        · subst x; simp
        · have gt := sub_pos.mpr (lt_of_le_of_ne hx.2 zero)
          have z := mul_neg_of_pos_of_neg (mul_pos (by linarith : 0 < p / 2) gt)
            (by linarith : p - 2 * c - (V - x) < 0); grind
    · have z := (low x hx.1 lt).trans_le mp; have ne : x ≠ X := by linarith [box.1]
      constructor
      · constructor <;> intro k <;> linarith [hx.2]
      · exact ⟨z.le.trans nn,⟨fun eq => by linarith, fun h => (ne h).elim⟩⟩
  · rcases le_or_gt (p - 2 * c) 0 with h | h
    · simp [best, max_eq_left h]; linarith
    · have pos : 0 < best := by dsimp [best]; rw [max_eq_right h.le]; positivity
      exact ⟨fun _ => by linarith, fun _ => pos⟩

end MathlibExt.GameTheory.UnlimitedPassMargin
