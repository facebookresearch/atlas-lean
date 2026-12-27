/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Matching proportional recovery with one lottery over creditor seniority -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TailCalibratedSeniority

/-- **Central-estate payments under a lottery over seniority orders.** Normalize
three positive claims $a,b,c$ to sum to one. Denote order probabilities by their
first and last creditor: $x,y,z$ for $ab,bc,ca$ and $X,Y,Z$ for their reverses.
For estates $E$ between the largest claim and one minus the largest claim, the first
creditor is paid fully, the middle gets the remainder and the last gets nothing.
The triple records the expected amounts paid to each named creditor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, specifies an
estate and claim caps. The six-order lottery is defined here. -/
def paid (a b c E x y z X Y Z : ℝ) : ℝ × ℝ × ℝ :=
  ((x + Z) * a + y * (E - b) + Y * (E - c), (y + X) * b + z * (E - c) + Z * (E - a),
    (z + Y) * c + x * (E - a) + X * (E - b))

/-- **Proportional seniority at both tails singles out one central proportional estate.**
Let $0<a<b<c<1/2$ sum to one and fix a single lottery over the six priority orders.
Proportional awards at estate $a/2$ require first-place probabilities $a,b,c$; at shortfall
$a/2$ the same numbers must be last-place probabilities. All lotteries matching
these two tails differ by one cyclic bias. Among estates $c≤E≤1-c$, all three
recover proportionally precisely at $E=1/2$ with zero bias, that is, when each order
and its reversal have equal mass. Such a calibrated lottery exists uniquely at
that estate. No separate lottery may be chosen for each tail.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, uses capped
claims and available assets. The priority and calibration result is derived here. -/
theorem central (a b c : ℝ) (ap : 0 < a) (ab : a < b) (bc : b < c) (cap : c < 1 / 2)
    (sum : a + b + c = 1) :
    let u := 1 / 2 - c; let v := 1 / 2 - a; let w := 1 / 2 - b
    let tails := fun x y z X Y Z : ℝ =>
      (x + Z) * (a / 2)=a * (a / 2) ∧ (y + X) * (a / 2)=b * (a / 2) ∧
        (z + Y) * (a / 2)=c * (a / 2) ∧
        a - (X + z) * (a / 2)=a * (1 - a / 2) ∧ b - (x + Y) * (a / 2)=b * (1 - a / 2) ∧
        c - (y + Z) * (a / 2)=c * (1 - a / 2)
    let law := fun x y z X Y Z : ℝ => 0≤x ∧ 0≤y ∧ 0≤z ∧ 0≤X ∧ 0≤Y ∧ 0≤Z ∧ x + y + z + X + Y + Z=1
    (∀ x y z X Y Z, law x y z X Y Z ∧ tails x y z X Y Z ↔ ∃ t : ℝ, |t|≤u ∧
      x=u + t ∧ y=v + t ∧ z=w + t ∧ X=u - t ∧ Y=v - t ∧ Z=w - t) ∧
      (∀ E ∈ Set.Icc c (1 - c),∀ x y z X Y Z, law x y z X Y Z → tails x y z X Y Z →
        (paid a b c E x y z X Y Z=(a * E, b * E, c * E) ↔ E=1 / 2 ∧ x=X ∧ y=Y ∧ z=Z)) ∧
        ∀ E ∈ Set.Icc c (1 - c), (∃ x y z X Y Z, law x y z X Y Z ∧ tails x y z X Y Z ∧
          paid a b c E x y z X Y Z=(a * E, b * E, c * E)) ↔ E=1 / 2 := by
  intro u v w tails law; have up : 0<u := sub_pos.mpr cap
  have middle : 3 * a<1 ∧ 1<3 * c := by constructor <;> linarith
  have classify x y z X Y Z : law x y z X Y Z ∧ tails x y z X Y Z ↔ ∃ t : ℝ, |t|≤u ∧
      x=u + t ∧ y=v + t ∧ z=w + t ∧ X=u - t ∧ Y=v - t ∧ Z=w - t := by
    have first f c : (f : ℝ) * (a / 2)=c * (a / 2) ↔ f=c := mul_left_inj' (by positivity)
    have last f c : c - f * (a / 2)=c * (1 - a / 2) ↔ f=c := by
      rw [← first f c]; constructor <;> intro e <;> linarith only [e]
    dsimp only [tails]; simp only [first, last]; dsimp [law, u, v, w]; constructor
    · rintro ⟨⟨_, _, _, _, _, _, total⟩,⟨e, f, g, i, j, k⟩⟩; refine ⟨x - (1 / 2 - c), ?_, ?_⟩
      · rw [abs_le]; constructor <;> linarith
      · grind
    · rintro ⟨t, h, rfl, rfl, rfl, rfl, rfl, rfl⟩; rw [abs_le] at h
      obtain ⟨l, r⟩ := h; grind
  have agreement E (hE : E ∈ Set.Icc c (1 - c)) x y z X Y Z (l : law x y z X Y Z)
      (t : tails x y z X Y Z) : paid a b c E x y z X Y Z=(a * E, b * E, c * E) ↔
        E=1 / 2 ∧ x=X ∧ y=Y ∧ z=Z := by
    obtain ⟨s, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (classify _ _ _ _ _ _).1 ⟨l, t⟩
    dsimp [paid, u, v, w]; simp only [Prod.mk.injEq]; constructor
    · rintro ⟨f, _, g⟩
      have one : (1 - 3 * a) * (E - 1 / 2) + s * (c - b)=0 := by
        nlinarith only [f, congrArg (fun q => q * (a + E)) sum, congrArg (fun q => q / 2) sum,
          congrArg (fun q => q * a) sum]
      have two : (1 - 3 * c) * (E - 1 / 2) + s * (b - a)=0 := by
        nlinarith only [g, congrArg (fun q => q * (c + E)) sum, congrArg (fun q => q / 2) sum,
          congrArg (fun q => q * c) sum]
      have mid : E=1 / 2 := by
        rcases lt_trichotomy E (1 / 2) with low|eq|high
        · have sign := mul_neg_of_pos_of_neg (sub_pos.mpr middle.1) (sub_neg.mpr low)
          have pos : 0<s := pos_of_mul_pos_left (b := c - b)
            (by linarith only [one, sign]) (by linarith)
          nlinarith only [two, mul_pos_of_neg_of_neg (sub_neg.mpr middle.2) (sub_neg.mpr low),
            mul_pos pos (sub_pos.mpr ab)]
        · exact eq
        · have sign := mul_pos (sub_pos.mpr middle.1) (sub_pos.mpr high)
          have neg : s<0 := neg_of_mul_neg_left (b := c - b)
            (by linarith only [one, sign]) (by linarith)
          nlinarith only [two, mul_neg_of_neg_of_pos (sub_neg.mpr middle.2) (sub_pos.mpr high),
            mul_neg_of_neg_of_pos neg (sub_pos.mpr ab)]
      have zero : s=0 := by
        rw [mid] at one
        rcases mul_eq_zero.mp (show s * (c - b)=0 by linarith only [one]) with e|e <;> linarith
      exact ⟨mid, by linarith, by linarith, by linarith⟩
    · rintro ⟨rfl, same, _, _⟩; have zero : s=0 := by linarith only [same]
      rw [zero]; obtain rfl : c=1 - a - b := by linarith only [sum]
      constructor
      · ring
      · constructor <;> ring
  refine ⟨classify, agreement, ?_⟩; intro E hE; constructor
  · rintro ⟨x, y, z, X, Y, Z, l, t, e⟩; exact ((agreement E hE _ _ _ _ _ _ l t).1 e).1
  · rintro rfl; have laws := (classify u v w u v w).2 ⟨0, by simp [up.le], by simp⟩
    exact ⟨u, v, w, u, v, w, laws.1, laws.2,
      (agreement _ hE _ _ _ _ _ _ laws.1 laws.2).2 ⟨rfl, rfl, rfl, rfl⟩⟩

end MathlibExt.GameTheory.TailCalibratedSeniority
