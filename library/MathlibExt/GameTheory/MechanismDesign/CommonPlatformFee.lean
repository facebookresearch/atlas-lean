/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The cost of imposing a single access fee on a two-sided platform -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CommonPlatformFee

/-- **Platform revenue at two enrollment levels.** Write $x,y$ for the fractions joining
on the two sides. At these quantities the fees are $a-x+ey$ and $b-y+fx$, respectively;
for $e,f≥0$ each side's willingness to pay is nondecreasing in participation on the other.
Fees may be negative and costs are zero. Revenue is the sum of fee times enrollment on each side.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
payoffs. The two-sided inverse demand and revenue are defined here. -/
def revenue (a b e f x y : ℝ) := x * (a - x + e * y) + y * (b - y + f * x)

private theorem squareGap (H J k D s : ℝ) (ph : 0 < H) (pz : 0 < H ^ 2 + J ^ 2 - k * H * J) :
    let Z := H ^ 2 + J ^ 2 - k * H * J
    ((J * s - D) / H) ^ 2 + s ^ 2 - k * ((J * s - D) / H) * s=
      D ^ 2 * (4 - k ^ 2) / (4 * Z) + (Z / H ^ 2) * (s - D * (2 * J - k * H) / (2 * Z)) ^ 2 := by
  intro Z; have nz : Z ≠ 0 := pz.ne'; field_simp [ph.ne', nz]; dsimp [Z]; ring

/-- **Exact revenue loss and the optimal common fee.** Assume nonnegative cross-side
slopes with sum $k<2$. Take the separate-fee benchmark enrollments $(X,Y)$ solving
$2X-kY=a$ and $2Y-kX=b$. Put $H=1+f$, $J=1+e$, $Z=H^2+J^2-kHJ$ and
$D=HX-JY-a+b$, the right fee less the left fee at that benchmark. A common fee shifts
right enrollment by $s=D(2J-kH)/(2Z)$ and left enrollment by $(Js-D)/H$. If both pairs
of enrollment levels are in the unit square, these are the unique revenue maxima in the
two respective classes. The loss from equal pricing is $D^2(4-k^2)/(4Z)$; it vanishes
exactly when the benchmark fees already agree. The inverse demand formulas then identify
the common fee itself. No restriction to nonnegative fees is imposed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
choices. The two-sided price restriction and its revenue cost are proved here. -/
theorem compare (a b e f : ℝ) (ee : 0 ≤ e) (ff : 0 ≤ f) (weak : e + f < 2) :
    let k := e + f; let H := 1 + f; let J := 1 + e; let Z := H ^ 2 + J ^ 2 - k * H * J
    let X := (2 * a + k * b) / (4 - k ^ 2); let Y := (2 * b + k * a) / (4 - k ^ 2)
    let D := H * X - J * Y - a + b; let s := D * (2 * J - k * H) / (2 * Z)
    let U := X + (J * s - D) / H; let V := Y + s; let P := revenue a b e f
    let allowed := fun x y : ℝ => x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1
    let common := fun x y : ℝ => a - x + e * y=b - y + f * x
    allowed X Y → allowed U V → (∀ x y, allowed x y → P x y ≤ P X Y ∧
      (P x y=P X Y ↔ x=X ∧ y=Y)) ∧ common U V ∧
      (∀ x y, allowed x y → common x y → P x y ≤ P U V ∧ (P x y=P U V ↔ x=U ∧ y=V)) ∧
      P X Y - P U V=D ^ 2 * (4 - k ^ 2) / (4 * Z) ∧ (P X Y=P U V ↔ D=0) := by
  intro k H J Z X Y D s U V P allowed common _ _
  have kk : 0 ≤ k := add_nonneg ee ff
  have small : 0 < 2 - k := by dsimp [k]; linarith
  have det : 0 < 4 - k ^ 2 := by nlinarith [mul_pos small (show 0 < 2 + k by linarith)]
  have hp : 0 < H := by dsimp [H]; linarith
  have jp : 0 < J := by dsimp [J]; linarith
  have zp : 0 < Z := by dsimp [Z]; nlinarith [sq_nonneg (H - J), mul_pos small (mul_pos hp jp)]
  have xeq : 2 * X - k * Y=a := by dsimp [X, Y]; field_simp [det.ne']; ring
  have yeq : 2 * Y - k * X=b := by dsimp [X, Y]; field_simp [det.ne']; ring
  have gap x y : P X Y - P x y=(x - X) ^ 2 + (y - Y) ^ 2 - k * (x - X) * (y - Y) := by
    dsimp [P, revenue]; dsimp [k] at *; linear_combination (x - X) * xeq + (y - Y) * yeq
  have all x y (neq : ¬(x=X ∧ y=Y)) : P x y < P X Y := by
    have z : 0 < (x - X) ^ 2 + (y - Y) ^ 2 := by
      rcases not_and_or.mp neq with dx|dy
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr dx), sq_nonneg (y - Y)]
      · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr dy), sq_nonneg (x - X)]
    nlinarith only [gap x y, mul_pos small z, mul_nonneg kk (sq_nonneg ((x - X) - (y - Y)))]
  have equalFee : common U V := by
    dsimp [common, U, V]; field_simp [hp.ne']; dsimp [D, H, J]; ring
  have expr x y (ok : common x y) : x - X=(J * (y - Y) - D) / H := by
    apply (eq_div_iff hp.ne').2; dsimp [J, D, H, common] at *; linarith only [ok]
  have bill x y (ok : common x y) : P X Y - P x y=
      D ^ 2 * (4 - k ^ 2) / (4 * Z) + (Z / H ^ 2) * (y - Y - s) ^ 2 := by
    rw [gap, expr x y ok]; exact squareGap H J k D (y - Y) hp zp
  have cost := bill U V equalFee; have yz : V - Y - s=0 := by dsimp [V]; ring
  rw [yz, zero_pow (by decide), mul_zero, add_zero] at cost
  refine ⟨?_, equalFee, ?_, cost, ?_⟩
  · intro x y _; by_cases eq : x=X ∧ y=Y
    · obtain ⟨rfl, rfl⟩ := eq; simp
    · have strict := all x y eq; exact ⟨strict.le, by grind⟩
  · intro x y _ ok; have v := bill x y ok; have h : 0 < Z / H ^ 2 := by positivity
    refine ⟨by linarith only [v, cost, mul_nonneg h.le (sq_nonneg (y - Y - s))], ?_⟩
    constructor
    · intro eq; have z : y - Y - s=0 := by
        by_contra ne; linarith only [v, cost, eq, mul_pos h (sq_pos_of_ne_zero ne)]
      have same : y=V := by dsimp [V]; linarith only [z]
      refine ⟨?_, same⟩; have hz := expr x y ok; rw [same] at hz
      linarith only [hz, expr U V equalFee]
    · rintro ⟨rfl, rfl⟩; rfl
  · constructor
    · intro eq; by_contra ne
      have h := div_pos (mul_pos (sq_pos_of_ne_zero ne) det) (show 0 < 4 * Z by positivity)
      linarith only [eq, cost, h]
    · intro zero; apply sub_eq_zero.mp
      simpa [zero] using cost

end MathlibExt.GameTheory.CommonPlatformFee
