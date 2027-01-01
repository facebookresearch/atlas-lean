/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # External bonuses in a triad of relative-performance contracts -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.TriadYardstickBonus

/-- **Marginal rewards delivered by a common grant, three supplements and peer stakes.**
A comparison at nonnegative rate $x$ transfers $x$ times the difference in outputs
between teams one and two; $y$ compares one and three, and $z$ two and three. Thus a
team gains the full stake per extra unit of its own output, while the pair's transfers
sum to zero. In addition each team gets rate $u$ plus its own supplement $a,b,d$.
Require all three supplements $a,b,d$ and all comparison stakes $x,y,z$ to be nonnegative.
Implementation means that the resulting marginal rates equal the three targets.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
incentives. The comparison stakes and marginal reward targets are specified here. -/
def fits (H M L u a b d x y z : ℝ) :=
  0≤a ∧ 0≤b ∧ 0≤d ∧ 0≤x ∧ 0≤y ∧ 0≤z ∧
    u + a + x + y=H ∧ u + b + x + z=M ∧ u + d + y + z=L

/-- **A higher common grant can increase the least additional individual bonus.**
Take three required marginal rewards $H≥M≥L≥0$ and mandate one common rate $0≤u≤L$.
Require all three supplements $a,b,d$ and all comparison stakes $x,y,z$ to be nonnegative.
The sum of individual supplements, excluding the three common grants, can be as low
as $s=\max(0,H-M-L+u)$ and no lower. There is only one minimizing scheme, including
all three bilateral stakes. The top team receives the whole supplement. The stakes
are half the pairwise sums of the residual target rates less the opposite residual
rate. Once $s>0$, the middle and bottom teams no longer stake anything against each
other, and each further unit of mandatory common rate costs an extra unit of targeted
support while $u≤L$. Ties in the target ordering and zero rates are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
actions. The minimum extra funding and unique stake pattern are derived here. -/
theorem supplements (H M L u : ℝ) (order : L ≤ M ∧ M ≤ H) (grant : 0 ≤ u ∧ u ≤ L) :
    let k := max 0 (H - M - L + u)
    let h := H - u - k; let m := M - u; let l := L - u
    let X := (h + m - l) / 2; let Y := (h + l - m) / 2; let Z := (m + l - h) / 2
    fits H M L u k 0 0 X Y Z ∧ (0<k → Z=0) ∧
      ∀ a b d x y z, fits H M L u a b d x y z → k≤a + b + d ∧
        (a + b + d=k ↔ a=k ∧ b=0 ∧ d=0 ∧ x=X ∧ y=Y ∧ z=Z) := by
  intro k h m l X Y Z
  have kn : 0≤k := le_max_left ..; have kl : H - M - L + u≤k := le_max_right ..
  have eq : k=0 ∨ k=H - M - L + u := max_choice ..
  have xx : 0≤X := by
    dsimp [X, h, m, l]; rcases eq with e|e <;> linarith [order.1, order.2, grant.2]
  have yy : 0≤Y := by
    dsimp [Y, h, m, l]; rcases eq with e|e <;> linarith [order.1, order.2, grant.2]
  have zz : 0≤Z := by dsimp [Z, h, m, l]; linarith only [kl]
  constructor
  · refine ⟨kn, le_rfl, le_rfl, xx, yy, zz, ?_, ?_, ?_⟩ <;> dsimp [X, Y, Z, h, m, l] <;> ring
  constructor
  · intro pos; dsimp [Z, h, m, l]; rw [eq.resolve_left pos.ne']; ring
  · rintro a b d x y z ⟨ap, bp, dp, _, _, zp, e1, e2, e3⟩
    have lb : k≤a + b + d := by
      dsimp [k]; apply max_le <;> linarith only [ap, bp, dp, zp, e1, e2, e3]
    refine ⟨lb, ?_, ?_⟩
    · intro full
      have bd : b=0 ∧ d=0 := by
        rcases eq with t|t <;> constructor <;> linarith only [full, t, ap, bp, dp, zp, e1, e2, e3]
      refine ⟨by linarith only [full, bd.1, bd.2], bd.1, bd.2, ?_, ?_, ?_⟩ <;>
        dsimp [X, Y, Z, h, m, l] <;> linarith only [full, bd.1, bd.2, e1, e2, e3]
    · rintro ⟨rfl, rfl, rfl, _, _, _⟩; ring

end MathlibExt.GameTheory.TriadYardstickBonus
