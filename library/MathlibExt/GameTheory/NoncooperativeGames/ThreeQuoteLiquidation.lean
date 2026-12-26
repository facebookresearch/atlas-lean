/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Liquidating one unit over three observed quotes -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThreeQuoteLiquidation

/-- **Loss against selling at the best of three quotes.** For real quotes $x, y, z$
and real amounts $a, b$, the regret is $\max(x, y, z) - (xa + yb + z(1 - a - b))$:
the best of the three quotes minus the receipts from selling $a$ at $x$, $b$ at
$y$ and the remaining $1 - a - b$ at $z$. No sign or budget condition is imposed;
with purchases or $a + b > 1$ the value can be negative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, evaluates actions using
continuations. The sequential sales and the hindsight benchmark are defined here. -/
def regret (x y z a b : ℝ) := max (max x y) z - (x * a + y * b + z * (1 - a - b))

private theorem threeFactors (a b y : ℝ) (ap : 0 < a) (bp : 0 < b) (yp : 0 < y)
    (cap : y ≤ 1) (prod : a * b * y = 8 / 27) : 2≤a + b + y := by
  by_contra! bad
  have s : (a + b) ^ 2<(2 - y) ^ 2 := by
    nlinarith only [mul_pos (show 0<2 - y - (a + b) by linarith)
      (show 0<2 - y + (a + b) by linarith only [cap, ap, bp])]
  have v : 4 * (a * b)<(2 - y) ^ 2 := by nlinarith only [s, sq_nonneg (a - b)]
  have w := mul_lt_mul_of_pos_right v yp
  have m := mul_nonneg (sq_nonneg (y - 2 / 3)) (show 0≤8 / 3 - y by linarith)
  nlinarith only [w, prod, m]

/-- **The smallest uniform regret is eight twenty-sevenths.** For three arbitrary
quotes in $[0,1]$, a policy sells $a$ at the first quote $x$, chosen from $x$
alone, and $b$ at the second quote $y$, chosen from $x$ and $y$, with $a, b \ge 0$
and $a + b \le 1$; the rest is sold at the last quote. One optimal policy starts
its record at $R=8/27$. At the first two dates, when a quote raises this record
from $u$ to $v$, sell the fraction $1-u/v$ of the *original* inventory; otherwise
sell nothing. This is feasible on every path and keeps the regret at most $R$.
No other such policy can reduce the worst loss. On the path starting at $4/9$
and then $2/3$, every policy guaranteeing $R$ must release one third at each of
those two quotes, leaving one third for the last.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares continuation
payoffs. The sale rule, exact regret and forced early quantities are derived here. -/
theorem liquidation : let I := Set.Icc (0 : ℝ) 1; let R : ℝ := 8 / 27
    let X := fun x => max R x; let Y := fun x y => max (X x) y
    let A := fun x => 1 - R / X x; let B := fun x y => 1 - X x / Y x y
    let safe := fun (f : ℝ → ℝ) (g : ℝ → ℝ → ℝ) e => ∀ x ∈ I,∀ y ∈ I,
      0≤f x ∧ 0≤g x y ∧ f x + g x y≤1 ∧ ∀ z ∈ I, regret x y z (f x) (g x y)≤e
    safe A B R ∧ IsLeast {e | ∃ f g, safe f g e} R ∧
      ∀ f g, safe f g R → f (4 / 9)=1 / 3 ∧ g (4 / 9) (2 / 3)=1 / 3 := by
  intro I R X Y A B safe
  have rp : 0<R := by norm_num [R]
  have ru : R≤1 := by norm_num [R]
  have good : safe A B R := by
    intro x hx y hy
    have lo : R≤X x := le_max_left ..
    have mid : X x≤Y x y := le_max_left ..
    have xl : 0<X x := rp.trans_le lo
    have yl := xl.trans_le mid
    have yc : Y x y≤1 := max_le (max_le ru hx.2) hy.2
    have dx : R / X x * (X x)=R := div_mul_cancel₀ _ xl.ne'
    have dy : (X x / Y x y) * Y x y=X x := div_mul_cancel₀ _ yl.ne'
    have prod : R / X x * (X x / Y x y) * Y x y=8 / 27 := by dsimp [R]; field_simp
    have lim := threeFactors _ _ _ (div_pos rp xl) (div_pos xl yl) yl yc prod
    have q : A x + B x y≤Y x y := by dsimp [A, B]; linarith only [lim]
    have an : 0≤A x := sub_nonneg.mpr ((div_le_one xl).2 lo)
    have bn : 0≤B x y := sub_nonneg.mpr ((div_le_one yl).2 mid)
    have old : x * A x=X x - R := by
      by_cases e : x≤R
      · have xx : X x=R := max_eq_left e
        dsimp only [A]; rw [xx, div_self rp.ne']; ring
      · have xx : X x=x := max_eq_right (by linarith)
        calc
          x * A x=X x * A x := congrArg (fun z : ℝ => z * A x) xx.symm
          _=X x - R := by dsimp only [A]; nlinarith only [dx]
    have add : y * B x y=Y x y - X x := by
      by_cases e : y≤X x
      · have yy : Y x y=X x := max_eq_left e
        dsimp only [B]; rw [yy, div_self xl.ne']; ring
      · have yy : Y x y=y := max_eq_right (by linarith)
        dsimp only [B]; nlinarith only [dy, congrArg (fun z : ℝ => z * (1 - X x / Y x y)) yy]
    refine ⟨an, bn, q.trans yc, ?_⟩; intro z hz
    dsimp [regret]; rw [old, add]; have xx := (le_max_right R x).trans mid
    have yy : y≤Y x y := le_max_right ..
    have remain := mul_nonneg hz.1 (show 0≤1 - A x - B x y by linarith only [q, yc])
    have used := mul_le_mul_of_nonneg_right hz.2 (add_nonneg an bn)
    apply sub_le_iff_le_add.mpr; apply max_le
    · apply max_le <;> linarith only [xx, yy, remain]
    · nlinarith only [q, used]
  have bound f g e (h : safe f g e) : R≤e ∧ (e=R → f (4 / 9)=1 / 3 ∧ g (4 / 9) (2 / 3)=1 / 3) := by
    have ix : (4 / 9 : ℝ) ∈ I := by constructor <;> norm_num
    have iy : (2 / 3 : ℝ) ∈ I := by constructor <;> norm_num
    have z : (0 : ℝ) ∈ I := by constructor <;> norm_num
    have o : (1 : ℝ) ∈ I := by constructor <;> norm_num
    have a := (h _ ix _ z).2.2.2 0 z
    have b := (h _ ix _ iy).2.2.2 0 z; have c := (h _ ix _ iy).2.2.2 1 o
    norm_num [regret] at a b c; dsimp [R]; constructor
    · linarith only [a, b, c]
    · intro eq; constructor <;> linarith only [eq, a, b, c]
  exact ⟨good,⟨⟨A, B, good⟩, fun _ ⟨f, g, h⟩ => (bound f g _ h).1⟩,
    fun f g h => (bound f g R h).2 rfl⟩

end MathlibExt.GameTheory.ThreeQuoteLiquidation
