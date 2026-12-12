/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Approximate security for lotteries on a weighted majority cycle -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CycleLotteryTolerance

/-- **Security against three pure opponents.** In cyclic order the pairwise margins are
$A$ over $B$ by $a$, $B$ over $C$ by $b$, and $C$ over $A$ by $c$. A lottery with weights
$x,y,z$ is $e$-secure when it is a probability vector and its expected margin against each
pure opponent is at least $-e$. These tests then also bound the margin against every mixed
opponent. All three cycle weights are positive in the results below.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, describes pairwise victory.
This weighted majority-lottery test is defined here. -/
def Secure (a b c e x y z : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z=1 ∧
  -e ≤ c * z - a * y ∧ -e ≤ a * x - b * z ∧ -e ≤ b * y - c * x

/-- **Full slack description and unique exact lottery.** Let $a,b,c>0$ and write $S=a+b+c$. For an
$e$-secure lottery the three margins plus $e$ are nonnegative slacks $u,v,w$, satisfying
$bu+cv+aw=eS$. Conversely every such slack triple yields a secure lottery if its recovered
coordinates $(b+v-w,c+w-u,a+u-v)/S$ are nonnegative. These correspondences are inverse. At $e=0$ the
unique secure lottery is $(b,c,a)/S$, with the margin opposite each candidate as its unnormalized
weight.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, discusses pairwise comparisons.
The slack coordinates and exact majority lottery are proved here. -/
theorem slacks (a b c e x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : let S := a + b + c
    (Secure a b c e x y z ↔ ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ b * u + c * v + a * w=e * S ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x * S=b + v - w ∧ y * S=c + w - u ∧ z * S=a + u - v) ∧
    (Secure a b c 0 x y z ↔ x=b / S ∧ y=c / S ∧ z=a / S) := by
  intro S; have pos : 0 < S := by dsimp [S]; linarith
  have spec (d : ℝ) : Secure a b c d x y z ↔ ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
      b * u + c * v + a * w=d * S ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      x * S=b + v - w ∧ y * S=c + w - u ∧ z * S=a + u - v := by
    constructor
    · rintro ⟨nx, ny, nz, m, h, j, k⟩
      refine ⟨c * z - a * y + d, a * x - b * z + d, b * y - c * x + d,
        by linarith, by linarith, by linarith, ?_, nx, ny, nz, ?_, ?_, ?_⟩
      all_goals dsimp [S]; nlinarith [congrArg (a * ·) m, congrArg (b * ·) m, congrArg (c * ·) m]
    · rintro ⟨u, v, w, nu, nv, nw, m, nx, ny, nz, X, Y, Z⟩
      have mass : (x + y + z) * S=1 * S := by dsimp [S] at *; linarith
      have one := mul_right_cancel₀ pos.ne' mass
      have recover (l h t s v : ℝ) (D : (l * h - t * s + d - v) * S=0) : l * h - t * s + d=v := by
        have := (mul_eq_zero.mp D).resolve_right pos.ne'; linarith
      have U : c * z - a * y + d=u := recover _ _ _ _ _ (by
        nlinarith [congrArg (c * ·) Z, congrArg (a * ·) Y, show u * S=u * (a + b + c) from rfl])
      have V : a * x - b * z + d=v := recover _ _ _ _ _ (by
        nlinarith [congrArg (a * ·) X, congrArg (b * ·) Z, show v * S=v * (a + b + c) from rfl])
      have W : b * y - c * x + d=w := recover _ _ _ _ _ (by
        nlinarith [congrArg (b * ·) Y, congrArg (c * ·) X, show w * S=w * (a + b + c) from rfl])
      exact ⟨nx, ny, nz, one, by linarith, by linarith, by linarith⟩
  refine ⟨spec e, ?_⟩; rw [spec]; constructor
  · rintro ⟨u, v, w, U, V, W, m, _, _, _, X, Y, Z⟩
    have nul : u=0 ∧ v=0 ∧ w=0 := by
      have eq : b * u + c * v + a * w=0 := by linarith
      have h := (add_eq_zero_iff_of_nonneg (add_nonneg (mul_nonneg hb.le U) (mul_nonneg hc.le V))
        (mul_nonneg ha.le W)).1 eq
      have k := (add_eq_zero_iff_of_nonneg (mul_nonneg hb.le U) (mul_nonneg hc.le V)).1 h.1
      exact ⟨(mul_eq_zero.mp k.1).resolve_left hb.ne', (mul_eq_zero.mp k.2).resolve_left hc.ne',
        (mul_eq_zero.mp h.2).resolve_left ha.ne'⟩
    obtain ⟨rfl, rfl, rfl⟩ := nul; simp_all [eq_div_iff pos.ne']
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by ring, by positivity, by positivity,
      by positivity, ?_, ?_, ?_⟩ <;> simp [pos.ne']

/-- **Triangle before a probability constraint binds.** Let $a,b,c>0$, write $S=a+b+c$, and let
$e>0$ satisfy $eS≤\min(ab,bc,ca)$. Then every distribution of slack mass, with arbitrary nonnegative
weights $i,j,k$ summing to one, yields a secure lottery: take $u=eSi/b$, $v=eSj/c$ and $w=eSk/a$ and
recover the coordinates as above. All secure lotteries occur this way. The whole region is therefore
the affine image of the ordinary simplex, with the three vertex profiles obtained by putting all
slack mass on just one pure opponent.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §13.5, p. 220, gives the pairwise winner criterion.
The small-tolerance triangle is proved here. -/
theorem triangle (a b c e x y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    let S := a + b + c; let M := e * S
    M ≤ min (a * b) (min (b * c) (c * a)) → (Secure a b c e x y z ↔
      ∃ i j k : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ i + j + k=1 ∧
        x * S=b + M * j / c - M * k / a ∧ y * S=c + M * k / a - M * i / b ∧
        z * S=a + M * i / b - M * j / c) := by
  intro S M small; have p : 0 < S := by dsimp [S]; linarith
  have pm : 0 < M := mul_pos he p; rw [(slacks a b c e x y z ha hb hc).1]; constructor
  · rintro ⟨u, v, w, U, V, W, m, _, _, _, X, Y, Z⟩; change b * u + c * v + a * w=M at m
    refine ⟨b * u / M, c * v / M, a * w / M,
      by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [← add_div,← add_div, m, div_self pm.ne']
    all_goals field_simp; ring_nf; linarith
  · rintro ⟨i, j, k, I, J, K, m, X, Y, Z⟩
    have cap := le_min_iff.mp small; obtain ⟨bc, ca⟩ := le_min_iff.mp cap.2
    have U : M * i / b ≤ c := (div_le_iff₀ hb).2 (by
      nlinarith [mul_nonneg pm.le (by linarith : 0 ≤ 1 - i)])
    have V : M * j / c ≤ a := (div_le_iff₀ hc).2 (by
      nlinarith [mul_nonneg pm.le (by linarith : 0 ≤ 1 - j)])
    have W : M * k / a ≤ b := (div_le_iff₀ ha).2 (by
      nlinarith [cap.1, mul_nonneg pm.le (by linarith : 0 ≤ 1 - k)])
    refine ⟨M * i / b, M * j / c, M * k / a,
      by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, X, Y, Z⟩
    · change _=M; field_simp; nlinarith [congrArg (M * ·) m]
    all_goals apply nonneg_of_mul_nonneg_left (b := S) _ p
    all_goals linarith [div_nonneg (mul_nonneg pm.le I) hb.le,
      div_nonneg (mul_nonneg pm.le J) hc.le,
      div_nonneg (mul_nonneg pm.le K) ha.le]

end MathlibExt.GameTheory.CycleLotteryTolerance
