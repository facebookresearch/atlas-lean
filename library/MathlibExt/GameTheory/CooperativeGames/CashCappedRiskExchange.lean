/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Cash needed for a voluntary bilateral exchange of risk -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CashCappedRiskExchange

/-- **Net gains from a symmetric exchange of risk and a one-way cash transfer.**
Two equal-mean portfolios have variances $a,b$ and covariance $c$. Both owners
value a unit reduction of variance at one cash unit. They exchange fraction $x$
of their respective portfolios. A fixed cash transfer $s$ goes from the second
owner to the first, and does not change variance. Compute the pair of gains over
keeping the old positions, using the variances of the two mixed portfolios.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares joint
and individual payoffs. The cash-limited bilateral swap is specified here. -/
def gains (a b c x s : ℝ) : ℝ × ℝ :=
  let v := fun A B => (1 - x) ^ 2 * A + x ^ 2 * B + 2 * x * (1 - x) * c
  (a - v a b + s, b - v b a - s)

/-- **Limited compensation can stop mutually beneficial risk exchange short of equal sharing.**
Let the covariance exceed or equal the safer variance, let the variance $D=a+b-2c$
of the portfolio difference be strictly positive, and cap the nonnegative transfer
at $F≥0$. Both must weakly prefer a swap to their original portfolios, with swap
fraction in $[0,1]$. The smallest acceptable transfer to the safer owner is
$L(x)=2(c-a)x+Dx^2$. All mutually acceptable transfers lie between this amount
and the smaller of the funding cap and the riskier owner's variance saving. The
unique fraction maximizing total gain among voluntary trades is the smaller of one
half and the nonnegative root of $L(x)=F$. Compared with unlimited compensation,
the lost total gain is exactly twice $D$ times the squared distance from one half.
The minimizing transfer is not claimed to be the only acceptable transfer.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns voluntary
agreement. The compensation-constrained risk exchange is derived here. -/
theorem exchange (a b c F : ℝ) (cov : a ≤ c) (spread : 0 < a + b - 2 * c) (fund : 0 ≤ F) :
    let D := a + b - 2 * c; let h := c - a; let L := fun x : ℝ => 2 * h * x + D * x ^ 2
    let T := fun x : ℝ => 2 * D * x * (1 - x); let level := (Real.sqrt (h ^ 2 + D * F) - h) / D
    let Q := min (1 / 2 : ℝ) level; let ok := fun x s : ℝ => s ∈ Set.Icc 0 F ∧
      0≤(gains a b c x s).1 ∧ 0≤(gains a b c x s).2
    (∀ x ∈ Set.Icc (0 : ℝ) 1,∀ s, ok x s ↔ L x≤s ∧ s≤min F (T x + L x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (∃ s, ok x s) ↔ x≤level) ∧
      Q ∈ Set.Icc (0 : ℝ) 1 ∧ ok Q (L Q) ∧ T (1 / 2) - T Q=2 * D * (1 / 2 - Q) ^ 2 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,∀ s, ok x s → let u := (gains a b c x s).1 + (gains a b c x s).2
        u≤T Q ∧ (u=T Q ↔ x=Q) := by
  intro D h L T level Q ok
  have dp : 0<D := spread; have hp : 0≤h := sub_nonneg.mpr cov
  have rad : 0≤h ^ 2 + D * F := add_nonneg (sq_nonneg _) (mul_nonneg dp.le fund)
  have sq := Real.sq_sqrt rad; have root := Real.sqrt_nonneg (h ^ 2 + D * F)
  have ge : h≤Real.sqrt (h ^ 2 + D * F) := by
    by_contra no; have g := lt_of_not_ge no; have m := mul_pos (sub_pos.mpr g)
      (show 0<h + Real.sqrt (h ^ 2 + D * F) by linarith only [g, root])
    nlinarith only [m, sq, mul_nonneg dp.le fund]
  have lp : 0≤level := div_nonneg (sub_nonneg.mpr ge) dp.le
  have hit : L level=F := by
    dsimp [L, level]; field_simp [dp.ne']; nlinarith only [sq]
  have increasing {x y : ℝ} (lo : 0≤x) (lt : x<y) : L x<L y := by
    have term : 0<2 * h + D * (x + y) := by
      nlinarith only [hp, mul_pos dp (show 0<x + y by linarith)]
    dsimp [L]; nlinarith only [mul_pos (sub_pos.mpr lt) term]
  have lpos x (p : 0≤x) : 0≤L x := by dsimp [L]; positivity
  have pair x s : (gains a b c x s).1=s - L x ∧ (gains a b c x s).2=T x + L x - s := by
    dsimp [gains, T, L, D, h]; constructor <;> ring
  have fit x (hx : x ∈ Set.Icc (0 : ℝ) 1) s : ok x s ↔ L x≤s ∧ s≤min F (T x + L x) := by
    dsimp only [ok]; rw [(pair x s).1, (pair x s).2, le_min_iff]; constructor
    · rintro ⟨box, u, v⟩; exact ⟨by linarith only [u], box.2, by linarith only [v]⟩
    · rintro ⟨u, v, w⟩
      exact ⟨⟨(lpos _ hx.1).trans u, v⟩, by linarith only [u], by linarith only [w]⟩
  have allowed x (hx : x ∈ Set.Icc (0 : ℝ) 1) : (∃ s, ok x s) ↔ x≤level := by
    constructor
    · rintro ⟨s, hs⟩; have z := (fit _ hx _).1 hs
      by_contra no; have bad := increasing lp (lt_of_not_ge no); rw [hit] at bad
      exact bad.not_ge (z.1.trans (z.2.trans (min_le_left ..)))
    · intro l; have le : L x≤F := by
        rw [← hit]; rcases l.eq_or_lt with rfl|lt; exacts [le_rfl, (increasing hx.1 lt).le]
      have tp : 0≤T x := by
        dsimp [T]; exact mul_nonneg (mul_nonneg (by linarith) hx.1) (sub_nonneg.mpr hx.2)
      exact ⟨L x, (fit _ hx _).2 ⟨le_rfl, le_min le (le_add_of_nonneg_left tp)⟩⟩
  have box : Q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min (by norm_num) lp, (min_le_left ..).trans (by norm_num)⟩
  have can := (allowed Q box).2 (min_le_right ..); obtain ⟨s, hs⟩ := can
  have works := (fit Q box s).1 hs
  refine ⟨fit, allowed, box, (fit Q box _).2 ⟨le_rfl, works.1.trans works.2⟩,
    by dsimp [T]; ring, ?_⟩
  intro x hx s okx u; have plus : u=T x := by dsimp [u]; rw [(pair x s).1, (pair x s).2]; ring
  rw [plus]; by_cases eq : x=Q
  · simp [eq]
  have below := (allowed x hx).1 ⟨s, okx⟩
  have strict : T x<T Q := by
    dsimp [Q] at eq ⊢; rcases le_total (1 / 2 : ℝ) level with l|r
    · rw [min_eq_left l] at eq ⊢; dsimp [T]
      nlinarith only [mul_pos dp (sq_pos_of_ne_zero (sub_ne_zero.mpr eq))]
    · rw [min_eq_right r] at eq ⊢; have lt := lt_of_le_of_ne below eq
      have cost := mul_pos (mul_pos dp (sub_pos.mpr lt))
        (show 0<1 - level - x by linarith only [r, lt])
      dsimp [T]; nlinarith only [cost]
  exact ⟨strict.le,⟨fun e => (strict.ne e).elim, False.elim ∘ eq⟩⟩

end MathlibExt.GameTheory.CashCappedRiskExchange
