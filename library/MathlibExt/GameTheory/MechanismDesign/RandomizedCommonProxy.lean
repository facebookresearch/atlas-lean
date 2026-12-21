/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # A central bidding quota for a common auction proxy -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RandomizedCommonProxy
open Finset

/-- **Classwise regret of a proxy bid.** One bid in the unit interval must serve
two classes of second-price purchase. In the low class the value is zero and the
rival density is $3(1-z)²$. In the high class the value is one and the density is
$3z²$. The first loss integrates the price on wins and the second integrates the
missed surplus on losses; `loss_eq_integrals` proves both integral formulas. Both compare with
bidding the true class-specific value.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2 and Theorem 14.2.3,
p. 237, specify second-price payments and truthful unrestricted bidding. The two laws are local. -/
def loss (x : ℝ) : ℝ × ℝ :=
  (3 * x ^ 2 / 2 - 2 * x ^ 3 + 3 * x ^ 4 / 4, 1 / 4 - x ^ 3 + 3 * x ^ 4 / 4)

/-- **The two regrets are the stated integrals.** The low-class regret of bid $x$ is
$\int_0^x z\cdot3(1-z)^2\,dz$, the price paid on wins against the rival density $3(1-z)^2$, and
the high-class regret is $\int_x^1(1-z)\cdot3z^2\,dz$, the surplus missed on losses against the
rival density $3z^2$.

Source: derived here by the fundamental theorem of calculus. -/
theorem loss_eq_integrals (x : ℝ) :
    (loss x).1 = ∫ z in (0 : ℝ)..x, z * (3 * (1 - z) ^ 2) ∧
      (loss x).2 = ∫ z in x..1, (1 - z) * (3 * z ^ 2) := by
  constructor
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => 3 * z ^ 2 / 2 - 2 * z ^ 3 + 3 * z ^ 4 / 4)
      (fun z _ => by
        have h := ((((hasDerivAt_pow 2 z).const_mul 3).div_const 2).sub
          ((hasDerivAt_pow 3 z).const_mul 2)).add (((hasDerivAt_pow 4 z).const_mul 3).div_const 4)
        convert h using 1; push_cast; ring)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [loss]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun z : ℝ => z ^ 3 - 3 * z ^ 4 / 4)
      (fun z _ => by
        have h := (hasDerivAt_pow 3 z).sub (((hasDerivAt_pow 4 z).const_mul 3).div_const 4)
        convert h using 1; push_cast; ring)
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [loss]; ring

/-- **The price of requiring central bids and the isolated two-quote optimum.**
Let $0<r<1/2$ and $0<t<1$. Require at least fraction $t$ of a finite bid lottery
to lie in $[r,1-r]$. The worst of the two expected regrets is at least
$1/8+3tr²(1-r)²/4$. Spending exactly $t$ in the band, equally on its two ends, and
splitting the rest equally on zero and one attains this value. An optimum using
only two quotes exists exactly when $t(1+4D)=1$, where $D$ is high-class regret
minus low-class regret at $r$. For two quotes at the optimum, the band bid has
mass exactly $t$ and is paired with the opposite extreme. Thus one cannot generally
meet the sharp bound by randomizing between a moderate bid and an extreme bid.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.2.2 and Theorem 14.2.3,
p. 237, give the benchmark. The central quota and support restriction are analyzed here. -/
theorem quota (r t : ℝ) (width : r ∈ Set.Ioo 0 (1 / 2)) (fraction : t ∈ Set.Ioo 0 1) :
    let band := Set.Icc r (1 - r); let D := (loss r).2 - (loss r).1
    let V := 1 / 8 + 3 * t * r ^ 2 * (1 - r) ^ 2 / 4
    let mix := fun p x y : ℝ => max (p * (loss x).1 + (1 - p) * (loss y).1)
      (p * (loss x).2 + (1 - p) * (loss y).2)
    (∀ {I : Type} [Fintype I] (w x : I → ℝ), (∀ i, 0≤w i ∧ x i ∈ Set.Icc 0 1) →
      (∑ i, w i)=1 → t≤(∑ i, if x i ∈ band then w i else 0) →
      V≤max (∑ i, w i * (loss (x i)).1) (∑ i, w i * (loss (x i)).2)) ∧
      (∀ j : Bool, let read := fun x => if j then (loss x).1 else (loss x).2
        t / 2 * (read r + read (1 - r)) + (1 - t) / 2 * (read 0 + read 1)=V) ∧
      (∀ p x y, p ∈ Set.Ioo 0 1 → x ∈ band → y ∈ Set.Icc 0 1 → y ∉ band → t≤p →
        (mix p x y=V ↔ p=t ∧ t * (1 + 4 * D)=1 ∧ ((x=r ∧ y=1) ∨ (x=1 - r ∧ y=0)))) ∧
      (∀ p ∈ Set.Icc (0 : ℝ) 1,∀ x ∈ band,∀ y ∈ band, V<mix p x y) ∧
      0<D ∧ ((∃ p x y, p ∈ Set.Ioo 0 1 ∧ x ∈ band ∧ y ∈ Set.Icc 0 1 ∧ y ∉ band ∧
        t≤p ∧ mix p x y=V) ↔ t * (1 + 4 * D)=1) := by
  intro band D V mix; have rp := width.1; have rh := width.2; have tp := fraction.1
  let H := 3 / 2 * r ^ 2 * (1 - r) ^ 2
  have pos : 0<H := by dsimp [H]; positivity [show 0<1 - r by linarith]
  let S := fun x : ℝ => (loss x).1 + (loss x).2
  have total x : S x=1 / 4 + 3 / 2 * (x * (1 - x)) ^ 2 := by dsimp [S, loss]; ring
  have idV : 2 * V=1 / 4 + t * H := by dsimp [H, V]; ring
  have nonneg x : 1 / 4≤S x := by rw [total]; nlinarith only [sq_nonneg (x * (1 - x))]
  have ends x (h : S x=1 / 4) : x=0 ∨ x=1 := by
    rw [total] at h; have z : x * (1 - x)=0 := by nlinarith only [h, sq_nonneg (x * (1 - x))]
    rcases mul_eq_zero.mp z with a|b
    · exact Or.inl a
    · exact Or.inr (by linarith only [b])
  have mid x (hx : x ∈ band) : 1 / 4 + H≤S x ∧ (S x=1 / 4 + H → x=r ∨ x=1 - r) := by
    have h := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    have diff : r * (1 - r)≤x * (1 - x) := by nlinarith only [h]
    have a : 0<r * (1 - r) := mul_pos rp (by linarith)
    have sq := mul_self_le_mul_self a.le diff
    rw [total]; dsimp [H]; constructor
    · nlinarith only [sq]
    · intro e; have same : r * (1 - r)=x * (1 - x) := by
        by_contra ne; have lt := lt_of_le_of_ne diff ne
        nlinarith only [e, mul_pos (sub_pos.mpr lt) (show 0<x * (1 - x) + r * (1 - r) by linarith)]
      have zero : (x - r) * (1 - r - x)=0 := by nlinarith only [same]
      rcases mul_eq_zero.mp zero with l|u
      · exact Or.inl (sub_eq_zero.mp l)
      · exact Or.inr (by linarith only [u])
  have dp : 0<D := by
    have h := mul_pos (show 0<1 - 2 * r by linarith)
      (show 0<1 + 2 * r - 2 * r ^ 2 by nlinarith only [mul_pos rp (show 0<1 - r by linarith)])
    dsimp [D, loss]; nlinarith only [h]
  have classify p x y (pr : p ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ band) (tgt : t≤p) :
      mix p x y=V ↔ p=t ∧ t * (1 + 4 * D)=1 ∧ ((x=r ∧ y=1) ∨ (x=1 - r ∧ y=0)) := by
    let A := p * (loss x).1 + (1 - p) * (loss y).1; let B := p * (loss x).2 + (1 - p) * (loss y).2
    have sum : A + B=p * S x + (1 - p) * S y := by dsimp [A, B, S]; ring
    constructor
    · intro opt; have l : A≤V := opt ▸ le_max_left ..; have u : B≤V := opt ▸ le_max_right ..
      have lo := mul_le_mul_of_nonneg_left (mid x hx).1 pr.1.le
      have hi := mul_le_mul_of_nonneg_left (nonneg y) (sub_nonneg.mpr pr.2.le)
      have ex : p=t := by
        by_contra ne; nlinarith only [lo, hi, sum, l, u, idV, mul_pos (sub_pos.mpr
          (lt_of_le_of_ne tgt (Ne.symm ne))) pos]
      subst p; have equal : A=B := by nlinarith only [lo, hi, sum, l, u, idV]
      have mx : S x=1 / 4 + H := by
        by_contra ne; nlinarith only [hi, sum, l, u, idV, mul_lt_mul_of_pos_left
          (lt_of_le_of_ne (mid x hx).1 (Ne.symm ne)) tp]
      have my : S y=1 / 4 := by
        by_contra ne; nlinarith only [lo, sum, l, u, idV, mul_lt_mul_of_pos_left
          (lt_of_le_of_ne (nonneg y) (Ne.symm ne)) (sub_pos.mpr pr.2)]
      have swap : (loss (1 - r)).2 - (loss (1 - r)).1= -D := by dsimp [loss, D]; ring
      have piv : t * D = t * ((loss r).2 - (loss r).1) := rfl
      have opp := congrArg (t*·) swap
      rcases (mid x hx).2 mx with e|e <;> rcases ends y my with f|f <;>
        dsimp only [A, B] at equal <;> rw [e, f] at equal <;> norm_num [loss] at equal piv opp ⊢ <;>
        first | exact ⟨by nlinarith only [equal, piv, opp], Or.inl ⟨e, f⟩⟩
              | exact ⟨by nlinarith only [equal, piv, opp], Or.inr ⟨e, f⟩⟩
              | exfalso; nlinarith only [equal, piv, opp, mul_pos tp dp, pr.2]
    · rintro ⟨rfl, eq, choice⟩; rcases choice with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;>
        dsimp [mix, D, V, loss] at eq ⊢ <;> apply max_eq_iff.mpr <;> left <;>
        constructor <;> nlinarith only [eq]
  refine ⟨?_, ?_, fun p x y hp hx _ _ ht => classify p x y hp hx ht, ?_, dp, ?_⟩
  · intro I _ w x ok mass quota
    have each i : (if x i ∈ band then w i else 0) * H + w i / 4≤w i * S (x i) := by
      split_ifs with h
      · nlinarith only [mul_le_mul_of_nonneg_left (mid _ h).1 (ok i).1]
      · nlinarith only [mul_le_mul_of_nonneg_left (nonneg (x i)) (ok i).1]
    have lower := sum_le_sum (fun i (_ : i ∈ (univ : Finset I)) => each i)
    rw [sum_add_distrib,← sum_mul,← sum_div, mass] at lower
    dsimp only [S] at lower; simp_rw [mul_add] at lower; rw [sum_add_distrib] at lower
    have mh := mul_le_mul_of_nonneg_right quota pos.le
    rcases le_total (∑ i, w i * (loss (x i)).1) (∑ i, w i * (loss (x i)).2) with h | h
    · rw [max_eq_right h]; linarith only [lower, mh, h, idV]
    · rw [max_eq_left h]; linarith only [lower, mh, h, idV]
  · intro j; cases j <;> dsimp [loss, V] <;> ring
  · intro p hp x hx y hy; have a := mul_le_mul_of_nonneg_left (mid x hx).1 hp.1
    have b := mul_le_mul_of_nonneg_left (mid y hy).1 (sub_nonneg.mpr hp.2)
    dsimp only [S] at a b; apply lt_of_not_ge; intro no; change max _ _≤V at no
    obtain ⟨lo, hi⟩ := max_le_iff.mp no
    nlinarith only [a, b, lo, hi, idV, mul_pos (sub_pos.mpr fraction.2) pos]
  · constructor
    · rintro ⟨p, x, y, pp, hx, _, _, pt, eq⟩; exact ((classify _ _ _ pp hx pt).1 eq).2.1
    · intro eq
      refine ⟨t, r, 1, fraction,⟨le_rfl, by linarith⟩,⟨by norm_num, le_rfl⟩, ?_, le_rfl, ?_⟩
      · intro bad; have bound := bad.2; linarith
      · exact (classify t r 1 fraction ⟨le_rfl, by linarith⟩ le_rfl).2
          ⟨rfl, eq, Or.inl ⟨rfl, rfl⟩⟩

end MathlibExt.GameTheory.RandomizedCommonProxy
