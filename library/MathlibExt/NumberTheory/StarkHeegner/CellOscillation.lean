/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform oscillation of the inverse powers in one periodic cell

The reciprocal of a quadratic form varies by order $R^{-3}$ on a bounded cell at distance
$R$. Raising reciprocals in $[0,1]$ to any power between one and two costs at most a factor two.
-/

namespace MetaMathlibExt.StarkHeegner

private theorem inv_power_diff {A B t : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (ht : t ∈ Set.Icc 1 2) :
    |A ^ (-t) - B ^ (-t)| ≤ 2 * |A - B| / (A * B) := by
  have hAp : 0 < A := by linarith only [hA]
  have hBp : 0 < B := by linarith only [hB]
  have hder (x : ℝ) (hx : x ∈ Set.Icc 0 1) :=
    (Real.hasDerivAt_rpow_const (x := x) (Or.inr ht.1)).hasDerivWithinAt (s := Set.Icc 0 1)
  have hbnd (x : ℝ) (hx : x ∈ Set.Icc 0 1) : ‖t * x ^ (t - 1)‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith only [ht.1])
      (Real.rpow_nonneg hx.1 _))]
    exact (mul_le_of_le_one_right (by linarith only [ht.1]) (Real.rpow_le_one hx.1 hx.2
      (sub_nonneg.mpr ht.1))).trans ht.2
  have hm (x : ℝ) (hx : 1 ≤ x) : x⁻¹ ∈ Set.Icc 0 1 :=
    ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hx⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbnd
    (hm B hB) (hm A hA)
  simp only [Real.norm_eq_abs, Real.inv_rpow hAp.le, Real.inv_rpow hBp.le,
    ← Real.rpow_neg hAp.le, ← Real.rpow_neg hBp.le] at h
  have he : A⁻¹ - B⁻¹ = -(A - B) / (A * B) := by field_simp; ring
  simpa only [he, abs_div, abs_neg, abs_of_pos (mul_pos hAp hBp), mul_div_assoc] using h

private abbrev qform (c x y : ℝ) := x ^ 2 + x * y + c * y ^ 2

private theorem form_lower {c x y R : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ R)
    (h : R ≤ max |x| |y|) : R ^ 2 ≤ 2 * qform c x y := by
  rcases le_max_iff.mp h with hx | hy
  · have hs := pow_le_pow_left₀ hr hx 2
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (x + y), mul_nonneg (by linarith : 0 ≤ 2 * c - 1) (sq_nonneg y)]
  · have hs := pow_le_pow_left₀ hr hy 2
    rw [sq_abs] at hs
    nlinarith only [hs, sq_nonneg (x + y), sq_nonneg x,
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg y)]

private theorem form_oscillation {c k R x y X Y : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (hr : 0 ≤ R)
    (hx : |x| ≤ 2 * k * R) (hy : |y| ≤ 2 * k * R)
    (hX : |X| ≤ 2 * k * R) (hY : |Y| ≤ 2 * k * R)
    (hdx : |x - X| ≤ k) (hdy : |y - Y| ≤ k) :
    |qform c x y - qform c X Y| ≤ 4 * (c + 2) * k ^ 2 * R := by
  have hsq (a b : ℝ) (ha : |a| ≤ 2 * k * R) (hb : |b| ≤ 2 * k * R) (hd : |a - b| ≤ k) :
      |a ^ 2 - b ^ 2| ≤ 4 * k ^ 2 * R := by
    rw [sq_sub_sq, abs_mul]
    nlinarith only [mul_le_mul hd ((abs_add_le a b).trans (add_le_add ha hb))
      (abs_nonneg _) hk]
  have hprod : |x * y - X * Y| ≤ 4 * k ^ 2 * R := by
    rw [show x * y - X * Y = (x - X) * y + X * (y - Y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    nlinarith only [mul_le_mul hdx hy (abs_nonneg _) hk,
      mul_le_mul hX hdy (abs_nonneg _) (by positivity)]
  have hdiff : qform c x y - qform c X Y =
      (x ^ 2 - X ^ 2) + (x * y - X * Y) + c * (y ^ 2 - Y ^ 2) := by
    dsimp [qform]; ring
  rw [hdiff]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg hc]
  nlinarith only [abs_add_le (x ^ 2 - X ^ 2) (x * y - X * Y), hprod, hsq x X hx hX hdx,
    mul_le_mul_of_nonneg_left (hsq y Y hy hY hdy) hc]

/-- **Oscillation of the Epstein summand.** Let $k>0,c\ge1$ be integers. In the cell
$x=ki+a$, $y=kj+1+b$, where $i\in\mathbb Z,j\ge0$ and $0\le a,b<k$, set
$R=\max(|i|,j+1)$ and $Q(x,y)=x^2+xy+cy^2$. For every $1\le t\le2$, the difference between
$Q(x,y)^{-t}$ and its value at $(ki,kj+1)$ has magnitude at most $32(c+2)k^2/R^3$.

Source: [OpenMaths, *Class numbers I: products of L-functions and a limit formula*
(§§5–6, (17.19)–(17.29))][openmaths2026classnumbersi]. The cell estimate is derived here. -/
public theorem cell_oscillation {k c : ℕ} (hk : 0 < k) (hc : 0 < c) (i : ℤ) (j : ℕ)
    (a b : Fin k) {t : ℝ} (ht : t ∈ Set.Icc 1 2) :
    let Q := fun x y : ℤ ↦ ((x ^ 2 + x * y + c * y ^ 2 : ℤ) : ℝ) ^ (-t)
    let R := max |(i : ℝ)| (j + 1)
    |Q (i * k + a.val) (j * k + 1 + b.val) - Q (i * k) (j * k + 1)| ≤
      32 * (c + 2) * (k : ℝ) ^ 2 / R ^ 3 := by
  intro Q R
  have hR : 1 ≤ R := le_trans (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ j + 1)
    (le_max_right _ _)
  have hRp : 0 < R := by linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hrad (d : ℕ) (hd : d < k) : |(i : ℝ)| ≤ |((i * k + d : ℤ) : ℝ)| := by
    exact_mod_cast (show |i| ≤ |i * (k : ℤ) + d| from by
      rcases le_or_gt 0 i with hi | hi
      · rw [abs_of_nonneg hi]
        apply le_trans _ (le_abs_self _)
        nlinarith [mul_nonneg hi (by omega : 0 ≤ (k : ℤ) - 1)]
      · rw [abs_of_neg hi]
        apply le_trans _ (neg_le_abs _)
        nlinarith [mul_nonpos_of_nonpos_of_nonneg (by omega : i + 1 ≤ 0)
          (by omega : 0 ≤ (k : ℤ) - 1)])
  have hgeom (a b : ℕ) (ha : a < k) (hb : b < k) :
      let x := ((i * k + a : ℤ) : ℝ)
      let y := ((j * k + 1 + b : ℤ) : ℝ)
      1 ≤ qform c x y ∧ R ^ 2 ≤ 2 * qform c x y ∧
        |x| ≤ 2 * (k : ℝ) * R ∧ |y| ≤ 2 * (k : ℝ) * R := by
    intro x y
    have hyy : (j : ℝ) + 1 ≤ y := by
      dsimp [y]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg j) (sub_nonneg.mpr hkR)]
    have hypos : 0 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hmax : R ≤ max |x| |y| := max_le ((hrad a ha).trans (le_max_left _ _))
      (hyy.trans ((le_abs_self y).trans (le_max_right _ _)))
    have hlo := form_lower hcR hRp.le hmax
    have hone : (1 : ℝ) ≤ qform c x y := by
      have hpos : (0 : ℤ) < (i * k + a : ℤ) ^ 2 + (i * k + a) * (j * k + 1 + b) +
          c * (j * k + 1 + b : ℤ) ^ 2 := by
        have hqr : 0 < qform c x y := by nlinarith only [hlo, sq_pos_of_pos hRp]
        dsimp only [qform, x, y] at hqr
        exact_mod_cast hqr
      dsimp only [qform, x, y]
      exact_mod_cast (show (1 : ℤ) ≤ _ from hpos)
    have hxr : |(i : ℝ)| ≤ R := le_max_left _ _
    have hjr : (j : ℝ) + 1 ≤ R := le_max_right _ _
    have hax : |x| ≤ 2 * (k : ℝ) * R := by
      dsimp only [x]; push_cast
      apply (abs_add_le _ _).trans
      simp only [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)]
      nlinarith only [mul_le_mul_of_nonneg_right hxr (Nat.cast_nonneg k),
        (by exact_mod_cast ha : (a : ℝ) < k), mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg k)]
    have hay : |y| ≤ 2 * (k : ℝ) * R := by
      rw [abs_of_nonneg hypos]; dsimp only [y]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hjr (Nat.cast_nonneg k),
        (by exact_mod_cast hb : (b : ℝ) + 1 ≤ k), mul_nonneg (Nat.cast_nonneg k) hRp.le]
    exact ⟨hone, hlo, hax, hay⟩
  obtain ⟨hA, hAr, hx, hy⟩ := hgeom a b a.isLt b.isLt
  obtain ⟨hB, hBr, hX, hY⟩ := hgeom 0 0 hk hk
  simp only [Nat.cast_zero, add_zero] at hB hBr hX hY
  have hosc := form_oscillation (Nat.cast_nonneg c) (Nat.cast_nonneg k) hRp.le hx hy hX hY
    (by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a.val)]
        exact_mod_cast a.isLt.le)
    (by push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b.val)]
        exact_mod_cast b.isLt.le)
  have hprod := mul_le_mul hAr hBr (sq_nonneg _) (by linarith only [hA])
  have h := inv_power_diff hA hB ht
  dsimp only [Q]; push_cast
  push_cast at hA hB hAr hBr hosc hprod h
  apply h.trans
  rw [div_le_div_iff₀ (by positivity) (pow_pos hRp 3)]
  nlinarith only [mul_le_mul_of_nonneg_right hosc (pow_nonneg hRp.le 3),
    mul_le_mul_of_nonneg_left hprod (show 0 ≤ (8 * (c + 2) * (k : ℝ) ^ 2) by positivity)]

end MetaMathlibExt.StarkHeegner
