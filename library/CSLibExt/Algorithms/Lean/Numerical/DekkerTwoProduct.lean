/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.VeltkampSplit

/-!
# Dekker's error-free product without a fused multiply-add

TWO-PRODUCT rounds the product of two binary floating-point numbers `a` and `b` to `x` and splits
each factor into two parts with shorter significands (`veltkampSplit`). It subtracts three of the
four products of these parts from `x`, one at a time; its second result `y` is the fourth product
minus what is left. It uses rounded multiplications, additions and subtractions alone. For
precision `p ≥ 6` and splitting point `⌈p / 2⌉`, `dekkerTwoProduct_spec` proves that these products
and subtractions are exact, that `a * b = x + y`, and that `x` and `y` are nonoverlapping and
nonadjacent.

The model is that of `CSLibExt.Algorithms.Lean.Numerical.FloatingPoint`: exponents are unbounded,
so neither overflow nor underflow occurs. The algorithm is parametrized by the rounding operation.
Nonadjacency is proved for rounding to nearest with ties to even; the identity and nonoverlap hold
for every rounding to nearest, whatever its rule for ties (`IsNearestRounding`).

## References

* J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
  Predicates*, Discrete & Computational Geometry 18(3), 305–363 (1997); report CMU-CS-96-140R,
  §2.5, Theorem 18 and Figure 12 (TWO-PRODUCT), which credits the method to Veltkamp through Dekker
  (not read; unverified).
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

variable {K : Type*} [Field K] [LinearOrder K]

@[expose] public section

/-- **Rounding to nearest with an arbitrary rule for ties.** The operation `r` rounds to nearest
at precision `p` if, for every `x` in the field, the value `r x` is a binary floating-point number
with a `p`-bit significand and unbounded exponent, and no such number is closer to `x`. When two
such numbers are equally close to `x`, `r x` may be either one. -/
def IsNearestRounding (p : ℕ) (r : K → K) : Prop :=
  ∀ x, IsFloat p (r x) ∧ ∀ f, IsFloat p f → |r x - x| ≤ |f - x|

/-- **Veltkamp splitting with a given rounding operation.** For any function `r`, meant as a
rounding operation, the four steps of `veltkampSplit` with `r` in place of `fl p`: round
`(2 ^ s + 1) * a` to `c`, round `c - a` to `big`, and return the rounded values of `c - big` (the
high part) and of `a` minus the high part (the low part). With `r = fl p` this is
`veltkampSplit p s`. -/
def veltkampSplitWith (r : K → K) (s : ℕ) (a : K) : K × K :=
  let c := r ((2 ^ s + 1) * a)
  let big := r (c - a)
  let hi := r (c - big)
  (hi, r (a - hi))

/-- **Dekker's TWO-PRODUCT algorithm.** The parameters are any function `r`, meant as a rounding
operation, and any function `split`, meant to return a high and a low part of its argument. Round
`a * b` to `x`. Then subtract from `x`, in turn, the rounded products high by high, low by high and
high by low of the parts of `a` and `b`, rounding each difference. The result is `x` together with
the rounded difference between the rounded product low by low and the last of these values. -/
def dekkerTwoProduct (r : K → K) (split : K → K × K) (a b : K) : K × K :=
  let x := r (a * b)
  let e₁ := r (x - r ((split a).1 * (split b).1))
  let e₂ := r (e₁ - r ((split a).2 * (split b).1))
  let e₃ := r (e₂ - r ((split a).1 * (split b).2))
  (x, r (r ((split a).2 * (split b).2) - e₃))

end

variable [IsStrictOrderedRing K]

/-!
### Multiples of a power of two

`VeltkampSplit` and `FusedProductResidual` have private lemmas like these for the values they need.
-/

/-- `x` is an integer multiple of `2 ^ e`. -/
private def OnGrid (e : ℤ) (x : K) : Prop := ∃ m : ℤ, x = (m : K) * 2 ^ e

private theorem OnGrid.mono {e f : ℤ} {x : K} (h : OnGrid f x) (hef : e ≤ f) : OnGrid e x := by
  obtain ⟨m, rfl⟩ := h
  refine ⟨m * 2 ^ (f - e).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hef),
    ← zpow_add₀ two_ne_zero, sub_add_cancel]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem OnGrid.sub {e : ℤ} {x y : K} (hx : OnGrid e x) (hy : OnGrid e y) :
    OnGrid e (x - y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m - n, by push_cast; ring⟩

private theorem OnGrid.mul {e f : ℤ} {x y : K} (hx : OnGrid e x) (hy : OnGrid f y) :
    OnGrid (e + f) (x * y) := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  exact ⟨m * n, by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

/-- For `p ≥ 1`, a multiple of `2 ^ e` of magnitude at most `2 ^ (e + p)` is a `p`-bit float. -/
private theorem OnGrid.isFloat {p : ℕ} (hp : 1 ≤ p) {e : ℤ} {x : K} (h : OnGrid e x)
    (hx : |x| ≤ 2 ^ (e + p)) : IsFloat p x := by
  obtain ⟨m, rfl⟩ := h
  have he : (0 : K) < 2 ^ e := zpow_pos two_pos e
  rw [abs_mul, abs_of_pos he, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm ((2 : K) ^ e),
    mul_le_mul_iff_left₀ he] at hx
  have hm : |m| ≤ 2 ^ p := by exact_mod_cast hx
  rcases hm.lt_or_eq with hm | hm
  · exact ⟨m, e, hm, rfl⟩
  -- The endpoints `±2 ^ p` have one-bit significands.
  have h1 : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by decide) (by omega)
  rcases (abs_eq (by positivity)).mp hm with rfl | rfl
  · exact ⟨1, p + e, by simpa, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩
  · exact ⟨-1, p + e, by simpa, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

/-! ### Rounding to nearest with an arbitrary rule for ties -/

namespace IsNearestRounding

variable {p : ℕ} {r : K → K}

/-- A rounding to nearest at precision `p` fixes every `p`-bit float. -/
private theorem eq_self (hr : IsNearestRounding p r) {x : K} (hx : IsFloat p x) : r x = x := by
  have h := (hr x).2 x hx
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.1 (abs_nonpos_iff.1 h)

private theorem apply_zero (hr : IsNearestRounding p r) : r 0 = 0 :=
  hr.eq_self ⟨0, 0, by simp, by simp⟩

/-- For `p ≥ 1`, rounding `x` with `|x| ≥ 2 ^ (e + p - 1)` to nearest at precision `p` gives a
multiple of `2 ^ e`. -/
private theorem onGrid (hr : IsNearestRounding p r) (hp : 1 ≤ p) {e : ℤ} {x : K}
    (hx : 2 ^ (e + p - 1) ≤ |x|) : OnGrid e (r x) := by
  have hF : (0 : K) < 2 ^ (e + p - 1) := zpow_pos two_pos _
  have h1 : (1 : ℤ) < 2 ^ p := one_lt_pow₀ (by decide) (by omega)
  have hle : (2 : K) ^ (e + p - 1) ≤ |r x| := by
    by_contra! hlt
    obtain ⟨hl, hu⟩ := abs_lt.mp hlt
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at hx
      have h := (hr x).2 (2 ^ (e + p - 1)) ⟨1, e + p - 1, by simpa, by simp⟩
      rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at h
      linarith
    · rw [abs_of_nonpos h0] at hx
      have h := (hr x).2 (-2 ^ (e + p - 1)) ⟨-1, e + p - 1, by simpa, by simp⟩
      rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at h
      linarith
  obtain ⟨m, d, hm, hrx⟩ := (hr x).1
  have hlt : (2 : K) ^ (e + p - 1) < 2 ^ (d + p) := by
    refine hle.trans_lt ?_
    have hd : (0 : K) < 2 ^ d := zpow_pos two_pos d
    rw [hrx, abs_mul, abs_of_pos hd, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm ((2 : K) ^ d)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hm) hd
  have hde := (zpow_lt_zpow_iff_right₀ (one_lt_two (α := K))).mp hlt
  exact OnGrid.mono ⟨m, hrx⟩ (by omega)

/-- For `p ≥ 1`, rounding `x` with `|x| ≤ 2 ^ (e + p)` to nearest at precision `p` has an error of
at most half of `2 ^ e`. -/
private theorem two_mul_abs_sub_le [FloorRing K] (hr : IsNearestRounding p r) (hp : 1 ≤ p)
    {e : ℤ} {x : K} (hx : |x| ≤ 2 ^ (e + p)) : 2 * |r x - x| ≤ 2 ^ e := by
  have he : (0 : K) < 2 ^ e := zpow_pos two_pos e
  rw [zpow_add₀ two_ne_zero, zpow_natCast] at hx
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  -- Compare with the multiple of `2 ^ e` nearest to `x`.
  have hf : IsFloat p ((rne (x / 2 ^ e) : K) * 2 ^ e) := by
    refine OnGrid.isFloat hp ⟨_, rfl⟩ ?_
    have hN : |rne (x / 2 ^ e)| ≤ 2 ^ p := by
      refine abs_le.mpr ⟨le_rne_of_le ?_, rne_le_of_le ?_⟩
      · rw [le_div_iff₀ he]
        push_cast
        linarith
      · rw [div_le_iff₀ he]
        push_cast
        linarith
    rw [abs_mul, abs_of_pos he, zpow_add₀ two_ne_zero, zpow_natCast, mul_comm ((2 : K) ^ e)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) he.le
  have h := (hr x).2 _ hf
  have hrw : (rne (x / 2 ^ e) : K) * 2 ^ e - x = ((rne (x / 2 ^ e) : K) - x / 2 ^ e) * 2 ^ e := by
    rw [sub_mul, div_mul_cancel₀ _ he.ne']
  rw [hrw, abs_mul, abs_of_pos he] at h
  linarith [mul_le_mul_of_nonneg_right (abs_rne_sub_le_half (x / 2 ^ e)) he.le]

end IsNearestRounding

variable [FloorRing K]

/-- **Ties to even is one rule for rounding to nearest.** In a linearly ordered field with a floor
function and for `p ≥ 1`, the operation `fl p` rounds to nearest at precision `p`: `fl p x` is a
binary floating-point number with a `p`-bit significand, and no such number is closer to `x`. -/
public theorem isNearestRounding_fl {p : ℕ} (hp : 1 ≤ p) :
    IsNearestRounding p (fl p : K → K) :=
  fun x => ⟨isFloat_fl hp x, fun _ hf => abs_fl_sub_le_of_isFloat hp x hf⟩

/-!
### Splitting

The argument for `split_grid` is that of `veltkampSplit_spec`, made independent of the rule for
ties.
-/

/-- For `p ≥ 1`, a nonzero `p`-bit float is `m * 2 ^ e` for some integers `m` and `e` with
`2 ^ (p - 1) ≤ |m| < 2 ^ p`. -/
private theorem exists_normalized {p : ℕ} (hp : 1 ≤ p) {a : K} (ha0 : a ≠ 0) (ha : IsFloat p a) :
    ∃ m e : ℤ, a = (m : K) * 2 ^ e ∧ 2 ^ (p - 1) ≤ |m| ∧ |m| < 2 ^ p := by
  have hrepr : a = (rne (a / 2 ^ ulpExp p a) : K) * 2 ^ ulpExp p a := (fl_eq_self hp ha).symm
  have hb := scaled_bounds hp ha0
  rw [(div_eq_iff (two_zpow_pos (K := K) _).ne').2 hrepr] at hb
  exact ⟨_, _, hrepr, by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩

/-- Let `r` round to nearest at precision `p`, let `1 ≤ s < p` and let `a` be a `p`-bit float.
For some exponent `e`, splitting `a` at `s` with rounding by `r` gives a high part that is a
multiple of `2 ^ (e + s)` of magnitude at most `2 ^ (e + p)` and a low part that is a multiple of
`2 ^ e` of magnitude at most half of `2 ^ (e + s)`. They sum to `a`, whose magnitude is at most
`2 ^ (e + p)` and, unless `a = 0`, at least `2 ^ (e + p - 1)`. -/
private theorem split_grid {p s : ℕ} (hs : 1 ≤ s) (hsp : s < p) {r : K → K}
    (hr : IsNearestRounding p r) {a : K} (ha : IsFloat p a) :
    ∃ e : ℤ, OnGrid (e + s) (veltkampSplitWith r s a).1 ∧
      |(veltkampSplitWith r s a).1| ≤ 2 ^ (e + p) ∧
      OnGrid e (veltkampSplitWith r s a).2 ∧ 2 * |(veltkampSplitWith r s a).2| ≤ 2 ^ (e + s) ∧
      a = (veltkampSplitWith r s a).1 + (veltkampSplitWith r s a).2 ∧
      |a| ≤ 2 ^ (e + p) ∧ (a = 0 ∨ 2 ^ (e + p - 1) ≤ |a|) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · have hsplit : veltkampSplitWith r s (0 : K) = (0, 0) := by
      simp [veltkampSplitWith, hr.apply_zero]
    rw [hsplit]
    refine ⟨0, ⟨0, by simp⟩, ?_, ⟨0, by simp⟩, ?_, by simp, ?_, Or.inl rfl⟩ <;>
      simp only [abs_zero, mul_zero] <;> positivity
  obtain ⟨m, e, hm, hm₁, hm₂⟩ := exists_normalized (by omega) ha0 ha
  have hE : (0 : K) < 2 ^ e := zpow_pos two_pos e
  have hS : (2 : K) ≤ 2 ^ s := by
    simpa using pow_le_pow_right₀ (one_le_two (α := K)) hs
  have hES : (0 : K) < 2 ^ e * 2 ^ s := mul_pos hE (two_pos.trans_le hS)
  have hP : (2 : K) ^ p = 2 * 2 ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  -- Express every power of two through `2 ^ e`, `2 ^ s` and `2 ^ (p - 1)`.
  have hes : (2 : K) ^ (e + s) = 2 ^ e * 2 ^ s := by rw [zpow_add₀ two_ne_zero, zpow_natCast]
  have hep : (2 : K) ^ (e + p) = 2 ^ e * (2 * 2 ^ (p - 1)) := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast, hP]
  have hep' : (2 : K) ^ (e + p - 1) = 2 ^ e * 2 ^ (p - 1) := by
    rw [zpow_sub_one₀ two_ne_zero, hep]
    ring
  have habs : |a| = |(m : K)| * 2 ^ e := by rw [hm, abs_mul, abs_of_pos hE]
  have hlo : (2 : K) ^ (p - 1) ≤ |(m : K)| := by exact_mod_cast hm₁
  have hhi : |(m : K)| ≤ 2 * 2 ^ (p - 1) - 1 := by
    rw [← hP]
    exact_mod_cast (show |m| ≤ 2 ^ p - 1 by omega)
  have halo : 2 ^ e * 2 ^ (p - 1) ≤ |a| := by
    rw [habs, mul_comm]
    exact mul_le_mul_of_nonneg_right hlo hE.le
  have hahi : |a| ≤ 2 ^ e * (2 * 2 ^ (p - 1) - 1) := by
    rw [habs, mul_comm]
    exact mul_le_mul_of_nonneg_left hhi hE.le
  -- The rounded value of `(2 ^ s + 1) * a`, on the grid `2 ^ (e + s)` with error at most one step.
  set c := r ((2 ^ s + 1) * a) with hc
  have hCabs : |(2 ^ s + 1) * a| = (2 ^ s + 1) * |a| := by rw [abs_mul, abs_of_pos (by positivity)]
  have hcg : OnGrid (e + s) c := by
    refine hr.onGrid (by omega) ?_
    rw [show e + s + p - 1 = (e + p - 1) + s by ring, zpow_add₀ two_ne_zero, zpow_natCast, hep',
      hCabs]
    nlinarith [mul_le_mul_of_nonneg_left halo (zero_le_two.trans hS), abs_nonneg a]
  have hce : |c - (2 ^ s + 1) * a| ≤ 2 ^ e * 2 ^ s := by
    have h : 2 * |c - (2 ^ s + 1) * a| ≤ 2 ^ (e + s + 1) := by
      refine hr.two_mul_abs_sub_le (by omega) ?_
      rw [show e + s + 1 + p = (e + p) + s + 1 by ring, zpow_add_one₀ two_ne_zero,
        zpow_add₀ two_ne_zero, zpow_natCast, hep, hCabs]
      nlinarith [mul_le_mul_of_nonneg_left hahi (zero_le_two.trans hS), abs_nonneg a]
    rw [zpow_add_one₀ two_ne_zero, hes] at h
    linarith
  -- The difference `c - a` is still in the binade of `2 ^ s * a`, or at its upper end.
  have hd : c - a = 2 ^ s * a + (c - (2 ^ s + 1) * a) := by ring
  have hSa : |2 ^ s * a| = 2 ^ s * |a| := by rw [abs_mul, abs_of_pos (by positivity)]
  have hdhi : |c - a| ≤ 2 ^ (e + s + p) := by
    rw [show e + s + p = (e + p) + s by ring, zpow_add₀ two_ne_zero, zpow_natCast, hep, hd]
    refine (abs_add_le _ _).trans ?_
    rw [hSa]
    nlinarith [mul_le_mul_of_nonneg_left hahi (zero_le_two.trans hS)]
  have hdlo : 2 ^ (e + s + p - 1) ≤ |c - a| := by
    rw [show e + s + p - 1 = (e + p - 1) + s by ring, zpow_add₀ two_ne_zero, zpow_natCast, hep']
    rcases hm₁.eq_or_lt with heq | hlt
    · -- At the lower end of the binade the first operation is exact.
      have hexact : c = (2 ^ s + 1) * a := by
        refine hr.eq_self ?_
        have hsp' : (2 : ℤ) ^ s ≤ 2 ^ (p - 1) := pow_le_pow_right₀ (by decide) (by omega)
        have hP' : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hone : (1 : ℤ) < 2 ^ (p - 1) := one_lt_pow₀ (by decide) (by omega)
        have hpos : (0 : ℤ) < 2 ^ s := by positivity
        have hfit : |(2 : ℤ) ^ s + 1| < 2 ^ p := by
          rw [abs_of_pos (by omega)]
          omega
        rcases (abs_eq (by positivity)).mp heq.symm with h | h
        · refine ⟨2 ^ s + 1, e + p - 1, hfit, ?_⟩
          rw [hep', hm, h]
          push_cast
          ring
        · refine ⟨-(2 ^ s + 1), e + p - 1, by rwa [abs_neg], ?_⟩
          rw [hep', hm, h]
          push_cast
          ring
      rw [hd, hexact, sub_self, add_zero, hSa]
      nlinarith [mul_le_mul_of_nonneg_left halo (zero_le_two.trans hS)]
    · have hlt' : (2 : K) ^ (p - 1) + 1 ≤ |(m : K)| := by exact_mod_cast hlt
      have h : 2 ^ e * (2 ^ (p - 1) + 1) ≤ |a| := by
        rw [habs, mul_comm]
        exact mul_le_mul_of_nonneg_right hlt' hE.le
      have htri := abs_sub_abs_le_abs_add (2 ^ s * a) (c - (2 ^ s + 1) * a)
      rw [← hd, hSa] at htri
      nlinarith [mul_le_mul_of_nonneg_left h (zero_le_two.trans hS)]
  set big := r (c - a) with hbig
  have hbg : OnGrid (e + s) big := hr.onGrid (by omega) hdlo
  have hbe : 2 * |big - (c - a)| ≤ 2 ^ (e + s) := hr.two_mul_abs_sub_le (by omega) hdhi
  -- The exact high part `c - big` lies on the grid `2 ^ (e + s)`, at most half a step from `a`.
  have hlow : 2 * |a - (c - big)| ≤ 2 ^ (e + s) := by
    rwa [show a - (c - big) = big - (c - a) by ring]
  have hhg : OnGrid (e + s) (c - big) := hcg.sub hbg
  have hhb : |c - big| ≤ 2 ^ (e + p) := by
    obtain ⟨h, hh⟩ := hhg
    have hstep : (2 : K) ^ (e + p) = 2 ^ (p - s) * 2 ^ (e + s) := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 1
      omega
    have hhabs : |c - big| = |(h : K)| * 2 ^ (e + s) := by
      rw [hh, abs_mul, abs_of_pos (two_zpow_pos (K := K) (e + s))]
    have hlt : |(h : K)| * 2 ^ (e + s) < (2 ^ (p - s) + 1) * 2 ^ (e + s) := by
      have htri := abs_sub_abs_le_abs_sub (c - big) a
      rw [abs_sub_comm (c - big) a] at htri
      rw [← hhabs, add_mul, ← hstep, hep]
      rw [hes] at hlow ⊢
      linarith [hES]
    have hh' : |h| < 2 ^ (p - s) + 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hlt (zpow_pos two_pos _).le
    rw [hhabs, hstep]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Int.lt_add_one_iff.mp hh')
      (zpow_pos two_pos _).le
  have hhi_eq : r (c - big) = c - big :=
    hr.eq_self (hhg.isFloat (by omega) (hhb.trans (zpow_le_zpow_right₀ one_le_two (by omega))))
  have hlg : OnGrid e (a - (c - big)) := OnGrid.sub ⟨m, hm⟩ (hhg.mono (by omega))
  have hlo_eq : r (a - (c - big)) = a - (c - big) := by
    refine hr.eq_self (hlg.isFloat (by omega) ?_)
    have h : (2 : K) ^ (e + s) ≤ 2 ^ (e + p) := zpow_le_zpow_right₀ one_le_two (by omega)
    linarith [abs_nonneg (a - (c - big))]
  have hsplit : veltkampSplitWith r s a = (c - big, a - (c - big)) := by
    simp only [veltkampSplitWith, ← hc, ← hbig, hhi_eq, hlo_eq]
  rw [hsplit]
  refine ⟨e, hhg, hhb, hlg, hlow, by ring, ?_, Or.inr ?_⟩
  · rw [hep]
    linarith
  · rwa [hep']

/-! ### The product -/

/-- Let `p ≥ 4`, let `p ≤ 2 * s ≤ p + 1`, let `r` round to nearest at precision `p`, and let `a`
and `b` be `p`-bit floats, both split at `s` with rounding by `r`. Then `a * b` is the sum of the
four partial products, rounding by `r` changes none of the partial products and differences of
TWO-PRODUCT, and the error `a * b - r (a * b)` is a `p`-bit float. -/
private theorem twoProduct_steps {p s : ℕ} (hp : 4 ≤ p) (hs₁ : p ≤ 2 * s) (hs₂ : 2 * s ≤ p + 1)
    {r : K → K} (hr : IsNearestRounding p r) {a b : K} (ha : IsFloat p a) (hb : IsFloat p b) :
    let A := veltkampSplitWith r s a
    let B := veltkampSplitWith r s b
    let x := r (a * b)
    a * b = A.1 * B.1 + A.2 * B.1 + A.1 * B.2 + A.2 * B.2 ∧
      r (A.1 * B.1) = A.1 * B.1 ∧ r (x - A.1 * B.1) = x - A.1 * B.1 ∧
      r (A.2 * B.1) = A.2 * B.1 ∧
      r (x - A.1 * B.1 - A.2 * B.1) = x - A.1 * B.1 - A.2 * B.1 ∧
      r (A.1 * B.2) = A.1 * B.2 ∧
      r (x - A.1 * B.1 - A.2 * B.1 - A.1 * B.2) = x - A.1 * B.1 - A.2 * B.1 - A.1 * B.2 ∧
      r (A.2 * B.2) = A.2 * B.2 ∧ IsFloat p (a * b - x) := by
  intro A B x
  obtain ⟨i, hA₁, hA₁', hA₂, hA₂', ha', haU, haL⟩ :=
    split_grid (s := s) (by omega) (by omega) hr ha
  obtain ⟨j, hB₁, hB₁', hB₂, hB₂', hb', hbU, hbL⟩ :=
    split_grid (s := s) (by omega) (by omega) hr hb
  change OnGrid (i + s) A.1 at hA₁
  change |A.1| ≤ _ at hA₁'
  change OnGrid i A.2 at hA₂
  change 2 * |A.2| ≤ _ at hA₂'
  change a = A.1 + A.2 at ha'
  change OnGrid (j + s) B.1 at hB₁
  change |B.1| ≤ _ at hB₁'
  change OnGrid j B.2 at hB₂
  change 2 * |B.2| ≤ _ at hB₂'
  change b = B.1 + B.2 at hb'
  -- Measure magnitudes in units of `T`, half the largest possible last place of `a * b`.
  set T : K := 2 ^ (i + j + p - 1) with hT
  have hT0 : 0 < T := zpow_pos two_pos _
  have hS : (2 : K) ≤ 2 ^ s := by
    simpa using pow_le_pow_right₀ (one_le_two (α := K)) (show 1 ≤ s by omega)
  have hTp : (2 : K) ^ (i + j + p) = 2 * T := by
    rw [hT, mul_comm, ← zpow_add_one₀ two_ne_zero]
    congr 1
    ring
  have hTs : (2 : K) ^ (i + j + s + p) = 2 * (2 ^ s * T) := by
    rw [show i + j + s + p = (i + j + p) + s by ring, zpow_add₀ two_ne_zero, zpow_natCast, hTp]
    ring
  have hprod (u v : K) (f g : ℤ) (hu : |u| ≤ 2 ^ f) (hv : |v| ≤ 2 ^ g) :
      |u * v| ≤ 2 ^ (f + g) := by
    rw [abs_mul, zpow_add₀ two_ne_zero]
    exact mul_le_mul hu hv (abs_nonneg _) (zpow_pos two_pos _).le
  have hdouble (u : K) : |2 * u| = 2 * |u| := by rw [abs_mul, abs_two]
  have h₁₁ : |A.1 * B.1| ≤ 2 ^ (i + j + 2 * p) := by
    convert hprod _ _ _ _ hA₁' hB₁' using 2
    ring
  have h₂₁ : |A.2 * B.1| ≤ 2 ^ s * T := by
    have h := hprod (2 * A.2) B.1 _ _ (by rwa [hdouble]) hB₁'
    rw [mul_assoc, hdouble, show i + s + (j + p) = i + j + s + p by ring, hTs] at h
    linarith
  have h₁₂ : |A.1 * B.2| ≤ 2 ^ s * T := by
    have h := hprod A.1 (2 * B.2) _ _ hA₁' (by rwa [hdouble])
    rw [mul_left_comm, hdouble, show i + p + (j + s) = i + j + s + p by ring, hTs] at h
    linarith
  have h₂₂ : |A.2 * B.2| ≤ T := by
    have h := hprod (2 * A.2) (2 * B.2) _ _ (by rwa [hdouble]) (by rwa [hdouble])
    have h' : (2 : K) ^ (i + s + (j + s)) ≤ 2 ^ (i + j + p + 1) :=
      zpow_le_zpow_right₀ one_le_two (by omega)
    rw [zpow_add_one₀ two_ne_zero, hTp] at h'
    rw [show 2 * A.2 * (2 * B.2) = 2 * (2 * (A.2 * B.2)) by ring, hdouble, hdouble] at h
    linarith
  -- The rounded product and its error.
  have herr : |x - a * b| ≤ T := by
    have h : 2 * |x - a * b| ≤ 2 ^ (i + j + p) := by
      refine hr.two_mul_abs_sub_le (by omega) ?_
      convert hprod _ _ _ _ haU hbU using 2
      ring
    linarith
  have hxg : OnGrid (i + j + p - 1) x := by
    by_cases hab : a * b = 0
    · have h0 : x = 0 := by
        change r (a * b) = 0
        rw [hab, hr.apply_zero]
      exact ⟨0, by simpa using h0⟩
    · obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hab
      refine hr.onGrid (by omega) ?_
      rw [show i + j + p - 1 + p - 1 = (i + p - 1) + (j + p - 1) by ring, zpow_add₀ two_ne_zero,
        abs_mul]
      exact mul_le_mul (haL.resolve_left ha0) (hbL.resolve_left hb0) (zpow_pos two_pos _).le
        (abs_nonneg _)
  -- Grids of the partial products.
  have g₁₁ : OnGrid (i + j + 2 * s) (A.1 * B.1) := by
    convert hA₁.mul hB₁ using 1
    ring
  have g₂₁ : OnGrid (i + j + s) (A.2 * B.1) := by
    convert hA₂.mul hB₁ using 1
    ring
  have g₁₂ : OnGrid (i + j + s) (A.1 * B.2) := by
    convert hA₁.mul hB₂ using 1
    ring
  have g₂₂ : OnGrid (i + j) (A.2 * B.2) := hA₂.mul hB₂
  have hxab : a * b = A.1 * B.1 + A.2 * B.1 + A.1 * B.2 + A.2 * B.2 := by
    rw [ha', hb']
    ring
  have hfirst := OnGrid.sub hxg (g₁₁.mono (by omega))
  have hsecond := OnGrid.sub (hfirst.mono (show i + j + s ≤ _ by omega)) g₂₁
  have hthird := (hsecond.sub g₁₂).mono (show i + j ≤ _ by omega)
  have hlast : OnGrid (i + j) (a * b - x) := by
    convert g₂₂.sub hthird using 1
    rw [hxab]
    ring
  have hp1 : 1 ≤ p := by omega
  refine ⟨hxab, hr.eq_self (g₁₁.isFloat hp1 ?_), hr.eq_self (hfirst.isFloat hp1 ?_),
    hr.eq_self (g₂₁.isFloat hp1 ?_), hr.eq_self (hsecond.isFloat hp1 ?_),
    hr.eq_self (g₁₂.isFloat hp1 ?_), hr.eq_self (hthird.isFloat hp1 ?_),
    hr.eq_self (g₂₂.isFloat hp1 ?_), hlast.isFloat hp1 ?_⟩
  · exact h₁₁.trans (zpow_le_zpow_right₀ one_le_two (by omega))
  · have hbound : (2 : K) ^ (i + j + p - 1 + p) = 2 ^ p * T := by
      rw [zpow_add₀ two_ne_zero, zpow_natCast, mul_comm]
    have hpow : 2 * (2 : K) ^ s + 2 ≤ 2 ^ p := by
      have h₁ : (2 : K) ^ s ≤ 2 ^ (p - 2) := pow_le_pow_right₀ one_le_two (by omega)
      have h₂ : (2 : K) ^ p = 4 * 2 ^ (p - 2) := by
        rw [show (4 : K) = 2 ^ 2 by norm_num, ← pow_add]
        congr 1
        omega
      linarith
    have hrw : x - A.1 * B.1 = (x - a * b) + A.2 * B.1 + A.1 * B.2 + A.2 * B.2 := by
      rw [hxab]
      ring
    rw [hbound, hrw]
    have h₁ := abs_add_le (x - a * b + A.2 * B.1 + A.1 * B.2) (A.2 * B.2)
    have h₂ := abs_add_three (x - a * b) (A.2 * B.1) (A.1 * B.2)
    linarith [mul_le_mul_of_nonneg_right hpow hT0.le]
  · rw [hTs]
    linarith [abs_nonneg (A.2 * B.1)]
  · have hrw : x - A.1 * B.1 - A.2 * B.1 = (x - a * b) + A.1 * B.2 + A.2 * B.2 := by
      rw [hxab]
      ring
    rw [hTs, hrw]
    linarith [abs_add_three (x - a * b) (A.1 * B.2) (A.2 * B.2),
      mul_le_mul_of_nonneg_right hS hT0.le]
  · rw [hTs]
    linarith [abs_nonneg (A.1 * B.2)]
  · have hrw : x - A.1 * B.1 - A.2 * B.1 - A.1 * B.2 = (x - a * b) + A.2 * B.2 := by
      rw [hxab]
      ring
    rw [hTp, hrw]
    linarith [abs_add_le (x - a * b) (A.2 * B.2)]
  · rw [hTp]
    linarith
  · rw [hTp, abs_sub_comm]
    linarith

/-- If `r` rounds to nearest at precision `p ≥ 1`, then `r z` and the error `z - r z` are
nonoverlapping: `r z` is a multiple of the last place of `z`, and the error is at most half of
it. -/
private theorem nonoverlapping_error {p : ℕ} (hp : 1 ≤ p) {r : K → K}
    (hr : IsNearestRounding p r) (z : K) : Nonoverlapping (r z) (z - r z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact Or.inl ⟨0, 0, by simp [hr.apply_zero], by simp [hr.apply_zero]⟩
  have hU := two_zpow_pos (K := K) (ulpExp p z)
  obtain ⟨hlo, hhi⟩ := scaled_bounds hp hz
  rw [abs_div, abs_of_pos hU] at hlo hhi
  rw [le_div_iff₀ hU] at hlo
  rw [div_lt_iff₀ hU] at hhi
  obtain ⟨n, hn⟩ : OnGrid (ulpExp p z) (r z) := by
    refine hr.onGrid hp (le_of_eq_of_le ?_ hlo)
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
    congr 1
    omega
  have herr : 2 * |r z - z| ≤ 2 ^ ulpExp p z := by
    refine hr.two_mul_abs_sub_le hp (hhi.le.trans_eq ?_)
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero, add_comm]
  refine Or.inl ⟨n, _, hn, ?_⟩
  rw [abs_sub_comm]
  linarith

/-- The rounded value `fl p z` and its error `z - fl p z` are nonadjacent: they stay
nonoverlapping when either one is doubled. In a tie `fl p z` is an even multiple of the last place
of `z`, because `fl` rounds ties to even. -/
private theorem nonadjacent_error (p : ℕ) (z : K) :
    Nonoverlapping (2 * fl p z) (z - fl p z) ∧ Nonoverlapping (fl p z) (2 * (z - fl p z)) := by
  have hU := two_zpow_pos (K := K) (ulpExp p z)
  have herr : 2 * |z - fl p z| ≤ 2 ^ ulpExp p z := by
    rw [abs_sub_comm, abs_fl_sub_eq]
    linarith [mul_le_mul_of_nonneg_right (abs_rne_sub_le_half (z / 2 ^ ulpExp p z)) hU.le]
  have hfl : fl p z = (rne (z / 2 ^ ulpExp p z) : K) * 2 ^ ulpExp p z := rfl
  constructor
  · refine Or.inl ⟨2 * rne (z / 2 ^ ulpExp p z), ulpExp p z, ?_, by linarith⟩
    rw [hfl]
    push_cast
    ring
  have hdouble : |2 * (z - fl p z)| = 2 * |z - fl p z| := by rw [abs_mul, abs_two]
  rcases herr.lt_or_eq with hlt | htie
  · exact Or.inl ⟨_, _, hfl, by rwa [hdouble]⟩
  · obtain ⟨n, hn⟩ : Even (rne (z / 2 ^ ulpExp p z)) := by
      refine even_of_abs_fl_sub_eq ?_
      rw [abs_sub_comm]
      linarith
    refine Or.inl ⟨n, ulpExp p z + 1, ?_, ?_⟩
    · rw [hfl, hn, zpow_add_one₀ two_ne_zero]
      push_cast
      ring
    · rw [hdouble, htie, zpow_add_one₀ two_ne_zero]
      linarith

/-- Let `p ≥ 4`, let `p ≤ 2 * s ≤ p + 1`, let `r` round to nearest at precision `p`, and let `a`
and `b` be `p`-bit floats. With splitting at `s` and every operation rounded by `r`, the second
result of TWO-PRODUCT is `a * b - r (a * b)`. -/
private theorem dekkerTwoProduct_snd {p s : ℕ} (hp : 4 ≤ p) (hs₁ : p ≤ 2 * s)
    (hs₂ : 2 * s ≤ p + 1) {r : K → K} (hr : IsNearestRounding p r) {a b : K} (ha : IsFloat p a)
    (hb : IsFloat p b) :
    (dekkerTwoProduct r (veltkampSplitWith r s) a b).2 = a * b - r (a * b) := by
  obtain ⟨hab, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := twoProduct_steps hp hs₁ hs₂ hr ha hb
  dsimp only [dekkerTwoProduct]
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  refine Eq.trans (congrArg r ?_) (hr.eq_self h₈)
  linarith only [hab]

/-- **Dekker's error-free product without a fused multiply-add.** In a linearly ordered field with
a floor function, let `a` and `b` be binary floating-point numbers with `p`-bit significands and
unbounded exponents, `p ≥ 6`. Split both by Veltkamp splitting at `⌈p / 2⌉`, which is
`(p + 1) / 2` in natural-number division. With every operation rounded to nearest, ties to even,
TWO-PRODUCT computes `x = fl (a * b)`, then `e₁`, `e₂`, `e₃` and `y` as in the statement. Then:

* `x` and `y` are floating-point numbers with `p`-bit significands, `a * b = x + y` exactly, and
  `y = a * b - fl (a * b)` is the rounding error of the product;
* `x` and `y` are nonoverlapping, and nonadjacent: they stay nonoverlapping when either one is
  doubled;
* each of the four partial products and each of the four subtractions after the first product is
  exact;
* if every operation, those of the splitting included, is instead rounded by one operation `r`
  that rounds to nearest at precision `p` with any rule for ties, the two results still have the
  exact sum `a * b`, the first being `r (a * b)`, and are still nonoverlapping.

Source: J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
Predicates*, Discrete & Computational Geometry 18(3), 305–363 (1997); report CMU-CS-96-140R, §2.5,
Theorem 18 and Figure 12 (not read; unverified). -/
public theorem dekkerTwoProduct_spec {p : ℕ} (hp : 6 ≤ p) {a b : K} (ha : IsFloat p a)
    (hb : IsFloat p b) :
    let aHi := (veltkampSplit p ((p + 1) / 2) a).1
    let aLo := (veltkampSplit p ((p + 1) / 2) a).2
    let bHi := (veltkampSplit p ((p + 1) / 2) b).1
    let bLo := (veltkampSplit p ((p + 1) / 2) b).2
    let x := fl p (a * b)
    let e₁ := fl p (x - fl p (aHi * bHi))
    let e₂ := fl p (e₁ - fl p (aLo * bHi))
    let e₃ := fl p (e₂ - fl p (aHi * bLo))
    let y := fl p (fl p (aLo * bLo) - e₃)
    dekkerTwoProduct (fl p) (veltkampSplit p ((p + 1) / 2)) a b = (x, y) ∧
      IsFloat p x ∧ IsFloat p y ∧ a * b = x + y ∧ y = a * b - fl p (a * b) ∧
      Nonoverlapping x y ∧ Nonoverlapping (2 * x) y ∧ Nonoverlapping x (2 * y) ∧
      (fl p (aHi * bHi) = aHi * bHi ∧ e₁ = x - aHi * bHi ∧
        fl p (aLo * bHi) = aLo * bHi ∧ e₂ = e₁ - aLo * bHi ∧
        fl p (aHi * bLo) = aHi * bLo ∧ e₃ = e₂ - aHi * bLo ∧
        fl p (aLo * bLo) = aLo * bLo ∧ y = aLo * bLo - e₃) ∧
      ∀ r : K → K, IsNearestRounding p r →
        let q := dekkerTwoProduct r (veltkampSplitWith r ((p + 1) / 2)) a b
        q.1 = r (a * b) ∧ a * b = q.1 + q.2 ∧ Nonoverlapping q.1 q.2 := by
  have hr := isNearestRounding_fl (K := K) (show 1 ≤ p by omega)
  obtain ⟨hab, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ :=
    twoProduct_steps (s := (p + 1) / 2) (by omega) (by omega) (by omega) hr ha hb
  have hy := dekkerTwoProduct_snd (s := (p + 1) / 2) (by omega) (by omega) (by omega) hr ha hb
  intro aHi aLo bHi bLo x e₁ e₂ e₃ y
  change fl p (aHi * bHi) = aHi * bHi at h₁
  change fl p (aLo * bHi) = aLo * bHi at h₃
  change fl p (aHi * bLo) = aHi * bLo at h₅
  change fl p (aLo * bLo) = aLo * bLo at h₇
  change y = a * b - x at hy
  change a * b = aHi * bHi + aLo * bHi + aHi * bLo + aLo * bLo at hab
  have he₁ : e₁ = x - aHi * bHi := (congrArg (fun z => fl p (x - z)) h₁).trans h₂
  have he₂ : e₂ = e₁ - aLo * bHi := by
    have h : e₂ = fl p (x - aHi * bHi - aLo * bHi) := by rw [← he₁, ← h₃]
    rw [h, he₁]
    exact h₄
  have he₃ : e₃ = e₂ - aHi * bLo := by
    have h : e₃ = fl p (x - aHi * bHi - aLo * bHi - aHi * bLo) := by rw [← he₁, ← he₂, ← h₅]
    rw [h, he₂, he₁]
    exact h₆
  refine ⟨rfl, isFloat_fl (by omega) _, isFloat_fl (by omega) _, ?_, hy, ?_, ?_, ?_,
    ⟨h₁, he₁, h₃, he₂, h₅, he₃, h₇, ?_⟩, fun r hr' => ⟨rfl, ?_, ?_⟩⟩
  · rw [hy]
    ring
  · rw [hy]
    exact nonoverlapping_error (by omega) hr _
  · rw [hy]
    exact (nonadjacent_error p _).1
  · rw [hy]
    exact (nonadjacent_error p _).2
  · rw [hy, he₃, he₂, he₁]
    linarith only [hab]
  · rw [dekkerTwoProduct_snd (by omega) (by omega) (by omega) hr' ha hb]
    simp [dekkerTwoProduct]
  · rw [dekkerTwoProduct_snd (by omega) (by omega) (by omega) hr' ha hb]
    exact nonoverlapping_error (by omega) hr' _

end Cslib.Algorithms.Lean.FloatingPoint
