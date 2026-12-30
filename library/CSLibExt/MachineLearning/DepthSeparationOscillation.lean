/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DepthSeparationConstruction
public import CSLibExt.MachineLearning.DepthSeparationPieces
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
For natural numbers `L, n` and `g : ℝ → ℝ` with `PiecesLE n g` and `n ≤ 2 ^ (L ^ 2)`, the `L1`
distance on `[0, 1]` from `g` to the `L ^ 2 + 2`-fold tent iterate is at least `1 / 32`.
Follows the counting-triangles proof of Theorem 5.1 in Telgarsky's
deep learning theory notes (Section 5.2).
-/

@[expose] public section

open Cslib.MachineLearning.DepthSeparationPieces Cslib.MachineLearning.Backpropagation

namespace Cslib.MachineLearning.DepthSeparation

/-- Iterated tent maps are continuous. -/
private theorem continuous_tentIter (k : ℕ) : Continuous (tentIter k) :=
  Continuous.iterate (by unfold tent relu; fun_prop) k

/-- Let `s` be a finite set of reals. If `g : ℝ → ℝ` satisfies
`(g y - g x) * (z - x) = (g z - g x) * (y - x)` whenever `x ≤ y ≤ z` and no
point of `s` lies strictly between `x` and `z`, then `g` is affine on every such `[x, z]` with
`x < z`. -/
private theorem exists_affine_of_sec {g : ℝ → ℝ} {s : Finset ℝ}
    (hsec : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      (∀ p ∈ s, ¬(x < p ∧ p < z)) →
      (g y - g x) * (z - x) = (g z - g x) * (y - x))
    {x z : ℝ} (hxz : x < z) (hs : ∀ p ∈ s, ¬(x < p ∧ p < z)) :
    ∃ c r : ℝ, ∀ y ∈ Set.Icc x z, g y = c + r * y := by
  refine ⟨g x - (g z - g x) / (z - x) * x, (g z - g x) / (z - x), fun y hy => ?_⟩
  have h := hsec x y z hy.1 hy.2 hs
  have hne := (sub_pos.mpr hxz).ne'
  field_simp
  linarith

/-- A real function with `PiecesLE n g` is continuous: near each point it agrees with an
affine function on each side, including the point itself. -/
private theorem piecesLE_continuous {g : ℝ → ℝ} {n : ℕ}
    (hP : PiecesLE n g) : Continuous g := by
  obtain ⟨s, -, hsec⟩ := hP
  refine continuous_iff_continuousAt.2 fun c => ?_
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    ((s.erase c).finite_toSet.isClosed.isOpen_compl.mem_nhds (x := c) (by simp))
  have hs : ∀ p ∈ s, p ≠ c → ¬(c - ε < p ∧ p < c + ε) := fun p hp hpc h =>
    hb (by rwa [Real.ball_eq_Ioo]) (by simp [hp, hpc])
  obtain ⟨c₁, r₁, h₁⟩ := exists_affine_of_sec hsec (sub_lt_self c hε)
    fun p hp h => hs p hp h.2.ne ⟨h.1, by linarith⟩
  obtain ⟨c₂, r₂, h₂⟩ := exists_affine_of_sec hsec (lt_add_of_pos_right c hε)
    fun p hp h => hs p hp h.1.ne' ⟨by linarith, h.2⟩
  have hleft := (by fun_prop : Continuous fun y => c₁ + r₁ * y).continuousOn.congr h₁
  have hright := (by fun_prop : Continuous fun y => c₂ + r₂ * y).continuousOn.congr h₂
  have hc := hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  rw [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at hc
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- If `a ≤ b` and the continuous function `h : ℝ → ℝ` agrees with `c + s * x` on `[a, b]`,
then the integral of `|h|` there is at least `|s * (b - a) ^ 2 / 4|`. Pair each point of the
first half with its translate in the second half to cancel the intercept. -/
private theorem integral_abs_affine_ge {h : ℝ → ℝ} {a b c s : ℝ} (hab : a ≤ b)
    (hcont : Continuous h) (heq : ∀ x ∈ Set.Icc a b, h x = c + s * x) :
    |s * (b - a) ^ 2 / 4| ≤ ∫ x in a..b, |h x| := by
  let d := (b - a) / 2
  have hd : 0 ≤ d := by unfold d; linarith
  have hb : a + d + d = b := by unfold d; ring
  have hi (p q : ℝ) := hcont.abs.intervalIntegrable (μ := MeasureTheory.volume) p q
  have ht : IntervalIntegrable (fun x => |h (x + d)|) MeasureTheory.volume a (a + d) :=
    (hcont.abs.comp (continuous_id'.add_const d)).intervalIntegrable _ _
  calc
    _ = ∫ _ in a..a + d, |s * d| := by
      rw [show s * (b - a) ^ 2 / 4 = d * (s * d) by unfold d; ring, abs_mul, abs_of_nonneg hd,
        intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
    _ ≤ ∫ x in a..a + d, |h x| + |h (x + d)| := by
      refine intervalIntegral.integral_mono_on (le_add_of_nonneg_right hd) (by simp)
        ((hi _ _).add ht) fun x hx => ?_
      have hdiff : s * d = h (x + d) - h x := by
        rw [heq _ ⟨by linarith [hx.1], by linarith [hx.2]⟩, heq _ ⟨hx.1, by linarith [hx.2]⟩]
        ring
      rw [hdiff, abs_sub_comm]
      simpa using abs_sub_le (h x) 0 (h (x + d))
    _ = _ := by
      rw [intervalIntegral.integral_add (hi _ _) ht,
        intervalIntegral.integral_comp_add_right (fun x => |h x|) d, hb,
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

/-- For natural `k, j` and `t ∈ [0, 1]` with `j ≤ 2 ^ k * t ≤ j + 1`, put `u = 2 ^ k * t - j`.
The `(k + 1)`-fold tent iterate at `t` is `2 * u` if `u ≤ 1 / 2` and `2 - 2 * u` otherwise. -/
private theorem tentIter_tooth (k j : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : (j : ℝ) ≤ 2 ^ k * t) (h1 : 2 ^ k * t ≤ j + 1) :
    tentIter (k + 1) t =
      if 2 ^ k * t ≤ j + 1 / 2 then 2 * (2 ^ k * t - j) else 2 - 2 * (2 ^ k * t - j) := by
  rw [tentIter_succ_eq_tent_fract k t ht.1 ht.2, ← Int.fract_sub_natCast _ j]
  rcases h1.lt_or_eq with h1 | h1
  · rw [Int.fract_eq_self.mpr ⟨sub_nonneg.mpr h0, by linarith⟩]
    split_ifs
    · exact tent_eq_two_mul _ (by linarith) (by linarith)
    · exact tent_eq_two_sub _ (by linarith) (by linarith)
  · rw [show 2 ^ k * t - j = 1 by linarith, ite_eq_right (by linarith), Int.fract_one,
      tent_eq_two_mul _ le_rfl (by norm_num)]
    norm_num

/-- Let `g : ℝ → ℝ` satisfy the secant identity for every `x ≤ y ≤ z` with no point of the
finite set `s` in `(x, z)`. Suppose `0 ≤ a < b ≤ 1`, `s` misses `(a, b)`, and for natural `k, j`,
multiplication by `2 ^ k` sends `a`, `m = (a + b) / 2` and `b` to `j`, `j + 1 / 2` and `j + 1`.
If the difference between the `(k + 1)`-fold tent iterate and `g` is continuous, the integral
of its absolute value on `[a, b]` is at least `1 / (4 * 2 ^ k)`. -/
private theorem tooth_integral_ge (k j : ℕ) (g : ℝ → ℝ) (s : Finset ℝ)
    (hsec : ∀ x y z : ℝ, x ≤ y → y ≤ z →
      (∀ p ∈ s, ¬(x < p ∧ p < z)) →
      (g y - g x) * (z - x) = (g z - g x) * (y - x))
    (hcont : Continuous (fun x => tentIter (k + 1) x - g x))
    (a b m : ℝ) (ha : (2 : ℝ) ^ k * a = j) (hb : (2 : ℝ) ^ k * b = ((j + 1 : ℕ) : ℝ))
    (hmid : (2 : ℝ) ^ k * m = j + 1 / 2) (hm : m = (a + b) / 2)
    (hlt : a < b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1) (hgood : ∀ p ∈ s, ¬(a < p ∧ p < b)) :
    1 / (4 * (2 : ℝ) ^ k) ≤ ∫ x in a..b, |tentIter (k + 1) x - g x| := by
  obtain ⟨c, r, hg⟩ := exists_affine_of_sec hsec hlt hgood
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  have ham : a ≤ m := by linarith
  have hmb : m ≤ b := by linarith
  push_cast at hb
  have ht (t : ℝ) (h : t ∈ Set.Icc a b) := tentIter_tooth k j
    (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨ha0.trans h.1, h.2.trans hb1⟩)
    (ha.symm.trans_le (mul_le_mul_of_nonneg_left h.1 hN.le))
    ((mul_le_mul_of_nonneg_left h.2 hN.le).trans_eq hb)
  have hL := integral_abs_affine_ge (c := -2 * j - c) (s := 2 * 2 ^ k - r) ham hcont
    fun t h => by
      have h' := Set.Icc_subset_Icc le_rfl hmb h
      rw [ht t h', hg t h', ite_eq_left ((mul_le_mul_of_nonneg_left h.2 hN.le).trans_eq hmid)]
      ring
  have hR := integral_abs_affine_ge (c := 2 + 2 * j - c) (s := -2 * 2 ^ k - r) hmb hcont
    fun t h => by
      have h' := Set.Icc_subset_Icc ham le_rfl h
      rw [ht t h', hg t h']
      have := hmid.symm.trans_le (mul_le_mul_of_nonneg_left h.1 hN.le)
      split_ifs <;> linarith
  -- Take opposite signs on the two halves: the quarter weights −, +, +, − cancel the slope r.
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.abs.intervalIntegrable a m)
    (hcont.abs.intervalIntegrable m b)]
  refine le_trans (le_of_eq ?_) (add_le_add ((le_abs_self _).trans hL) ((neg_le_abs _).trans hR))
  have hw : (2 : ℝ) ^ k * (b - a) = 1 := by rw [mul_sub, ha, hb]; ring
  rw [hm, div_eq_iff (by positivity)]
  calc
    1 = (2 ^ k * (b - a)) ^ 2 := by rw [hw, one_pow]
    _ = _ := by ring

/-- Dyadic grid points are strictly monotone in the numerator. -/
private theorem dyad_strictMono (k m n : ℕ) (h : m < n) :
    (m : ℝ) / (2 : ℝ) ^ k < (n : ℝ) / (2 : ℝ) ^ k := by
  gcongr

/-- Scaling a dyadic grid point by `2 ^ k` recovers the numerator. -/
private theorem dyad_mul (k j : ℕ) :
    (2 : ℝ) ^ k * ((j : ℝ) / (2 : ℝ) ^ k) = (j : ℝ) := by
  field_simp

/-- Dyadic grid points at or below the top stay in `[0, 1]`. -/
private theorem dyad_le_one (k j : ℕ) (hj : j ≤ 2 ^ k) :
    (j : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
  rw [div_le_iff₀ (by positivity), one_mul]
  exact_mod_cast hj

/-- For real functions `f, g` with continuous absolute difference and naturals `k, m`, the
integral of `|f - g|` over `[0, m / 2 ^ k]` splits over the `m` dyadic intervals. -/
private theorem integral_split_dyadic (f g : ℝ → ℝ) (k : ℕ)
    (hcont : Continuous (fun x => |f x - g x|)) (m : ℕ) :
    ∫ x in (0 : ℝ)..((m : ℝ) / (2 : ℝ) ^ k), |f x - g x|
      = ∑ j ∈ Finset.range m,
        ∫ x in ((j : ℝ) / (2 : ℝ) ^ k)..
          (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k), |f x - g x| := by
  simpa only [Nat.cast_zero, zero_div] using
    (intervalIntegral.sum_integral_adjacent_intervals (n := m)
      (a := fun j : ℕ => (j : ℝ) / 2 ^ k) (μ := MeasureTheory.volume)
      fun _ _ => hcont.intervalIntegrable _ _).symm

/-- **Functions with few pieces cannot approximate deep tent iterates.** Let $\Delta$ be the tent
map on $[0, 1]$ and $\Delta^{k}$ its $k$-fold iterate. For every natural number $L$ and every
function $g : \mathbb{R} \to \mathbb{R}$ that is piecewise affine with at most $n \le 2^{L^2}$
pieces (`PiecesLE`),

$$\int_0^1 \bigl| \Delta^{L^2 + 2}(x) - g(x) \bigr|\, dx \ge \frac{1}{32}.$$ -/
theorem tentIter_l1_ge_of_piecesLE (L : ℕ) (g : ℝ → ℝ)
    {n : ℕ} (hP : PiecesLE n g) (hn : (n : ℝ) ≤ (2 : ℝ) ^ (L ^ 2)) :
    (1 / 32 : ℝ) ≤ ∫ x in (0 : ℝ)..1, |tentIter (L ^ 2 + 2) x - g x| := by
  classical
  have hk2 : L ^ 2 + 2 = (L ^ 2 + 1) + 1 := by omega
  rw [hk2]
  have hcont : Continuous
      (fun x => tentIter ((L ^ 2 + 1) + 1) x - g x) :=
    (continuous_tentIter _).sub (piecesLE_continuous hP)
  obtain ⟨s, hcard, hsec⟩ := hP
  have hcontAbs : Continuous
      (fun x => |tentIter ((L ^ 2 + 1) + 1) x - g x|) := hcont.abs
  have hper : ∀ j ∈ (Finset.range (2 ^ (L ^ 2 + 1))).filter
      (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
        p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))),
      1 / (4 * (2 : ℝ) ^ (L ^ 2 + 1)) ≤ ∫ x in
        ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))..
        (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)),
        |tentIter ((L ^ 2 + 1) + 1) x - g x| := by
    intro j hj
    have hgood : ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
        p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) :=
      (Finset.mem_filter.mp hj).2
    have hjlt : j < 2 ^ (L ^ 2 + 1) :=
      Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj1 : j + 1 ≤ 2 ^ (L ^ 2 + 1) := by omega
    have ha0 : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) := by
      positivity
    have hb1 : ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) ≤ 1 :=
      dyad_le_one _ _ hj1
    have hlt : (j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
        < ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) :=
      dyad_strictMono _ _ _ (by omega)
    have haj := dyad_mul (L ^ 2 + 1) j
    have hbj := dyad_mul (L ^ 2 + 1) (j + 1)
    have hmeq : (2 : ℝ) ^ (L ^ 2 + 1)
        * ((((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
          + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) / 2)
        = (j : ℝ) + 1 / 2 := by
      have hr : (2 : ℝ) ^ (L ^ 2 + 1)
          * ((((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
            + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) / 2)
          = (((2 : ℝ) ^ (L ^ 2 + 1)
            * ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))
            + (2 : ℝ) ^ (L ^ 2 + 1)
              * (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) / 2 := by
        ring
      rw [hr, haj, hbj, Nat.cast_add, Nat.cast_one]
      ring
    exact tooth_integral_ge (L ^ 2 + 1) j g s hsec hcont
      ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
      (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
      ((((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
        + (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) / 2)
      haj hbj hmeq rfl hlt ha0 hb1 hgood
  have hex : ∀ j ∈ (Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))),
        ∃ p ∈ s, (j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)) := by
    intro j hj
    have hne : ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
        p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))) :=
      (Finset.mem_filter.mp hj).2
    by_contra hcon
    push Not at hcon
    exact hne (fun p hps h => (not_le_of_gt h.2) (hcon p hps h.1))
  have hne : ∀ j ∈ (Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))),
        (s.filter (fun p => (j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))).Nonempty := by
    intro j hj
    obtain ⟨p, hps, hpb⟩ := hex j hj
    exact ⟨p, Finset.mem_filter.mpr ⟨hps, hpb⟩⟩
  have hinj : Function.Injective
      (fun a : ↥((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))) =>
        (⟨Finset.min' (s.filter (fun p => (a.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
            (hne a.1 a.2),
          (Finset.mem_filter.mp
            (Finset.min'_mem _ _)).1⟩ : ↥s)) := by
    intro a b hab
    have hval : Finset.min' (s.filter (fun p => (a.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < p ∧ p < (((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
          (hne a.1 a.2)
        = Finset.min' (s.filter (fun p => (b.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < p ∧ p < (((b.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
          (hne b.1 b.2) :=
      Subtype.ext_iff.mp hab
    have hqa : (a.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < Finset.min' (s.filter (fun p => (a.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
            < p ∧ p < (((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
            (hne a.1 a.2) ∧
        Finset.min' (s.filter (fun p => (a.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < p ∧ p < (((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
          (hne a.1 a.2)
          < (((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hne a.1 a.2))).2
    have hqb : (b.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < Finset.min' (s.filter (fun p => (b.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
            < p ∧ p < (((b.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
            (hne b.1 b.2) ∧
        Finset.min' (s.filter (fun p => (b.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)
          < p ∧ p < (((b.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
          (hne b.1 b.2)
          < (((b.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)) :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hne b.1 b.2))).2
    rw [← hval] at hqb
    have hab_eq : a.1 = b.1 := by
      by_contra hne_ab
      rcases lt_or_gt_of_ne hne_ab with hlt_ab | hgt_ab
      · have hle : a.1 + 1 ≤ b.1 := by omega
        rcases lt_or_eq_of_le hle with hlt2 | heq
        · have hmo := dyad_strictMono (L ^ 2 + 1) (a.1 + 1) b.1 hlt2
          linarith [hqa.2, hqb.1, hmo]
        · have heqR : ((((a.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))
              = ((b.1 : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)) := by
            rw [heq]
          linarith [hqa.2, hqb.1, heqR]
      · have hgt_ab' : b.1 < a.1 := hgt_ab
        have hle : b.1 + 1 ≤ a.1 := by omega
        rcases lt_or_eq_of_le hle with hlt2 | heq
        · have hmo := dyad_strictMono (L ^ 2 + 1) (b.1 + 1) a.1 hlt2
          linarith [hqb.2, hqa.1, hmo]
        · rw [heq] at hqb
          linarith [hqb.2, hqa.1]
    exact Subtype.ext hab_eq
  have hBs : ((Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card
      ≤ s.card := by
    have hcard2 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_coe] at hcard2
    exact hcard2
  have hGB : ((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card
        + ((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ¬∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card
        = 2 ^ (L ^ 2 + 1) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.range (2 ^ (L ^ 2 + 1)))
      (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
        p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))
      (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
      Finset.card_range] at h
    exact h
  have hGN : ((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card
        + n ≥ 2 ^ (L ^ 2 + 1) + 1 := by omega
  have hGNcast : ((((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card : ℕ) : ℝ)
        + (n : ℝ) ≥ ((2 ^ (L ^ 2 + 1) : ℕ) : ℝ) + 1 := by
    exact_mod_cast hGN
  have hNcast : ((2 ^ (L ^ 2 + 1) : ℕ) : ℝ)
      = (2 : ℝ) ^ (L ^ 2 + 1) := by norm_cast
  have hPs : (2 : ℝ) ^ (L ^ 2 + 1) = (2 : ℝ) ^ (L ^ 2) * 2 :=
    pow_succ _ _
  have hPpos : (0 : ℝ) < (2 : ℝ) ^ (L ^ 2) := by positivity
  have hgP : ((((Finset.range (2 ^ (L ^ 2 + 1))).filter
          (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
            p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card : ℕ) : ℝ)
      ≥ (2 : ℝ) ^ (L ^ 2) + 1 := by
    linarith [hGNcast, hNcast, hPs, hn]
  have hsplit := integral_split_dyadic (tentIter ((L ^ 2 + 1) + 1)) g
    (L ^ 2 + 1) hcontAbs (2 ^ (L ^ 2 + 1))
  have haN : (((2 ^ (L ^ 2 + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))
      = 1 := by
    have hne : (2 : ℝ) ^ (L ^ 2 + 1) ≠ 0 := by positivity
    rw [hNcast]
    exact div_self hne
  rw [haN] at hsplit
  have hdrop : (∑ j ∈ (Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))),
        ∫ x in ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))..
          (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)),
        |tentIter ((L ^ 2 + 1) + 1) x - g x|)
      ≤ ∑ j ∈ Finset.range (2 ^ (L ^ 2 + 1)),
        ∫ x in ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))..
          (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)),
        |tentIter ((L ^ 2 + 1) + 1) x - g x| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ (Finset.range (2 ^ (L ^ 2 + 1))))
      (fun j _ _ => intervalIntegral.integral_nonneg_of_forall
        (dyad_strictMono _ _ _ (by omega)).le (fun _ => abs_nonneg _))
  have hgood_ineq : ((((Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card : ℕ) : ℝ)
      * (1 / (4 * (2 : ℝ) ^ (L ^ 2 + 1)))
      ≤ ∑ j ∈ (Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)))),
        ∫ x in ((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))..
          (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1)),
        |tentIter ((L ^ 2 + 1) + 1) x - g x| := by
    have h := Finset.sum_le_sum (fun j hj => hper j hj)
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  have hfin : (1 / 32 : ℝ)
      ≤ ((((Finset.range (2 ^ (L ^ 2 + 1))).filter
        (fun (j : ℕ) => ∀ p ∈ s, ¬((j : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1) < p ∧
          p < (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (L ^ 2 + 1))))).card : ℕ) : ℝ)
      * (1 / (4 * (2 : ℝ) ^ (L ^ 2 + 1))) := by
    have h4W : (0 : ℝ) < 4 * (2 : ℝ) ^ (L ^ 2 + 1) := by positivity
    have heq : ∀ G : ℝ, G * (1 / (4 * (2 : ℝ) ^ (L ^ 2 + 1)))
        = G / (4 * (2 : ℝ) ^ (L ^ 2 + 1)) := fun G => by ring
    rw [heq, le_div_iff₀ h4W]
    linarith [hgP, hPs, hPpos]
  rw [hsplit]
  exact hfin.trans (hgood_ineq.trans hdrop)

/-- **Shallow ReLU networks miss the deep tent iterate.** Let $L \ge 2$ and let $N$ be a ReLU
network in the sense of `IsReluNetUpTo` with $M$ layers, each of which, the output layer included,
applies the ReLU coordinatewise after an affine map, with $1 \le M \le L$, input and output width
$1$, positive widths $d_0, \dots, d_{M-1}$ and total width $\sum_{i=1}^{M} d_i \le 2^L$. Then
$\int_0^1 |t^{(L^2+2)}(x) - N(x)|\,dx \ge 1/32$, where $t^{(L^2+2)}$ is the $(L^2+2)$-fold iterate
of the tent map. -/
theorem tentIter_l1_ge_of_reluNet (L : ℕ) (hL : 2 ≤ L) (d : ℕ → ℕ)
    (Nnet : Net d) (M : ℕ) (hM0 : 0 < M) (hM : M ≤ L)
    (hN : IsReluNetUpTo d Nnet M) (hd0 : d 0 = 1) (hdM : d M = 1)
    (hpos : ∀ j < M, 0 < d j)
    (hsum : ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) ≤ (2 : ℝ) ^ L) :
    (1 / 32 : ℝ) ≤ ∫ x in (0 : ℝ)..1,
      |tentIter (L ^ 2 + 2) x - (Nnet.forward M (inputVec d x)) ⟨0, by omega⟩| := by
  obtain ⟨n, hPn, hnb⟩ :=
    net_piecesLE d Nnet M hN hd0 hdM hM0 hpos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hSnn : (0 : ℝ) ≤ ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hcase : (2 * ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) / (M : ℝ)) ^ M
      ≤ (2 : ℝ) ^ (L ^ 2) := by
    rcases lt_or_ge M 2 with hM1 | hM2
    · have hMeq : M = 1 := by omega
      subst hMeq
      rw [Nat.cast_one, div_one, pow_one]
      have h1 : (2 : ℝ) * ((∑ i ∈ Finset.Icc 1 1, d i) : ℝ)
          ≤ 2 * (2 : ℝ) ^ L :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      have h2 : (2 : ℝ) * (2 : ℝ) ^ L = (2 : ℝ) ^ (L + 1) := by
        rw [pow_succ']
      have h3 : (2 : ℝ) ^ (L + 1) ≤ (2 : ℝ) ^ (L ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith [hL])
      linarith [h1, h2, h3]
    · have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      have hbase : (2 * ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) / (M : ℝ))
          ≤ (2 : ℝ) ^ L := by
        rw [div_le_iff₀ hMpos]
        have g1 : (2 : ℝ) * ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ)
            ≤ 2 * (2 : ℝ) ^ L :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
        have g2 : (2 : ℝ) ^ L * 2 ≤ (2 : ℝ) ^ L * (M : ℝ) :=
          mul_le_mul_of_nonneg_left h2M (by positivity)
        linarith [g1, g2]
      have hnn : (0 : ℝ)
          ≤ (2 * ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) / (M : ℝ)) :=
        div_nonneg (mul_nonneg (by norm_num) hSnn) (le_of_lt hMpos)
      have hpow : ((2 * ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) / (M : ℝ))) ^ M
          ≤ ((2 : ℝ) ^ L) ^ M :=
        pow_le_pow_left₀ hnn hbase M
      have hpow2 : ((2 : ℝ) ^ L) ^ M = (2 : ℝ) ^ (L * M) := by
        rw [← pow_mul]
      have hLM : L * M ≤ L ^ 2 := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left hM (Nat.zero_le L)
      have hpow3 : (2 : ℝ) ^ (L * M) ≤ (2 : ℝ) ^ (L ^ 2) :=
        pow_le_pow_right₀ (by norm_num) hLM
      linarith [hpow, hpow2, hpow3]
  exact tentIter_l1_ge_of_piecesLE L _ hPn (hnb.trans hcase)

/-- **Depth separation for ReLU networks.** Let $L \ge 2$ and let $f_k$ be the $k$-fold iterate of
the tent map $t(x) = 2\,\mathrm{relu}(x) - 4\,\mathrm{relu}(x - 1/2) + 2\,\mathrm{relu}(x - 1)$.
Then:

- the first $2(L^2 + 2)$ layers of the tent network `tentNet`, on the input vector
  $(x) \in \mathbb{R}^1$, output $f_{L^2 + 2}(x)$ for every real $x$;
- every ReLU network $N$ in the sense of `IsReluNetUpTo` (each of its $M$ layers, the output layer
  included, applies the ReLU coordinatewise after an affine map) with one input and one output,
  $1 \le M \le L$ layers, positive widths $d_1, \dots, d_{M-1}$ and total width
  $\sum_{i=1}^M d_i \le 2^L$ satisfies

$$\int_0^1 \bigl|f_{L^2+2}(x) - N(x)\bigr|\,dx \ge \frac{1}{32}.$$ -/
theorem depth_separation (L : ℕ) (hL : 2 ≤ L) (d : ℕ → ℕ) (Nnet : Net d)
    (M : ℕ) (hM0 : 0 < M) (hM : M ≤ L) (hN : IsReluNetUpTo d Nnet M)
    (hd0 : d 0 = 1) (hdM : d M = 1) (hpos : ∀ j < M, 0 < d j)
    (hsum : ((∑ i ∈ Finset.Icc 1 M, d i) : ℝ) ≤ (2 : ℝ) ^ L) :
    (∀ x : ℝ, (tentNet.forward (2 * (L ^ 2 + 2)) (single x)) 0
      = tentIter (L ^ 2 + 2) x) ∧
    (1 / 32 : ℝ) ≤ ∫ x in (0 : ℝ)..1,
      |tentIter (L ^ 2 + 2) x - (Nnet.forward M (inputVec d x)) ⟨0, by omega⟩| := by
  refine ⟨fun x => tentNet_forward _ x, ?_⟩
  exact tentIter_l1_ge_of_reluNet L hL d Nnet M hM0 hM hN hd0 hdM
    hpos hsum

end Cslib.MachineLearning.DepthSeparation
