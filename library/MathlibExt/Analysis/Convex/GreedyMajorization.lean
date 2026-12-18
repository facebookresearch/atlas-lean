/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Greedy majorization bound for sums of a convex function

Let `f` be convex on `[0, M]` with `f 0 = 0`, and let `x i ∈ [0, M]` for `i` in a finite set
`s`, with `∑ i ∈ s, x i = q * M + r` for a natural number `q` and a real `r ∈ [0, M]`. Then
`∑ i ∈ s, f (x i) ≤ q * f M + f r`: among the vectors with entries in `[0, M]` and a given sum,
the greedy vector `(M, …, M, r, 0, …, 0)`, with `q` entries `M`, has the largest sum of values
of `f`. In the language of majorization, the greedy vector majorizes each such vector, and the
bound is Karamata's inequality for that pair.

If moreover `f` is strictly convex on `[0, M]` and `r < M`, equality holds exactly when every
`x i` is `0`, `r` or `M` and exactly `q` of them equal `M`; with the sum `q * M + r`, this says
that the nonzero entries of `x` are those of the greedy vector, in some order.

The proof bounds `f` on `[0, M]` by its piecewise-linear interpolant at `0`, `r` and `M`, which
is `y ↦ a * y + b * max (y - r) 0` with `a = f r / r` and `b ≥ 0` the increase of slope at `r`,
and bounds `∑ i ∈ s, max (x i - r) 0` by `q * (M - r)`. For `r = 0` and `r = M` the chord of
`f` through `0` and `M` suffices.

## Main results

* `ConvexOn.sum_le_mul_add_of_sum_eq`: the bound `∑ i ∈ s, f (x i) ≤ q * f M + f r`.
* `StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq`: its equality case.
* `MathlibExt.GreedyMajorization.eq_greedy_of_card`: an antitone nonnegative sequence that
  vanishes from `N` on, sums to `q * p 0 + r` below `N` with `0 ≤ r`, and takes only the values
  `0`, `r` and `p 0 > 0`, `q` times the last, is the greedy vector `(p 0, …, p 0, r, 0, …)`.

## References

* A. J. Aw, N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
  majorization*, J. Math. Biol. 77 (2018), 711–737. For vectors that sum to `1`, with largest
  entry `M`, `q = ⌊1/M⌋` and `r = 1 - q * M`, and for `f` continuous and convex on `[0, ∞)`
  with `f 0 = 0`: Theorem 3.9 proves the bound for `f` nonnegative on `[0, 1]` and vectors of
  length `I ≥ 2` (so `1/I ≤ M ≤ 1`), and Theorem 3.2(ii) for `f` nonnegative on `[0, ∞)`
  with `p ↦ ∑ᵢ f (p i)` bounded on the vectors with finitely many nonzero nonnegative entries
  that sum to `1`, and `M < 1`. Both show that the greedy vector majorizes the given vector
  and apply Karamata's inequality.
-/

public section

open Finset

variable {ι : Type*}

/-- On `[u, v] ⊆ s`, a function convex on `s` lies below its chord through `u` and `v`. -/
private theorem chord_le {f : ℝ → ℝ} {s : Set ℝ} (hf : ConvexOn ℝ s f) {u v y : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (huv : u < v) (hy : y ∈ Set.Icc u v) :
    f y ≤ f u + (f v - f u) / (v - u) * (y - u) := by
  have hvu : 0 < v - u := sub_pos.2 huv
  have hne : v - u ≠ 0 := hvu.ne'
  have ha : 0 ≤ (v - y) / (v - u) := div_nonneg (by linarith [hy.2]) hvu.le
  have hb : 0 ≤ (y - u) / (v - u) := div_nonneg (by linarith [hy.1]) hvu.le
  have hab : (v - y) / (v - u) + (y - u) / (v - u) = 1 := by field_simp; ring
  have key := hf.2 hu hv ha hb hab
  have hy' : ((v - y) / (v - u)) • u + ((y - u) / (v - u)) • v = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hy'] at key
  simp only [smul_eq_mul] at key
  calc f y ≤ (v - y) / (v - u) * f u + (y - u) / (v - u) * f v := key
    _ = f u + (f v - f u) / (v - u) * (y - u) := by field_simp; ring

/-- On `(u, v)`, with `u, v ∈ s`, a function strictly convex on `s` lies strictly below its
chord through `u` and `v`. -/
private theorem chord_lt {f : ℝ → ℝ} {s : Set ℝ} (hf : StrictConvexOn ℝ s f) {u v y : ℝ}
    (hu : u ∈ s) (hv : v ∈ s) (hy : y ∈ Set.Ioo u v) :
    f y < f u + (f v - f u) / (v - u) * (y - u) := by
  have hvu : 0 < v - u := sub_pos.2 (hy.1.trans hy.2)
  calc f y = (v - u) * f y / (v - u) := by field_simp
    _ < ((v - y) * f u + (y - u) * f v) / (v - u) :=
        div_lt_div_of_pos_right (hf.secant_strict_mono_aux1 hu hv hy.1 hy.2) hvu
    _ = f u + (f v - f u) / (v - u) * (y - u) := by field_simp; ring

/-- If `x i ∈ [0, M]` and `∑ i ∈ s, x i = q * M + r` with `0 ≤ r ≤ M`, the parts of the `x i`
above `r` add up to at most `q * (M - r)`: at most `q` entries exceed `r` by up to `M - r`
each, and if more do, their total is at most `q * M + r`. -/
private theorem sum_max_sub_le {s : Finset ι} {x : ι → ℝ} {M r : ℝ} {q : ℕ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 M) (hr0 : 0 ≤ r) (hrM : r ≤ M)
    (hsum : ∑ i ∈ s, x i = q * M + r) :
    ∑ i ∈ s, max (x i - r) 0 ≤ q * (M - r) := by
  classical
  set T := s.filter (fun i => r < x i) with hT
  have hmax : ∑ i ∈ s, max (x i - r) 0 = ∑ i ∈ T, (x i - r) := by
    rw [hT, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith [not_lt.1 h])
  rw [hmax, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hXk : ∑ i ∈ T, x i ≤ T.card * M := by
    have := Finset.sum_le_card_nsmul T x M (fun i hi => (hx i (Finset.mem_filter.1 hi).1).2)
    simpa [nsmul_eq_mul] using this
  have hXS : ∑ i ∈ T, x i ≤ q * M + r := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i hi _ => (hx i hi).1)
  rcases le_or_gt (T.card : ℝ) q with hk | hk
  · nlinarith
  · have hk' : (q : ℝ) + 1 ≤ T.card := by
      have : q < T.card := by exact_mod_cast hk
      exact_mod_cast this
    nlinarith

/-- For `0 < r < M`, a function convex on `[0, M]` with `f 0 = 0` lies below its
piecewise-linear interpolant at `0`, `r` and `M`, written `y ↦ a * y + (c - a) * max (y - r) 0`
with `a` and `c` the slopes of `f` on `[0, r]` and `[r, M]`. -/
private theorem le_interpolant {f : ℝ → ℝ} {M r y : ℝ} (hf : ConvexOn ℝ (Set.Icc 0 M) f)
    (hf0 : f 0 = 0) (hr0 : 0 < r) (hrM : r < M) (hy : y ∈ Set.Icc 0 M) :
    f y ≤ f r / r * y + ((f M - f r) / (M - r) - f r / r) * max (y - r) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, (hr0.trans hrM).le⟩
  have hMm : M ∈ Set.Icc 0 M := ⟨(hr0.trans hrM).le, le_rfl⟩
  have hrm : r ∈ Set.Icc 0 M := ⟨hr0.le, hrM.le⟩
  have hfr : f r / r * r = f r := div_mul_cancel₀ _ hr0.ne'
  rcases le_total y r with hyr | hyr
  · have h1 := chord_le hf h0 hrm hr0 ⟨hy.1, hyr⟩
    rw [max_eq_right (by linarith)]
    calc f y ≤ f 0 + (f r - f 0) / (r - 0) * (y - 0) := h1
      _ = _ := by rw [hf0]; ring
  · have h1 := chord_le hf hrm hMm hrM ⟨hyr, hy.2⟩
    rw [max_eq_left (by linarith)]
    calc f y ≤ f r + (f M - f r) / (M - r) * (y - r) := h1
      _ = _ := by linear_combination -hfr

/-- The interpolant of `le_interpolant` lies strictly above a strictly convex `f` off the
nodes `0`, `r` and `M`. -/
private theorem lt_interpolant {f : ℝ → ℝ} {M r y : ℝ} (hf : StrictConvexOn ℝ (Set.Icc 0 M) f)
    (hf0 : f 0 = 0) (hr0 : 0 < r) (hrM : r < M) (hy : y ∈ Set.Icc 0 M) (hy0 : y ≠ 0)
    (hyr : y ≠ r) (hyM : y ≠ M) :
    f y < f r / r * y + ((f M - f r) / (M - r) - f r / r) * max (y - r) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, (hr0.trans hrM).le⟩
  have hMm : M ∈ Set.Icc 0 M := ⟨(hr0.trans hrM).le, le_rfl⟩
  have hrm : r ∈ Set.Icc 0 M := ⟨hr0.le, hrM.le⟩
  have hfr : f r / r * r = f r := div_mul_cancel₀ _ hr0.ne'
  rcases lt_or_gt_of_ne hyr with hyr | hyr
  · have h1 := chord_lt hf h0 hrm ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), hyr⟩
    rw [max_eq_right (by linarith)]
    calc f y < f 0 + (f r - f 0) / (r - 0) * (y - 0) := h1
      _ = _ := by rw [hf0]; ring
  · have h1 := chord_lt hf hrm hMm ⟨hyr, lt_of_le_of_ne hy.2 hyM⟩
    rw [max_eq_left (by linarith)]
    calc f y < f r + (f M - f r) / (M - r) * (y - r) := h1
      _ = _ := by linear_combination -hfr

/-- For `0 < r < M`, the interpolant of `le_interpolant` summed over the `x i` is at most
`q * f M + f r`. -/
private theorem sum_interpolant_le {f : ℝ → ℝ} {M r : ℝ} {q : ℕ}
    (hf : ConvexOn ℝ (Set.Icc 0 M) f) (hf0 : f 0 = 0) (hr0 : 0 < r) (hrM : r < M)
    {s : Finset ι} {x : ι → ℝ} (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 M)
    (hsum : ∑ i ∈ s, x i = q * M + r) :
    ∑ i ∈ s, (f r / r * x i + ((f M - f r) / (M - r) - f r / r) * max (x i - r) 0) ≤
      q * f M + f r := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, (hr0.trans hrM).le⟩
  have hMm : M ∈ Set.Icc 0 M := ⟨(hr0.trans hrM).le, le_rfl⟩
  have hac : f r / r ≤ (f M - f r) / (M - r) := by
    have := hf.slope_mono_adjacent h0 hMm hr0 hrM
    rwa [hf0, sub_zero, sub_zero] at this
  have hpos := sum_max_sub_le hx hr0.le hrM.le hsum
  have hfr : f r / r * r = f r := div_mul_cancel₀ _ hr0.ne'
  have hfM : (f M - f r) / (M - r) * (M - r) = f M - f r :=
    div_mul_cancel₀ _ (sub_pos.2 hrM).ne'
  calc ∑ i ∈ s, (f r / r * x i + ((f M - f r) / (M - r) - f r / r) * max (x i - r) 0)
      = f r / r * (q * M + r) + ((f M - f r) / (M - r) - f r / r) *
          ∑ i ∈ s, max (x i - r) 0 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
    _ ≤ f r / r * (q * M + r) + ((f M - f r) / (M - r) - f r / r) * (q * (M - r)) := by
        gcongr
    _ = q * f M + f r := by linear_combination (1 + (q : ℝ)) * hfr + (q : ℝ) * hfM

/-- **Greedy bound for sums of a convex function.** Let $f : \mathbb{R} \to \mathbb{R}$ be convex
on $[0, M]$ with $f(0) = 0$, let $x_i \in [0, M]$ for every $i$ in a finite set $s$, and suppose
that $\sum_{i \in s} x_i = q \cdot M + r$ for a natural number $q$ and a real
$r \in [0, M]$. Then

$$\sum_{i \in s} f(x_i) \le q \cdot f(M) + f(r).$$

The right side is the sum of the values of $f$ at the entries of the greedy vector
$(M, \dots, M, r)$, with $q$ entries $M$.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, prove the case $\sum_{i \in s} x_i = 1$, with
$M$ the largest $x_i$, $q = \lfloor 1/M \rfloor$ and $r = 1 - q \cdot M$, for $f$ continuous
and convex on $[0, \infty)$: Theorem 3.9 for $f$ nonnegative on $[0, 1]$ and $x$ of length
$I \ge 2$ (so $1/I \le M \le 1$), and Theorem 3.2(ii) for $f$ nonnegative on $[0, \infty)$,
with $p \mapsto \sum_i f(p_i)$ bounded on the vectors with finitely many nonzero nonnegative
entries that sum to $1$, and $M < 1$. -/
theorem ConvexOn.sum_le_mul_add_of_sum_eq {f : ℝ → ℝ} {M r : ℝ} {q : ℕ}
    (hf : ConvexOn ℝ (Set.Icc 0 M) f) (hf0 : f 0 = 0) {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 M) (hr : r ∈ Set.Icc 0 M)
    (hsum : ∑ i ∈ s, x i = q * M + r) :
    ∑ i ∈ s, f (x i) ≤ q * f M + f r := by
  obtain ⟨hr0, hrM⟩ := hr
  rcases (hr0.trans hrM).eq_or_lt with hM | hM
  · -- `M = 0`: every term vanishes
    subst hM
    have hr' : r = 0 := le_antisymm hrM hr0
    subst hr'
    have hx0 : ∀ i ∈ s, x i = 0 := fun i hi => le_antisymm (hx i hi).2 (hx i hi).1
    rw [Finset.sum_congr rfl fun i hi => by rw [hx0 i hi]]
    simp [hf0]
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, hM.le⟩
  have hMm : M ∈ Set.Icc 0 M := ⟨hM.le, le_rfl⟩
  have hchord : ∑ i ∈ s, f (x i) ≤ (q * M + r) / M * f M := by
    calc ∑ i ∈ s, f (x i) ≤ ∑ i ∈ s, (f 0 + (f M - f 0) / (M - 0) * (x i - 0)) :=
          Finset.sum_le_sum fun i hi => chord_le hf h0 hMm hM (hx i hi)
      _ = (q * M + r) / M * f M := by
          simp only [hf0, sub_zero, zero_add]
          rw [← Finset.mul_sum, hsum]; ring
  rcases hr0.eq_or_lt with hr0' | hr0'
  · subst hr0'
    calc ∑ i ∈ s, f (x i) ≤ (q * M + 0) / M * f M := hchord
      _ = q * f M + f 0 := by rw [hf0]; field_simp; ring
  rcases hrM.eq_or_lt with hrM' | hrM'
  · subst hrM'
    calc ∑ i ∈ s, f (x i) ≤ (q * r + r) / r * f r := hchord
      _ = q * f r + f r := by field_simp
  calc ∑ i ∈ s, f (x i)
      ≤ ∑ i ∈ s, (f r / r * x i + ((f M - f r) / (M - r) - f r / r) * max (x i - r) 0) :=
        Finset.sum_le_sum fun i hi => le_interpolant hf hf0 hr0' hrM' (hx i hi)
    _ ≤ q * f M + f r := sum_interpolant_le hf hf0 hr0' hrM' hx hsum

/-- **Equality in the greedy bound for sums of a strictly convex function.** Let
$f : \mathbb{R} \to \mathbb{R}$ be strictly convex on $[0, M]$ with $f(0) = 0$, let
$x_i \in [0, M]$ for every $i$ in a finite set $s$, and suppose that
$\sum_{i \in s} x_i = q \cdot M + r$ for a natural number $q$ and a real $r \in [0, M)$. Then

$$\sum_{i \in s} f(x_i) = q \cdot f(M) + f(r)$$

if and only if every $x_i$ is $0$, $r$ or $M$ and exactly $q$ of the $x_i$ equal $M$. Given the
sum, these conditions say that the nonzero $x_i$ are the nonzero entries of the greedy vector
$(M, \dots, M, r)$, with $q$ entries $M$, in some order.

A. J. Aw and N. A. Rosenberg, *Bounding measures of genetic similarity and diversity using
majorization*, J. Math. Biol. 77 (2018), 711–737, Theorem 3.2, show for a strictly convex,
continuous $f$ that is nonnegative on $[0, \infty)$, with $p \mapsto \sum_i f(p_i)$ bounded on
the vectors with finitely many nonzero nonnegative entries that sum to $1$, that among the
decreasingly ordered such vectors with first entry $M \in (0, 1)$, only the greedy vector
attains the bound. -/
theorem StrictConvexOn.sum_eq_mul_add_iff_of_sum_eq {f : ℝ → ℝ} {M r : ℝ} {q : ℕ}
    (hf : StrictConvexOn ℝ (Set.Icc 0 M) f) (hf0 : f 0 = 0) {s : Finset ι} {x : ι → ℝ}
    (hx : ∀ i ∈ s, x i ∈ Set.Icc 0 M) (hr : r ∈ Set.Ico 0 M)
    (hsum : ∑ i ∈ s, x i = q * M + r) :
    ∑ i ∈ s, f (x i) = q * f M + f r ↔
      (∀ i ∈ s, x i = 0 ∨ x i = r ∨ x i = M) ∧ (s.filter fun i => x i = M).card = q := by
  classical
  obtain ⟨hr0, hrM⟩ := hr
  have hM : 0 < M := hr0.trans_lt hrM
  have h0 : (0 : ℝ) ∈ Set.Icc 0 M := ⟨le_rfl, hM.le⟩
  have hMm : M ∈ Set.Icc 0 M := ⟨hM.le, le_rfl⟩
  have hsplit : ∀ g : ι → ℝ, ∑ i ∈ s, g i =
      ∑ i ∈ s.filter (fun i => x i = M), g i + ∑ i ∈ s.filter (fun i => ¬ x i = M), g i :=
    fun g => (Finset.sum_filter_add_sum_filter_not s _ g).symm
  have hA : ∀ g : ℝ → ℝ, ∑ i ∈ s.filter (fun i => x i = M), g (x i) =
      (s.filter fun i => x i = M).card * g M := fun g => by
    rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2],
      Finset.sum_const, nsmul_eq_mul]
  have hAx : ∑ i ∈ s.filter (fun i => x i = M), x i =
      (s.filter fun i => x i = M).card * M := by
    simpa using hA id
  constructor
  · intro heq
    -- every entry is `0`, `r` or `M`: otherwise the sum lies strictly below the bound
    have hval : ∀ i ∈ s, x i = 0 ∨ x i = r ∨ x i = M := by
      by_contra hcon
      simp only [not_forall, not_or] at hcon
      obtain ⟨j, hj, hj0, hjr, hjM⟩ := hcon
      have hjI : x j ∈ Set.Ioo 0 M :=
        ⟨lt_of_le_of_ne (hx j hj).1 (Ne.symm hj0), lt_of_le_of_ne (hx j hj).2 hjM⟩
      rcases hr0.eq_or_lt with hr0' | hr0'
      · subst hr0'
        have hlt : ∑ i ∈ s, f (x i) < ∑ i ∈ s, (f 0 + (f M - f 0) / (M - 0) * (x i - 0)) :=
          Finset.sum_lt_sum (fun i hi => chord_le hf.convexOn h0 hMm hM (hx i hi))
            ⟨j, hj, chord_lt hf h0 hMm hjI⟩
        have hval' : ∑ i ∈ s, (f 0 + (f M - f 0) / (M - 0) * (x i - 0)) = q * f M + f 0 := by
          simp only [hf0, sub_zero, zero_add]
          rw [← Finset.mul_sum, hsum]; field_simp; ring
        linarith
      · have hlt := Finset.sum_lt_sum
          (fun i hi => le_interpolant hf.convexOn hf0 hr0' hrM (hx i hi))
          ⟨j, hj, lt_interpolant hf hf0 hr0' hrM (hx j hj) hj0 hjr hjM⟩
        have := sum_interpolant_le hf.convexOn hf0 hr0' hrM hx hsum
        linarith
    refine ⟨hval, ?_⟩
    rcases hr0.eq_or_lt with hr0' | hr0'
    · -- `r = 0`: the entries not equal to `M` vanish, so the sum is `M` times their number
      subst hr0'
      have hB : ∑ i ∈ s.filter (fun i => ¬ x i = M), x i = 0 :=
        Finset.sum_eq_zero fun i hi => by
          obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
          rcases hval i hi with h | h | h
          · exact h
          · exact h
          · exact absurd h hiM
      have hcount : ((s.filter fun i => x i = M).card : ℝ) * M = q * M := by
        have := hsplit x
        rw [hAx, hB, hsum] at this
        simpa using this.symm
      exact_mod_cast mul_right_cancel₀ hM.ne' hcount
    · -- `0 < r < M`: `f` agrees with its interpolant at `0`, `r` and `M`, whose slope
      -- increases strictly at `r`
      set a := f r / r with ha
      set c := (f M - f r) / (M - r) with hc
      have hfr' : a * r = f r := div_mul_cancel₀ _ hr0'.ne'
      have hfM' : c * (M - r) = f M - f r := div_mul_cancel₀ _ (sub_pos.2 hrM).ne'
      have hac : a < c := by
        have := hf.slope_strict_mono_adjacent h0 hMm hr0' hrM
        rwa [hf0, sub_zero, sub_zero] at this
      have hfg : ∀ i ∈ s, f (x i) = a * x i + (c - a) * max (x i - r) 0 := fun i hi => by
        rcases hval i hi with h | h | h
        · rw [h, hf0, max_eq_right (by linarith)]; ring
        · rw [h, sub_self, max_self]; linear_combination -hfr'
        · rw [h, max_eq_left (by linarith)]; linear_combination -hfr' - hfM'
      have hmax : ∑ i ∈ s, max (x i - r) 0 = (s.filter fun i => x i = M).card * (M - r) := by
        rw [hsplit, hA (fun y => max (y - r) 0), max_eq_left (by linarith : (0 : ℝ) ≤ M - r)]
        have hB : ∑ i ∈ s.filter (fun i => ¬ x i = M), max (x i - r) 0 = 0 :=
          Finset.sum_eq_zero fun i hi => by
            obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
            rcases hval i hi with h | h | h
            · rw [h]; exact max_eq_right (by linarith)
            · rw [h, sub_self, max_self]
            · exact absurd h hiM
        rw [hB, add_zero]
      have hsumf : ∑ i ∈ s, f (x i) =
          a * (q * M + r) + (c - a) * ((s.filter fun i => x i = M).card * (M - r)) := by
        rw [Finset.sum_congr rfl hfg, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum, hmax]
      have hkey : (c - a) * (M - r) * (((s.filter fun i => x i = M).card : ℝ) - q) = 0 := by
        linear_combination hsumf.symm.trans heq - (1 + (q : ℝ)) * hfr' - (q : ℝ) * hfM'
      have hne : (c - a) * (M - r) ≠ 0 := mul_ne_zero (sub_pos.2 hac).ne' (sub_pos.2 hrM).ne'
      have := (mul_eq_zero.1 hkey).resolve_left hne
      exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨hval, hcard⟩
    -- the entries not equal to `M` are `0` or `r`, and they add up to `r`
    have hB : ∀ i ∈ s.filter (fun i => ¬ x i = M), f (x i) = x i / r * f r := fun i hi => by
      obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
      rcases hval i hi with h | h | h
      · rw [h, hf0, zero_div, zero_mul]
      · rw [h]
        rcases eq_or_ne r 0 with h' | h'
        · rw [h', hf0, mul_zero]
        · rw [div_self h', one_mul]
      · exact absurd h hiM
    have hBx : ∑ i ∈ s.filter (fun i => ¬ x i = M), x i = r := by
      have := hsplit x
      rw [hAx, hcard, hsum] at this
      linarith
    rw [hsplit, hA f, hcard, Finset.sum_congr rfl hB, ← Finset.sum_mul, ← Finset.sum_div, hBx]
    rcases eq_or_ne r 0 with h' | h'
    · rw [h', hf0]; simp
    · rw [div_self h', one_mul]

/-! ### Greedy vectors among sequences -/

namespace MathlibExt.GreedyMajorization

/-- A sum over a sequence that vanishes from `N` on, of a function that vanishes at `0`, is
its sum over `range N`. This is Mathlib's `finsum_eq_sum_of_support_subset` for the finset
`range N`, which contains the support of `g ∘ p`. -/
theorem finsum_comp_eq_sum_range {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0)
    (g : ℝ → ℝ) (hg : g 0 = 0) : ∑ᶠ i, g (p i) = ∑ i ∈ range N, g (p i) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  rw [Function.mem_support] at hi
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra h
  exact hi (by rw [hN i (not_lt.1 h), hg])

/-- A sum over a sequence that vanishes from `N` on is its sum over `range N`. This is
Mathlib's `finsum_eq_sum_of_support_subset` for the finset `range N`, which contains the support
of `p`; the proof takes `g = id` in `finsum_comp_eq_sum_range`. -/
theorem finsum_eq_sum_range {p : ℕ → ℝ} {N : ℕ} (hN : ∀ i, N ≤ i → p i = 0) :
    ∑ᶠ i, p i = ∑ i ∈ range N, p i :=
  finsum_comp_eq_sum_range hN id rfl

/-- A sequence with finite support vanishes from some index on. This is Mathlib's
`Set.Finite.bddAbove` for `Function.support p`: an upper bound `B` of the support gives the index
`B + 1`, also when the support is empty. -/
theorem exists_forall_le_eq_zero_of_support_finite {p : ℕ → ℝ}
    (hfin : (Function.support p).Finite) :
    ∃ N, ∀ i, N ≤ i → p i = 0 := by
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B + 1, fun i hi => ?_⟩
  by_contra h
  have := hB (Function.mem_support.2 h)
  omega

/-- An antitone nonnegative vector, vanishing from `N` on and with sum `q * p 0 + r` over
`range N`, where `0 ≤ r`, whose terms below `N` are `0`, `r` or `p 0` with exactly `q` of them
equal to `p 0 > 0`, is the greedy vector `(p 0, …, p 0, r, 0, …)`. -/
theorem eq_greedy_of_card {p : ℕ → ℝ} {N q : ℕ} {r : ℝ} (hp : ∀ i, 0 ≤ p i)
    (hanti : Antitone p) (hN : ∀ i, N ≤ i → p i = 0) (hsum : ∑ i ∈ range N, p i = q * p 0 + r)
    (hM : 0 < p 0) (hr0 : 0 ≤ r)
    (hval : ∀ i ∈ range N, p i = 0 ∨ p i = r ∨ p i = p 0)
    (hcard : ((range N).filter fun i => p i = p 0).card = q) :
    ∀ i, p i = if i < q then p 0 else if i = q then r else 0 := by
  classical
  have hMi : ∀ i, p i = p 0 → i < N := fun i h => by
    by_contra h'
    rw [hN i (not_lt.1 h')] at h
    exact hM.ne h
  have hdown : ∀ i j, j ≤ i → p i = p 0 → p j = p 0 := fun i j hji h =>
    le_antisymm (hanti (Nat.zero_le j)) (h ▸ hanti hji)
  -- the entries equal to `p 0` are the first `q`
  have hiff : ∀ i, p i = p 0 ↔ i < q := by
    intro i
    constructor
    · intro h
      have hsub : range (i + 1) ⊆ (range N).filter fun j => p j = p 0 := fun j hj => by
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hpj := hdown i j hj' h
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hMi j hpj), hpj⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
    · intro hi
      by_contra h
      have hsub : ((range N).filter fun j => p j = p 0) ⊆ range i := fun j hj => by
        obtain ⟨-, hpj⟩ := Finset.mem_filter.1 hj
        rw [Finset.mem_range]
        by_contra hij
        exact h (hdown j i (not_lt.1 hij) hpj)
      have := Finset.card_le_card hsub
      rw [Finset.card_range, hcard] at this
      omega
  have hqN : q ≤ N := hcard ▸ (Finset.card_filter_le _ _).trans (Finset.card_range N).le
  have hrest : ∀ i, q ≤ i → p i = 0 ∨ p i = r := fun i hi => by
    by_cases hiN : i < N
    · rcases hval i (Finset.mem_range.2 hiN) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd ((hiff i).1 h) (not_lt.2 hi)
    · exact Or.inl (hN i (not_lt.1 hiN))
  -- the entries from `q` on add up to `r`
  have hIco : ∑ i ∈ Finset.Ico q N, p i = r := by
    have h1 := Finset.sum_range_add_sum_Ico p hqN
    have h2 : ∑ i ∈ range q, p i = q * p 0 := by
      rw [Finset.sum_congr rfl fun i hi => (hiff i).2 (Finset.mem_range.1 hi)]
      simp
    rw [h2, hsum] at h1
    linarith
  intro i
  rcases lt_trichotomy i q with hi | hi | hi
  · rw [ite_eq_left hi]; exact (hiff i).2 hi
  · subst hi
    rw [ite_eq_right (lt_irrefl i), ite_eq_left rfl]
    rcases hrest i le_rfl with h | h
    · -- every later entry then vanishes, so `r = 0`
      have hz : ∑ j ∈ Finset.Ico i N, p j = 0 :=
        Finset.sum_eq_zero fun j hj => le_antisymm
          (h ▸ hanti (Finset.mem_Ico.1 hj).1) (hp j)
      rw [h]; linarith
    · exact h
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases hrest i hi.le with h | h
    · exact h
    · rcases hr0.eq_or_lt with hr | hr
      · rw [h, hr]
      · -- a second entry `r` would make the entries from `q` on add up to at least `2 * r`
        exfalso
        have hiN : i < N := by
          by_contra hiN
          rw [hN i (not_lt.1 hiN)] at h
          exact hr.ne h
        have hpq : r ≤ p q := h ▸ hanti hi.le
        have hpair : p q + p i ≤ ∑ j ∈ Finset.Ico q N, p j := by
          rw [← Finset.sum_pair (f := p) (by omega : q ≠ i)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro j hj
              simp only [Finset.mem_insert, Finset.mem_singleton] at hj
              rcases hj with rfl | rfl
              · exact Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
              · exact Finset.mem_Ico.2 ⟨hi.le, hiN⟩)
            (fun j _ _ => hp j)
        linarith

end MathlibExt.GreedyMajorization
