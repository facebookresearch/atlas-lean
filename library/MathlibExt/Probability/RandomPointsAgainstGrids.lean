/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.GraphInfluenceModels
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import MathlibExt.Topology.MetricSpace.BoxCoveringNumbers

/-!
# Random points against grids

Some $d$ numbers must be chosen in $[0, 1]$, and only $n$ trials of the score are possible. One can
try a grid with $m$ values of each number, so $n = m^d$, or $n$ independent uniform random points.
Often only one of the $d$ numbers matters, and nobody knows which one. Which choice is better?

* `nearest_point_on_interval`, on one number: for $n \ge 1$ the mean distance from $x \in [0, 1]$ to
  the nearest of $n$ independent uniform points is $(1 + |1 - 2x|^{n+1})/(2(n + 1)) \le 1/(n + 1)$,
  while any $m \ge 1$ numbers leave a point of $[0, 1]$ at distance at least $1/(2m)$, and the $m$
  midpoints come within $1/(2m)$ of every point of $[0, 1]$.
* `random_points_against_grids`, on $d$ numbers: when the score depends on one unknown number
  through a $1$-Lipschitz function, $n \ge 1$ random points lose at most $1/(n + 1)$ on average,
  every grid with $m \ge 1$ values of each number loses at least $1/(2m)$ for some score, and the
  $n$ points of the diagonal of midpoints, with all coordinates equal to $(2k + 1)/(2n)$, lose at
  most $1/(2n)$ for every score. For the scores that are $1$-Lipschitz in all the numbers for the
  maximum distance, the midpoint grid with $m$ values of each number loses at most $1/(2m)$, and
  every set of fewer than $(m + 1)^d$ points loses at least $1/(2m)$ for some score.

**Reading.** With $n = m^d$ trials, $m, d \ge 1$, every product grid with $m$ values per coordinate
loses at least $1/(2m)$ for some $1$-Lipschitz score of one coordinate, while independent uniform
points lose at most $1/(n + 1)$ on average for every such score. The comparison is with product
grids, not with every fixed choice of points: the diagonal of midpoints, with $n \ge 1$ points, has
the worst-case guarantee $1/(2n)$ for the scores of one coordinate, and for $n = m^d$ with $m, d \ge
1$ this is at most both the bound $1/(n + 1)$ for random points and the guarantee $1/(2m)$ of the
midpoint grid (proved in the tests). When all the numbers matter, no set of fewer than $(m + 1)^d$
points beats the midpoint grid of $m^d$ points in the worst case, for $m \ge 1$. Nothing is claimed
on adaptive search, on noisy evaluations or on several important numbers.

## Implementation notes

The uniform law on $[0, 1]^\iota$ is `uniformCoordinates`; the $n$ random points of $[0, 1]^d$ have
the law `Measure.pi fun _ : Fin n => uniformCoordinates (Fin d)`. The distance on `Fin d → ℝ` is the
maximum distance. A score that is $1$-Lipschitz on $[0, 1]$ only extends to the whole line with the
same constant, by Mathlib's `LipschitzOnWith.extend_real`, so the theorems assume it on the whole
line. The empty infimum and supremum of real numbers are $0$, which is why $n \ge 1$ is assumed
where the nearest or the best point is used. The lower bound for all the numbers comes from the
exact covering numbers of boxes in the maximum distance, `BoxCoveringNumbers.box_counts`.

## References

* Arman, Bondarenko and Prymak, arXiv:2404.00547v1, introduction (not read; unverified), for the
  covering of the cube by translates of its interior
* J. Bergstra and Y. Bengio, *Random Search for Hyper-Parameter Optimization*, Journal of Machine
  Learning Research 13, 2012 (not read; unverified), for random search against grid search
-/

@[expose] public section

namespace MathlibExt.Probability.RandomPointsAgainstGrids

open MeasureTheory Set Filter MathlibExt.GameTheory.GraphInfluenceModels

/-! ### One number -/

-- The uniform law on `[0, 1]` is a probability law.
private theorem isProbabilityMeasure_unit :
    IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

-- A number below the infimum of finitely many numbers is below each of them.
private theorem lt_iInf_iff {n : ℕ} (hn : 1 ≤ n) {t : ℝ} {f : Fin n → ℝ} :
    t < ⨅ j, f j ↔ ∀ j, t < f j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · exact fun h j => h.trans_le (ciInf_le (Finite.bddBelow_range f) j)
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := f)
    rw [← hj]
    exact h j

-- The points of `[0, 1]` at distance more than `t > 0` from `x ∈ [0, 1]` have length
-- `max (x - t) 0 + max (1 - x - t) 0`.
private theorem unit_far (x : ℝ) {t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (ht : 0 < t) :
    volume.restrict (Icc (0 : ℝ) 1) {v | t < |x - v|} =
      ENNReal.ofReal (max (x - t) 0 + max (1 - x - t) 0) := by
  have hm : MeasurableSet {v : ℝ | t < |x - v|} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.restrict_apply hm]
  have hset : {v : ℝ | t < |x - v|} ∩ Icc 0 1 = Ico 0 (x - t) ∪ Ioc (x + t) 1 := by
    ext v
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc, lt_abs]
    constructor
    · rintro ⟨h | h, h0, h1⟩
      · left; exact ⟨h0, by linarith⟩
      · right; exact ⟨by linarith, h1⟩
    · rintro (⟨h0, h⟩ | ⟨h, h1⟩)
      · exact ⟨Or.inl (by linarith), h0, by linarith [hx.2]⟩
      · exact ⟨Or.inr (by linarith), by linarith [hx.1], h1⟩
  rw [hset, measure_union (by
      rw [Set.disjoint_left]
      intro v hv hv'
      linarith [hv.2, hv'.1]) measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
  congr 1
  · rw [show x - t - 0 = x - t by ring]
    rcases le_total (x - t) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h, max_eq_right h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  · rcases le_total (1 - x - t) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos (by linarith), max_eq_right h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
      ring_nf

-- The integral over `t > 0` of `(max (a - t) 0 + max (b - t) 0) ^ n` for `0 ≤ a ≤ b`,
-- `a + b = 1` and `n ≥ 1`.
private theorem integral_tail {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hsum : a + b = 1) {n : ℕ}
    (hn : 1 ≤ n) :
    IntegrableOn (fun t => (max (a - t) 0 + max (b - t) 0) ^ n) (Ioi 0) ∧
    ∫ t in Ioi 0, (max (a - t) 0 + max (b - t) 0) ^ n =
      (1 + (b - a) ^ (n + 1)) / (2 * (n + 1)) := by
  set h : ℝ → ℝ := fun t => (max (a - t) 0 + max (b - t) 0) ^ n with hh
  have hcont : Continuous h := by fun_prop
  have hb : 0 ≤ b := by linarith
  have hzero : ∀ t ∈ Ioi b, h t = 0 := fun t ht => by
    have ht' : b < t := ht
    simp only [hh, max_eq_right (by linarith : a - t ≤ 0), max_eq_right (by linarith : b - t ≤ 0),
      add_zero]
    exact zero_pow (by omega)
  have hint1 : IntegrableOn h (Ioc 0 b) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn h (Ioi b) :=
    (integrableOn_zero (s := Ioi b)).congr_fun (fun t ht => (hzero t ht).symm) measurableSet_Ioi
  refine ⟨by rw [← Ioc_union_Ioi_eq_Ioi hb]; exact hint1.union hint2, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      (fun t ht => hzero t (by
        have h1 : 0 < t := ht.1
        have h2 : ¬ (0 < t ∧ t ≤ b) := ht.2
        rw [mem_Ioi]
        by_contra hc
        exact h2 ⟨h1, not_lt.1 hc⟩)),
    ← intervalIntegral.integral_of_le hb,
    ← intervalIntegral.integral_add_adjacent_intervals (b := a) (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
  have e1 : ∫ t in (0 : ℝ)..a, h t = ∫ t in (0 : ℝ)..a, (1 - 2 * t) ^ n := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le ha] at ht
    simp only [hh, max_eq_left (by linarith [ht.2] : 0 ≤ a - t),
      max_eq_left (by linarith [ht.2] : 0 ≤ b - t)]
    congr 1
    linarith
  have e2 : ∫ t in a..b, h t = ∫ t in a..b, (b - t) ^ n := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    simp only [hh, max_eq_right (by linarith [ht.1] : a - t ≤ 0),
      max_eq_left (by linarith [ht.2] : 0 ≤ b - t), zero_add]
  have f1 : ∫ t in (0 : ℝ)..a, (1 - 2 * t) ^ n =
      (fun t : ℝ => -(1 - 2 * t) ^ (n + 1) / (2 * (n + 1))) a -
        (fun t : ℝ => -(1 - 2 * t) ^ (n + 1) / (2 * (n + 1))) 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(1 - 2 * t) ^ (n + 1) / (2 * (n + 1))) (fun t _ => ?_)
      ((by fun_prop : Continuous fun t : ℝ => (1 - 2 * t) ^ n).intervalIntegrable _ _)
    have hd := ((((hasDerivAt_id t).const_mul 2).const_sub 1).pow (n + 1)).neg.div_const
      (2 * ((n : ℝ) + 1))
    convert hd using 1
    · funext x
      rfl
    · simp only [Nat.add_sub_cancel, id]
      push_cast
      field_simp
  have f2 : ∫ t in a..b, (b - t) ^ n =
      (fun t : ℝ => -(b - t) ^ (n + 1) / (n + 1)) b -
        (fun t : ℝ => -(b - t) ^ (n + 1) / (n + 1)) a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -(b - t) ^ (n + 1) / (n + 1)) (fun t _ => ?_)
      ((by fun_prop : Continuous fun t : ℝ => (b - t) ^ n).intervalIntegrable _ _)
    have hd := (((hasDerivAt_id t).const_sub b).pow (n + 1)).neg.div_const ((n : ℝ) + 1)
    convert hd using 1
    · funext x
      rfl
    · simp only [Nat.add_sub_cancel, id]
      push_cast
      field_simp
  rw [e1, e2, f1, f2]
  have h1a : 1 - 2 * a = b - a := by linarith
  beta_reduce
  rw [h1a, show b - b = 0 by ring, zero_pow (Nat.succ_ne_zero n)]
  field_simp
  ring

-- The mean distance from `x ∈ [0, 1]` to the nearest of `n ≥ 1` uniform points of `[0, 1]`.
private theorem integral_nearest {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ u, ⨅ j, |x - u j| ∂(uniformCoordinates (Fin n)) =
      (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hFm : Measurable fun u : Fin n → ℝ => ⨅ j, |x - u j| :=
    Measurable.iInf fun j => by fun_prop
  have hF0 : ∀ u : Fin n → ℝ, 0 ≤ ⨅ j, |x - u j| := fun u => le_ciInf fun j => abs_nonneg _
  have hmax : ∀ t, max (x - t) 0 + max (1 - x - t) 0 =
      max (min x (1 - x) - t) 0 + max (max x (1 - x) - t) 0 := fun t => by
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  have htail : EqOn (fun t => uniformCoordinates (Fin n) {u | t < ⨅ j, |x - u j|})
      (fun t => ENNReal.ofReal ((max (min x (1 - x) - t) 0 + max (max x (1 - x) - t) 0) ^ n))
      (Ioi 0) := by
    intro t ht
    have hset : {u : Fin n → ℝ | t < ⨅ j, |x - u j|} = univ.pi fun _ => {v | t < |x - v|} := by
      ext u
      simp only [mem_ofPred_eq, mem_univ_pi]
      exact lt_iInf_iff hn
    simp only [hset, uniformCoordinates, Measure.pi_pi, unit_far x hx ht, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← ENNReal.ofReal_pow (by positivity), hmax]
  obtain ⟨hI, hval⟩ := integral_tail (a := min x (1 - x)) (b := max x (1 - x))
    (le_min hx.1 (by linarith [hx.2])) min_le_max (by rw [min_add_max]; ring) hn
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable,
    lintegral_eq_lintegral_meas_lt _ (Eventually.of_forall hF0) hFm.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioi htail,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun t => by positivity), hval,
    ENNReal.toReal_ofReal (div_nonneg (add_nonneg zero_le_one
      (pow_nonneg (by linarith [min_le_max (a := x) (b := 1 - x)]) _)) (by positivity)),
    max_sub_min_eq_abs,
    show 1 - x - x = 1 - 2 * x by ring]

-- Some point of `[0, 1]` is at distance at least `1/(2m)` from each of `m` given numbers.
private theorem exists_far (m : ℕ) (a : Fin m → ℝ) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∀ i, 1 / (2 * m) ≤ |x - a i| := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun i => i.elim0⟩
  by_contra h
  push Not at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmem : ∀ j : Fin (m + 1), (j : ℝ) / m ∈ Icc (0 : ℝ) 1 := fun j => by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hm']
    exact_mod_cast Nat.lt_succ_iff.1 j.2
  choose f hf using fun j : Fin (m + 1) => h _ (hmem j)
  obtain ⟨j, j', hne, hjj⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have h1 := hf j
  have h2 := hf j'
  rw [hjj] at h1
  have hlt : |(j : ℝ) / m - j' / m| < 1 / m := by
    calc |(j : ℝ) / m - j' / m| ≤ |(j : ℝ) / m - a (f j')| + |a (f j') - j' / m| :=
          abs_sub_le _ _ _
      _ = |(j : ℝ) / m - a (f j')| + |(j' : ℝ) / m - a (f j')| := by
          rw [abs_sub_comm (a (f j'))]
      _ < 1 / (2 * m) + 1 / (2 * m) := add_lt_add h1 h2
      _ = 1 / m := by field_simp; ring
  rw [div_sub_div_same, abs_div, abs_of_pos hm', div_lt_div_iff_of_pos_right hm'] at hlt
  have : (j : ℕ) = j' := by
    have h3 : |((j : ℕ) : ℝ) - ((j' : ℕ) : ℝ)| < 1 := hlt
    rw [abs_lt] at h3
    have h4 : (j : ℤ) - j' < 1 := by exact_mod_cast h3.2
    have h5 : -1 < (j : ℤ) - j' := by exact_mod_cast h3.1
    omega
  exact hne (Fin.ext this)

-- Every point of `[0, 1]` is within `1/(2m)` of one of the midpoints `(2i + 1)/(2m)`.
private theorem exists_midpoint {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i : Fin m, |x - (2 * i + 1) / (2 * m)| ≤ 1 / (2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨⟨min ⌊x * m⌋₊ (m - 1), by omega⟩, ?_⟩
  have hlo : ((min ⌊x * m⌋₊ (m - 1) : ℕ) : ℝ) ≤ x * m := by
    calc ((min ⌊x * m⌋₊ (m - 1) : ℕ) : ℝ) ≤ (⌊x * m⌋₊ : ℝ) := by exact_mod_cast min_le_left _ _
      _ ≤ x * m := Nat.floor_le (by positivity [hx.1])
  have hhi : x * m ≤ ((min ⌊x * m⌋₊ (m - 1) : ℕ) : ℝ) + 1 := by
    rcases le_total ⌊x * m⌋₊ (m - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_right h, Nat.cast_sub (by omega), Nat.cast_one]
      nlinarith [hx.2]
  set k : ℕ := min ⌊x * m⌋₊ (m - 1) with hk
  have hkey : x - (2 * (k : ℝ) + 1) / (2 * m) = (2 * (x * m) - 2 * k - 1) / (2 * m) := by
    field_simp
    ring
  rw [hkey, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * m),
    div_le_div_iff_of_pos_right (by positivity), abs_le]
  constructor <;> linarith

-- Bounds on `(1 + |1 - 2x|^(n + 1))/(2(n + 1))` for `x ∈ [0, 1]`, with the cases of equality.
private theorem bounds_nearest (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 / (2 * (n + 1)) ≤ (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) ∧
    (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) ≤ 1 / (n + 1) ∧
    ((1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) = 1 / (n + 1) ↔ x = 0 ∨ x = 1) ∧
    ((1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) = 1 / (2 * (n + 1)) ↔ x = 1 / 2) := by
  have h0 : 0 ≤ |1 - 2 * x| := abs_nonneg _
  have h1 : |1 - 2 * x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hp0 : 0 ≤ |1 - 2 * x| ^ (n + 1) := pow_nonneg h0 _
  have hp1 : |1 - 2 * x| ^ (n + 1) ≤ 1 := pow_le_one₀ h0 h1
  have hpos : (0 : ℝ) < 2 * (n + 1) := by positivity
  have htwo : (1 : ℝ) / (n + 1) = 2 / (2 * (n + 1)) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_le_div_iff_of_pos_right hpos]
    linarith
  · rw [htwo, div_le_div_iff_of_pos_right hpos]
    linarith
  · rw [htwo, div_left_inj₀ hpos.ne']
    constructor
    · intro h
      have h' : |1 - 2 * x| ^ (n + 1) = 1 := by linarith
      rw [pow_eq_one_iff_of_nonneg h0 (by omega), abs_eq zero_le_one] at h'
      rcases h' with h' | h'
      · left; linarith
      · right; linarith
    · rintro (rfl | rfl) <;> norm_num
  · rw [div_left_inj₀ hpos.ne']
    constructor
    · intro h
      have h' : |1 - 2 * x| ^ (n + 1) = 0 := by linarith
      rw [pow_eq_zero_iff (by omega), abs_eq_zero] at h'
      linarith
    · rintro rfl
      norm_num

/-- **For $n \ge 1$ independent uniform points of $[0, 1]$, the mean distance from $x \in [0, 1]$ to
the nearest one is $(1 + |1 - 2x|^{n+1})/(2(n + 1))$, which lies between $1/(2(n + 1))$ and
$1/(n + 1)$; any $m \ge 1$ numbers leave a point of $[0, 1]$ at distance at least $1/(2m)$ from all
of them, while the $m$ midpoints $(2i + 1)/(2m)$ come within $1/(2m)$ of every point of $[0, 1]$.**
Let $x \in [0, 1]$. Then:

1. for $n \ge 1$ independent random numbers $U_1, \dots, U_n$, each uniform on $[0, 1]$, the mean of
   $\min_j |x - U_j|$ is $(1 + |1 - 2x|^{n+1})/(2(n + 1))$;
2. for every $n \ge 0$,
   $\frac{1}{2(n + 1)} \le \frac{1 + |1 - 2x|^{n+1}}{2(n + 1)} \le \frac{1}{n + 1}$, with equality
   on the right exactly when $x = 0$ or $x = 1$, and on the left exactly when $x = 1/2$;
3. for every $m \ge 1$ and real numbers $a_0, \dots, a_{m-1}$, some $y \in [0, 1]$ satisfies
   $|y - a_i| \ge 1/(2m)$ for every $i$;
4. for every $m \ge 1$, some $i \in \{0, \dots, m - 1\}$ satisfies $|x - (2i + 1)/(2m)| \le 1/(2m)$.

Source: derived here. Random search against grid search for hyper-parameters is the subject of J.
Bergstra and Y. Bengio, *Random Search for Hyper-Parameter Optimization*, Journal of Machine
Learning Research 13, 2012 (not read; unverified). -/
theorem nearest_point_on_interval :
    (∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ u, ⨅ j, |x - u j| ∂(uniformCoordinates (Fin n)) =
        (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1))) ∧
    (∀ (n : ℕ), ∀ x ∈ Icc (0 : ℝ) 1,
      1 / (2 * (n + 1)) ≤ (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) ∧
      (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) ≤ 1 / (n + 1) ∧
      ((1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) = 1 / (n + 1) ↔ x = 0 ∨ x = 1) ∧
      ((1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) = 1 / (2 * (n + 1)) ↔ x = 1 / 2)) ∧
    (∀ (m : ℕ) (a : Fin m → ℝ), ∃ x ∈ Icc (0 : ℝ) 1, ∀ i, 1 / (2 * m) ≤ |x - a i|) ∧
    (∀ {m : ℕ}, 0 < m → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ i : Fin m, |x - (2 * i + 1) / (2 * m)| ≤ 1 / (2 * m)) := by
  exact ⟨fun hn x hx => integral_nearest hn hx, fun n x hx => bounds_nearest n hx, exists_far,
    fun hm x hx => exists_midpoint hm hx⟩

/-! ### Several numbers -/

-- The `i`-th coordinates of `n` independent uniform points of `[0, 1]^d` are `n` independent
-- uniform numbers.
private theorem measurePreserving_coordinate {n d : ℕ} (i : Fin d) :
    MeasurePreserving (fun (u : Fin n → Fin d → ℝ) (j : Fin n) => u j i)
      (Measure.pi fun _ : Fin n => uniformCoordinates (Fin d)) (uniformCoordinates (Fin n)) := by
  have := isProbabilityMeasure_unit
  exact measurePreserving_pi _ _ fun _ =>
    measurePreserving_eval (μ := fun _ : Fin d => volume.restrict (Icc (0 : ℝ) 1)) i

-- The distance to the nearest of `n ≥ 1` uniform points is integrable.
private theorem integrable_nearest {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun v : Fin n → ℝ => ⨅ j, |x - v j|) (uniformCoordinates (Fin n)) := by
  have := isProbabilityMeasure_unit
  have : IsProbabilityMeasure (uniformCoordinates (Fin n)) := ⟨uniformCoordinates_univ _⟩
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hae : ∀ᵐ v ∂(Measure.pi fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)),
      v ⟨0, hn⟩ ∈ Icc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1))
      ⟨0, hn⟩).ae (ae_restrict_mem measurableSet_Icc)
  refine Integrable.of_mem_Icc 0 1 (Measurable.iInf fun j => by fun_prop).aemeasurable ?_
  filter_upwards [hae] with v hv
  refine ⟨le_ciInf fun j => abs_nonneg _, (ciInf_le (Finite.bddBelow_range _) ⟨0, hn⟩).trans ?_⟩
  rw [abs_le]
  constructor <;> linarith [hv.1, hv.2, hx.1, hx.2]

/-- **For $d, m, n \ge 1$ and scores that are $1$-Lipschitz functions of one unknown coordinate, $n$
independent uniform points of $[0, 1]^d$ lose at most $1/(n + 1)$ on average, every grid with $m$
values per coordinate loses at least $1/(2m)$ for some such score, and the $n$ diagonal midpoints
lose at most $1/(2n)$ for every such score. For scores that are $1$-Lipschitz for the maximum
distance, the midpoint grid loses at most $1/(2m)$, and for any fewer than $(m + 1)^d$ points some
such score is at least $1/(2m)$ higher at a point of the cube than at each of the given points.**
Points of $\mathbb{R}^d$ are written $y = (y_1, \dots, y_d)$. A score of the $d$ numbers that
depends on the $i$-th one only is $y \mapsto g(y_i)$, with $g : \mathbb{R} \to \mathbb{R}$ such that
$|g(s) - g(t)| \le |s - t|$ for all $s, t$. The coordinate $i$ is not known to whoever chooses the
points, so the points do not depend on $i$ or $g$. Then:

1. for $n \ge 1$ independent random points $Y^1, \dots, Y^n$, each uniform on $[0, 1]^d$, every $i$,
   every such $g$ and every $x \in [0, 1]$, the mean of $g(x) - \max_j g(Y^j_i)$ is at most
   $1/(n + 1)$;
2. for every grid $A_1 \times \dots \times A_d$, where each $A_j$ consists of $m \ge 1$ real
   numbers, and every $i$, there are such a $g$, which may depend on the grid and on $i$, and some
   $x \in [0, 1]$ with $g(x) - g(y_i) \ge 1/(2m)$ for every point $y$ of the grid;
3. for $n \ge 1$, let $D_k$ be the point of $\mathbb{R}^d$ with all coordinates equal to
   $(2k + 1)/(2n)$, for $k = 0, \dots, n - 1$; for every $i$, every such $g$ and every
   $x \in [0, 1]$, some $k$ satisfies $g(x) - g((D_k)_i) \le 1/(2n)$;
4. for every $m \ge 1$, every $f : \mathbb{R}^d \to \mathbb{R}$ such that
   $|f(y) - f(z)| \le \max_j |y_j - z_j|$ for all $y, z$, and every $x \in [0, 1]^d$, some point $p$
   of the midpoint grid, with coordinates $p_j = (2k_j + 1)/(2m)$ and $k_j \in \{0, \dots, m - 1\}$,
   satisfies $f(x) - f(p) \le 1/(2m)$;
5. for every $m \ge 1$ and every $n < (m + 1)^d$ points $P_1, \dots, P_n$ of $\mathbb{R}^d$, some
   such $f$ and some $x \in [0, 1]^d$ satisfy $f(x) - f(P_k) \ge 1/(2m)$ for every $k$.

Source: J. Bergstra and Y. Bengio, *Random Search for Hyper-Parameter Optimization*, Journal of
Machine Learning Research 13, 2012 (not read; unverified), explain why random search can try more
distinct values of a relevant coordinate than a product grid. For the covering bound underlying item
5 when $m = 1$, the cube $[-1, 1]^d$ needs at least $2^d$ translates of its interior: Arman,
Bondarenko and Prymak, arXiv:2404.00547v1, introduction (not read; unverified). Derived here: the
bounds in items 1–4 and the deduction of item 5 from the covering numbers of boxes for the maximum
distance. -/
theorem random_points_against_grids :
    (∀ {n d : ℕ}, 1 ≤ n → ∀ (i : Fin d) (g : ℝ → ℝ), LipschitzWith 1 g → ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ u, (g x - ⨆ j, g (u j i)) ∂(Measure.pi fun _ : Fin n => uniformCoordinates (Fin d)) ≤
        1 / (n + 1)) ∧
    (∀ {d m : ℕ} (A : Fin d → Fin m → ℝ) (i : Fin d), ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      ∃ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ univ.pi fun j => range (A j), 1 / (2 * m) ≤ g x - g (y i)) ∧
    (∀ {n d : ℕ}, 0 < n → ∀ (i : Fin d) (g : ℝ → ℝ), LipschitzWith 1 g → ∀ x ∈ Icc (0 : ℝ) 1,
      ∃ k : Fin n, g x - g ((fun _ : Fin d => (2 * (k : ℝ) + 1) / (2 * n)) i) ≤ 1 / (2 * n)) ∧
    (∀ {d m : ℕ}, 0 < m → ∀ f : (Fin d → ℝ) → ℝ, LipschitzWith 1 f →
      ∀ x ∈ Icc (0 : Fin d → ℝ) 1,
        ∃ k : Fin d → Fin m, f x - f (fun j => (2 * k j + 1) / (2 * m)) ≤ 1 / (2 * m)) ∧
    (∀ {d m n : ℕ}, n < (m + 1) ^ d → ∀ P : Fin n → Fin d → ℝ, ∃ f : (Fin d → ℝ) → ℝ,
      LipschitzWith 1 f ∧ ∃ x ∈ Icc (0 : Fin d → ℝ) 1, ∀ k, 1 / (2 * m) ≤ f x - f (P k)) := by
  refine ⟨fun {n d} hn i g hg x hx => ?_, fun {d m} A i => ?_, fun {n d} hn i g hg x hx => ?_,
    fun {d m} hm f hf x hx => ?_, fun {d m n} hlt P => ?_⟩
  · -- random points, one number matters
    have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hφ := measurePreserving_coordinate (n := n) i
    have hFm : Measurable fun v : Fin n → ℝ => ⨅ j, |x - v j| :=
      Measurable.iInf fun j => by fun_prop
    have hcomp : ∫ u, (⨅ j, |x - u j i|) ∂(Measure.pi fun _ : Fin n => uniformCoordinates (Fin d))
        = ∫ v, (⨅ j, |x - v j|) ∂(uniformCoordinates (Fin n)) := by
      have h := integral_map (f := fun v : Fin n → ℝ => ⨅ j, |x - v j|) hφ.aemeasurable
        hFm.aestronglyMeasurable
      rw [hφ.map_eq] at h
      exact h.symm
    have hint : Integrable (fun u : Fin n → Fin d → ℝ => ⨅ j, |x - u j i|)
        (Measure.pi fun _ : Fin n => uniformCoordinates (Fin d)) :=
      (hφ.integrable_comp hFm.aestronglyMeasurable).2 (integrable_nearest hn hx)
    have hpt : ∀ u : Fin n → Fin d → ℝ, g x - ⨆ j, g (u j i) ≤ ⨅ j, |x - u j i| := fun u => by
      refine le_ciInf fun j => ?_
      have h1 : g (u j i) ≤ ⨆ j, g (u j i) :=
        le_ciSup (f := fun j => g (u j i)) (Finite.bddAbove_range _) j
      have h2 := hg.dist_le_mul x (u j i)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h2
      linarith [le_abs_self (g x - g (u j i))]
    calc ∫ u, (g x - ⨆ j, g (u j i)) ∂(Measure.pi fun _ : Fin n => uniformCoordinates (Fin d))
        ≤ ∫ u, (⨅ j, |x - u j i|) ∂(Measure.pi fun _ : Fin n => uniformCoordinates (Fin d)) := by
          by_cases h : Integrable (fun u : Fin n → Fin d → ℝ => g x - ⨆ j, g (u j i))
            (Measure.pi fun _ : Fin n => uniformCoordinates (Fin d))
          · exact integral_mono h hint hpt
          · rw [integral_undef h]
            exact integral_nonneg fun u => le_ciInf fun j => abs_nonneg _
      _ = (1 + |1 - 2 * x| ^ (n + 1)) / (2 * (n + 1)) := by rw [hcomp, integral_nearest hn hx]
      _ ≤ 1 / (n + 1) := (bounds_nearest n hx).2.1
  · -- any grid, one number matters
    obtain ⟨x, hx, hfar⟩ := exists_far m (A i)
    refine ⟨fun y => -|y - x|, LipschitzWith.of_dist_le_mul fun y z => ?_, x, hx, fun y hy => ?_⟩
    · simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show -|y - x| - -|z - x| = |z - x| - |y - x| by ring]
      have h := abs_abs_sub_abs_le_abs_sub (z - x) (y - x)
      rw [show z - x - (y - x) = z - y by ring, abs_sub_comm z y] at h
      exact h
    · obtain ⟨k, hk⟩ := hy i (mem_univ i)
      rw [show -|x - x| - -|y i - x| = |y i - x| by simp, ← hk, abs_sub_comm]
      exact hfar k
  · -- the diagonal of midpoints, one number matters
    obtain ⟨k, hk⟩ := exists_midpoint hn hx
    refine ⟨k, ?_⟩
    have h := hg.dist_le_mul x ((2 * (k : ℝ) + 1) / (2 * n))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    linarith [le_abs_self (g x - g ((2 * (k : ℝ) + 1) / (2 * n)))]
  · -- the midpoint grid, all numbers matter
    have hxj : ∀ j, x j ∈ Icc (0 : ℝ) 1 := fun j => ⟨hx.1 j, hx.2 j⟩
    choose k hk using fun j => exists_midpoint hm (hxj j)
    refine ⟨k, ?_⟩
    have hdist : dist x (fun j => (2 * (k j : ℝ) + 1) / (2 * m)) ≤ 1 / (2 * m) :=
      (dist_pi_le_iff (by positivity)).2 fun j => by rw [Real.dist_eq]; exact hk j
    have h := hf.dist_le_mul x (fun j => (2 * (k j : ℝ) + 1) / (2 * m))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    linarith [le_abs_self (f x - f fun j => (2 * (k j : ℝ) + 1) / (2 * m))]
  · -- any points, all numbers matter
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, 0, ⟨le_rfl, zero_le_one⟩,
        fun k => k.elim0⟩
    have hKne : (Icc (0 : Fin d → ℝ) 1).Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    obtain ⟨x, hxK, hmax⟩ := isCompact_Icc.exists_isMaxOn hKne
      (Metric.continuous_infDist_pt (range P)).continuousOn
    set M := Metric.infDist x (range P) with hMdef
    have hPne : (range P).Nonempty := ⟨P ⟨0, hn⟩, mem_range_self _⟩
    have hcover : Icc (0 : Fin d → ℝ) 1 ⊆ ⋃ k, Metric.closedBall (P k) M := by
      intro y hy
      obtain ⟨z, hz, hzd⟩ := (finite_range P).isCompact.exists_infDist_eq_dist hPne y
      obtain ⟨k, rfl⟩ := hz
      refine mem_iUnion.2 ⟨k, ?_⟩
      rw [Metric.mem_closedBall, ← hzd]
      exact isMaxOn_iff.1 hmax y hy
    have hm : 1 ≤ m := by
      by_contra h
      rw [show m = 0 by omega, zero_add, one_pow] at hlt
      omega
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hbound : 1 / (2 * m) ≤ M := by
      by_contra hcon
      push Not at hcon
      set r : ℝ := (M + 1 / (2 * m)) / 2 with hrdef
      have hM0 : 0 ≤ M := Metric.infDist_nonneg
      have hpos : 0 < 1 / (2 * (m : ℝ)) := by positivity
      have hr0 : 0 < r := by linarith
      have hMr : M ≤ r := by linarith
      have hr1 : r < 1 / (2 * m) := by linarith
      have hrr : (0 : NNReal) < ⟨r, hr0.le⟩ := by exact_mod_cast hr0
      have hcov : Metric.IsCover ⟨r, hr0.le⟩ (Icc (0 : Fin d → ℝ) 1) (range P) := by
        refine Metric.isCover_iff_subset_iUnion_closedBall.mpr fun y hy => ?_
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hcover hy)
        exact mem_iUnion₂.mpr ⟨P k, mem_range_self k, Metric.closedBall_subset_closedBall hMr hk⟩
      have hb := (BoxCoveringNumbers.box_counts (ι := Fin d) (l := 0) (u := 1) zero_le_one
        hrr).2.1
      have h1 := hcov.externalCoveringNumber_le_encard
      rw [hb] at h1
      have h2 : (range P).encard ≤ n := by
        rw [← image_univ]
        refine (encard_image_le _ _).trans ?_
        simp [encard_univ]
      have h3 : (∏ _i : Fin d, max 1 ⌈(1 - 0 : ℝ) / (2 * r)⌉₊) ≤ n := by
        have := h1.trans h2
        simp only [Pi.one_apply, Pi.zero_apply] at this
        exact_mod_cast this
      have h4 : m + 1 ≤ ⌈(1 - 0 : ℝ) / (2 * r)⌉₊ := by
        refine Nat.lt_ceil.2 ?_
        rw [show (1 - 0 : ℝ) = 1 by norm_num, lt_div_iff₀ (by positivity)]
        rw [lt_div_iff₀ (by positivity)] at hr1
        linarith
      have h5 : (m + 1) ^ d ≤ ∏ _i : Fin d, max 1 ⌈(1 - 0 : ℝ) / (2 * r)⌉₊ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact Nat.pow_le_pow_left (h4.trans (le_max_right _ _)) d
      omega
    refine ⟨fun y => -dist y x, LipschitzWith.of_dist_le_mul fun y z => ?_, x, hxK, fun k => ?_⟩
    · simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      rw [show -dist y x - -dist z x = dist z x - dist y x by ring, abs_sub_comm]
      exact abs_dist_sub_le y z x
    · simp only [dist_self, neg_zero, zero_sub, neg_neg]
      calc 1 / (2 * (m : ℝ)) ≤ M := hbound
        _ ≤ dist x (P k) := Metric.infDist_le_dist_of_mem (mem_range_self k)
        _ = dist (P k) x := dist_comm _ _

end MathlibExt.Probability.RandomPointsAgainstGrids
