/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fisher separability of random points in a ball

Let $(\cdot, \cdot)$ be the standard inner product and $\alpha > 0$. A point $x$ is
*Fisher-separable* from a finite set $Y$ with threshold $\alpha$ if $(x, y) \le \alpha (x, x)$ for
every $y \in Y$, and a finite set is Fisher-separable if each of its points is Fisher-separable from
the others. A point $x$ is not Fisher-separable from $y$ exactly when it lies in the open ball of
centre $y/(2\alpha)$ and radius $\lVert y \rVert/(2\alpha)$.

In $\mathbb R^n$, $n \ge 1$, let $V$ be the volume of the unit ball $B^n$ and let a random point
have a density at most $C/(r^n V)$, for constants $C, r > 0$. For a finite set $Y \subseteq B^n$
with fewer than $b^n$ points, the probability that the point is not Fisher-separable from $Y$ is
less than $C (b/(2 r \alpha))^n$; for fewer than $b^n$ independent such points with densities
vanishing outside $B^n$, the probability that they do not form a Fisher-separable set is less than
$C (b^2/(2 r \alpha))^n$. When $2 r \alpha > b > 1$, respectively $2 r \alpha > b^2 > 1$, these
bounds decrease exponentially in $n$. The explicit bound on the sphere is not proved here.

## Main results

* `not_fisherSeparable_iff_mem_ball`: non-separability from a point as membership of a ball.
* `randomPoint_fisherSeparable`: a random point is Fisher-separable from a set of fewer than $b^n$
  points of the unit ball, except with probability less than $C (b/(2 r \alpha))^n$.
* `randomSet_fisherSeparable`: fewer than $b^n$ independent random points of the unit ball form a
  Fisher-separable set, except with probability less than $C (b^2/(2 r \alpha))^n$.

## References

* [A. N. Gorban, V. A. Makarov and I. Y. Tyukin, *High-dimensional brain in a high-dimensional
  world: blessing of dimensionality* (Section 2 (Definitions 1–2, Eqs. (1)–(3), Theorems 1–2),
  Section 4 (Eqs. (5)–(14), Table 1) and Section 5 (concept cells, hippocampal CA1
  model))][gorban2020high] (not read; unverified)
-/

public section

namespace Domains.Biology.Neuroscience.FisherSeparability

open MeasureTheory Metric Set
open scoped RealInnerProductSpace ENNReal

/-- **Non-separability from a point is membership of a ball.** In a real inner product space, let
$\alpha > 0$. A point $x$ is Fisher-separable from a point $y$ with threshold $\alpha$ when
$(x, y) \le \alpha (x, x)$. It fails to be, $\alpha (x, x) < (x, y)$, exactly when $x$ lies in the
open ball of centre $y/(2\alpha)$ and radius $\lVert y \rVert/(2\alpha)$:

$$\alpha (x, x) < (x, y) \iff \Big\lVert x - \frac{y}{2\alpha} \Big\rVert <
  \frac{\lVert y \rVert}{2\alpha}.$$

Source: Derived here from the repository page
[Fisher separability of random points in high dimension](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/part-04/stochastic-separation-in-high-dimensions/fisher-separability-of-random-points-in-high-dimension.md),
which credits [A. N. Gorban, V. A. Makarov and I. Y. Tyukin, *High-dimensional brain in a
high-dimensional world: blessing of dimensionality* (Section 2 (Definitions 1–2, Eqs. (1)–(3),
Theorems 1–2), Section 4 (Eqs. (5)–(14), Table 1) and Section 5 (concept cells, hippocampal CA1
model))][gorban2020high] (not read; unverified). -/
theorem not_fisherSeparable_iff_mem_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α : ℝ} (hα : 0 < α) (x y : E) :
    α * ⟪x, x⟫ < ⟪x, y⟫ ↔ ‖x - (2 * α)⁻¹ • y‖ < ‖y‖ / (2 * α) := by
  have key : ‖x - (2 * α)⁻¹ • y‖ ^ 2 = (‖y‖ / (2 * α)) ^ 2 + (α * ⟪x, x⟫ - ⟪x, y⟫) / α := by
    rw [← real_inner_self_eq_norm_sq, div_pow, ← real_inner_self_eq_norm_sq y]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm x y]
    field_simp
    ring
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), key]
  constructor
  · intro h
    have : (α * ⟪x, x⟫ - ⟪x, y⟫) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
    linarith
  · intro h
    have h' : (α * ⟪x, x⟫ - ⟪x, y⟫) / α < 0 := by linarith
    have := (div_neg_iff.1 h').resolve_left (fun h => absurd h.2 (not_lt.2 hα.le))
    linarith [this.1]

/-- For a density at most $C/(r^n V)$ on $\mathbb R^n$, $V$ the volume of the unit ball, the set
of points not Fisher-separable from one point $v$ of the closed unit ball has mass at most
$C/(2 r \alpha)^n$: it lies in a ball of radius $1/(2\alpha)$. -/
private theorem withDensity_not_separable_le {n : ℕ} (hn : 0 < n) {C r α : ℝ} (hC : 0 < C)
    (hr : 0 < r) (hα : 0 < α) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ∀ x, ρ x ≤ C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ 1) :
    volume.withDensity (fun x => ENNReal.ofReal (ρ x))
        {u : EuclideanSpace ℝ (Fin n) | α * ⟪u, u⟫ < ⟪u, v⟫} ≤
      ENNReal.ofReal (C / (2 * r * α) ^ n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hV : ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hVpos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have h2α : 0 < 2 * α := by positivity
  have hsub : {u : EuclideanSpace ℝ (Fin n) | α * ⟪u, u⟫ < ⟪u, v⟫} ⊆
      ball ((2 * α)⁻¹ • v) (1 / (2 * α)) := fun u hu => by
    rw [mem_ball, dist_eq_norm]
    calc ‖u - (2 * α)⁻¹ • v‖ < ‖v‖ / (2 * α) := (not_fisherSeparable_iff_mem_ball hα u v).1 hu
      _ ≤ 1 / (2 * α) := div_le_div_of_nonneg_right hv h2α.le
  calc volume.withDensity (fun x => ENNReal.ofReal (ρ x))
        {u : EuclideanSpace ℝ (Fin n) | α * ⟪u, u⟫ < ⟪u, v⟫}
      ≤ volume.withDensity (fun x => ENNReal.ofReal (ρ x)) (ball ((2 * α)⁻¹ • v) (1 / (2 * α))) :=
        measure_mono hsub
    _ = ∫⁻ x in ball ((2 * α)⁻¹ • v) (1 / (2 * α)), ENNReal.ofReal (ρ x) :=
        withDensity_apply _ measurableSet_ball
    _ ≤ ∫⁻ _ in ball ((2 * α)⁻¹ • v) (1 / (2 * α)), ENNReal.ofReal
          (C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hρ x)
    _ = ENNReal.ofReal (C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) *
          volume (ball ((2 * α)⁻¹ • v) (1 / (2 * α))) := setLIntegral_const _ _
    _ = ENNReal.ofReal (C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) *
          (ENNReal.ofReal ((1 / (2 * α)) ^ n) *
            ENNReal.ofReal (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) := by
        rw [Measure.addHaar_ball _ _ (by positivity), finrank_euclideanSpace_fin, hV]
    _ = ENNReal.ofReal (C / (2 * r * α) ^ n) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow, one_pow, mul_pow, mul_pow]
        field_simp
        rw [mul_pow, mul_comm]

/-- **Fisher separability of a random point from a finite set in the ball.** In $\mathbb R^n$,
$n \ge 1$, with the standard inner product, let $V$ be the volume of the unit ball $B^n$ and let
$\alpha, b, C, r > 0$. A point $x$ is Fisher-separable from a finite set $Y$ with threshold $\alpha$
when $(x, y) \le \alpha (x, x)$ for every $y \in Y$. Let $Y \subseteq B^n$ be a finite set with
$|Y| < b^n$ points, and let a random point have a density $\rho$ with $\rho \le C/(r^n V)$. Then the
probability $\psi$ that the point is not Fisher-separable from $Y$ satisfies

$$\psi < C \Big(\frac{b}{2 r \alpha}\Big)^n,$$

so the point is Fisher-separable from $Y$ with probability $1 - \psi$. When $2 r \alpha > b > 1$ the
bound decreases exponentially in $n$.

Source: Derived here from the repository page
[Fisher separability of random points in high dimension](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/part-04/stochastic-separation-in-high-dimensions/fisher-separability-of-random-points-in-high-dimension.md),
which credits [A. N. Gorban, V. A. Makarov and I. Y. Tyukin, *High-dimensional brain in a
high-dimensional world: blessing of dimensionality* (Section 2 (Definitions 1–2, Eqs. (1)–(3),
Theorems 1–2), Section 4 (Eqs. (5)–(14), Table 1) and Section 5 (concept cells, hippocampal CA1
model))][gorban2020high] (not read; unverified). -/
theorem randomPoint_fisherSeparable {n : ℕ} (hn : 0 < n) {C r α b : ℝ} (hC : 0 < C)
    (hr : 0 < r) (hα : 0 < α) (hb : 0 < b) (Y : Finset (EuclideanSpace ℝ (Fin n)))
    (hY : ∀ y ∈ Y, ‖y‖ ≤ 1) (hcard : (Y.card : ℝ) < b ^ n) (ρ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ∀ x, ρ x ≤ C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))) :
    volume.withDensity (fun x => ENNReal.ofReal (ρ x))
        {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ Y, α * ⟪x, x⟫ < ⟪x, y⟫} <
      ENNReal.ofReal (C * (b / (2 * r * α)) ^ n) := by
  calc volume.withDensity (fun x => ENNReal.ofReal (ρ x))
        {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ Y, α * ⟪x, x⟫ < ⟪x, y⟫}
      ≤ volume.withDensity (fun x => ENNReal.ofReal (ρ x))
          (⋃ y ∈ Y, {u : EuclideanSpace ℝ (Fin n) | α * ⟪u, u⟫ < ⟪u, y⟫}) :=
        measure_mono fun x ⟨y, hy, h⟩ => mem_biUnion hy h
    _ ≤ ∑ y ∈ Y, volume.withDensity (fun x => ENNReal.ofReal (ρ x))
          {u : EuclideanSpace ℝ (Fin n) | α * ⟪u, u⟫ < ⟪u, y⟫} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ Y, ENNReal.ofReal (C / (2 * r * α) ^ n) := Finset.sum_le_sum fun y hy =>
        withDensity_not_separable_le hn hC hr hα ρ hρ y (hY y hy)
    _ = ENNReal.ofReal (Y.card * (C / (2 * r * α) ^ n)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal (C * (b / (2 * r * α)) ^ n) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have hpos : 0 < C / (2 * r * α) ^ n := by positivity
        calc (Y.card : ℝ) * (C / (2 * r * α) ^ n) < b ^ n * (C / (2 * r * α) ^ n) :=
              mul_lt_mul_of_pos_right hcard hpos
          _ = C * (b / (2 * r * α)) ^ n := by rw [div_pow]; ring

/-- **Fisher separability of a random set in the ball.** In $\mathbb R^n$, $n \ge 1$, with the
standard inner product, let $V$ be the volume of the unit ball $B^n$ and let $\alpha, b, C, r > 0$.
A finite family of points $x_1, \dots, x_N$ is Fisher-separable with threshold $\alpha$ when
$(x_i, x_j) \le \alpha (x_i, x_i)$ for all $i \ne j$. Let $x_1, \dots, x_N$ be independent random
points, $N < b^n$, where $x_i$ has a density $\rho_i$ with $\rho_i \le C/(r^n V)$ that vanishes
outside $B^n$. Then the probability $\psi$ that $x_1, \dots, x_N$ are not Fisher-separable
satisfies

$$\psi < C \Big(\frac{b^2}{2 r \alpha}\Big)^n,$$

so they are Fisher-separable with probability $1 - \psi$. When $2 r \alpha > b^2 > 1$ the bound
decreases exponentially in $n$.

Source: Derived here from the repository page
[Fisher separability of random points in high dimension](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/mathematical-neuroscience/part-02/part-04/stochastic-separation-in-high-dimensions/fisher-separability-of-random-points-in-high-dimension.md),
which credits [A. N. Gorban, V. A. Makarov and I. Y. Tyukin, *High-dimensional brain in a
high-dimensional world: blessing of dimensionality* (Section 2 (Definitions 1–2, Eqs. (1)–(3),
Theorems 1–2), Section 4 (Eqs. (5)–(14), Table 1) and Section 5 (concept cells, hippocampal CA1
model))][gorban2020high] (not read; unverified). -/
theorem randomSet_fisherSeparable {n : ℕ} (hn : 0 < n) {C r α b : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hα : 0 < α) (hb : 0 < b) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} (hN : (N : ℝ) < b ^ n)
    (X : Fin N → Ω → EuclideanSpace ℝ (Fin n)) (hXm : ∀ i, Measurable (X i))
    (hind : ProbabilityTheory.iIndepFun X P) (ρ : Fin N → EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ∀ i x, ρ i x ≤ C / (r ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
    (hsupp : ∀ i x, 1 < ‖x‖ → ρ i x = 0)
    (hlaw : ∀ i, P.map (X i) = volume.withDensity (fun x => ENNReal.ofReal (ρ i x))) :
    P {ω | ∃ i j, i ≠ j ∧ α * ⟪X i ω, X i ω⟫ < ⟪X i ω, X j ω⟫} <
      ENNReal.ofReal (C * (b ^ 2 / (2 * r * α)) ^ n) := by
  have hS : MeasurableSet {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      α * ⟪p.1, p.1⟫ < ⟪p.1, p.2⟫} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  -- For `i ≠ j`, the probability that `x_i` is not separable from `x_j`.
  have hpair : ∀ i j, i ≠ j → P {ω | α * ⟪X i ω, X i ω⟫ < ⟪X i ω, X j ω⟫} ≤
      ENNReal.ofReal (C / (2 * r * α) ^ n) := by
    intro i j hij
    have hprod := (hind.indepFun hij).map_prod_eq_prod_map_map (hXm i).aemeasurable
      (hXm j).aemeasurable
    have hset : {ω | α * ⟪X i ω, X i ω⟫ < ⟪X i ω, X j ω⟫} = (fun ω => (X i ω, X j ω)) ⁻¹'
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          α * ⟪p.1, p.1⟫ < ⟪p.1, p.2⟫} := rfl
    rw [hset, ← Measure.map_apply ((hXm i).prodMk (hXm j)) hS, hprod, hlaw i, hlaw j,
      Measure.prod_apply_symm hS]
    have hprob : IsProbabilityMeasure (volume.withDensity
        (fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (ρ j x))) := by
      rw [← hlaw j]
      infer_instance
    have hae : ∀ᵐ v ∂(volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) =>
        ENNReal.ofReal (ρ j x))), ‖v‖ ≤ 1 := by
      have hmeas : MeasurableSet {v : EuclideanSpace ℝ (Fin n) | 1 < ‖v‖} :=
        measurableSet_lt measurable_const measurable_norm
      have hnull : volume.withDensity (fun x : EuclideanSpace ℝ (Fin n) =>
          ENNReal.ofReal (ρ j x)) {v | 1 < ‖v‖} = 0 := by
        rw [withDensity_apply _ hmeas]
        refine (setLIntegral_congr_fun hmeas fun v hv => ?_).trans lintegral_zero
        rw [hsupp j v hv, ENNReal.ofReal_zero]
      rw [ae_iff]
      simpa [not_le] using hnull
    calc ∫⁻ v, volume.withDensity (fun x => ENNReal.ofReal (ρ i x))
          ((fun u => (u, v)) ⁻¹' {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
            α * ⟪p.1, p.1⟫ < ⟪p.1, p.2⟫}) ∂(volume.withDensity (fun x => ENNReal.ofReal (ρ j x)))
        ≤ ∫⁻ _v, ENNReal.ofReal (C / (2 * r * α) ^ n)
            ∂(volume.withDensity (fun x => ENNReal.ofReal (ρ j x))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with v hv
          exact withDensity_not_separable_le hn hC hr hα (ρ i) (hρ i) v hv
      _ = ENNReal.ofReal (C / (2 * r * α) ^ n) := by
          rw [lintegral_const, measure_univ, mul_one]
  -- A union bound over the ordered pairs.
  calc P {ω | ∃ i j, i ≠ j ∧ α * ⟪X i ω, X i ω⟫ < ⟪X i ω, X j ω⟫}
      ≤ P (⋃ p ∈ (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2),
          {ω | α * ⟪X p.1 ω, X p.1 ω⟫ < ⟪X p.1 ω, X p.2 ω⟫}) := by
        refine measure_mono fun ω ⟨i, j, hij, h⟩ => ?_
        exact mem_biUnion (x := (i, j)) (by simp [hij]) h
    _ ≤ ∑ p ∈ (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2),
          P {ω | α * ⟪X p.1 ω, X p.1 ω⟫ < ⟪X p.1 ω, X p.2 ω⟫} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2),
          ENNReal.ofReal (C / (2 * r * α) ^ n) :=
        Finset.sum_le_sum fun p hp => hpair p.1 p.2 (Finset.mem_filter.1 hp).2
    _ ≤ ∑ _p : Fin N × Fin N, ENNReal.ofReal (C / (2 * r * α) ^ n) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (C / (2 * r * α) ^ n)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [sq, ← Nat.cast_mul, ENNReal.ofReal_natCast]
    _ < ENNReal.ofReal (C * (b ^ 2 / (2 * r * α)) ^ n) := by
        rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
        have hpos : 0 < C / (2 * r * α) ^ n := by positivity
        have hN2 : (N : ℝ) ^ 2 < (b ^ n) ^ 2 :=
          pow_lt_pow_left₀ hN (Nat.cast_nonneg N) (by norm_num)
        calc (N : ℝ) ^ 2 * (C / (2 * r * α) ^ n) < (b ^ n) ^ 2 * (C / (2 * r * α) ^ n) :=
              mul_lt_mul_of_pos_right hN2 hpos
          _ = C * (b ^ 2 / (2 * r * α)) ^ n := by rw [div_pow, ← pow_mul, ← pow_mul]; ring

end Domains.Biology.Neuroscience.FisherSeparability
