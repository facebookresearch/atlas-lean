/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.Manifold.MorseInequalities.Basic
import MathlibExt.Geometry.Manifold.MorseInequalities.Homology
public import MathlibExt.Geometry.Manifold.MorseTheory
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Contractible
import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
import MathlibExt.AlgebraicTopology.SingularHomology.RelativeBaseCases
import MathlibExt.AlgebraicTopology.SingularHomology.RingCoefficientExcision
import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology

/-!
# The relative homology of a Morse handle in Euclidean space

Write a point of $\mathbb{R}^n$ as $y = (u, v)$, where $u \in \mathbb{R}^d$ collects the first
$d$ coordinates, and put $\xi = |u|^2$, $\eta = |v|^2$ and $Q = \eta - \xi$, the Morse quadratic
form of index $d$. This file proves the three facts about the standard model of a
nondegenerate critical point that the proof of the Morse inequalities uses.

* $Q = \eta - \xi$.
* For every $\varepsilon > 0$ there is a smooth cutoff $\mu \colon \mathbb{R} \to \mathbb{R}$ with
  $\mu(0) > \varepsilon$, $\mu = 0$ on $[2\varepsilon, \infty)$, $\mu \ge 0$ and
  $-1 < \mu' \le 0$. It is $\mu(r) = \int_r^{2\varepsilon} \rho$ for a smooth $\rho$ with
  $0 \le \rho \le 9/10$ that equals $9/10$ on $(-\infty, 3\varepsilon/2]$ and vanishes on
  $[2\varepsilon, \infty)$.
* Let $\Omega = \{\xi < \alpha, \eta < \beta\}$, let $X$ be the part of $\Omega$ where
  $Q - \mu(\xi + 2\eta) \le -\varepsilon$ and let $A$ be the part of $\Omega$ where
  $Q \le -\varepsilon$, for an antitone $\mu \ge 0$ with $r + \mu(r) \ge \varepsilon$ for
  $r \ge 0$ and $0 < \varepsilon < \alpha$, $0 < \beta$. Then $H_k(X, X \cap A; \mathbb{R})$ is
  $\mathbb{R}$ for $k = d$ and $0$ otherwise: the pair has the homology of a $d$-cell attached
  along its boundary.

For the last statement, shrinking $v$ to $0$ keeps both $X$ and $A$ invariant, because $Q$ and
$\eta$ decrease while $Q - \mu(\xi + 2\eta)$ does not increase when $\mu$ is antitone. Hence $X$
deformation retracts onto the open ball $\{\xi < \alpha, v = 0\}$ and is contractible, and
$X \cap A$ deformation retracts onto the annulus $\{\varepsilon \le \xi < \alpha, v = 0\}$,
which is homotopy equivalent to the sphere $S^{d-1}$ by radial projection. The long exact
sequence of the pair with contractible total space then identifies
$H_{k+1}(X, X \cap A)$ with the reduced homology $\tilde H_k(S^{d-1})$, and $H_0(X, X \cap A)$
vanishes because $X$ is path connected and $X \cap A$ is nonempty. For $d = 0$ the set $A$ is
empty and $X$ is contractible.

## References

* [J. Milnor, *Morse Theory* (§3, Theorem 3.2 and its proof)][milnor1963morse]: the functions
  $\xi$, $\eta$, $\mu$ and the handle $e^\lambda$.
-/

@[expose] public section

open scoped ContDiff

namespace MathlibExt.Geometry.Manifold.MorseInequalities

open MathlibExt.Geometry.Manifold.MorseTheoryWanted

/-- **Negative part of the Morse quadratic form.** For $d, n \in \mathbb{N}$ and
$y \in \mathbb{R}^n$, the sum $\sum_{i < d} y_i^2$ of the squares of the first $d$ coordinates. -/
noncomputable def morseNeg (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < d then y i ^ 2 else 0

/-- **Positive part of the Morse quadratic form.** For $d, n \in \mathbb{N}$ and
$y \in \mathbb{R}^n$, the sum $\sum_{i \ge d} y_i^2$ of the squares of the remaining
coordinates. -/
noncomputable def morsePos (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < d then 0 else y i ^ 2

/-- **The negative part of the Morse form is nonnegative.** For $y \in \mathbb{R}^n$,
$\sum_{i < d} y_i^2 \ge 0$. -/
theorem morseNeg_nonneg (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ morseNeg d n y :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- **The positive part of the Morse form is nonnegative.** For $y \in \mathbb{R}^n$,
$\sum_{i \ge d} y_i^2 \ge 0$. -/
theorem morsePos_nonneg (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ morsePos d n y :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- **The two parts of the Morse form add up to the squared norm.** For $y \in \mathbb{R}^n$,
$\sum_{i < d} y_i^2 + \sum_{i \ge d} y_i^2 = |y|^2$. -/
theorem morseNeg_add_morsePos (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    morseNeg d n y + morsePos d n y = ‖y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, morseNeg, morsePos, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The negative part of the Morse form vanishes at the origin.** $\sum_{i < d} 0^2 = 0$. -/
@[simp]
theorem morseNeg_zero (d n : ℕ) : morseNeg d n 0 = 0 := by
  simp [morseNeg]

/-- **The positive part of the Morse form vanishes at the origin.** $\sum_{i \ge d} 0^2 = 0$. -/
@[simp]
theorem morsePos_zero (d n : ℕ) : morsePos d n 0 = 0 := by
  simp [morsePos]

/-- **Smoothness of the negative part of the Morse form.** The map
$y \mapsto \sum_{i < d} y_i^2$ on $\mathbb{R}^n$ is $C^\infty$. -/
theorem contDiff_morseNeg (d n : ℕ) : ContDiff ℝ ∞ (morseNeg d n) := by
  unfold morseNeg
  refine ContDiff.sum fun i _ => ?_
  by_cases h : (i : ℕ) < d
  · simp only [h, ite_true]
    fun_prop
  · simp only [h, ite_false]
    exact contDiff_const

/-- **Smoothness of the positive part of the Morse form.** The map
$y \mapsto \sum_{i \ge d} y_i^2$ on $\mathbb{R}^n$ is $C^\infty$. -/
theorem contDiff_morsePos (d n : ℕ) : ContDiff ℝ ∞ (morsePos d n) := by
  unfold morsePos
  refine ContDiff.sum fun i _ => ?_
  by_cases h : (i : ℕ) < d
  · simp only [h, ite_true]
    exact contDiff_const
  · simp only [h, ite_false]
    fun_prop

/-- **The Morse quadratic form splits into its positive and negative parts.** For
$d, n \in \mathbb{N}$ and $y \in \mathbb{R}^n$,
$-\sum_{i<d} y_i^2 + \sum_{i \ge d} y_i^2 = \sum_{i \ge d} y_i^2 - \sum_{i<d} y_i^2$, that is,
$Q = \eta - \xi$. -/
theorem morseQuadratic_eq_morsePos_sub_morseNeg (d n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    morseQuadratic d n y = morsePos d n y - morseNeg d n y := by
  simp only [morseQuadratic, morsePos, morseNeg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **A cutoff function for the Morse handle.** For every $\varepsilon > 0$ there is a
$C^\infty$ function $\mu \colon \mathbb{R} \to \mathbb{R}$ with $\mu(0) > \varepsilon$,
$\mu(r) = 0$ for $r \ge 2\varepsilon$, $\mu \ge 0$, and $-1 < \mu'(r) \le 0$ for every
$r \in \mathbb{R}$. -/
theorem exists_morseCutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ ε < μ 0 ∧ (∀ r, 2 * ε ≤ r → μ r = 0) ∧
      (∀ r, 0 ≤ μ r) ∧ (∀ r, -1 < deriv μ r ∧ deriv μ r ≤ 0) := by
  set ρ : ℝ → ℝ := fun t => 9 / 10 * Real.smoothTransition (4 - 2 * t / ε) with hρdef
  have hρc : ContDiff ℝ ∞ ρ := by
    have h1 : ContDiff ℝ ∞ (fun t : ℝ => 4 - 2 * t / ε) := by fun_prop
    exact contDiff_const.mul ((Real.smoothTransition.contDiff (n := ⊤)).comp h1)
  have hρcont : Continuous ρ := hρc.continuous
  have hρ0 : ∀ t, 0 ≤ ρ t := fun t => by
    have := Real.smoothTransition.nonneg (4 - 2 * t / ε)
    simp only [hρdef]; positivity
  have hρle : ∀ t, ρ t ≤ 9 / 10 := fun t => by
    have := Real.smoothTransition.le_one (4 - 2 * t / ε)
    simp only [hρdef]; linarith
  have hρz : ∀ t, 2 * ε ≤ t → ρ t = 0 := by
    intro t ht
    simp only [hρdef]
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    rw [sub_nonpos, le_div_iff₀ hε]; linarith
  have hρone : ∀ t, t ≤ 3 / 2 * ε → ρ t = 9 / 10 := by
    intro t ht
    simp only [hρdef]
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have : 2 * t / ε ≤ 3 := by rw [div_le_iff₀ hε]; linarith
    linarith
  set F : ℝ → ℝ := fun r => ∫ t in (0 : ℝ)..r, ρ t with hFdef
  have hF : ∀ r, HasDerivAt F (ρ r) r := fun r =>
    (hρcont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hFmono : Monotone F :=
    monotone_of_deriv_nonneg (fun r => (hF r).differentiableAt) fun r => by
      rw [(hF r).deriv]; exact hρ0 r
  have hFconst : ∀ r, 2 * ε ≤ r → F r = F (2 * ε) := by
    intro r hr
    have h := intervalIntegral.integral_interval_sub_left (μ := MeasureTheory.volume)
      (hρcont.intervalIntegrable 0 r) (hρcont.intervalIntegrable 0 (2 * ε))
    have h0 : ∫ t in (2 * ε)..r, ρ t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le hr] at ht
        exact hρz t ht.1
    simp only [hFdef]
    linarith
  refine ⟨fun r => F (2 * ε) - F r, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : ∀ r, HasDerivAt (fun r => F (2 * ε) - F r) (-ρ r) r := fun r =>
      (hF r).const_sub _
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun r => (hd r).differentiableAt, ?_⟩
    rw [show deriv (fun r => F (2 * ε) - F r) = fun r => -ρ r from funext fun r => (hd r).deriv]
    exact hρc.neg
  · have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hρcont.intervalIntegrable 0 (3 / 2 * ε)) (hρcont.intervalIntegrable (3 / 2 * ε) (2 * ε))
    have h2 : ∫ t in (0 : ℝ)..(3 / 2 * ε), ρ t = 3 / 2 * ε * (9 / 10) := by
      rw [intervalIntegral.integral_congr (g := fun _ => (9 / 10 : ℝ))]
      · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      · intro t ht
        rw [Set.uIcc_of_le (by positivity)] at ht
        exact hρone t ht.2
    have h3 : 0 ≤ ∫ t in (3 / 2 * ε)..(2 * ε), ρ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => hρ0 t
    simp only [hFdef, intervalIntegral.integral_same, sub_zero]
    nlinarith
  · intro r hr
    simp only [hFconst r hr, sub_self]
  · intro r
    rcases le_total r (2 * ε) with h | h
    · simpa using hFmono h
    · simp [hFconst r h]
  · intro r
    rw [((hF r).const_sub (F (2 * ε))).deriv]
    constructor <;> linarith [hρ0 r, hρle r]

/-! ### Coordinates -/

variable {d n : ℕ}

-- Scale the last `n - d` coordinates by `s`.
private noncomputable def shrinkV (d n : ℕ) (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if (i : ℕ) < d then y i else s * y i

private theorem continuous_shrinkV :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin n) => shrinkV d n p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < d
  · simp only [h, ite_true]
    exact (PiLp.continuous_apply 2 _ i).comp continuous_snd
  · simp only [h, ite_false]
    exact continuous_fst.mul ((PiLp.continuous_apply 2 _ i).comp continuous_snd)

private theorem shrinkV_one (y : EuclideanSpace ℝ (Fin n)) : shrinkV d n 1 y = y := by
  ext i; simp [shrinkV]

private theorem morseNeg_shrinkV (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    morseNeg d n (shrinkV d n s y) = morseNeg d n y := by
  simp only [morseNeg, shrinkV, PiLp.toLp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private theorem morsePos_shrinkV (s : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    morsePos d n (shrinkV d n s y) = s ^ 2 * morsePos d n y := by
  simp only [morsePos, shrinkV, PiLp.toLp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private theorem morseNeg_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    morseNeg d n (c • y) = c ^ 2 * morseNeg d n y := by
  simp only [morseNeg, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private theorem morsePos_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    morsePos d n (c • y) = c ^ 2 * morsePos d n y := by
  simp only [morsePos, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

-- A sum over the first `d` indices of `Fin n`, reindexed by `Fin d`.
private theorem sum_ite_lt (hd : d ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, (if (i : ℕ) < d then f i else 0) = ∑ j : Fin d, f (Fin.castLE hd j) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_nbij (Fin.castLE hd) ?_ ?_ ?_ ?_
  · intro j _; simp
  · intro a _ b _ h; exact Fin.castLE_injective hd h
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    exact ⟨⟨i, hi⟩, by simp, Fin.ext rfl⟩
  · intro j _; rfl

-- The first `d` coordinates, and the extension by zero.
private noncomputable def fstD (hd : d ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => y (Fin.castLE hd j)

private noncomputable def inclD (d n : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => if h : (i : ℕ) < d then w ⟨i, h⟩ else 0

private theorem continuous_fstD (hd : d ≤ n) : Continuous (fstD hd) :=
  (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => PiLp.continuous_apply 2 _ (Fin.castLE hd j))

private theorem continuous_inclD : Continuous (inclD d n) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  by_cases h : (i : ℕ) < d
  · simp only [h, ↓reduceDIte]
    exact PiLp.continuous_apply 2 _ _
  · simp only [h, ↓reduceDIte]
    exact continuous_const

private theorem norm_fstD_sq (hd : d ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    ‖fstD hd y‖ ^ 2 = morseNeg d n y := by
  rw [EuclideanSpace.real_norm_sq_eq, morseNeg, sum_ite_lt hd]
  rfl

private theorem inclD_castLE (hd : d ≤ n) (w : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inclD d n w (Fin.castLE hd j) = w j := by
  simp [inclD]

private theorem morseNeg_inclD (hd : d ≤ n) (w : EuclideanSpace ℝ (Fin d)) :
    morseNeg d n (inclD d n w) = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, morseNeg, sum_ite_lt hd]
  simp only [inclD_castLE]

private theorem morsePos_inclD (w : EuclideanSpace ℝ (Fin d)) :
    morsePos d n (inclD d n w) = 0 :=
  Finset.sum_eq_zero fun i _ => by by_cases h : (i : ℕ) < d <;> simp [inclD, h]

private theorem fstD_inclD (hd : d ≤ n) (w : EuclideanSpace ℝ (Fin d)) :
    fstD hd (inclD d n w) = w := by
  ext j; simp [fstD, inclD_castLE]

private theorem inclD_fstD (hd : d ≤ n) (y : EuclideanSpace ℝ (Fin n)) :
    inclD d n (fstD hd y) = shrinkV d n 0 y := by
  ext i
  by_cases h : (i : ℕ) < d
  · simp [inclD, fstD, shrinkV, h]
  · simp [inclD, shrinkV, h]

private theorem inclD_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    inclD d n (c • w) = c • inclD d n w := by
  ext i
  by_cases h : (i : ℕ) < d <;> simp [inclD, h]

/-! ### The handle and its deformation retractions -/

variable {ε α β : ℝ} {μ : ℝ → ℝ}

-- The two sets of the handle pair, exactly as in the statement of the main theorem.
private abbrev handleX (d n : ℕ) (ε α β : ℝ) (μ : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | morseNeg d n y < α ∧ morsePos d n y < β ∧
    morseQuadratic d n y - μ (morseNeg d n y + 2 * morsePos d n y) ≤ -ε}

private abbrev handleA (d n : ℕ) (ε α β : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | morseNeg d n y < α ∧ morsePos d n y < β ∧ morseQuadratic d n y ≤ -ε}

private theorem shrinkV_mem_handleX (hμ : Antitone μ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ handleX d n ε α β μ) :
    shrinkV d n s y ∈ handleX d n ε α β μ := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [morseQuadratic_eq_morsePos_sub_morseNeg] at h3
  have hη := morsePos_nonneg d n y
  have hle : s ^ 2 * morsePos d n y ≤ morsePos d n y := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [morseNeg_shrinkV]; exact h1
  · rw [morsePos_shrinkV]; linarith
  · rw [morseQuadratic_eq_morsePos_sub_morseNeg, morseNeg_shrinkV, morsePos_shrinkV]
    have := hμ (show morseNeg d n y + 2 * (s ^ 2 * morsePos d n y) ≤
      morseNeg d n y + 2 * morsePos d n y by linarith)
    linarith

private theorem shrinkV_mem_handleA {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ handleA d n ε α β) :
    shrinkV d n s y ∈ handleA d n ε α β := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [morseQuadratic_eq_morsePos_sub_morseNeg] at h3
  have hη := morsePos_nonneg d n y
  have hle : s ^ 2 * morsePos d n y ≤ morsePos d n y := by
    have : s ^ 2 ≤ 1 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [morseNeg_shrinkV]; exact h1
  · rw [morsePos_shrinkV]; linarith
  · rw [morseQuadratic_eq_morsePos_sub_morseNeg, morseNeg_shrinkV, morsePos_shrinkV]
    linarith

private theorem mem_handleX_of_flat (hβ : 0 < β) (hμε : ∀ r, 0 ≤ r → ε ≤ r + μ r)
    {z : EuclideanSpace ℝ (Fin n)} (hz0 : morsePos d n z = 0) (hzα : morseNeg d n z < α) :
    z ∈ handleX d n ε α β μ := by
  refine ⟨hzα, by rw [hz0]; exact hβ, ?_⟩
  rw [morseQuadratic_eq_morsePos_sub_morseNeg, hz0]
  have := hμε _ (morseNeg_nonneg d n z)
  simp only [mul_zero, add_zero, zero_sub]
  linarith

private theorem mem_handleA_of_flat (hβ : 0 < β) {z : EuclideanSpace ℝ (Fin n)}
    (hz0 : morsePos d n z = 0) (hzε : ε ≤ morseNeg d n z) (hzα : morseNeg d n z < α) :
    z ∈ handleA d n ε α β :=
  ⟨hzα, by rw [hz0]; exact hβ, by rw [morseQuadratic_eq_morsePos_sub_morseNeg, hz0]; linarith⟩

private theorem continuous_shrinkV_comp {Z : Type*} [TopologicalSpace Z] {s : Z → ℝ}
    {f : Z → EuclideanSpace ℝ (Fin n)} (hs : Continuous s) (hf : Continuous f) :
    Continuous fun z => shrinkV d n (s z) (f z) :=
  continuous_shrinkV.comp (hs.prodMk hf)

-- The handle deformation retracts onto a ball, so it is contractible.
private theorem contractible_handleX (hε : 0 < ε) (hεα : ε < α) (hβ : 0 < β)
    (hμ : Antitone μ) (hμε : ∀ r, 0 ≤ r → ε ≤ r + μ r) :
    ContractibleSpace (handleX d n ε α β μ) := by
  set X := handleX d n ε α β μ
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ X :=
    mem_handleX_of_flat hβ hμε (by simp [morsePos]) (by simp [morseNeg]; linarith)
  let vk : C(X, X) :=
    ⟨fun y => ⟨shrinkV d n 0 y, shrinkV_mem_handleX hμ le_rfl zero_le_one y.2⟩,
      (continuous_shrinkV_comp continuous_const continuous_subtype_val).subtype_mk _⟩
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id X) vk :=
    { toFun := fun p => ⟨shrinkV d n (1 - (p.1 : ℝ)) p.2,
        shrinkV_mem_handleX hμ (by linarith [p.1.2.2]) (by linarith [p.1.2.1]) p.2.2⟩
      continuous_toFun := (continuous_shrinkV_comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left := fun y => Subtype.ext (by simp [shrinkV_one])
      map_one_left := fun y => Subtype.ext (by simp [vk]) }
  let H₂ : ContinuousMap.Homotopy vk (ContinuousMap.const X ⟨0, h0⟩) :=
    { toFun := fun p => ⟨(1 - (p.1 : ℝ)) • shrinkV d n 0 p.2, by
        have ht0 := p.1.2.1
        have ht1 := p.1.2.2
        have hξ := morseNeg_nonneg d n (p.2 : EuclideanSpace ℝ (Fin n))
        have hα := p.2.2.1
        refine mem_handleX_of_flat hβ hμε ?_ ?_
        · rw [morsePos_smul, morsePos_shrinkV]; ring
        · rw [morseNeg_smul, morseNeg_shrinkV]
          have : (1 - (p.1 : ℝ)) ^ 2 ≤ 1 := by nlinarith
          nlinarith⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_shrinkV_comp continuous_const (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun y => Subtype.ext (by simp [vk])
      map_one_left := fun y => Subtype.ext (by simp) }
  exact (contractible_iff_id_nullhomotopic X).2 ⟨⟨0, h0⟩, ⟨H₁.trans H₂⟩⟩

-- The intersection of the handle with the lower part is homotopy equivalent to the sphere
-- of dimension `d - 1`: retract onto `v = 0`, then project radially.
private noncomputable def handleSphereEquiv (hd : d ≤ n) (hε : 0 < ε) (hεα : ε < α)
    (hβ : 0 < β) (hμ : Antitone μ) (hμε : ∀ r, 0 ≤ r → ε ≤ r + μ r) :
    ContinuousMap.HomotopyEquiv
      {x : handleX d n ε α β μ | (x : EuclideanSpace ℝ (Fin n)) ∈ handleA d n ε α β}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  set X := handleX d n ε α β μ
  set A := handleA d n ε α β
  set Y := {x : X | (x : EuclideanSpace ℝ (Fin n)) ∈ A}
  have hξY : ∀ y : Y, ε ≤ morseNeg d n y.1.1 := fun y => by
    have h := y.2.2.2
    rw [morseQuadratic_eq_morsePos_sub_morseNeg] at h
    linarith [morsePos_nonneg d n y.1.1]
  have hnorm : ∀ y : Y, ‖fstD hd y.1.1‖ ^ 2 = morseNeg d n y.1.1 := fun y => norm_fstD_sq hd _
  have hpos : ∀ y : Y, 0 < ‖fstD hd y.1.1‖ := fun y => by
    have h1 := hnorm y
    have h2 := hξY y
    have h3 := norm_nonneg (fstD hd y.1.1)
    by_contra h
    have : ‖fstD hd y.1.1‖ = 0 := le_antisymm (not_lt.1 h) h3
    rw [this] at h1
    linarith
  have hcont_norm : Continuous fun y : Y => ‖fstD hd y.1.1‖ :=
    continuous_norm.comp ((continuous_fstD hd).comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hcont_inv : Continuous fun y : Y => ‖fstD hd y.1.1‖⁻¹ :=
    hcont_norm.inv₀ fun y => (hpos y).ne'
  have hsε := Real.sqrt_nonneg ε
  have hsε2 := Real.sq_sqrt hε.le
  have hsεpos := Real.sqrt_pos.2 hε
  -- Radial projection to the unit sphere.
  let toS : C(Y, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨fun y => ⟨‖fstD hd y.1.1‖⁻¹ • fstD hd y.1.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (hpos y).ne'⟩,
      by
        refine Continuous.subtype_mk ?_ _
        exact hcont_inv.smul ((continuous_fstD hd).comp
          (continuous_subtype_val.comp continuous_subtype_val))⟩
  -- The sphere of radius `√ε` in the plane `v = 0`.
  have hmem : ∀ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      morsePos d n (inclD d n (Real.sqrt ε • (w : EuclideanSpace ℝ (Fin d)))) = 0 ∧
      morseNeg d n (inclD d n (Real.sqrt ε • (w : EuclideanSpace ℝ (Fin d)))) = ε := by
    intro w
    refine ⟨morsePos_inclD _, ?_⟩
    rw [morseNeg_inclD hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsε,
      mem_sphere_zero_iff_norm.1 w.2, mul_one, hsε2]
  let fromS : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, Y) :=
    ⟨fun w => ⟨⟨inclD d n (Real.sqrt ε • (w : EuclideanSpace ℝ (Fin d))),
        mem_handleX_of_flat hβ hμε (hmem w).1 (by rw [(hmem w).2]; exact hεα)⟩,
        mem_handleA_of_flat hβ (hmem w).1 (hmem w).2.ge (by rw [(hmem w).2]; exact hεα)⟩,
      by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_inclD.comp (continuous_subtype_val.const_smul (Real.sqrt ε))⟩
  have hright : toS.comp fromS = ContinuousMap.id _ := by
    ext1 w
    apply Subtype.ext
    have hw := mem_sphere_zero_iff_norm.1 w.2
    simp only [toS, fromS, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.id_apply, fstD_inclD, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsε, hw,
      mul_one, smul_smul, inv_mul_cancel₀ hsεpos.ne', one_smul]
  -- Retract onto `v = 0`.
  let vk : C(Y, Y) :=
    ⟨fun y => ⟨⟨shrinkV d n 0 y.1.1, shrinkV_mem_handleX hμ le_rfl zero_le_one y.1.2⟩,
        shrinkV_mem_handleA le_rfl zero_le_one y.2⟩,
      ((continuous_shrinkV_comp continuous_const
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  let K₁ : ContinuousMap.Homotopy (ContinuousMap.id Y) vk :=
    { toFun := fun p => ⟨⟨shrinkV d n (1 - (p.1 : ℝ)) p.2.1.1,
          shrinkV_mem_handleX hμ (by linarith [p.1.2.2]) (by linarith [p.1.2.1]) p.2.1.2⟩,
        shrinkV_mem_handleA (by linarith [p.1.2.2]) (by linarith [p.1.2.1]) p.2.2⟩
      continuous_toFun := ((continuous_shrinkV_comp
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
        ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)).subtype_mk
          _).subtype_mk _
      map_zero_left := fun y => Subtype.ext (Subtype.ext (by simp [shrinkV_one]))
      map_one_left := fun y => Subtype.ext (Subtype.ext (by simp [vk])) }
  -- Radial straight-line homotopy inside the annulus `ε ≤ ξ < α`, `v = 0`.
  have hrad : ∀ (t : unitInterval) (y : Y),
      morsePos d n (((1 - (t : ℝ)) + t * (Real.sqrt ε * ‖fstD hd y.1.1‖⁻¹)) •
          shrinkV d n 0 y.1.1) = 0 ∧
      ε ≤ morseNeg d n (((1 - (t : ℝ)) + t * (Real.sqrt ε * ‖fstD hd y.1.1‖⁻¹)) •
          shrinkV d n 0 y.1.1) ∧
      morseNeg d n (((1 - (t : ℝ)) + t * (Real.sqrt ε * ‖fstD hd y.1.1‖⁻¹)) •
          shrinkV d n 0 y.1.1) < α := by
    intro t y
    have ht0 := t.2.1
    have ht1 := t.2.2
    set a := ‖fstD hd y.1.1‖ with ha
    set b := Real.sqrt ε
    set c := (1 - (t : ℝ)) + t * (b * a⁻¹)
    have hapos : 0 < a := hpos y
    have hξ : morseNeg d n y.1.1 = a ^ 2 := (hnorm y).symm
    have hba : b ≤ a := by
      have := Real.sqrt_le_sqrt (hξY y)
      rwa [hξ, Real.sqrt_sq hapos.le] at this
    have hca : c * a = (1 - (t : ℝ)) * a + t * b := by
      simp only [c]
      rw [add_mul, mul_assoc (t : ℝ), mul_assoc b, inv_mul_cancel₀ hapos.ne', mul_one]
    have hlo : b ≤ c * a := by rw [hca]; nlinarith
    have hhi : c * a ≤ a := by rw [hca]; nlinarith
    have hval : morseNeg d n (c • shrinkV d n 0 y.1.1) = (c * a) ^ 2 := by
      rw [morseNeg_smul, morseNeg_shrinkV, hξ]; ring
    refine ⟨by rw [morsePos_smul, morsePos_shrinkV]; ring, ?_, ?_⟩
    · rw [hval, ← hsε2]
      exact pow_le_pow_left₀ hsε hlo 2
    · rw [hval]
      have h1 : (c * a) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (hsε.trans hlo) hhi 2
      have h2 := y.1.2.1
      rw [hξ] at h2
      linarith
  let K₂ : ContinuousMap.Homotopy vk (fromS.comp toS) :=
    { toFun := fun p => ⟨⟨((1 - (p.1 : ℝ)) + p.1 * (Real.sqrt ε * ‖fstD hd p.2.1.1‖⁻¹)) •
            shrinkV d n 0 p.2.1.1,
          mem_handleX_of_flat hβ hμε (hrad p.1 p.2).1 (hrad p.1 p.2).2.2⟩,
        mem_handleA_of_flat hβ (hrad p.1 p.2).1 (hrad p.1 p.2).2.1 (hrad p.1 p.2).2.2⟩
      continuous_toFun := by
        have hc : Continuous fun p : unitInterval × Y =>
            (1 - (p.1 : ℝ)) + p.1 * (Real.sqrt ε * ‖fstD hd p.2.1.1‖⁻¹) :=
          (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_const.mul (hcont_inv.comp continuous_snd)))
        have hv : Continuous fun p : unitInterval × Y => shrinkV d n 0 p.2.1.1 :=
          continuous_shrinkV_comp continuous_const
            ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_snd)
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hc.smul hv
      map_zero_left := fun y => Subtype.ext (Subtype.ext (by simp [vk]))
      map_one_left := fun y => Subtype.ext (Subtype.ext (by
        simp only [toS, fromS, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          Set.Icc.coe_one, sub_self, zero_add, one_mul, inclD_smul, inclD_fstD, smul_smul])) }
  exact
    { toFun := toS
      invFun := fromS
      left_inv := ⟨(K₁.trans K₂).symm⟩
      right_inv := by rw [hright] }

-- Reduced real homology of a sphere vanishes off its dimension. This is the real-coefficient
-- form of `isZero_reducedSphereHomology_of_ne` (stated there for abelian-group coefficients),
-- with the same proof.
open CategoryTheory Limits AlgebraicTopology in
private theorem isZero_reducedSphere_of_ne (n k : ℕ) (hkn : k ≠ n) :
    IsZero (reducedSingularHomology (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k
      (TopCat.sphere.{0} n)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact absurd rfl hkn
    | succ j =>
      exact (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℝ) (j + 1)
        (ModuleCat.of ℝ ℝ) (TopCat.sphere.{0} 0) (Nat.succ_ne_zero j)).of_iso
        ((reducedSingularHomologyFunctorIso (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) (j + 1)
          (Nat.succ_ne_zero j)).app (TopCat.sphere.{0} 0))
  | succ n ih =>
    cases k with
    | zero =>
      have : PathConnectedSpace (TopCat.sphere.{0} (n + 1)) :=
        pathConnectedSpace_sphere (n + 1) (Nat.succ_ne_zero n)
      exact isZero_reducedSingularHomologyZero_of_pathConnectedSpace (ModuleCat.{0} ℝ)
        (ModuleCat.of ℝ ℝ) _
    | succ j =>
      exact (ih j fun h => hkn (by rw [h])).of_iso
        (reducedSphereSuspensionIso (ModuleCat.of ℝ ℝ) n j)

open CategoryTheory AlgebraicTopology in
/-- **The Morse handle is a handle pair.** Let $d \le n$, write $y = (u, v)$ for
$y \in \mathbb{R}^n$ with $u$ the first $d$ coordinates, and put $\xi = |u|^2$, $\eta = |v|^2$,
$Q = \eta - \xi$. Let $0 < \varepsilon < \alpha$, $0 < \beta$, and let
$\mu \colon \mathbb{R} \to \mathbb{R}$ be antitone with $r + \mu(r) \ge \varepsilon$ for
$r \ge 0$. For
$X = \{\xi < \alpha, \eta < \beta, Q - \mu(\xi + 2\eta) \le -\varepsilon\}$ and
$A = \{\xi < \alpha, \eta < \beta, Q \le -\varepsilon\}$, the real vector space
$H_k(X, X \cap A; \mathbb{R})$ is finite-dimensional, of dimension $1$ for $k = d$ and $0$ for
$k \ne d$. -/
theorem isHandlePair_morseHandle {d n : ℕ} (hd : d ≤ n) {ε α β : ℝ} (hε : 0 < ε)
    (hεα : ε < α) (hβ : 0 < β) {μ : ℝ → ℝ} (hμ : Antitone μ)
    (hμε : ∀ r, 0 ≤ r → ε ≤ r + μ r) :
    IsHandlePair
      {y : EuclideanSpace ℝ (Fin n) | morseNeg d n y < α ∧ morsePos d n y < β ∧
        morseQuadratic d n y - μ (morseNeg d n y + 2 * morsePos d n y) ≤ -ε}
      {y : EuclideanSpace ℝ (Fin n) | morseNeg d n y < α ∧ morsePos d n y < β ∧
        morseQuadratic d n y ≤ -ε} d := by
  change IsHandlePair (handleX d n ε α β μ) (handleA d n ε α β) d
  have hX := contractible_handleX (d := d) (n := n) hε hεα hβ hμ hμε
  intro k
  let P := TopPair.ofSubset (X := TopCat.of (handleX d n ε α β μ))
    {x : handleX d n ε α β μ | (x : EuclideanSpace ℝ (Fin n)) ∈ handleA d n ε α β}
  have : ContractibleSpace P.fst := hX
  change Module.Finite ℝ ((relativeSingularHomologyFunctor _ (ModuleCat.of ℝ ℝ) k).obj P) ∧
    Module.finrank ℝ ((relativeSingularHomologyFunctor _ (ModuleCat.of ℝ ℝ) k).obj P) =
      if k = d then 1 else 0
  cases d with
  | zero =>
    have : IsEmpty P.snd := ⟨fun y => by
      have h := y.2.2.2
      rw [morseQuadratic_eq_morsePos_sub_morseNeg] at h
      have h0 : morseNeg 0 n y.1.1 = 0 := by simp [morseNeg]
      linarith [morsePos_nonneg 0 n y.1.1]⟩
    let e := singularHomologyEmptyPairObjIso _ (ModuleCat.of ℝ ℝ) P k
    cases k with
    | zero =>
      let l := (e.symm ≪≫ singularHomologyZeroIso_of_contractible _ (ModuleCat.of ℝ ℝ)
        (handleX 0 n ε α β μ)).toLinearEquiv
      exact ⟨.equiv l.symm, by rw [l.finrank_eq]; exact (Module.finrank_self ℝ).trans (by simp)⟩
    | succ j =>
      have := ModuleCat.isZero_iff_subsingleton.mp
        ((isZero_singularHomology_of_contractible _ (ModuleCat.of ℝ ℝ) (j + 1)
          (Nat.succ_ne_zero j) (handleX 0 n ε α β μ)).of_iso e.symm)
      exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
  | succ m =>
    let h : ContinuousMap.HomotopyEquiv P.snd (TopCat.sphere.{0} m) :=
      (handleSphereEquiv hd hε hεα hβ hμ hμε).trans
        (Homeomorph.ulift.symm.toHomotopyEquiv)
    cases k with
    | zero =>
      have w₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 :=
        ⟨EuclideanSpace.single 0 1, by simp⟩
      have hne : Nonempty P.snd := ⟨h.invFun (ULift.up w₀)⟩
      have := ModuleCat.isZero_iff_subsingleton.mp
        (isZero_relativeSingularHomologyZero_of_pathConnectedSpace _ (ModuleCat.of ℝ ℝ) P hne)
      exact ⟨inferInstance, by simp [Module.finrank_zero_of_subsingleton]⟩
    | succ j =>
      let e := relativeSingularHomologyReducedIsoOfContractibleAmbient _ (ModuleCat.of ℝ ℝ) P j ≪≫
        reducedSingularHomologyMapIso _ j (TopCat.ofHom h.toFun) (TopCat.ofHom h.invFun)
          h.left_inv.some h.right_inv.some (ModuleCat.of ℝ ℝ)
      by_cases hj : j = m
      · subst hj
        let l := (e ≪≫ reducedSphereHomologyIso (ModuleCat.of ℝ ℝ) j).toLinearEquiv
        exact ⟨.equiv l.symm, by rw [l.finrank_eq]; exact (Module.finrank_self ℝ).trans (by simp)⟩
      · have := ModuleCat.isZero_iff_subsingleton.mp
          ((isZero_reducedSphere_of_ne m j hj).of_iso e)
        exact ⟨inferInstance, by simp [hj, Module.finrank_zero_of_subsingleton]⟩

end MathlibExt.Geometry.Manifold.MorseInequalities
