/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.ContinuousPartialsContDiff
import MathlibExt.Analysis.Calculus.CoordinateLipschitz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Bounded second coordinate partials

Existence of all ordered second partials, with uniform bounds on the two mixed ones, gives a
continuously differentiable planar function. With separate uniform bounds on all four, the
differential is globally Lipschitz, and the first-order Taylor error admits a quadratic bound that
keeps the individual coordinate bounds.
-/

public section

open Set Filter Metric
open scoped NNReal Topology ContDiff

namespace BoundedSecondPartials

local notation "Plane" => (Fin 2 → ℝ)
private abbrev e (i : Fin 2) : Plane := Pi.single i 1

variable {f : Plane → ℝ} {g : Fin 2 → Plane → ℝ} {H : Fin 2 → Fin 2 → Plane → ℝ}
  {M : Fin 2 → Fin 2 → ℝ≥0}

-- Every coordinate slice of a first partial is differentiable, with derivative bounded by the
-- corresponding second-partial bound; these are the hypotheses of the `CoordinateLipschitz`
-- estimates.
private theorem slice_bounds (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (e j))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (i : Fin 2) :
    (∀ z j, Differentiable ℝ (fun t => g i (Function.update z j t))) ∧
      ∀ z j t, ‖deriv (fun u => g i (Function.update z j u)) t‖ ≤ M i j := by
  have hd (z : Plane) (j : Fin 2) (t : ℝ) :
      HasDerivAt (fun u => g i (Function.update z j u)) (H i j (Function.update z j t)) t := by
    have hs : HasDerivAt (fun r : ℝ => g i (Function.update z j t + (r - t) • e j))
        (H i j (Function.update z j t)) t :=
      HasDerivAt.comp_sub_const t t (by simpa [HasLineDerivAt] using h₂ i j (Function.update z j t))
    convert hs using 2 with r
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp [e]
    · simp [e, hk]
  exact ⟨fun z j t => (hd z j t).differentiableAt, fun z j t => by
    rw [(hd z j t).deriv, Real.norm_eq_abs]; exact hb i j _⟩

private theorem differential
    (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (e i))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (e j))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (x : Plane) :
    HasFDerivAt f (∑ i, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (g i x)) x :=
  MetaMathlibExt.hasFDerivAt_of_hasLineDerivAt_single (.of_forall fun y i => h₁ i y)
    (fun i => (CoordinateLipschitz.lipschitzWith_sum_of_bounded_coordinate_derivs (M := M i)
      (slice_bounds h₂ hb i).1 (slice_bounds h₂ hb i).2).continuous.continuousAt)

/-- **Bounded mixed second partials imply continuous differentiability in the plane.**
Let $f:\mathbb R^2\to\mathbb R$ have both first partials everywhere. Suppose each first partial
has both coordinate partials everywhere, and the two mixed second partials
$\partial_j\partial_i f$ with $i\ne j$ are bounded in absolute value. Then $f$ is $C^1$.
Continuity of the second partials is not assumed, and the pure second partials need not be
bounded: each first partial is Lipschitz in the other coordinate and continuous in its own.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§8.6, Exercise 8.6.6, p. 63, where each of the four second partials is bounded; that exercise is a
special case. -/
theorem contDiff_of_bounded_second_partials {f : (Fin 2 → ℝ) → ℝ}
    (h₁ : ∀ i x, LineDifferentiableAt ℝ f x (Pi.single i 1))
    (h₂ : ∀ i j x, LineDifferentiableAt ℝ (fun p => lineDeriv ℝ f p (Pi.single i 1)) x
      (Pi.single j 1))
    (hb : ∀ i j, i ≠ j → ∃ C : ℝ≥0, ∀ x,
      |lineDeriv ℝ (fun p => lineDeriv ℝ f p (Pi.single i 1)) x (Pi.single j 1)| ≤ C) :
    ContDiff ℝ 1 f := by
  apply contDiffOn_univ.mp
  apply (MetaMathlibExt.contDiffOn_one_iff_lineDeriv_single isOpen_univ).mpr
  intro i
  refine ⟨fun x _ => h₁ i x, ?_⟩
  rw [continuousOn_univ]
  set G : (Fin 2 → ℝ) → ℝ := fun p => lineDeriv ℝ f p (Pi.single i 1) with hG
  have hd : ∀ (j : Fin 2) (z : Fin 2 → ℝ) (t : ℝ), HasDerivAt (fun u => G (Function.update z j u))
      (lineDeriv ℝ G (Function.update z j t) (Pi.single j 1)) t := by
    intro j z t
    have hs : HasDerivAt (fun r : ℝ => G (Function.update z j t + (r - t) • Pi.single j 1))
        (lineDeriv ℝ G (Function.update z j t) (Pi.single j 1)) t :=
      HasDerivAt.comp_sub_const t t
        (by simpa [HasLineDerivAt] using (h₂ i j (Function.update z j t)).hasLineDerivAt)
    convert hs using 2 with r
    congr 1
    funext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk]
  clear_value G
  obtain ⟨j, hji⟩ : ∃ j : Fin 2, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨C, hC⟩ := hb i j hji.symm
  have hcont : ∀ z, Continuous fun t => G (Function.update z i t) := fun z =>
    continuous_iff_continuousAt.2 fun t => (hd i z t).continuousAt
  have hlip : ∀ z, LipschitzWith C fun t => G (Function.update z j t) := by
    intro z
    apply lipschitzWith_of_nnNorm_deriv_le (fun t => (hd j z t).differentiableAt)
    intro t
    rw [(hd j z t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, hG]
    exact hC _
  let φ : ℝ × ℝ → (Fin 2 → ℝ) := fun p => Function.update (Function.update 0 i p.2) j p.1
  have hφ : Continuous (G ∘ φ) := by
    apply continuous_prod_of_continuous_lipschitzWith _ C
    · intro s
      have : (fun t => (G ∘ φ) (s, t)) =
          fun t => G (Function.update (Function.update 0 j s) i t) := by
        funext t
        simp only [Function.comp, φ]
        rw [Function.update_comm hji.symm]
      rw [this]
      exact hcont (Function.update 0 j s)
    · intro t
      exact hlip (Function.update 0 i t)
  have hk : ∀ k : Fin 2, k = i ∨ k = j := by
    intro k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  have hrec : G = (G ∘ φ) ∘ fun p : Fin 2 → ℝ => (p j, p i) := by
    funext p
    simp only [Function.comp, φ]
    congr 1
    funext k
    rcases hk k with rfl | rfl
    · simp [hji.symm]
    · simp
  rw [hrec]
  exact hφ.comp (by fun_prop)

/-- **Lipschitz bound for the differential from bounded second partials.**
In the real plane with the maximum norm, suppose $g_i=\partial_i f$ exists everywhere and
$H_{ij}=\partial_j g_i$ exists everywhere with $|H_{ij}|\le M_{ij}$ for nonnegative constants
$M_{ij}$. The Fréchet differential of $f$ is globally Lipschitz in operator norm with constant
$\sum_{i,j} M_{ij}$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.6, p. 63, asks only for continuous differentiability. The global Lipschitz estimate and its
constant are derived here. -/
theorem lipschitz_fderiv (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (Pi.single i 1))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (Pi.single j 1))
    (hb : ∀ i j x, |H i j x| ≤ M i j) : LipschitzWith (∑ i, ∑ j, M i j) (fderiv ℝ f) := by
  apply LipschitzWith.of_dist_le_mul; intro y x
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity); intro v
  have form (z : Plane) : fderiv ℝ f z v = ∑ i, v i * g i z := by
    rw [(differential h₁ h₂ hb z).fderiv]; simp [smul_eq_mul]
  rw [sub_apply, form, form, ← Finset.sum_sub_distrib, Real.norm_eq_abs]
  simp_rw [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum; intro i _
  rw [abs_mul, mul_comm, mul_assoc]
  have hgi := (CoordinateLipschitz.lipschitzWith_sum_of_bounded_coordinate_derivs (M := M i)
    (slice_bounds h₂ hb i).1 (slice_bounds h₂ hb i).2).dist_le_mul y x
  rw [Real.dist_eq] at hgi
  exact (mul_le_mul_of_nonneg_right hgi (abs_nonneg _)).trans
    (by rw [← mul_assoc]; gcongr; exact norm_le_pi_norm v i)

/-- **A quadratic linearization error with individual second-partial bounds.**
For a real planar function $f$, suppose $g_i=\partial_i f$ and $H_{ij}=\partial_j g_i$ exist
everywhere, with $|H_{ij}|\le M_{ij}$ everywhere. For any displacement $v$ from $x$, the absolute
error in the linear approximation is at most $\tfrac12\sum_{i,j} M_{ij}|v_i||v_j|$. No joint
differentiability of the first partials is assumed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.6, Exercise
8.6.6, p. 63, poses the $C^1$ regularity problem. The quadratic error bound, its factor $1/2$
and its entrywise weights are derived here. -/
theorem abs_linearization_error (h₁ : ∀ i x, HasLineDerivAt ℝ f (g i x) x (Pi.single i 1))
    (h₂ : ∀ i j x, HasLineDerivAt ℝ (g i) (H i j x) x (Pi.single j 1))
    (hb : ∀ i j x, |H i j x| ≤ M i j) (x v : Fin 2 → ℝ) :
    |f (x + v) - f x - fderiv ℝ f x v| ≤ (∑ i, ∑ j, (M i j : ℝ) * |v j| * |v i|) / 2 := by
  let L (z : Plane) := fderiv ℝ f z v
  let K := ∑ i, ∑ j, (M i j : ℝ) * |v j| * |v i|
  have hL (z : Plane) : L z = ∑ i, v i * g i z := by
    dsimp [L]; rw [(differential h₁ h₂ hb z).fderiv]; simp [smul_eq_mul]
  let R (t : ℝ) := f (x + t • v) - f x - t * L x
  have hR (t : ℝ) : HasDerivAt R (L (x + t • v) - L x) t := by
    have hpath : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id' t).smul_const v).const_add x
    have hline := (differential h₁ h₂ hb (x + t • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      t hpath
    simpa [R, L, Function.comp_def] using
      (hline.sub_const (f x)).fun_sub ((hasDerivAt_id' t).mul_const (L x))
  have hbound (t : ℝ) (ht : 0 ≤ t) : |L (x + t • v) - L x| ≤ t * K := by
    rw [hL, hL, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold K; rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _
    have h := CoordinateLipschitz.dist_le_sum_of_bounded_coordinate_derivs (M := M i)
      (slice_bounds h₂ hb i).1 (slice_bounds h₂ hb i).2 (x + t • v) x
    simp only [Real.dist_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul,
      abs_of_nonneg ht] at h
    calc |v i * (g i (x + t • v) - g i x)| ≤ |v i| * (∑ j, (M i j : ℝ) * (t * |v j|)) := by
           rw [abs_mul]; gcongr
         _ = t * ∑ j, (M i j : ℝ) * |v j| * |v i| := by
           simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  have hQ (t : ℝ) : HasDerivAt (fun s : ℝ => K / 2 * s ^ 2) (t * K) t := by
    convert (hasDerivAt_pow 2 t).const_mul (K / 2) using 1; push_cast; ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := R) (B := fun s => K / 2 * s ^ 2) (fun s _ => (hR s).continuousAt.continuousWithinAt)
    (fun s _ => (hR s).hasDerivWithinAt) (by simp [R]) hQ (fun t ht => hbound t ht.1)
    (x := 1) (by norm_num)
  simpa [R, L, K, Real.norm_eq_abs] using h

end BoundedSecondPartials
