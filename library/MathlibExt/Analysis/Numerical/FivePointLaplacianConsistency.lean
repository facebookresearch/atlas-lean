/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Analysis.Numerical.FivePointLaplacian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import MathlibExt.Analysis.Numerical.CenteredSecondDifference

/-!
# Consistency of the five-point Laplacian

On the unit square $\bar\Omega = [0, 1]^2$, with the mesh of width $h = 1/N$, the five-point
Laplacian $\Delta_h$ of `MathlibExt.Analysis.Numerical.FivePointLaplacian`, applied to the values
of a function $v$ at the mesh points $(i/N, j/N)$, approximates the Laplacian
$\Delta v = \partial^2 v/\partial x^2 + \partial^2 v/\partial y^2$ at the interior mesh points.
The largest error over the interior mesh tends to $0$ as $N \to \infty$ for $v$ of class $C^2$
on $\bar\Omega$, and is at most $\frac{h^2}{6} M_4$ for $v$ of class $C^4$, where $M_4$ is the
larger of the suprema of $|\partial^4 v/\partial x^4|$ and $|\partial^4 v/\partial y^4|$ over
$\bar\Omega$.

## Main statements

* `MathlibExt.Analysis.Numerical.FivePointLaplacian.fivePointLaplacian_consistency`: both
  statements.

## Implementation notes

The partial derivatives of $v$ in $x$ and in $y$ are the derivatives of $v$ along the
horizontal and vertical lines through the point, and "of class $C^k$ on $\bar\Omega$" is
`ContDiffOn ℝ k v (Icc 0 1 ×ˢ Icc 0 1)`. On the closed square the derivatives along a line are
taken within $[0, 1]$; at the interior mesh points they are the ordinary ones. Along a line
these derivatives are the iterated Fréchet derivatives of $v$ within the square, applied to the
direction of the line, so they are continuous on the compact square. The fourth-order bound
then follows from `MathlibExt.Analysis.Numerical.exists_centered_second_difference_eq`. The
second-order statement follows from first-order Taylor expansions with Lagrange remainder and
the uniform continuity of the second derivatives on the square.

## References

* [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential
  Equations*][arnold2018numerical]
-/

open Set Filter Topology
open scoped Pointwise

namespace MathlibExt.Analysis.Numerical.FivePointLaplacian

/-- Along a horizontal line, the derivatives of `v` within `[0, 1]` are its iterated Fréchet
derivatives within the unit square applied to the direction `(1, 0)`. -/
private theorem iteratedDerivWithin_horizontal {n : WithTop ℕ∞} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Icc 0 1 ×ˢ Icc 0 1)) {k : ℕ} (hk : k ≤ n) {t y : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun s => v (s, y)) (Icc 0 1) t =
      iteratedFDerivWithin ℝ k v (Icc 0 1 ×ˢ Icc 0 1) (t, y) (fun _ => (1, 0)) := by
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hSdef
  set a : ℝ × ℝ := (0, y) with hadef
  set S₁ : Set (ℝ × ℝ) := (fun z => z + a) ⁻¹' S with hS₁def
  have hS₁eq : S₁ = Icc 0 1 ×ˢ Icc (-y) (1 - y) := by
    ext ⟨z₁, z₂⟩
    simp only [hS₁def, hSdef, hadef, mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  have hS₁ : UniqueDiffOn ℝ S₁ := by
    rw [hS₁eq]
    exact (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by linarith))
  have hpre : (ContinuousLinearMap.inl ℝ ℝ ℝ) ⁻¹' S₁ = Icc 0 1 := by
    ext s
    simp [hS₁def, hSdef, hadef, hy.1, hy.2]
  have hadd : ContDiff ℝ n (fun z : ℝ × ℝ => z + a) := contDiff_id.add contDiff_const
  have hf₁ : ContDiffOn ℝ n (fun z => v (z + a)) S₁ :=
    hv.comp hadd.contDiffOn (fun z hz => hz)
  have hcomp : (fun s => v (s, y)) = (fun z => v (z + a)) ∘ ContinuousLinearMap.inl ℝ ℝ ℝ := by
    ext s
    simp [hadef]
  have hSa : a +ᵥ S₁ = S := by
    ext q
    simp only [mem_vadd_set, hS₁def, mem_preimage, vadd_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [add_comm]
    · intro hq
      exact ⟨q - a, by simpa using hq, by abel⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, hcomp, ← hpre,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right _ hf₁ hS₁
      (by rw [hpre]; exact uniqueDiffOn_Icc zero_lt_one)
      (by simp [hS₁def, hSdef, hadef, ht.1, ht.2, hy.1, hy.2]) hk,
    iteratedFDerivWithin_comp_add_right, hSa]
  simp [hadef]

/-- Along a vertical line, the derivatives of `v` within `[0, 1]` are its iterated Fréchet
derivatives within the unit square applied to the direction `(0, 1)`. -/
private theorem iteratedDerivWithin_vertical {n : WithTop ℕ∞} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Icc 0 1 ×ˢ Icc 0 1)) {k : ℕ} (hk : k ≤ n) {x s : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    iteratedDerivWithin k (fun r => v (x, r)) (Icc 0 1) s =
      iteratedFDerivWithin ℝ k v (Icc 0 1 ×ˢ Icc 0 1) (x, s) (fun _ => (0, 1)) := by
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 with hSdef
  set a : ℝ × ℝ := (x, 0) with hadef
  set S₁ : Set (ℝ × ℝ) := (fun z => z + a) ⁻¹' S with hS₁def
  have hS₁eq : S₁ = Icc (-x) (1 - x) ×ˢ Icc 0 1 := by
    ext ⟨z₁, z₂⟩
    simp only [hS₁def, hSdef, hadef, mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hS₁ : UniqueDiffOn ℝ S₁ := by
    rw [hS₁eq]
    exact (uniqueDiffOn_Icc (by linarith)).prod (uniqueDiffOn_Icc zero_lt_one)
  have hpre : (ContinuousLinearMap.inr ℝ ℝ ℝ) ⁻¹' S₁ = Icc 0 1 := by
    ext r
    simp [hS₁def, hSdef, hadef, hx.1, hx.2]
  have hadd : ContDiff ℝ n (fun z : ℝ × ℝ => z + a) := contDiff_id.add contDiff_const
  have hf₁ : ContDiffOn ℝ n (fun z => v (z + a)) S₁ :=
    hv.comp hadd.contDiffOn (fun z hz => hz)
  have hcomp : (fun r => v (x, r)) = (fun z => v (z + a)) ∘ ContinuousLinearMap.inr ℝ ℝ ℝ := by
    ext r
    simp [hadef]
  have hSa : a +ᵥ S₁ = S := by
    ext q
    simp only [mem_vadd_set, hS₁def, mem_preimage, vadd_eq_add]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [add_comm]
    · intro hq
      exact ⟨q - a, by simpa using hq, by abel⟩
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, hcomp, ← hpre,
    ContinuousLinearMap.iteratedFDerivWithin_comp_right _ hf₁ hS₁
      (by rw [hpre]; exact uniqueDiffOn_Icc zero_lt_one)
      (by simp [hS₁def, hSdef, hadef, hx.1, hx.2, hs.1, hs.2]) hk,
    iteratedFDerivWithin_comp_add_right, hSa]
  simp [hadef]

/-- The derivatives of `v` along horizontal lines are continuous on the unit square. -/
private theorem continuousOn_iteratedDerivWithin_horizontal {n : WithTop ℕ∞} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Icc 0 1 ×ˢ Icc 0 1)) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDerivWithin k (fun s => v (s, q.2)) (Icc 0 1) q.1)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  refine ((continuous_eval_const fun _ : Fin k => ((1 : ℝ), (0 : ℝ))).comp_continuousOn
    (hv.continuousOn_iteratedFDerivWithin hk hS)).congr fun q hq => ?_
  exact iteratedDerivWithin_horizontal hv hk hq.1 hq.2

/-- The derivatives of `v` along vertical lines are continuous on the unit square. -/
private theorem continuousOn_iteratedDerivWithin_vertical {n : WithTop ℕ∞} {v : ℝ × ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Icc 0 1 ×ˢ Icc 0 1)) {k : ℕ} (hk : k ≤ n) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDerivWithin k (fun r => v (q.1, r)) (Icc 0 1) q.2)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  have hS : UniqueDiffOn ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)
  refine ((continuous_eval_const fun _ : Fin k => ((0 : ℝ), (1 : ℝ))).comp_continuousOn
    (hv.continuousOn_iteratedFDerivWithin hk hS)).congr fun q hq => ?_
  exact iteratedDerivWithin_vertical hv hk hq.1 hq.2

/-- For an index `i` with `1 ≤ i ≤ N - 1`, the mesh width `1 / N` is positive, and the two
neighbours `i / N - 1 / N` and `i / N + 1 / N` of the mesh coordinate `i / N` lie in `[0, 1]`:
`0 ≤ i / N - 1 / N` and `i / N + 1 / N ≤ 1`. -/
private theorem mesh_bounds {N : ℕ} {i : ℤ} (hi : 1 ≤ i) (hi' : i ≤ (N : ℤ) - 1) :
    0 < 1 / (N : ℝ) ∧ 0 ≤ (i : ℝ) / N - 1 / N ∧ (i : ℝ) / N + 1 / N ≤ 1 := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast (show (2 : ℤ) ≤ N by omega)
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hi2 : (i : ℝ) ≤ N - 1 := by exact_mod_cast hi'
  have hNpos : (0 : ℝ) < N := by linarith
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← sub_div]
    exact div_nonneg (by linarith) hNpos.le
  · rw [← add_div, div_le_one hNpos]
    linarith

/-- On the restriction of `v` to the mesh, the five-point Laplacian at an interior index is
the sum of the centered second differences in `x` and in `y`. -/
private theorem fivePointLaplacian_restrict_eq (v : ℝ × ℝ → ℝ) {N : ℕ} (p : ↥(interiorMesh N)) :
    fivePointLaplacian N (fun q : ↥(closedMesh N) => v ((q.val.1 : ℝ) / N, (q.val.2 : ℝ) / N)) p =
      (v ((p.val.1 : ℝ) / N + 1 / N, (p.val.2 : ℝ) / N) -
          2 * v ((p.val.1 : ℝ) / N, (p.val.2 : ℝ) / N) +
          v ((p.val.1 : ℝ) / N - 1 / N, (p.val.2 : ℝ) / N)) / (1 / (N : ℝ)) ^ 2 +
        (v ((p.val.1 : ℝ) / N, (p.val.2 : ℝ) / N + 1 / N) -
          2 * v ((p.val.1 : ℝ) / N, (p.val.2 : ℝ) / N) +
          v ((p.val.1 : ℝ) / N, (p.val.2 : ℝ) / N - 1 / N)) / (1 / (N : ℝ)) ^ 2 := by
  rw [fivePointLaplacian_apply_restrict N (fun z => v ((z.1 : ℝ) / N, (z.2 : ℝ) / N)) p]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one, add_div, sub_div]
  ring

/-- For a function of class `C²` on `[x - h, x + h]` with `h > 0`, the centered second
difference quotient is the average of the second derivative at two interior points. -/
private theorem exists_centered_second_difference_eq_avg {f : ℝ → ℝ} {x h : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 2 f (Icc (x - h) (x + h))) :
    ∃ ξ₁ ∈ Ioo (x - h) (x + h), ∃ ξ₂ ∈ Ioo (x - h) (x + h),
      (f (x + h) - 2 * f x + f (x - h)) / h ^ 2 =
        (iteratedDeriv 2 f ξ₁ + iteratedDeriv 2 f ξ₂) / 2 := by
  have hlx := sub_lt_self x hh
  have hxr := lt_add_of_pos_right x hh
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (Icc_mem_nhds hlx hxr)
  -- A first-order Taylor expansion with Lagrange remainder from `x` to `y`.
  have taylor (y : ℝ) (hne : x ≠ y) (hsub : uIcc x y ⊆ Icc (x - h) (x + h)) :
      ∃ z ∈ uIoo x y, f y = f x + (y - x) * deriv f x + (y - x) ^ 2 / 2 * iteratedDeriv 2 f z := by
    have hu := uniqueDiffOn_uIcc hne
    have hfy : ContDiffOn ℝ 2 f (uIcc x y) := hf.mono hsub
    have hd := hfy.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hu
    obtain ⟨z, hz, ht⟩ := taylor_mean_remainder_lagrange hne hfy.of_succ
      (hd.mono Ioo_subset_Icc_self)
    have atX : iteratedDerivWithin 1 f (uIcc x y) x = iteratedDeriv 1 f x :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hfx.of_le (by norm_num)) left_mem_uIcc
    have hzI : z ∈ Ioo (x - h) (x + h) := by
      rcases le_total x y with hxy | hxy
      · rw [uIoo_of_le hxy] at hz
        rw [uIcc_of_le hxy] at hsub
        exact ⟨lt_of_lt_of_le hlx hz.1.le, lt_of_lt_of_le hz.2 (hsub ⟨hxy, le_rfl⟩).2⟩
      · rw [uIoo_of_ge hxy] at hz
        rw [uIcc_of_ge hxy] at hsub
        exact ⟨lt_of_le_of_lt (hsub ⟨le_rfl, hxy⟩).1 hz.1, lt_trans hz.2 hxr⟩
    have atZ : iteratedDerivWithin 2 f (uIcc x y) z = iteratedDeriv 2 f z :=
      iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt (Icc_mem_nhds hzI.1 hzI.2))
        (Ioo_subset_Icc_self hz)
    refine ⟨z, hz, ?_⟩
    norm_num [taylorWithinEval_succ, atX, iteratedDeriv_one, atZ, smul_eq_mul,
      Nat.factorial] at ht
    linear_combination ht
  obtain ⟨ξ₁, hξ₁, h₁⟩ := taylor (x + h) hxr.ne (by
    rw [uIcc_of_le hxr.le]
    exact Icc_subset_Icc hlx.le le_rfl)
  obtain ⟨ξ₂, hξ₂, h₂⟩ := taylor (x - h) hlx.ne' (by
    rw [uIcc_of_ge hlx.le]
    exact Icc_subset_Icc le_rfl hxr.le)
  rw [uIoo_of_le hxr.le] at hξ₁
  rw [uIoo_of_ge hlx.le] at hξ₂
  refine ⟨ξ₁, ⟨hlx.trans hξ₁.1, hξ₁.2⟩, ξ₂, ⟨hξ₂.1, hξ₂.2.trans hxr⟩, ?_⟩
  rw [h₁, h₂]
  field_simp
  ring

/-- **Consistency of the five-point Laplacian.** Let $\Delta_h$ be the five-point Laplacian of
mesh width $h = 1/N$ on the unit square $\bar\Omega = [0, 1]^2$, applied to the values of
$v : \mathbb{R}^2 \to \mathbb{R}$ at the mesh points $(i/N, j/N)$, and let
$\Delta v = \partial^2 v/\partial x^2 + \partial^2 v/\partial y^2$, where the partial derivatives
are the second derivatives of $v$ along the horizontal and the vertical line through the point.
Let $e_N$ be the largest of the errors $|\Delta_h v - \Delta v|$ at the interior mesh points
$\Omega_h$, and $e_N = 0$ when there are none.

1. If $v$ is of class $C^2$ on $\bar\Omega$, then $e_N \to 0$ as $N \to \infty$.
2. If $v$ is of class $C^4$ on $\bar\Omega$, then $e_N \le \frac{h^2}{6} M_4$ for every $N$, where
   $M_4$ is the larger of the suprema over $\bar\Omega$ of $|\partial^4 v/\partial x^4|$ and
   $|\partial^4 v/\partial y^4|$, the fourth derivatives of $v$ along the horizontal and the
   vertical lines, taken within $[0, 1]$.

Source: [D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*
(Ch. 2, §1, pp. 8–9)][arnold2018numerical], Theorem 2.1, which states both parts, and the error
formula for the three-point difference on p. 8, from which the fourth-order bound follows. The
argument for the second-order part is derived here, from the uniform continuity of the second
derivatives on the square; the notes give the limit of the three-point difference at a single
point (p. 7). -/
public theorem fivePointLaplacian_consistency {v : ℝ × ℝ → ℝ} :
    (ContDiffOn ℝ 2 v (Icc 0 1 ×ˢ Icc 0 1) →
      Tendsto (fun N : ℕ => ⨆ p : ↥(interiorMesh N),
          |fivePointLaplacian N
              (fun q : ↥(closedMesh N) => v ((q.val.1 : ℝ) / N, (q.val.2 : ℝ) / N)) p -
            (iteratedDeriv 2 (fun t => v (t, (p.val.2 : ℝ) / N)) ((p.val.1 : ℝ) / N) +
              iteratedDeriv 2 (fun s => v ((p.val.1 : ℝ) / N, s)) ((p.val.2 : ℝ) / N))|)
        atTop (𝓝 0)) ∧
    (ContDiffOn ℝ 4 v (Icc 0 1 ×ˢ Icc 0 1) → ∀ N : ℕ,
      ⨆ p : ↥(interiorMesh N),
          |fivePointLaplacian N
              (fun q : ↥(closedMesh N) => v ((q.val.1 : ℝ) / N, (q.val.2 : ℝ) / N)) p -
            (iteratedDeriv 2 (fun t => v (t, (p.val.2 : ℝ) / N)) ((p.val.1 : ℝ) / N) +
              iteratedDeriv 2 (fun s => v ((p.val.1 : ℝ) / N, s)) ((p.val.2 : ℝ) / N))| ≤
        (1 / (N : ℝ)) ^ 2 / 6 *
          max (sSup ((fun q : ℝ × ℝ =>
                |iteratedDerivWithin 4 (fun t => v (t, q.2)) (Icc 0 1) q.1|) ''
                (Icc 0 1 ×ˢ Icc 0 1)))
            (sSup ((fun q : ℝ × ℝ =>
                |iteratedDerivWithin 4 (fun s => v (q.1, s)) (Icc 0 1) q.2|) ''
                (Icc 0 1 ×ˢ Icc 0 1)))) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨fun hv => ?_, fun hv N => ?_⟩
  · have hux := hK.uniformContinuousOn_of_continuous
      (continuousOn_iteratedDerivWithin_horizontal hv (k := 2) le_rfl)
    have huy := hK.uniformContinuousOn_of_continuous
      (continuousOn_iteratedDerivWithin_vertical hv (k := 2) le_rfl)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δx, hδx, hx⟩ := Metric.uniformContinuousOn_iff.1 hux (ε / 4) (by positivity)
    obtain ⟨δy, hδy, hy⟩ := Metric.uniformContinuousOn_iff.1 huy (ε / 4) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (lt_min hδx hδy)
    refine ⟨N₀ + 1, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
    refine lt_of_le_of_lt (Real.iSup_le (fun p => ?_) (by positivity)) (half_lt_self hε)
    obtain ⟨hi, hi', hj, hj'⟩ := (mem_interiorMesh_iff N p.val).mp p.property
    obtain ⟨hh, hx0, hx1⟩ := mesh_bounds hi hi'
    obtain ⟨-, hy0, hy1⟩ := mesh_bounds hj hj'
    set h := 1 / (N : ℝ) with hhdef
    set x := (p.val.1 : ℝ) / N with hxdef
    set y := (p.val.2 : ℝ) / N with hydef
    have hhδ : h < min δx δy := by
      refine lt_of_le_of_lt ?_ hN₀
      rw [hhdef]
      gcongr
      exact_mod_cast hN
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hyI : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hfx : ContDiffOn ℝ 2 (fun t => v (t, y)) (Icc 0 1) :=
      hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun t ht => ⟨ht, Ioo_subset_Icc_self hyI⟩
    have hgy : ContDiffOn ℝ 2 (fun s => v (x, s)) (Icc 0 1) :=
      hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨Ioo_subset_Icc_self hxI, hs⟩
    obtain ⟨ξ₁, hξ₁, ξ₂, hξ₂, hξe⟩ :=
      exists_centered_second_difference_eq_avg hh (hfx.mono (Icc_subset_Icc hx0 hx1))
    obtain ⟨η₁, hη₁, η₂, hη₂, hηe⟩ :=
      exists_centered_second_difference_eq_avg hh (hgy.mono (Icc_subset_Icc hy0 hy1))
    -- At points of `(0, 1)` the second derivatives along the lines are taken within `[0, 1]`.
    have hfx2 (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2 (fun t => v (t, y)) z =
        iteratedDerivWithin 2 (fun t => v (t, (z, y).2)) (Icc 0 1) (z, y).1 :=
      (iteratedDerivWithin_eq_iteratedDeriv hU (hfx.contDiffAt (Icc_mem_nhds hz.1 hz.2))
        (Ioo_subset_Icc_self hz)).symm
    have hgy2 (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : iteratedDeriv 2 (fun s => v (x, s)) z =
        iteratedDerivWithin 2 (fun s => v ((x, z).1, s)) (Icc 0 1) (x, z).2 :=
      (iteratedDerivWithin_eq_iteratedDeriv hU (hgy.contDiffAt (Icc_mem_nhds hz.1 hz.2))
        (Ioo_subset_Icc_self hz)).symm
    have hmem (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
        (a, b) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨Ioo_subset_Icc_self ha, Ioo_subset_Icc_self hb⟩
    have hin (z : ℝ) (hz : z ∈ Ioo (x - h) (x + h)) : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hin' (z : ℝ) (hz : z ∈ Ioo (y - h) (y + h)) : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hclose (z : ℝ) (hz : z ∈ Ioo (x - h) (x + h)) :
        |iteratedDeriv 2 (fun t => v (t, y)) z - iteratedDeriv 2 (fun t => v (t, y)) x| <
          ε / 4 := by
      rw [hfx2 z (hin z hz), hfx2 x hxI, ← Real.dist_eq]
      refine hx _ (hmem z y (hin z hz) hyI) _ (hmem x y hxI hyI) ?_
      have hzx : |z - x| < h := by
        rw [abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      exact hzx.trans (lt_of_lt_of_le hhδ (min_le_left _ _))
    have hclose' (z : ℝ) (hz : z ∈ Ioo (y - h) (y + h)) :
        |iteratedDeriv 2 (fun s => v (x, s)) z - iteratedDeriv 2 (fun s => v (x, s)) y| <
          ε / 4 := by
      rw [hgy2 z (hin' z hz), hgy2 y hyI, ← Real.dist_eq]
      refine hy _ (hmem x z hxI (hin' z hz)) _ (hmem x y hxI hyI) ?_
      have hzy : |z - y| < h := by
        rw [abs_lt]
        constructor <;> linarith [hz.1, hz.2]
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
      exact hzy.trans (lt_of_lt_of_le hhδ (min_le_right _ _))
    rw [fivePointLaplacian_restrict_eq v p]
    rw [hξe, hηe]
    have e1 := hclose ξ₁ hξ₁
    have e2 := hclose ξ₂ hξ₂
    have e3 := hclose' η₁ hη₁
    have e4 := hclose' η₂ hη₂
    rw [abs_lt] at e1 e2 e3 e4
    rw [abs_le]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  · have hbx := hK.bddAbove_image
      (continuousOn_iteratedDerivWithin_horizontal hv (k := 4) le_rfl).abs
    have hby := hK.bddAbove_image
      (continuousOn_iteratedDerivWithin_vertical hv (k := 4) le_rfl).abs
    set Mx := sSup ((fun q : ℝ × ℝ =>
      |iteratedDerivWithin 4 (fun t => v (t, q.2)) (Icc 0 1) q.1|) '' (Icc 0 1 ×ˢ Icc 0 1))
      with hMx
    set My := sSup ((fun q : ℝ × ℝ =>
      |iteratedDerivWithin 4 (fun s => v (q.1, s)) (Icc 0 1) q.2|) '' (Icc 0 1 ×ˢ Icc 0 1))
      with hMy
    have hMx0 : 0 ≤ Mx := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact abs_nonneg _)
    have hMy0 : 0 ≤ My := Real.sSup_nonneg (by rintro _ ⟨q, -, rfl⟩; exact abs_nonneg _)
    refine Real.iSup_le (fun p => ?_) (by positivity)
    obtain ⟨hi, hi', hj, hj'⟩ := (mem_interiorMesh_iff N p.val).mp p.property
    obtain ⟨hh, hx0, hx1⟩ := mesh_bounds hi hi'
    obtain ⟨-, hy0, hy1⟩ := mesh_bounds hj hj'
    set h := 1 / (N : ℝ) with hhdef
    set x := (p.val.1 : ℝ) / N with hxdef
    set y := (p.val.2 : ℝ) / N with hydef
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hyI : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hfx : ContDiffOn ℝ 4 (fun t => v (t, y)) (Icc 0 1) :=
      hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht => ⟨ht, hyI⟩
    have hgy : ContDiffOn ℝ 4 (fun s => v (x, s)) (Icc 0 1) :=
      hv.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨hxI, hs⟩
    obtain ⟨ξ, hξ, hξe⟩ :=
      exists_centered_second_difference_eq hh (hfx.mono (Icc_subset_Icc hx0 hx1))
    obtain ⟨η, hη, hηe⟩ :=
      exists_centered_second_difference_eq hh (hgy.mono (Icc_subset_Icc hy0 hy1))
    have hξI : ξ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    have hηI : η ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hη.1], by linarith [hη.2]⟩
    have hξM : |iteratedDeriv 4 (fun t => v (t, y)) ξ| ≤ Mx := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hU
        (hfx.contDiffAt (Icc_mem_nhds hξI.1 hξI.2)) (Ioo_subset_Icc_self hξI)]
      exact le_csSup hbx ⟨(ξ, y), ⟨Ioo_subset_Icc_self hξI, hyI⟩, rfl⟩
    have hηM : |iteratedDeriv 4 (fun s => v (x, s)) η| ≤ My := by
      rw [← iteratedDerivWithin_eq_iteratedDeriv hU
        (hgy.contDiffAt (Icc_mem_nhds hηI.1 hηI.2)) (Ioo_subset_Icc_self hηI)]
      exact le_csSup hby ⟨(x, η), ⟨hxI, Ioo_subset_Icc_self hηI⟩, rfl⟩
    rw [fivePointLaplacian_restrict_eq v p]
    rw [hξe, hηe]
    have habs (a b e f : ℝ) :
        |a + h ^ 2 / 12 * e + (b + h ^ 2 / 12 * f) - (a + b)| = h ^ 2 / 12 * |e + f| := by
      rw [show a + h ^ 2 / 12 * e + (b + h ^ 2 / 12 * f) - (a + b) = h ^ 2 / 12 * (e + f) by ring,
        abs_mul, abs_of_nonneg (by positivity)]
    rw [habs]
    calc h ^ 2 / 12 *
          |iteratedDeriv 4 (fun t => v (t, y)) ξ + iteratedDeriv 4 (fun s => v (x, s)) η|
      _ ≤ h ^ 2 / 12 * (Mx + My) := by
          gcongr
          exact (abs_add_le _ _).trans (add_le_add hξM hηM)
      _ ≤ h ^ 2 / 12 * (max Mx My + max Mx My) := by
          gcongr
          exacts [le_max_left _ _, le_max_right _ _]
      _ = h ^ 2 / 6 * max Mx My := by ring

end MathlibExt.Analysis.Numerical.FivePointLaplacian
