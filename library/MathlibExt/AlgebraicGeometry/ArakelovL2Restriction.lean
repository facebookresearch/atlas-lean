/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import MathlibExt.AlgebraicGeometry.ArakelovGromovInequality

/-!
# `L²` norms of sections under restriction to a submanifold

Let `M` be a compact complex manifold of dimension `n` with finitely many Hermitian holomorphic line
bundles, and `V` a closed complex submanifold of `M`. For a holomorphic section of the tensor
product of the powers of the bundles of multidegree `m`, the squared `L²` norm on `V` is at most a
constant times `(1 + ∑ m)^(2n)` times the squared `L²` norm on `M`, with a constant independent of
`m` and of the section.

## Main result

* `MetaMathlibExt.exists_integral_submanifold_sq_le_integral_sq`:
  `∫_V |s|² dΩ_V ≤ C (1 + ∑ m)^(2n) ∫_M |s|² dΩ_M`.

## References

* [A. Moriwaki, *Continuity of volumes on arithmetic varieties*][moriwaki2009continuity]
-/

public section

open MeasureTheory
open scoped ContDiff Manifold

namespace MetaMathlibExt

/-- The total volume of a compact complex manifold is finite. -/
private theorem isFiniteMeasure_measure {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    [MeasurableSpace M] [BorelSpace M] {U : Gromov.ChartCover n k M}
    (Ω : Gromov.PositiveVolume U) : IsFiniteMeasure Ω.measure := by
  cases isEmpty_or_nonempty M
  · infer_instance
  -- The section `1` of the empty tensor product has norm `1`. Gromov's inequality bounds this norm
  -- by a multiple of its integral, which would be `0` if the total volume were infinite.
  let H : Gromov.HermitianLines U 0 := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  let s : Gromov.Section H 0 := ⟨fun _ _ ↦ 1, fun _ ↦ analyticOnNhd_const, by simp⟩
  have hs : ∀ x, s.pointwiseNorm x = 1 := fun x ↦ by simp [Gromov.Section.pointwiseNorm, s]
  obtain ⟨C, -, h⟩ := gromov_sup_pow_le_integral U Ω H
  refine ⟨lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  have h1 := h 1 one_pos 0 s (Classical.arbitrary M)
  norm_num [hs, measureReal_def, htop] at h1

/-- **$L^2$ norms under restriction to a submanifold.** Let $M$ be a (possibly empty) compact
complex manifold of dimension $n$, $\bar H_1, \dots, \bar H_l$ holomorphic line bundles on $M$ with
smooth hermitian metrics, $V$ a closed complex submanifold of $M$ of dimension $d$, and $\Omega_M$,
$\Omega_V$ smooth positive volume forms on $M$ and $V$. There is a real constant $C$ such that

$$\int_V |s|_V|^2 \, \Omega_V \le C (m_1 + \dots + m_l + 1)^{2n} \int_M |s|^2 \, \Omega_M$$

for all integers $m_1, \dots, m_l \ge 0$ and all holomorphic sections $s$ on $M$ of
$H_1^{\otimes m_1} \otimes \dots \otimes H_l^{\otimes m_l}$, where $|s|$ is the pointwise norm of
the tensor product metric and $|s|_V|(y) = |s|(y)$ for $y \in V$.

Here a closed complex submanifold of dimension $d$ is a closed subset of $M$ whose subspace topology
carries a structure of complex manifold of dimension $d$ for which the inclusion in $M$ is a
holomorphic embedding. The line bundles and their metrics are given in local frames, and $\Omega_M$
by its densities, over one finite cover of $M$ by holomorphic charts, and $\Omega_V$ by its
densities over such a cover of $V$. The embedding condition, `_hemb`, belongs to the definition of a
submanifold, but the proof does not need it: it uses only that $V$ is closed and has finite volume.

Source: [A. Moriwaki, *Continuity of volumes on arithmetic varieties* (arXiv version 2,
Corollary 1.1.3, p. 8)][moriwaki2009continuity]. -/
theorem exists_integral_submanifold_sq_le_integral_sq {n d k k' l : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℂ) M] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω M]
    [MeasurableSpace M] [BorelSpace M] {U : Gromov.ChartCover n k M}
    (ΩM : Gromov.PositiveVolume U) (H : Gromov.HermitianLines U l)
    {V : Set M} (hV : IsClosed V)
    [ChartedSpace (Fin d → ℂ) V] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω V]
    (_hemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin n → ℂ) ω (Subtype.val : V → M))
    {W : Gromov.ChartCover d k' V} (ΩV : Gromov.PositiveVolume W) :
    ∃ C : ℝ, ∀ (m : Fin l → ℕ) (s : Gromov.Section H m),
      ∫ y : V, s.pointwiseNorm y ^ 2 ∂ΩV.measure ≤
        C * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) * ∫ x, s.pointwiseNorm x ^ 2 ∂ΩM.measure := by
  cases isEmpty_or_nonempty M
  · have := Function.isEmpty (Subtype.val : V → M)
    exact ⟨0, fun m s ↦ by simp [integral_of_isEmpty]⟩
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
  have := isFiniteMeasure_measure ΩV
  obtain ⟨C, -, h⟩ := gromov_sup_pow_le_integral U ΩM H
  refine ⟨ΩV.measure.real Set.univ * (C * 2 ^ (2 * n)), fun m s ↦ ?_⟩
  have hle : ∀ y, s.pointwiseNorm y ^ 2 ≤ C * 2 ^ (2 * n) * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) *
      ∫ x, s.pointwiseNorm x ^ 2 ∂ΩM.measure := fun y ↦ by
    simpa using h 2 two_pos m s y
  calc ∫ y : V, s.pointwiseNorm y ^ 2 ∂ΩV.measure
      ≤ ∫ _ : V, C * 2 ^ (2 * n) * (1 + ∑ a, (m a : ℝ)) ^ (2 * n) *
          ∫ x, s.pointwiseNorm x ^ 2 ∂ΩM.measure ∂ΩV.measure :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _) (integrable_const _)
          (.of_forall fun y ↦ hle y)
    _ = _ := by rw [integral_const, smul_eq_mul]; ring

end MetaMathlibExt
