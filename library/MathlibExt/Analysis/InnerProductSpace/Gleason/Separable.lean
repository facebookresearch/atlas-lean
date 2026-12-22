/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/Gleason.lean` (leanprover/lean-eval, https://github.com/leanprover/lean-eval),
revision `38361be884302c7edce1908c4aef8296eb2cb27e`, problem `gleason_theorem_separable` (submitter
Kim Morrison).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
lean-eval ships no `NOTICE` file.
Changes made: the statement and docstring of `gleason_theorem_separable` are moved here from
`WantedExt/Analysis/GleasonWanted.lean` (namespace `MathlibExt.Analysis.GleasonWanted.Analysis`)
unchanged, and proved.
-/
module

public import MathlibExt.Analysis.InnerProductSpace.Gleason.SphereFinite
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Gleason's theorem for separable Hilbert spaces

Let `H` be a separable complex Hilbert space of dimension at least `3` and `f` a frame function
on its unit sphere. By `SphereFrameFunction.exists_isPositive_subspace`, the quadratic extension
`q x = ‖x‖² f (x / ‖x‖)` of `f` is the quadratic form of a positive operator on every
finite-dimensional subspace of dimension at least `3`, and any finitely many vectors of `H` lie
in such a subspace. This file patches these local representations together: the complex
polarization of `q` is a bounded sesquilinear form, and the Riesz representation
(`InnerProductSpace.continuousLinearMapOfBilin`) turns it into a positive operator `ρ` with
`f x = Re ⟪x, ρ x⟫` on the unit sphere.

## Main declarations

* `exists_finiteDimensional_superset`: in a space of dimension at least `3`, every finite set
  lies in a finite-dimensional subspace of dimension at least `3`.
* `exists_isPositive_of_locally_isPositive`: a function that is locally the quadratic form of a
  positive operator, and bounded by `‖x‖²`, is the quadratic form of a positive operator.
* `gleason_theorem_separable`: Gleason's theorem for separable Hilbert spaces.

## References

* A. M. Gleason, *Measures on the closed subspaces of a Hilbert space*, J. Math. Mech. 6 (1957),
  885-893.
-/

@[expose] public section

-- The declaration names are kept from the wanted statements they prove.
set_option linter.dupNamespace false

namespace MathlibExt.Analysis.Gleason

open Module Submodule InnerProductSpace
open scoped InnerProductSpace ComplexOrder

-- In a complex vector space of dimension at least `3`, every finite set lies in a
-- finite-dimensional subspace of dimension at least `3`.
theorem exists_finiteDimensional_superset {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hdim : 3 ≤ Module.rank ℂ V) (s : Finset V) :
    ∃ M : Submodule ℂ V, FiniteDimensional ℂ M ∧ 3 ≤ finrank ℂ M ∧ ∀ x ∈ s, x ∈ M := by
  classical
  obtain ⟨t, ht, hli⟩ :=
    (le_rank_iff_exists_linearIndependent_finset (K := ℂ) (V := V) (n := 3)).mp
      (by exact_mod_cast hdim)
  refine ⟨span ℂ ((t ∪ s : Finset V) : Set V), inferInstance, ?_,
    fun x hx => subset_span (by simp [hx])⟩
  have h3 : finrank ℂ (span ℂ (t : Set V)) = 3 := by
    rw [finrank_span_finset_eq_card hli, ht]
  have hle : span ℂ (t : Set V) ≤ span ℂ ((t ∪ s : Finset V) : Set V) :=
    span_mono (by simp)
  have := Submodule.finrank_mono hle
  omega

/-- The norm of `a - b - I c + I d` is at most `a + b + c + d` for nonnegative reals
`a, b, c, d`. -/
private theorem norm_polarization_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) :
    ‖(a : ℂ) - b - Complex.I * c + Complex.I * d‖ ≤ a + b + c + d := by
  calc ‖(a : ℂ) - b - Complex.I * c + Complex.I * d‖
      ≤ ‖(a : ℂ) - b - Complex.I * c‖ + ‖Complex.I * d‖ := norm_add_le _ _
    _ ≤ ‖(a : ℂ) - b‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ := by
        gcongr
        exact norm_sub_le _ _
    _ ≤ ‖(a : ℂ)‖ + ‖(b : ℂ)‖ + ‖Complex.I * c‖ + ‖Complex.I * d‖ := by
        gcongr
        exact norm_sub_le _ _
    _ = a + b + c + d := by
        simp [Complex.norm_real, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg hc,
          abs_of_nonneg hd]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Patching local quadratic representations.** Let $H$ be a complex Hilbert space of dimension at
least $3$, possibly infinite (separability is not assumed), and $q : H \to \mathbb{R}$ a function
with $0 \le q(x) \le \|x\|^2$ for every $x \in H$. Suppose that on every finite-dimensional subspace
$M$ of $H$ of dimension at least $3$ there is a continuous linear operator $T$ on $M$ that is
positive (self-adjoint, with $\operatorname{Re} \langle T x, x \rangle \ge 0$ for every $x \in M$)
with $q(z) = \operatorname{Re} \langle T z, z \rangle$ for every $z \in M$. Then there is a
continuous linear operator $\rho$ on $H$ that is positive (self-adjoint, with
$\operatorname{Re} \langle \rho x, x \rangle \ge 0$ for every $x$) and satisfies
$q(x) = \operatorname{Re} \langle \rho x, x \rangle$ for every $x \in H$. -/
theorem exists_isPositive_of_locally_isPositive (hdim : 3 ≤ Module.rank ℂ H) (q : H → ℝ)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ ‖x‖ ^ 2)
    (hrep : ∀ (M : Submodule ℂ H) [FiniteDimensional ℂ M], 3 ≤ finrank ℂ M →
      ∃ T : M →L[ℂ] M, T.IsPositive ∧ ∀ z : M, q z = (⟪T z, z⟫_ℂ).re) :
    ∃ ρ : H →L[ℂ] H, ρ.IsPositive ∧ ∀ x, q x = (⟪ρ x, x⟫_ℂ).re := by
  classical
  -- The complex polarization of `q`.
  let S : H → H → ℂ := fun v w =>
    ((q (v + w) : ℂ) - q (v - w) - Complex.I * q (v + Complex.I • w) +
      Complex.I * q (v - Complex.I • w)) / 4
  -- On a subspace where `q` is the quadratic form of a positive `T`, `S v w = ⟪T v, w⟫`.
  have hlocal : ∀ s : Finset H, ∃ M : Submodule ℂ H, ∃ hs : ∀ x ∈ s, x ∈ M,
      ∃ T : M →L[ℂ] M, (∀ z : M, (q z : ℂ) = ⟪T z, z⟫_ℂ) ∧
        ∀ v w : M, S v w = ⟪T v, w⟫_ℂ := by
    intro s
    obtain ⟨M, hMfin, hM3, hs⟩ := exists_finiteDimensional_superset hdim s
    obtain ⟨T, hT, hTq⟩ := hrep M hM3
    have hq' : ∀ z : M, (q z : ℂ) = ⟪T z, z⟫_ℂ := fun z => by
      rw [hTq z]
      simpa using ((T.isPositive_iff_complex.mp hT) z).1
    refine ⟨M, hs, T, hq', fun v w => ?_⟩
    have h := inner_map_polarization' (T : M →ₗ[ℂ] M) v w
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [h, ← hq', ← hq', ← hq', ← hq']
    simp [S]
  have hadd_left : ∀ x y z, S (x + y) z = S x z + S y z := by
    intro x y z
    obtain ⟨M, hs, T, -, hS⟩ := hlocal {x, y, z}
    have hx : x ∈ M := hs x (by simp)
    have hy : y ∈ M := hs y (by simp)
    have hz : z ∈ M := hs z (by simp)
    have h := hS (⟨x, hx⟩ + ⟨y, hy⟩) ⟨z, hz⟩
    rw [map_add, inner_add_left, ← hS, ← hS] at h
    exact h
  have hsmul_left : ∀ (c : ℂ) x y, S (c • x) y = (starRingEnd ℂ) c * S x y := by
    intro c x y
    obtain ⟨M, hs, T, -, hS⟩ := hlocal {x, y}
    have hx : x ∈ M := hs x (by simp)
    have hy : y ∈ M := hs y (by simp)
    have h := hS (c • ⟨x, hx⟩) ⟨y, hy⟩
    rw [map_smul, inner_smul_left, ← hS] at h
    exact h
  have hadd_right : ∀ x y z, S x (y + z) = S x y + S x z := by
    intro x y z
    obtain ⟨M, hs, T, -, hS⟩ := hlocal {x, y, z}
    have hx : x ∈ M := hs x (by simp)
    have hy : y ∈ M := hs y (by simp)
    have hz : z ∈ M := hs z (by simp)
    have h := hS ⟨x, hx⟩ (⟨y, hy⟩ + ⟨z, hz⟩)
    rw [inner_add_right, ← hS, ← hS] at h
    exact h
  have hsmul_right : ∀ (c : ℂ) x y, S x (c • y) = c * S x y := by
    intro c x y
    obtain ⟨M, hs, T, -, hS⟩ := hlocal {x, y}
    have hx : x ∈ M := hs x (by simp)
    have hy : y ∈ M := hs y (by simp)
    have h := hS ⟨x, hx⟩ (c • ⟨y, hy⟩)
    rw [inner_smul_right, ← hS] at h
    exact h
  have hself : ∀ x, S x x = q x := by
    intro x
    obtain ⟨M, hs, T, hq', hS⟩ := hlocal {x}
    have hx : x ∈ M := hs x (by simp)
    rw [hS ⟨x, hx⟩ ⟨x, hx⟩, ← hq']
  have hS0l : ∀ y, S 0 y = 0 := fun y => by
    simpa using hsmul_left 0 0 y
  have hS0r : ∀ x, S x 0 = 0 := fun x => by
    simpa using hsmul_right 0 x 0
  -- `‖S u v‖ ≤ ‖u‖² + ‖v‖²`, from `0 ≤ q ≤ ‖·‖²` and the parallelogram law.
  have hb1 : ∀ u v, ‖S u v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    intro u v
    have p1 := parallelogram_law_with_norm ℂ u v
    have p2 := parallelogram_law_with_norm ℂ u (Complex.I • v)
    have hIv : ‖Complex.I • v‖ = ‖v‖ := by simp [norm_smul]
    simp only [hIv] at p1 p2
    have h := norm_polarization_le (hq0 (u + v)) (hq0 (u - v)) (hq0 (u + Complex.I • v))
      (hq0 (u - Complex.I • v))
    have h4 : ‖S u v‖ = ‖(q (u + v) : ℂ) - q (u - v) - Complex.I * q (u + Complex.I • v) +
        Complex.I * q (u - Complex.I • v)‖ / 4 := by
      simp only [S, norm_div]
      norm_num
    rw [h4]
    linarith [hq1 (u + v), hq1 (u - v), hq1 (u + Complex.I • v), hq1 (u - Complex.I • v)]
  -- Homogeneity turns this into `‖S x y‖ ≤ 2 ‖x‖ ‖y‖`.
  have hbound : ∀ x y, ‖S x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
    intro x y
    rcases eq_or_ne x 0 with rfl | hx
    · simp [hS0l]
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hS0r]
    have hx' : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hx
    have hy' : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    have hxy : S x y = (‖x‖ : ℂ) * ‖y‖ * S ((‖x‖ : ℂ)⁻¹ • x) ((‖y‖ : ℂ)⁻¹ • y) := by
      rw [hsmul_left, hsmul_right, map_inv₀, Complex.conj_ofReal]
      field_simp
    have h := hb1 ((‖x‖ : ℂ)⁻¹ • x) ((‖y‖ : ℂ)⁻¹ • y)
    have hxn : ‖(‖x‖ : ℂ)⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
    have hyn : ‖(‖y‖ : ℂ)⁻¹ • y‖ = 1 := norm_smul_inv_norm hy
    rw [hxn, hyn] at h
    rw [hxy, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_norm, abs_norm]
    nlinarith [norm_nonneg x, norm_nonneg y, mul_nonneg (norm_nonneg x) (norm_nonneg y)]
  -- The bounded sesquilinear form and its Riesz representation.
  let B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ := LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) S hadd_left
    (fun c x y => by rw [hsmul_left, smul_eq_mul]) hadd_right
    (fun c x y => by rw [hsmul_right, smul_eq_mul]; rfl)
  let Bc : H →L⋆[ℂ] H →L[ℂ] ℂ := B.mkContinuous₂ 2 hbound
  have hρ : ∀ x, ⟪continuousLinearMapOfBilin Bc x, x⟫_ℂ = q x := fun x => by
    rw [continuousLinearMapOfBilin_apply]
    exact hself x
  refine ⟨continuousLinearMapOfBilin Bc, ?_, fun x => by rw [hρ x, Complex.ofReal_re]⟩
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  rw [hρ x]
  simpa using hq0 x

end MathlibExt.Analysis.Gleason

namespace MathlibExt.Analysis.GleasonWanted.Analysis

open MathlibExt.Analysis.Gleason

/-- **Gleason's theorem for separable Hilbert spaces.** Let $H$ be a separable complex Hilbert
space whose dimension over $\mathbb{C}$ is at least $3$, and let $f$ be a frame function on the
unit sphere of $H$. Then there is a positive continuous linear operator $\rho$ on $H$ such that
$f(x) = \operatorname{Re} \langle x, \rho x \rangle$ for every unit vector $x$ in $H$.

The statement does not assert that $\rho$ is trace class with trace $1$, nor that $\rho$ is
unique.

Source: A. M. Gleason, Measures on the closed subspaces of a Hilbert space, J. Math. Mech. 6 (1957),
885-893. Via leanprover/lean-eval@38361be, problem `gleason_theorem_separable`. -/
theorem gleason_theorem_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hdim : 3 ≤ Module.rank ℂ H)
    (f : SphereFrameFunction H) :
    ∃ ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      ∀ x : Metric.sphere (0 : H) 1,
        f.f x = (inner ℂ (x : H) (ρ (x : H))).re := by
  obtain ⟨ρ, hρ, hq⟩ := exists_isPositive_of_locally_isPositive hdim f.quad f.quad_nonneg
    f.quad_le fun M _ hM => f.exists_isPositive_subspace M hM
  refine ⟨ρ, hρ, fun x => ?_⟩
  have hx : ‖(x : H)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  rw [← f.onUnit_coe, ← f.quad_of_norm_eq_one hx, hq, ← inner_conj_symm, Complex.conj_re]

end MathlibExt.Analysis.GleasonWanted.Analysis
