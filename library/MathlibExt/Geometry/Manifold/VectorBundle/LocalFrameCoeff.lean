/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Regularity of a section through its coefficients in a local frame

Let `V → M` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field
`𝕜`, and let `s` be a `C^n` local frame of `V` on a set `U ⊆ M`
(`IsLocalFrameOn I F n s U`). Mathlib shows that a section `t` of `V` is `C^n` on `U` as soon
as all of its coefficients in the frame are (`IsLocalFrameOn.contMDiffOn_of_coeff`). This file
proves the converse, so that `t` is `C^n` on `U` if and only if all of its coefficients are,
together with pointwise versions and the analogous statement for continuity.

The proof compares the frame with a fixed basis of the model fiber through a local
trivialisation around each point: the matrix expressing the frame in that basis has `C^n`
entries and is invertible, so Cramer's rule expresses each coefficient of `t` as a quotient
of determinants of matrices with `C^n` entries whose denominator does not vanish.

## Main results

* `IsLocalFrameOn.contMDiffWithinAt_coeff`: if `t` is `C^n` within `U` at a point of `U`,
  then so is each of its coefficients in the frame.
* `IsLocalFrameOn.contMDiffOn_iff_coeff`: `t` is `C^n` on `U` if and only if each of its
  coefficients in the frame is `C^n` on `U`.
* `IsLocalFrameOn.contMDiffAt_iff_coeff`: the same at a point of which `U` is a neighbourhood.
* `IsLocalFrameOn.continuousOn_iff_coeff`: for a continuous local frame, `t` is continuous on
  `U` if and only if each of its coefficients is.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 10.22 and Exercise 10.23.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Bundle Filter Module Matrix

open scoped Topology Bundle Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {n : ℕ∞ω} {ι : Type*} {s : ι → (x : M) → V x} {u : Set M} {x : M} {t : (x : M) → V x}

omit [CompleteSpace 𝕜] in
/-- The determinant of a square matrix of scalar functions which are `C^n` within `w` at `x`
is `C^n` within `w` at `x`. -/
theorem Matrix.contMDiffWithinAt_det_of_entries {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : M → Matrix κ κ 𝕜} {w : Set M}
    (hA : ∀ p q, ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ A y p q) w x) :
    ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ (A y).det) w x := by
  simp_rw [det_apply]
  refine ContMDiffWithinAt.sum fun σ _ ↦ ?_
  have hprod : ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ ∏ r, A y (σ r) r) w x :=
    ContMDiffWithinAt.prod fun r _ ↦ hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

omit [CompleteSpace 𝕜] in
/-- Cramer's rule with variable coefficients: if a square matrix `A y` and a vector `b y`
depend on `y` through scalar functions that are `C^n` within `w` at `x`, and `det (A x) ≠ 0`,
then each entry `cramer (A y) (b y) j / det (A y)` of the solution of `A y * v = b y` is
`C^n` within `w` at `x`. -/
theorem Matrix.contMDiffWithinAt_cramer_div_det {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : M → Matrix κ κ 𝕜} {b : M → κ → 𝕜} {w : Set M}
    (hA : ∀ p q, ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ A y p q) w x)
    (hb : ∀ p, ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ b y p) w x)
    (hdet : (A x).det ≠ 0) (j : κ) :
    ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ cramer (A y) (b y) j / (A y).det) w x := by
  have hnum : ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ cramer (A y) (b y) j) w x := by
    simp_rw [cramer_apply]
    refine contMDiffWithinAt_det_of_entries fun p q ↦ ?_
    by_cases hq : q = j
    · subst hq
      simpa [updateCol_apply] using hb p
    · simpa [updateCol_apply, hq] using hA p q
  exact hnum.div₀ (contMDiffWithinAt_det_of_entries hA) hdet

namespace IsLocalFrameOn

/-- Let `V` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field,
let `s` be a `C^n` local frame of `V` on a set `u`, and let `x ∈ u`. If a section `t` of `V` is
`C^n` within `u` at `x` (as the map `y ↦ ⟨y, t y⟩` into the total space), then for every index
`i` the `i`-th coefficient function `y ↦ hs.coeff i y (t y)` of `t` in the frame is `C^n` within
`u` at `x`. -/
theorem contMDiffWithinAt_coeff [ContMDiffVectorBundle n F V I]
    (hs : IsLocalFrameOn I F n s u) (hx : x ∈ u) (ht : CMDiffAt[u] n (T% t) x) (i : ι) :
    CMDiffAt[u] n ((LinearMap.piApply (hs.coeff i)) t) x := by
  classical
  let e := trivializationAt F V x
  have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let := hs.fintypeOfFiniteDimensional hx
  -- The frame at `x`, read in the trivialisation `e`, is a basis `b₀` of the model fiber.
  let b₀ : Basis ι 𝕜 F := (hs.toBasisAt hx).map (e.linearEquivAt 𝕜 x hxe)
  -- The frame and the section `t` in the coordinates given by `e` and `b₀`.
  let A : M → Matrix ι ι 𝕜 := fun y ↦ Matrix.of fun p q ↦ b₀.repr (e ⟨y, s q y⟩).2 p
  let c : M → ι → 𝕜 := fun y p ↦ b₀.repr (e ⟨y, t y⟩).2 p
  have hrepr (p : ι) : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜) n (fun v : F ↦ b₀.repr v p) :=
    (LinearMap.toContinuousLinearMap (b₀.coord p)).contMDiff
  have hA (p q : ι) : ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ A y p q) u x :=
    (hrepr p).contMDiffAt.comp_contMDiffWithinAt x
      ((e.contMDiffWithinAt_section_iff u hxe).1 (hs.contMDiffOn q x hx))
  have hc (p : ι) : ContMDiffWithinAt I 𝓘(𝕜) n (fun y ↦ c y p) u x :=
    (hrepr p).contMDiffAt.comp_contMDiffWithinAt x
      ((e.contMDiffWithinAt_section_iff u hxe).1 ht)
  -- On `u ∩ e.baseSet`, `A` is an invertible change-of-basis matrix, and Cramer's rule
  -- expresses the coefficient of `t` in terms of `A` and `c`.
  have hkey : ∀ y ∈ u ∩ e.baseSet, (A y).det ≠ 0 ∧
      (LinearMap.piApply (hs.coeff i)) t y = cramer (A y) (c y) i / (A y).det := by
    rintro y ⟨hyu, hye⟩
    let Φ := e.linearEquivAt 𝕜 y hye
    let β : Basis ι 𝕜 F := (hs.toBasisAt hyu).map Φ
    have hΦ (v : V y) : (e ⟨y, v⟩).2 = Φ v := (e.linearEquivAt_apply y hye v).symm
    have hAy : A y = b₀.toMatrix β := by
      ext p q
      simp [A, β, Basis.toMatrix_apply, hΦ]
    have hdet : IsUnit (A y).det := by
      rw [hAy]
      let := b₀.invertibleToMatrix β
      exact isUnit_det_of_invertible _
    have hcy : c y = A y *ᵥ β.repr (Φ (t y)) := by
      rw [hAy, Basis.toMatrix_mulVec_repr]
      ext p
      simp [c, hΦ]
    have hcoeff : (LinearMap.piApply (hs.coeff i)) t y = β.repr (Φ (t y)) i := by
      simp [LinearMap.piApply, hs.coeff_apply_of_mem hyu, β, Basis.map_repr]
    refine ⟨hdet.ne_zero, ?_⟩
    rw [hcoeff, hcy, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hdet.ne_zero]
  obtain ⟨hdetx, heqx⟩ := hkey x ⟨hx, hxe⟩
  refine (contMDiffWithinAt_cramer_div_det hA hc hdetx i).congr_of_eventuallyEq ?_ heqx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds hxe)] with y hyu hye
  exact (hkey y ⟨hyu, hye⟩).2

/-- Let `V` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field,
and let `s` be a `C^n` local frame of `V` on a set `u`. If a section `t` of `V` is `C^n` on `u`
(as the map `y ↦ ⟨y, t y⟩` into the total space), then for every index `i` the `i`-th
coefficient function `y ↦ hs.coeff i y (t y)` of `t` in the frame is `C^n` on `u`. -/
theorem contMDiffOn_coeff [ContMDiffVectorBundle n F V I]
    (hs : IsLocalFrameOn I F n s u) (ht : CMDiff[u] n (T% t)) (i : ι) :
    CMDiff[u] n ((LinearMap.piApply (hs.coeff i)) t) :=
  fun _ hx ↦ hs.contMDiffWithinAt_coeff hx (ht _ hx) i

/-- Let `V` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field,
and let `s` be a `C^n` local frame of `V` on a set `u`. A section `t` of `V` is `C^n` on `u`
(as the map `y ↦ ⟨y, t y⟩` into the total space) if and only if, for every index `i`, its
`i`-th coefficient function `y ↦ hs.coeff i y (t y)` in the frame is `C^n` on `u`. -/
theorem contMDiffOn_iff_coeff [ContMDiffVectorBundle n F V I]
    (hs : IsLocalFrameOn I F n s u) :
    CMDiff[u] n (T% t) ↔ ∀ i, CMDiff[u] n ((LinearMap.piApply (hs.coeff i)) t) :=
  ⟨fun ht i ↦ hs.contMDiffOn_coeff ht i, hs.contMDiffOn_of_coeff⟩

/-- Let `V` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field,
and let `s` be a `C^n` local frame of `V` on a neighbourhood `u` of a point `x`. If a section `t`
of `V` is `C^n` at `x` (as the map `y ↦ ⟨y, t y⟩` into the total space), then for every index
`i` the `i`-th coefficient function `y ↦ hs.coeff i y (t y)` of `t` in the frame is `C^n` at
`x`. -/
theorem contMDiffAt_coeff [ContMDiffVectorBundle n F V I]
    (hs : IsLocalFrameOn I F n s u) (hu : u ∈ 𝓝 x) (ht : CMDiffAt n (T% t) x) (i : ι) :
    CMDiffAt n ((LinearMap.piApply (hs.coeff i)) t) x :=
  (hs.contMDiffWithinAt_coeff (mem_of_mem_nhds hu) ht.contMDiffWithinAt i).contMDiffAt hu

/-- Let `V` be a `C^n` vector bundle of finite rank over a complete nontrivially normed field,
and let `s` be a `C^n` local frame of `V` on a neighbourhood `u` of a point `x`. A section `t` of
`V` is `C^n` at `x` (as the map `y ↦ ⟨y, t y⟩` into the total space) if and only if, for every
index `i`, its `i`-th coefficient function `y ↦ hs.coeff i y (t y)` in the frame is `C^n` at
`x`. -/
theorem contMDiffAt_iff_coeff [ContMDiffVectorBundle n F V I]
    (hs : IsLocalFrameOn I F n s u) (hu : u ∈ 𝓝 x) :
    CMDiffAt n (T% t) x ↔ ∀ i, CMDiffAt n ((LinearMap.piApply (hs.coeff i)) t) x :=
  ⟨fun ht i ↦ hs.contMDiffAt_coeff hu ht i, fun h ↦ hs.contMDiffAt_of_coeff h hu⟩

/-- Let `V` be a vector bundle of finite rank over a complete nontrivially normed field, and let
`s` be a continuous local frame (a local frame of class `C^0`) of `V` on a set `u`. If a section
`t` of `V` is continuous on `u` (as the map `y ↦ ⟨y, t y⟩` into the total space), then for every
index `i` the `i`-th coefficient function `y ↦ hs.coeff i y (t y)` of `t` in the frame is
continuous on `u`. -/
theorem continuousOn_coeff (hs : IsLocalFrameOn I F 0 s u) (ht : ContinuousOn (T% t) u)
    (i : ι) : ContinuousOn ((LinearMap.piApply (hs.coeff i)) t) u :=
  contMDiffOn_zero_iff.1 (hs.contMDiffOn_coeff (contMDiffOn_zero_iff.2 ht) i)

/-- Let `V` be a vector bundle of finite rank over a complete nontrivially normed field, and let
`s` be a continuous local frame (a local frame of class `C^0`) of `V` on a set `u`. A section `t`
of `V` is continuous on `u` (as the map `y ↦ ⟨y, t y⟩` into the total space) if and only if, for
every index `i`, its `i`-th coefficient function `y ↦ hs.coeff i y (t y)` in the frame is
continuous on `u`. -/
theorem continuousOn_iff_coeff (hs : IsLocalFrameOn I F 0 s u) :
    ContinuousOn (T% t) u ↔ ∀ i, ContinuousOn ((LinearMap.piApply (hs.coeff i)) t) u := by
  rw [← contMDiffOn_zero_iff (I := I) (I' := I.prod 𝓘(𝕜, F)), hs.contMDiffOn_iff_coeff]
  simp_rw [contMDiffOn_zero_iff]

end IsLocalFrameOn
