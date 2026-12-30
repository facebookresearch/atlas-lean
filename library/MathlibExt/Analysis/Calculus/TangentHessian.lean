/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Hessian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Hessians in tangent coordinates on an embedded manifold -/

@[expose] public section

open Set EuclideanGeometry
open scoped RealInnerProductSpace ContDiff Topology

namespace MetaMathlibExt

variable {n d : ℕ}

/-- A local graph over the tangent plane at $m$ in an orthonormal frame. The graph
parametrizes exactly the part of $M$ in an open ambient neighborhood. Its normal
displacement is smooth on an open coordinate neighborhood of zero and vanishes
there to first order. -/
structure TangentGraph (M : Set (EuclideanSpace ℝ (Fin n))) (m : EuclideanSpace ℝ (Fin n))
    (d : ℕ) where
  /-- Linear map sending the coordinate axes to the tangent frame. -/
  frame : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)
  /-- The columns are orthonormal for the ambient inner product. -/
  orthonormal : Orthonormal ℝ (fun i => frame (Pi.single i 1))
  /-- Open domain in the full coordinate space. -/
  domain : Set (Fin d → ℝ)
  /-- The parameter domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The origin belongs to the domain. -/
  zero_mem : 0 ∈ domain
  /-- Ambient neighborhood cutting out the graph. -/
  patch : Set (EuclideanSpace ℝ (Fin n))
  /-- The ambient neighborhood is open. -/
  isOpen_patch : IsOpen patch
  /-- Normal displacement from the affine tangent plane. -/
  height : (Fin d → ℝ) → EuclideanSpace ℝ (Fin n)
  /-- Smoothness is local to the parameter domain. -/
  smooth : ContDiffOn ℝ ∞ height domain
  /-- The graph passes through the base point. -/
  height_zero : height 0 = 0
  /-- The graph is tangent to the frame at the base point. -/
  flat : HasFDerivAt height (0 : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)) 0
  /-- The displacement is perpendicular to the tangent plane. -/
  normal : ∀ x ∈ domain, height x ∈ (LinearMap.range frame.toLinearMap)ᗮ
  /-- The graph covers the specified part of the manifold exactly. -/
  image_eq : (fun x => m + frame x + height x) '' domain = patch ∩ M

/-- The local graph presentation of a smooth embedded $d$-manifold without boundary:
every point has a smooth normal graph over an open neighborhood in its tangent plane. -/
def IsEmbeddedManifold (M : Set (EuclideanSpace ℝ (Fin n))) (d : ℕ) : Prop :=
  ∀ m ∈ M, Nonempty (TangentGraph M m d)

variable {M : Set (EuclideanSpace ℝ (Fin n))} {m : EuclideanSpace ℝ (Fin n)}

namespace TangentGraph

variable (C : TangentGraph M m d)

/-- Centered coordinates of the projection onto the affine tangent plane at $m$. -/
noncomputable def coordinates (p : EuclideanSpace ℝ (Fin n)) : Fin d → ℝ :=
  fun i => ⟪p - m, C.frame (Pi.single i 1)⟫

/-- The graph parametrization, used as an inverse only on the coordinate domain. -/
noncomputable def inv (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin n) := m + C.frame x + C.height x

/-- The parameter origin represents the base point. -/
theorem inv_zero : C.inv 0 = m := by simp [inv, C.height_zero]

/-- The base point has all projection coordinates zero. -/
theorem coordinates_self : C.coordinates m = 0 := by ext; simp [coordinates]

/-- On the coordinate domain the parametrization takes values on the manifold. -/
theorem inv_mem {x : Fin d → ℝ} (hx : x ∈ C.domain) : C.inv x ∈ C.patch ∩ M := by
  rw [← C.image_eq]
  exact ⟨x, hx, rfl⟩

/-- Centered projection coordinates are smooth in the ambient space. -/
theorem contDiff_coordinates : ContDiff ℝ ∞ C.coordinates := by
  apply contDiff_pi.mpr
  intro i
  exact (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

/-- The inverse is smooth on the open parameter domain. -/
theorem contDiffOn_inv : ContDiffOn ℝ ∞ C.inv C.domain :=
  (contDiffOn_const.add C.frame.contDiff.contDiffOn).add C.smooth

/-- At zero the derivative of the parametrization sends each axis to the corresponding
orthonormal tangent vector. -/
theorem hasFDerivAt_inv : HasFDerivAt C.inv C.frame 0 := by
  simpa only [add_zero] using! (C.frame.hasFDerivAt.const_add m).add C.flat

/-- Projecting a graph point onto the affine tangent plane removes the normal displacement. -/
theorem orthogonalProjection_inv {x : Fin d → ℝ} (hx : x ∈ C.domain) :
    (orthogonalProjection (AffineSubspace.mk' m (LinearMap.range C.frame.toLinearMap))
      (C.inv x) : EuclideanSpace ℝ (Fin n)) = m + C.frame x := by
  rw [coe_orthogonalProjection_eq_iff_mem]
  constructor
  · rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact ⟨x, rfl⟩
  · rw [AffineSubspace.direction_mk', vsub_eq_sub, inv, add_sub_cancel_left]
    exact C.normal x hx

/-- On the parameter domain, centered tangent coordinates recover each parameter. -/
theorem coordinates_inv {x : Fin d → ℝ} (hx : x ∈ C.domain) : C.coordinates (C.inv x) = x := by
  funext i
  have h : C.frame x = ∑ j, x j • C.frame (Pi.single j 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    rw [map_sum]
    simp only [map_smul]
  have hn : ⟪C.height x, C.frame (Pi.single i 1)⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (K := LinearMap.range C.frame.toLinearMap)
      ⟨Pi.single i 1, rfl⟩ (C.normal x hx)
  rw [coordinates, inv, add_sub_right_comm, add_sub_cancel_left, inner_add_left, hn, add_zero, h]
  simpa using C.orthonormal.inner_left_fintype x i

/-- On the local patch of the manifold the graph parametrization inverts the projection. -/
theorem inv_coordinates {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ C.patch ∩ M) :
    C.inv (C.coordinates p) = p := by
  rw [← C.image_eq] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact congrArg C.inv (C.coordinates_inv hx)

end TangentGraph

/-- **Hessian in tangent coordinates.** Let $M$ be a smooth embedded $d$-manifold
without boundary, given by local graphs. At $m \in M$ take the orthonormal frame of
$C$. The coordinates are the inner products of $p-m$ with these frame vectors.
For a real function on $M$ of class $C^2$ near $m$, take its Hessian at zero after
composition with the local inverse of these coordinates. The ambient representative
$f$ can be arbitrary away from $M$.

The manifold and local $C^2$ hypotheses specify the geometric setting. The matrix
expression itself only uses the chosen parametrization and the representative.

Source: D. L. Donoho and C. Grimes, *Hessian eigenmaps: Locally linear embedding techniques for
high-dimensional data*, PNAS 100(10) (2003), 5591–5596, [§4, construction of tangent coordinates
and first display](https://pmc.ncbi.nlm.nih.gov/articles/PMC156245/#sec5) (not read; unverified)
-/
noncomputable def tangentHessian (C : TangentGraph M m d) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (_hM : IsEmbeddedManifold M d) (_hf : ContDiffAt ℝ 2 (f ∘ C.inv) 0) :
    Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix (f ∘ C.inv) 0

/-- The mixed partial in tangent coordinates, specializing `hessianMatrix_apply` at zero
to the $C^2$ pullback along the local graph. The inner derivative is along axis $j$. -/
theorem tangentHessian_apply (C : TangentGraph M m d) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hM : IsEmbeddedManifold M d) (hf : ContDiffAt ℝ 2 (f ∘ C.inv) 0) (i j : Fin d) :
    tangentHessian C f hM hf i j = deriv (fun s : ℝ => deriv (fun t : ℝ =>
      f (C.inv (s • Pi.single i 1 + t • Pi.single j 1))) 0) 0 := by
  simp [tangentHessian, hessianMatrix_apply]

/-- Ambient representatives agreeing on the manifold give the same tangent Hessian
when both pullbacks are $C^2$ near zero. -/
theorem tangentHessian_congr (C : TangentGraph M m d) (hM : IsEmbeddedManifold M d)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffAt ℝ 2 (f ∘ C.inv) 0) (hg : ContDiffAt ℝ 2 (g ∘ C.inv) 0)
    (hfg : EqOn f g M) : tangentHessian C f hM hf = tangentHessian C g hM hg := by
  ext i j
  rw [tangentHessian_apply, tangentHessian_apply]
  apply Filter.EventuallyEq.deriv_eq
  have hs : Continuous (fun s : ℝ => s • Pi.single i (1 : ℝ) : ℝ → Fin d → ℝ) := by fun_prop
  filter_upwards [(hs.continuousAt (x := 0)).preimage_mem_nhds
    (C.isOpen_domain.mem_nhds (by simp [C.zero_mem]))] with s hsi
  apply Filter.EventuallyEq.deriv_eq
  have ht : Continuous (fun t : ℝ => s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ) :
      ℝ → Fin d → ℝ) := by fun_prop
  filter_upwards [(ht.continuousAt (x := 0)).preimage_mem_nhds
    (C.isOpen_domain.mem_nhds (by simpa using hsi))] with t htj
  exact hfg (C.inv_mem htj).2

end MetaMathlibExt
