/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CotangentSymplectic

/-!
# Tests for the canonical symplectic structure of $T^*\mathbb{R}^n$

On $T^*\mathbb{R}$, with $x = q_0$ and $\xi = p_0$:

* the tautological form takes the value $\xi$ on $\partial_x$, and $\omega(\partial_\xi, \partial_x)
  = 1$, the sign of $\omega = d\xi \wedge dx$;
* the Hamilton vector field of $\xi$ is $\partial_x$ and that of $x$ is $-\partial_\xi$;
* $\{\xi, x\} = 1$, conservation along integral curves on all times and on an open interval, and
  Hamilton's equations along the integral curve $t \mapsto z + t\,\partial_x$ of $H_\xi$.
-/

namespace MathlibExtTest.Geometry.CotangentSymplectic

open scoped ContDiff

open MathlibExt.Geometry.CotangentSymplectic
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold
  (E idxP idxQ poissonBracket)

private noncomputable abbrev dx : E 1 := EuclideanSpace.single (idxQ 0) 1
private noncomputable abbrev dξ : E 1 := EuclideanSpace.single (idxP 0) 1

private theorem fderiv_coord (k : Fin (2 * 1)) (z : E 1) :
    fderiv ℝ (fun w : E 1 => w k) z = EuclideanSpace.proj k :=
  (EuclideanSpace.proj (𝕜 := ℝ) k).fderiv

/-- The tautological form takes the value $\xi$ on $\partial_x$ and vanishes on $\partial_\xi$. -/
example (z : E 1) : liouvilleForm 1 z ![dx] = z (idxP 0) ∧ liouvilleForm 1 z ![dξ] = 0 := by
  simp [liouvilleForm_apply, idxP, idxQ]

/-- $\omega(\partial_\xi, \partial_x) = 1$ and $\omega(\partial_x, \partial_\xi) = -1$. -/
example (z : E 1) : canonicalForm 1 z ![dξ, dx] = 1 ∧ canonicalForm 1 z ![dx, dξ] = -1 := by
  simp [canonicalForm_apply, idxP, idxQ]

/-- The Hamilton vector field of $\xi$ is $\partial_x$: its components are $1$ along $x$ and $0$
along $\xi$. -/
example (z : E 1) :
    hamiltonVectorField 1 (fun w => w (idxP 0)) z (idxQ 0) = 1 ∧
      hamiltonVectorField 1 (fun w => w (idxP 0)) z (idxP 0) = 0 := by
  obtain ⟨hq, hp⟩ := hamiltonVectorField_apply_idx (fun w : E 1 => w (idxP 0)) z 0
  rw [hq, hp, fderiv_coord]
  simp [idxP, idxQ]

/-- The Hamilton vector field of $x$ is $-\partial_\xi$. -/
example (z : E 1) :
    hamiltonVectorField 1 (fun w => w (idxQ 0)) z (idxQ 0) = 0 ∧
      hamiltonVectorField 1 (fun w => w (idxQ 0)) z (idxP 0) = -1 := by
  obtain ⟨hq, hp⟩ := hamiltonVectorField_apply_idx (fun w : E 1 => w (idxQ 0)) z 0
  rw [hq, hp, fderiv_coord]
  simp [idxP, idxQ]

/-- The canonical relation $\{\xi, x\} = 1$, and $\{x, \xi\} = -1$. -/
example (z : E 1) :
    poissonBracket (fun w : E 1 => w (idxP 0)) (fun w => w (idxQ 0)) z = 1 ∧
      poissonBracket (fun w : E 1 => w (idxQ 0)) (fun w => w (idxP 0)) z = -1 := by
  simp [poissonBracket, fderiv_coord, idxP, idxQ]

/-- The vector $\partial_x$ satisfies $\iota_V \omega = -d\xi$, so it is the Hamilton vector field
of $\xi$. -/
example (z : E 1) : dx = hamiltonVectorField 1 (fun w => w (idxP 0)) z := by
  rw [← forall_canonicalForm_eq_neg_fderiv_iff]
  intro w
  rw [fderiv_coord, canonicalForm_apply]
  simp [idxP, idxQ]

/-- Along an integral curve of $H_f$ defined for all times, a differentiable $f$ keeps its initial
value. -/
example (f : E 1 → ℝ) (hf : Differentiable ℝ f) (γ : ℝ → E 1)
    (hγ : ∀ t, HasDerivAt γ (hamiltonVectorField 1 f (γ t)) t) : f (γ 5) = f (γ 0) :=
  apply_integralCurve_eq hf isOpen_univ isPreconnected_univ (fun t _ => hγ t) (Set.mem_univ 5)
    (Set.mem_univ 0)

/-- An integral curve on the open interval $(0, 1)$ only: a differentiable $f$ is constant along it
there. -/
example (f : E 1 → ℝ) (hf : Differentiable ℝ f) (γ : ℝ → E 1)
    (hγ : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt γ (hamiltonVectorField 1 f (γ t)) t) :
    f (γ (1 / 4)) = f (γ (3 / 4)) :=
  apply_integralCurve_eq hf isOpen_Ioo isPreconnected_Ioo hγ (by norm_num) (by norm_num)

/-- The Hamilton vector field of $\xi$ is $\partial_x$ at every point. -/
private theorem hamiltonVectorField_ξ (z : E 1) :
    hamiltonVectorField 1 (fun w => w (idxP 0)) z = dx := by
  rw [eq_comm, ← forall_canonicalForm_eq_neg_fderiv_iff]
  intro w
  rw [fderiv_coord, canonicalForm_apply]
  simp [idxP, idxQ]

/-- The curve $t \mapsto z + t\,\partial_x$ is an integral curve of $H_\xi$: Hamilton's equations
give $\dot x = 1$ and $\dot\xi = 0$ along it. -/
example (z : E 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (z + s • dx) (idxQ 0)) 1 t ∧
      HasDerivAt (fun s : ℝ => (z + s • dx) (idxP 0)) 0 t := by
  have hγ : HasDerivAt (fun s : ℝ => z + s • dx)
      (hamiltonVectorField 1 (fun w => w (idxP 0)) (z + t • dx)) t := by
    rw [hamiltonVectorField_ξ]
    simpa using ((hasDerivAt_id t).smul_const dx).const_add z
  obtain ⟨hq, hp⟩ := hamilton_equations hγ 0
  rw [fderiv_coord] at hq hp
  refine ⟨hq.congr_deriv ?_, hp.congr_deriv ?_⟩ <;> simp [idxP, idxQ]

/-- The canonical form is closed, smooth and non-degenerate. -/
example : extDeriv (canonicalForm 1) = 0 ∧ ContDiff ℝ ∞ (canonicalForm 1) ∧
    ∃ w, canonicalForm 1 0 ![dx, w] ≠ 0 :=
  ⟨extDeriv_canonicalForm, contDiff_canonicalForm,
    canonicalForm_nondegenerate 0 (by simp [dx])⟩

end MathlibExtTest.Geometry.CotangentSymplectic
