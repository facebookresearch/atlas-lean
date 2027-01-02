/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Berry connection and Berry curvature of a two-dimensional Bloch band

The local geometry of an isolated simple band of a Bloch Hamiltonian over the Brillouin plane:
the Berry connection of a unit eigenvector section, its gauge law, and the gauge-invariant Berry
curvature of the band projector.

## i. Overview

A Bloch Hamiltonian is a family `H(k)` of Hermitian `N × N` matrices over the Brillouin plane
`k = (kₓ, k_y) ∈ ℝ²`. A band is an isolated simple eigenvalue `E(k)` of `H(k)` with rank-one
orthogonal eigenprojection `P(k)`. On an open patch where `P = |u⟩⟨u|` for a `C²` unit
eigenvector section `u`, the Berry connection is `A_μ = i ⟨u | ∂_μ u⟩`. It changes by `-∂_μ χ` under
the gauge change `u ↦ e^{iχ} u` with a smooth phase `χ`, so the connection is gauge-dependent,
whereas the Berry curvature `Ω = ∂ₓ A_y - ∂_y Aₓ`, which depends on `P` alone, is a globally defined
field. Berry's formula writes it as `-2 Im ⟨∂ₓ u | ∂_y u⟩`, and the gauge-free form used here as the
definition is `i tr (P [∂ₓ P, ∂_y P])`.

Vectors of `ℂᴺ` are functions `Fin N → ℂ` with `⟨v | w⟩ = star v ⬝ᵥ w`, linear in the second
argument. All derivatives are partial derivatives along the two coordinate axes of the plane
(`kPartial`), taken entrywise for matrices (`kPartialMatrix`).

## ii. Key results

- `CondensedMatter.BandTheory.kPartial` : the partial derivative along a coordinate axis.
- `CondensedMatter.BandTheory.berryConnection` : `A_μ = i ⟨u | ∂_μ u⟩` of a section `u`.
- `CondensedMatter.BandTheory.berryConnection_ofReal` : `i ⟨u | ∂_μ u⟩` is real for a
  differentiable unit section.
- `CondensedMatter.BandTheory.berryConnection_gauge` : `A_μ ↦ A_μ - ∂_μ χ` under `u ↦ e^{iχ} u`,
  for a differentiable unit section `u` and a differentiable phase `χ`.
- `CondensedMatter.BandTheory.berryCurvatureComplex` : the complex number `i tr (P [∂ₓ P, ∂_y P])`.
- `CondensedMatter.BandTheory.berryCurvature` : its real part, the Berry curvature `Ω` of a family
  of projections.
- `CondensedMatter.BandTheory.berryCurvatureComplex_vecMulVec` : it is the real number
  `-2 Im ⟨∂ₓ u | ∂_y u⟩` for `P = |u⟩⟨u|` with a differentiable unit section `u`.
- `CondensedMatter.BandTheory.berryCurvature_vecMulVec` : Berry's formula, the same for the real
  part.
- `CondensedMatter.BandTheory.berryCurvature_eq_curl` : `Ω = ∂ₓ A_y - ∂_y Aₓ` for a `C²` unit
  section.
- `CondensedMatter.BandTheory.IsBlochHamiltonian` : a smooth periodic Hermitian family.
- `CondensedMatter.BandTheory.IsIsolatedSimpleBand` : an isolated simple band with its smooth
  rank-one eigenprojection.

## iii. Table of contents

- A. Partial derivatives on the Brillouin plane
- B. The Berry connection and its gauge law
- C. The Berry curvature of a band projector
- D. Bloch Hamiltonians and isolated simple bands

## iv. References

* [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators* (Chapter 2,
  §§2.2.1–2.2.4, 2.4)][asboth2016topological]. The Berry connection, its gauge law and the
  Berry curvature as the curl of the connection are Eqs. (2.20), (2.22), (2.31), (2.40) there.
  That text defines the Chern number with the opposite sign, `Q = -(1/2π) ∫ Ω`, Eqs. (2.38) and
  (2.41); the sign used here is the one of the Atlas page.
-/

@[expose] public section

open scoped ContDiff Matrix

namespace CondensedMatter.BandTheory

/-! ## A. Partial derivatives on the Brillouin plane -/

-- The Brillouin plane `ℝ²`, with the coordinates `(kₓ, k_y)` indexed by `Fin 2`.
local notation "BrillouinPlane" => EuclideanSpace ℝ (Fin 2)

/-- The partial derivative `∂_μ f (k)` of a function on the Brillouin plane along the coordinate
axis `μ`, where `μ = 0` is `kₓ` and `μ = 1` is `k_y`. It is the derivative at `0` of
`t ↦ f (k + t e_μ)`, which is the Fréchet derivative applied to `e_μ` wherever `f` is
differentiable.

Source: derived here. -/
noncomputable def kPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 2) (f : BrillouinPlane → F) (k : BrillouinPlane) : F :=
  lineDeriv ℝ f k (EuclideanSpace.single μ (1 : ℝ))

/-- The entrywise partial derivative `∂_μ P (k)` of a matrix-valued function on the Brillouin
plane, along the coordinate axis `μ`.

Source: derived here. -/
noncomputable def kPartialMatrix {N : ℕ} (μ : Fin 2)
    (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) (k : BrillouinPlane) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => kPartial μ (fun q => P q i j) k

variable {N : ℕ}

private lemma kPartial_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Fin 2) (f : BrillouinPlane → F) (k : BrillouinPlane) :
    kPartial μ f k = deriv (fun t : ℝ => f (k + t • EuclideanSpace.single μ (1 : ℝ))) 0 := rfl

private lemma hasDerivAt_line_scalar (μ : Fin 2) (f : BrillouinPlane → ℝ) (k : BrillouinPlane)
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t : ℝ => f (k + t • EuclideanSpace.single μ (1 : ℝ))) (kPartial μ f k) 0 := by
  have := hf.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single μ (1 : ℝ))
  rwa [← hf.lineDeriv_eq_fderiv] at this

private lemma hasDerivAt_line (μ : Fin 2) (u : BrillouinPlane → Fin N → ℂ) (k : BrillouinPlane)
    (hu : DifferentiableAt ℝ u k) (a : Fin N) :
    HasDerivAt (fun t : ℝ => u (k + t • EuclideanSpace.single μ (1 : ℝ)) a)
      (kPartial μ u k a) 0 := by
  have h1 : HasLineDerivAt ℝ u (kPartial μ u k) k (EuclideanSpace.single μ (1 : ℝ)) := by
    have := hu.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single μ (1 : ℝ))
    rwa [← hu.lineDeriv_eq_fderiv] at this
  exact hasDerivAt_pi.1 h1 a

private lemma star_dotProduct' (v w : Fin N → ℂ) : star (v ⬝ᵥ w) = star w ⬝ᵥ star v := by
  simp [dotProduct, star_sum, star_mul]

private lemma add_star_eq_zero_of_re_eq_zero (z : ℂ) (h : z.re = 0) : z + star z = 0 := by
  apply Complex.ext <;> simp [h]

/-! ## B. The Berry connection and its gauge law -/

/-- The **Berry connection** `A_μ (k) = i ⟨u (k) | ∂_μ u (k)⟩` of a section `u` of a band, in the
coordinate direction `μ` (`μ = 0` for `kₓ`, `μ = 1` for `k_y`), where
`⟨v | w⟩ = star v ⬝ᵥ w`. It is the real part of `i ⟨u | ∂_μ u⟩`, which is that number itself when
`u` has unit norm near `k` (`berryConnection_ofReal`).

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.1, (2.20), (2.40))][asboth2016topological]. -/
noncomputable def berryConnection (u : BrillouinPlane → Fin N → ℂ) (μ : Fin 2)
    (k : BrillouinPlane) : ℝ :=
  (Complex.I * (star (u k) ⬝ᵥ kPartial μ u k)).re

/-- Differentiating `⟨u | u⟩ = 1` along a coordinate axis: if `u` is differentiable at `k` and has
unit norm near `k`, then `⟨u | ∂_μ u⟩` is purely imaginary.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.1)][asboth2016topological]. -/
lemma re_dotProduct_kPartial (μ : Fin 2) (u : BrillouinPlane → Fin N → ℂ) (k : BrillouinPlane)
    (hu : DifferentiableAt ℝ u k) (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    (star (u k) ⬝ᵥ kPartial μ u k).re = 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ a, star (u (k + t • EuclideanSpace.single μ (1 : ℝ)) a) *
        u (k + t • EuclideanSpace.single μ (1 : ℝ)) a)
      (∑ a, (star (kPartial μ u k a) * u k a + star (u k a) * kPartial μ u k a)) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have hs := (hasDerivAt_line μ u k hu a).star
    have hm := hs.mul (hasDerivAt_line μ u k hu a)
    simp only [zero_smul, add_zero] at hm
    exact hm
  have hconst : HasDerivAt
      (fun t : ℝ => ∑ a, star (u (k + t • EuclideanSpace.single μ (1 : ℝ)) a) *
        u (k + t • EuclideanSpace.single μ (1 : ℝ)) a) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq ?_
    have hc : Filter.Tendsto (fun t : ℝ => k + t • EuclideanSpace.single μ (1 : ℝ)) (nhds 0)
        (nhds k) := by
      have : Continuous fun t : ℝ => k + t • EuclideanSpace.single μ (1 : ℝ) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually h1] with t ht
    simpa [dotProduct] using ht
  have hz : star (u k) ⬝ᵥ kPartial μ u k + star (star (u k) ⬝ᵥ kPartial μ u k) = 0 := by
    simpa [dotProduct, Finset.sum_add_distrib, mul_comm, add_comm] using hsum.unique hconst
  simpa [Complex.add_re, Complex.star_def] using congrArg Complex.re hz

/-- The complex number `i ⟨u | ∂_μ u⟩` is the real number `berryConnection u μ k` when `u` is
differentiable at `k` and has unit norm near `k`, so that the Berry connection is real-valued.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.1, (2.20))][asboth2016topological]. -/
lemma berryConnection_ofReal (u : BrillouinPlane → Fin N → ℂ) (μ : Fin 2) (k : BrillouinPlane)
    (hu : DifferentiableAt ℝ u k) (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    Complex.I * (star (u k) ⬝ᵥ kPartial μ u k) = (berryConnection u μ k : ℂ) := by
  have h := re_dotProduct_kPartial μ u k hu h1
  apply Complex.ext <;> simp [berryConnection, h]

/-- **Gauge law of the Berry connection.** Under the smooth local `U(1)` gauge change
`u ↦ e^{iχ} u` of a unit section, `A_μ ↦ A_μ - ∂_μ χ`. Here `u` and the real phase `χ` are
differentiable at `k` and `⟨u (k) | u (k)⟩ = 1`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.1, (2.22))][asboth2016topological]. -/
theorem berryConnection_gauge (u : BrillouinPlane → Fin N → ℂ) (χ : BrillouinPlane → ℝ)
    (μ : Fin 2) (k : BrillouinPlane) (hu : DifferentiableAt ℝ u k)
    (hχ : DifferentiableAt ℝ χ k) (h1 : star (u k) ⬝ᵥ u k = 1) :
    berryConnection (fun q => Complex.exp ((χ q : ℂ) * Complex.I) • u q) μ k =
      berryConnection u μ k - kPartial μ χ k := by
  have hφ := ((hasDerivAt_line_scalar μ χ k hχ).ofReal_comp.mul_const Complex.I).cexp
  have hcomp : HasDerivAt (fun t : ℝ => (fun q => Complex.exp ((χ q : ℂ) * Complex.I) • u q)
      (k + t • EuclideanSpace.single μ (1 : ℝ)))
      (fun a => Complex.exp ((χ k : ℂ) * Complex.I) *
        (((kPartial μ χ k : ℝ) : ℂ) * Complex.I * u k a + kPartial μ u k a)) 0 := by
    refine hasDerivAt_pi.2 fun a => ?_
    have := hφ.mul (hasDerivAt_line μ u k hu a)
    simp only [zero_smul, add_zero] at this
    convert this using 1
    · ring
  have hker : kPartial μ (fun q => Complex.exp ((χ q : ℂ) * Complex.I) • u q) k =
      fun a => Complex.exp ((χ k : ℂ) * Complex.I) *
        (((kPartial μ χ k : ℝ) : ℂ) * Complex.I * u k a + kPartial μ u k a) := hcomp.deriv
  unfold berryConnection
  rw [hker]
  set c : ℂ := Complex.exp ((χ k : ℂ) * Complex.I) with hcdef
  set b : ℂ := ((kPartial μ χ k : ℝ) : ℂ) * Complex.I with hbdef
  set d := kPartial μ u k
  have hc : star c * c = 1 := by
    have hn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h2 := Complex.mul_conj c
    rw [Complex.normSq_eq_norm_sq, hn] at h2
    rw [Complex.star_def, mul_comm]
    simpa using h2
  have hterm : ∀ a, star (c * u k a) * (c * (b * u k a + d a)) =
      b * (star (u k a) * u k a) + star (u k a) * d a := by
    intro a
    rw [star_mul']
    linear_combination (star (u k a) * (b * u k a + d a)) * hc
  have key : star (c • u k) ⬝ᵥ (fun a => c * (b * u k a + d a)) =
      b * (star (u k) ⬝ᵥ u k) + star (u k) ⬝ᵥ d := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (Complex.I * (star (c • u k) ⬝ᵥ _)).re = _
  rw [key, h1]
  simp [hbdef, Complex.mul_re, Complex.mul_im]
  ring

/-! ## C. The Berry curvature of a band projector -/

/-- The complex number `i tr (P (k) [∂ₓ P (k), ∂_y P (k)])` of a family `P` of matrices over the
Brillouin plane, where `[A, B] = A B - B A` and `∂ₓ = ∂_0`, `∂_y = ∂_1` are the entrywise partial
derivatives `kPartialMatrix`. For the band projector it is the Berry curvature, which is real
(`berryCurvatureComplex_vecMulVec`).

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.3, (2.29)–(2.31), §2.4, (2.54))][asboth2016topological]. -/
noncomputable def berryCurvatureComplex (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (k : BrillouinPlane) : ℂ :=
  Complex.I * Matrix.trace (P k * (kPartialMatrix 0 P k * kPartialMatrix 1 P k -
    kPartialMatrix 1 P k * kPartialMatrix 0 P k))

/-- The **Berry curvature** `Ω (k) = i tr (P (k) [∂ₓ P (k), ∂_y P (k)])` of a family `P` of
orthogonal projections over the Brillouin plane, the real part of `berryCurvatureComplex P k`.
It depends on the band only through its projector `P`, so it is invariant under every gauge
change of an eigenvector section.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.3, (2.29)–(2.31), §2.4, (2.54))][asboth2016topological]. -/
noncomputable def berryCurvature (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (k : BrillouinPlane) : ℝ :=
  (berryCurvatureComplex P k).re

private lemma kPartialMatrix_vecMulVec (μ : Fin 2) (u : BrillouinPlane → Fin N → ℂ)
    (k : BrillouinPlane) (hu : DifferentiableAt ℝ u k) :
    kPartialMatrix μ (fun q => Matrix.vecMulVec (u q) (star (u q))) k =
      Matrix.vecMulVec (kPartial μ u k) (star (u k)) +
        Matrix.vecMulVec (u k) (star (kPartial μ u k)) := by
  refine Matrix.ext fun i j => ?_
  have hi := hasDerivAt_line μ u k hu i
  have hj := (hasDerivAt_line μ u k hu j).star
  have h := hi.mul hj
  have h2 := h.deriv
  simp only [kPartialMatrix, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.add_apply,
    Pi.star_apply]
  rw [kPartial_eq_deriv μ (fun q => u q i * star (u q j))]
  simp only [zero_smul, add_zero] at h2
  exact h2

private lemma trace_proj_mul (u dx dy : Fin N → ℂ) (h1 : star u ⬝ᵥ u = 1)
    (hx : star u ⬝ᵥ dx + star (star u ⬝ᵥ dx) = 0)
    (hy : star u ⬝ᵥ dy + star (star u ⬝ᵥ dy) = 0) :
    Matrix.trace (Matrix.vecMulVec u (star u) *
      ((Matrix.vecMulVec dx (star u) + Matrix.vecMulVec u (star dx)) *
        (Matrix.vecMulVec dy (star u) + Matrix.vecMulVec u (star dy)) -
       (Matrix.vecMulVec dy (star u) + Matrix.vecMulVec u (star dy)) *
        (Matrix.vecMulVec dx (star u) + Matrix.vecMulVec u (star dx)))) =
      star dx ⬝ᵥ dy - star dy ⬝ᵥ dx := by
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
  have e1 : u ⬝ᵥ star u = 1 := by rw [dotProduct_comm]; exact h1
  have e2 : u ⬝ᵥ star dy = star (star u ⬝ᵥ dy) := by
    rw [dotProduct_comm, star_dotProduct', star_star]
  have e3 : u ⬝ᵥ star dx = star (star u ⬝ᵥ dx) := by
    rw [dotProduct_comm, star_dotProduct', star_star]
  have e4 : star dx ⬝ᵥ u = star (star u ⬝ᵥ dx) := by rw [star_dotProduct', star_star]
  have e5 : star dy ⬝ᵥ u = star (star u ⬝ᵥ dy) := by rw [star_dotProduct', star_star]
  have hx' : star (star u ⬝ᵥ dx) = -(star u ⬝ᵥ dx) := eq_neg_of_add_eq_zero_right hx
  have hy' : star (star u ⬝ᵥ dy) = -(star u ⬝ᵥ dy) := eq_neg_of_add_eq_zero_right hy
  rw [e1, e2, e3, e4, e5, h1, hx', hy']
  ring

/-- **Berry's formula for the Berry curvature of a unit section.** If `u` is differentiable at `k`
and has unit norm near `k`, then `i tr (P [∂ₓ P, ∂_y P])` for the rank-one projector `P = |u⟩⟨u|` is
the real number `-2 Im ⟨∂ₓ u | ∂_y u⟩`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.4, (2.54))][asboth2016topological]. -/
theorem berryCurvatureComplex_vecMulVec (u : BrillouinPlane → Fin N → ℂ) (k : BrillouinPlane)
    (hu : DifferentiableAt ℝ u k) (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    berryCurvatureComplex (fun q => Matrix.vecMulVec (u q) (star (u q))) k =
      ((-2 * (star (kPartial 0 u k) ⬝ᵥ kPartial 1 u k).im : ℝ) : ℂ) := by
  have hx := add_star_eq_zero_of_re_eq_zero _ (re_dotProduct_kPartial 0 u k hu h1)
  have hy := add_star_eq_zero_of_re_eq_zero _ (re_dotProduct_kPartial 1 u k hu h1)
  unfold berryCurvatureComplex
  rw [kPartialMatrix_vecMulVec 0 u k hu, kPartialMatrix_vecMulVec 1 u k hu,
    trace_proj_mul _ _ _ h1.self_of_nhds hx hy]
  have hw : star (kPartial 1 u k) ⬝ᵥ kPartial 0 u k =
      star (star (kPartial 0 u k) ⬝ᵥ kPartial 1 u k) := by
    rw [star_dotProduct', star_star]
  rw [hw]
  set z := star (kPartial 0 u k) ⬝ᵥ kPartial 1 u k
  have : z - star z = ((2 * z.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj z
  rw [this]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- **Berry's formula** for the Berry curvature of a unit section: for `u` differentiable at `k`
with unit norm near `k`, the Berry curvature of `P = |u⟩⟨u|` is `-2 Im ⟨∂ₓ u | ∂_y u⟩`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.4, (2.54))][asboth2016topological]. -/
theorem berryCurvature_vecMulVec (u : BrillouinPlane → Fin N → ℂ) (k : BrillouinPlane)
    (hu : DifferentiableAt ℝ u k) (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    berryCurvature (fun q => Matrix.vecMulVec (u q) (star (u q))) k =
      -2 * (star (kPartial 0 u k) ⬝ᵥ kPartial 1 u k).im := by
  unfold berryCurvature
  rw [berryCurvatureComplex_vecMulVec u k hu h1, Complex.ofReal_re]

/-- Second-derivative formula along a coordinate line: for `u` of class `C²` at `k`, the function
`t ↦ ∂_μ u_a (k + t e_ν)` has derivative `D²u_a (k) (e_ν) (e_μ)` at `t = 0`. -/
private lemma hasDerivAt_kPartial_line (μ ν : Fin 2) (u : BrillouinPlane → Fin N → ℂ)
    (k : BrillouinPlane) (hu : ContDiffAt ℝ 2 u k) (a : Fin N) :
    HasDerivAt (fun t : ℝ => kPartial μ u (k + t • EuclideanSpace.single ν (1 : ℝ)) a)
      (fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single ν (1 : ℝ))
        (EuclideanSpace.single μ (1 : ℝ))) 0 := by
  set g : BrillouinPlane → ℂ := fun q => u q a with hgdef
  have hg : ContDiffAt ℝ 2 g k := contDiffAt_pi.1 hu a
  have hdiffr : DifferentiableAt ℝ (fderiv ℝ g) k :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in nhds k,
      kPartial μ u q a = fderiv ℝ g q (EuclideanSpace.single μ (1 : ℝ)) := by
    filter_upwards [hu.eventually (by simp)] with q hq
    have hqu : DifferentiableAt ℝ u q := hq.differentiableAt (by norm_num)
    have hgq : DifferentiableAt ℝ g q := (differentiableAt_pi.1 hqu) a
    have h1 := (hasDerivAt_line μ u q hqu a).deriv
    have h2 : deriv (fun t : ℝ => u (q + t • EuclideanSpace.single μ (1 : ℝ)) a) 0 =
        fderiv ℝ g q (EuclideanSpace.single μ (1 : ℝ)) := by
      rw [← hgq.lineDeriv_eq_fderiv]; rfl
    rw [← h1, h2]
  have hL : HasFDerivAt (fun q => fderiv ℝ g q (EuclideanSpace.single μ (1 : ℝ)))
      ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single μ (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ g) k)) k :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single μ (1 : ℝ))).hasFDerivAt.comp k
      hdiffr.hasFDerivAt
  have hline := hL.hasLineDerivAt (EuclideanSpace.single ν (1 : ℝ))
  have hc : Filter.Tendsto (fun t : ℝ => k + t • EuclideanSpace.single ν (1 : ℝ)) (nhds 0)
      (nhds k) := by
    have : Continuous fun t : ℝ => k + t • EuclideanSpace.single ν (1 : ℝ) := by fun_prop
    simpa using this.tendsto 0
  refine HasDerivAt.congr_of_eventuallyEq ?_ (hc.eventually hev)
  exact hline

/-- The derivative along the axis `ν` of the complex function `q ↦ i ⟨u (q) | ∂_μ u (q)⟩` at `k`,
for `u` of class `C²` at `k`. -/
private lemma hasDerivAt_conn_line (μ ν : Fin 2) (u : BrillouinPlane → Fin N → ℂ)
    (k : BrillouinPlane) (hu : ContDiffAt ℝ 2 u k) :
    HasDerivAt (fun t : ℝ => Complex.I *
        (star (u (k + t • EuclideanSpace.single ν (1 : ℝ))) ⬝ᵥ
          kPartial μ u (k + t • EuclideanSpace.single ν (1 : ℝ))))
      (Complex.I * ∑ a, (star (kPartial ν u k a) * kPartial μ u k a +
        star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single ν (1 : ℝ))
          (EuclideanSpace.single μ (1 : ℝ)))) 0 := by
  have hu1 : DifferentiableAt ℝ u k := hu.differentiableAt (by norm_num)
  refine HasDerivAt.const_mul Complex.I ?_
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ a, star (u (k + t • EuclideanSpace.single ν (1 : ℝ)) a) *
        kPartial μ u (k + t • EuclideanSpace.single ν (1 : ℝ)) a)
      (∑ a, (star (kPartial ν u k a) * kPartial μ u k a +
        star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single ν (1 : ℝ))
          (EuclideanSpace.single μ (1 : ℝ)))) 0 := by
    refine HasDerivAt.fun_sum fun a _ => ?_
    have hm := (hasDerivAt_line ν u k hu1 a).star.mul (hasDerivAt_kPartial_line μ ν u k hu a)
    simp only [zero_smul, add_zero] at hm
    exact hm
  exact hsum

/-- The partial derivative `∂_ν A_μ (k)` of the Berry connection of a `C²` unit section is the real
part of the derivative of the complex function `i ⟨u | ∂_μ u⟩`. -/
private lemma kPartial_berryConnection (μ ν : Fin 2) (u : BrillouinPlane → Fin N → ℂ)
    (k : BrillouinPlane) (hu : ContDiffAt ℝ 2 u k)
    (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    kPartial ν (berryConnection u μ) k =
      (Complex.I * ∑ a, (star (kPartial ν u k a) * kPartial μ u k a +
        star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single ν (1 : ℝ))
          (EuclideanSpace.single μ (1 : ℝ)))).re := by
  have hd := hasDerivAt_conn_line μ ν u k hu
  have hc : Filter.Tendsto (fun t : ℝ => k + t • EuclideanSpace.single ν (1 : ℝ)) (nhds 0)
      (nhds k) := by
    have : Continuous fun t : ℝ => k + t • EuclideanSpace.single ν (1 : ℝ) := by fun_prop
    simpa using this.tendsto 0
  have hev : ∀ᶠ q in nhds k,
      Complex.I * (star (u q) ⬝ᵥ kPartial μ u q) = (berryConnection u μ q : ℂ) := by
    filter_upwards [hu.eventually (by simp), h1.eventually_nhds] with q hq hq1
    exact berryConnection_ofReal u μ q (hq.differentiableAt (by norm_num)) hq1
  have hd' := hd.congr_of_eventuallyEq
    (f₁ := fun t : ℝ => (berryConnection u μ (k + t • EuclideanSpace.single ν (1 : ℝ)) : ℂ))
    ((hc.eventually hev).mono fun t ht => ht.symm)
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd'
  rw [kPartial_eq_deriv]
  simpa [Function.comp_def] using hre.deriv

/-- **The Berry curvature is the curl of the Berry connection.** If `u` is of class `C²` at `k`
and has unit norm near `k`, then the Berry curvature of the rank-one projector `P = |u⟩⟨u|` equals
`∂ₓ A_y - ∂_y Aₓ` at `k`, where `A_μ` is the Berry connection of `u`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.3, (2.31))][asboth2016topological]. -/
theorem berryCurvature_eq_curl (u : BrillouinPlane → Fin N → ℂ) (k : BrillouinPlane)
    (hu : ContDiffAt ℝ 2 u k) (h1 : ∀ᶠ q in nhds k, star (u q) ⬝ᵥ u q = 1) :
    berryCurvature (fun q => Matrix.vecMulVec (u q) (star (u q))) k =
      kPartial 0 (berryConnection u 1) k - kPartial 1 (berryConnection u 0) k := by
  have hu1 : DifferentiableAt ℝ u k := hu.differentiableAt (by norm_num)
  rw [berryCurvature_vecMulVec u k hu1 h1, kPartial_berryConnection 1 0 u k hu h1,
    kPartial_berryConnection 0 1 u k hu h1]
  have hsymm : ∀ a, fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ (fun q => u q a)) k (EuclideanSpace.single 1 (1 : ℝ))
        (EuclideanSpace.single 0 (1 : ℝ)) :=
    fun a => ((contDiffAt_pi.1 hu a).isSymmSndFDerivAt (by simp)) _ _
  have hS : ∑ a, star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ)) =
      ∑ a, star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k
        (EuclideanSpace.single 1 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) :=
    Finset.sum_congr rfl fun a _ => by rw [hsymm a]
  set z := star (kPartial 0 u k) ⬝ᵥ kPartial 1 u k with hzdef
  have hz : ∑ a, star (kPartial 0 u k a) * kPartial 1 u k a = z := rfl
  have hz' : ∑ a, star (kPartial 1 u k a) * kPartial 0 u k a = star z := by
    rw [hzdef, star_dotProduct', star_star]; rfl
  rw [← Complex.sub_re, ← mul_sub]
  simp only [Finset.sum_add_distrib, hz, hz']
  have : z + ∑ a, star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k
        (EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 1 (1 : ℝ)) -
      (star z + ∑ a, star (u k a) * fderiv ℝ (fderiv ℝ (fun q => u q a)) k
        (EuclideanSpace.single 1 (1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ))) = z - star z := by
    rw [hS]; ring
  rw [this]
  have h2 : z - star z = ((2 * z.im : ℝ) : ℂ) * Complex.I := Complex.sub_conj z
  rw [h2]
  simp [Complex.mul_re]

/-! ## D. Bloch Hamiltonians and isolated simple bands -/

/-- A **smooth periodic Bloch Hamiltonian** over the Brillouin torus `ℝ² / Λ*`, where `Λ*` is the
lattice spanned over `ℤ` by the basis `b` of the plane: a family `H (k)` of Hermitian `N × N`
matrices, with smooth entries, such that `H (k + b i) = H (k)` for the two basis vectors `b i`
and every `k`.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.4, (2.39))][asboth2016topological]. -/
structure IsBlochHamiltonian (b : Module.Basis (Fin 2) ℝ BrillouinPlane)
    (H : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- Each `H (k)` is Hermitian. -/
  isHermitian : ∀ k, (H k).IsHermitian
  /-- The entries of `H` are smooth functions of `k`. -/
  smooth : ∀ i j, ContDiff ℝ ∞ fun k => H k i j
  /-- `H` is invariant under translation by the two generators of `Λ*`. -/
  periodic : ∀ (i : Fin 2) k, H (k + b i) = H k

/-- An **isolated simple band** `E` of a family `H` of Hermitian matrices, with its smooth rank-one
orthogonal eigenprojection `P`. For every `k`, `E (k)` is a simple eigenvalue of `H (k)`, namely the
one whose eigenspace is the range of `P (k)`; it is separated by a gap at least `g > 0`, the same
for all `k`, from every other eigenvalue of `H (k)`; and `P (k)` is the orthogonal projection onto
that eigenspace.

Concretely: `P (k)` is Hermitian, idempotent and of trace `1` (an orthogonal projection of rank
one), `H (k) P (k) = E (k) P (k)` (its range lies in the `E (k)`-eigenspace), every eigenvector of
`H (k)` for `E (k)` lies in the range of `P (k)` (the eigenvalue is simple), and every eigenvalue
`μ` of `H (k)` is either `E (k)` or at distance at least `g` from it. The entries of `P` are smooth
in `k`, as the Atlas page takes the eigenprojection to be; the pointwise conditions alone do not
make the branch `E` continuous.

Source: [J. K. Asbóth, L. Oroszlány and A. Pályi, *A Short Course on Topological Insulators*
(§2.2.4)][asboth2016topological]. -/
structure IsIsolatedSimpleBand (H : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ)
    (E : BrillouinPlane → ℝ) (P : BrillouinPlane → Matrix (Fin N) (Fin N) ℂ) : Prop where
  /-- The entries of the eigenprojection are smooth functions of `k`. -/
  smooth : ∀ i j, ContDiff ℝ ∞ fun k => P k i j
  /-- Each `P (k)` is Hermitian. -/
  isHermitian : ∀ k, (P k).IsHermitian
  /-- Each `P (k)` is idempotent. -/
  idempotent : ∀ k, P k * P k = P k
  /-- Each `P (k)` has trace `1`, that is, rank one. -/
  trace_eq_one : ∀ k, (P k).trace = 1
  /-- The range of `P (k)` lies in the `E (k)`-eigenspace of `H (k)`. -/
  eigen : ∀ k, H k * P k = (E k : ℂ) • P k
  /-- The eigenvalue `E (k)` is simple: its eigenvectors lie in the range of `P (k)`. -/
  simple : ∀ k (v : Fin N → ℂ), H k *ᵥ v = (E k : ℂ) • v → P k *ᵥ v = v
  /-- Every eigenvalue of `H (k)` other than `E (k)` is at distance at least `g` from it. -/
  gap : ∃ g : ℝ, 0 < g ∧ ∀ k (μ : ℂ) (v : Fin N → ℂ), v ≠ 0 → H k *ᵥ v = μ • v →
    μ = E k ∨ g ≤ ‖μ - E k‖

end CondensedMatter.BandTheory
