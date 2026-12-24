/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.LorentzianPolynomials

/-!
# Shared definitions for the theory of Lorentzian polynomials

Auxiliary notions used in the proof that the closure of the strictly Lorentzian polynomials is
the set of Lorentzian polynomials (Brändén and Huh, *Lorentzian polynomials*, Ann. of Math. 192
(2020), Theorem 2.25):

* `bform H u v`: the bilinear form `uᵀ H v` of a real square matrix;
* `AtMostOnePos H`: the reverse Cauchy–Schwarz inequality, which for a symmetric matrix says that
  `H` has at most one positive eigenvalue;
* `StrictLorAt H u`: `uᵀ H u > 0` and `H` is negative definite on the `H`-orthogonal complement
  of `u`, which for a symmetric matrix says that `H` is nonsingular with exactly one positive
  eigenvalue;
* `dirDeriv u f`: the directional derivative `∑ i, u i ∂ᵢ f`;
* `hessAt f w`: the Hessian matrix of `f` at the point `w`;
* `shiftOp θ i j f`: the operator `(1 + θ wᵢ ∂ⱼ) f`;
* `IsRayleigh c f`: a directional form of the `c`-Rayleigh property, stated for iterated
  directional derivatives in nonnegative directions; it implies Brändén and Huh's
  Definition 2.18;
* `posCone`: the nonzero vectors with nonnegative entries.

It also collects basic facts used throughout: nonnegativity of the coefficients of partial
derivatives, the evaluation of directional derivatives, the stability of homogeneous polynomials
of degree at most one with nonnegative coefficients (`isStable_of_isHomogeneous_zero`,
`isStable_of_isHomogeneous_one`) and the continuity of linear functionals of the coefficients on
`H n d` (`continuous_linearMap_val`).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Lorentzian

set_option autoImplicit false

open MvPolynomial Matrix

open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials

variable {σ : Type*}

/-- The bilinear form `uᵀ H v` of a square matrix `H`. -/
def bform [Fintype σ] (H : Matrix σ σ ℝ) (u v : σ → ℝ) : ℝ := u ⬝ᵥ H *ᵥ v

/-- **At most one positive eigenvalue**, in reverse Cauchy–Schwarz form: whenever `uᵀ H u > 0`,
`(uᵀ H u) (vᵀ H v) ≤ (uᵀ H v)²` for every `v`. -/
def AtMostOnePos [Fintype σ] (H : Matrix σ σ ℝ) : Prop :=
  ∀ u v : σ → ℝ, 0 < bform H u u → bform H u u * bform H v v ≤ bform H u v ^ 2

/-- **Lorentzian signature witnessed at `u`**: `uᵀ H u > 0` and `vᵀ H v < 0` for every nonzero `v`
with `uᵀ H v = 0`. -/
def StrictLorAt [Fintype σ] (H : Matrix σ σ ℝ) (u : σ → ℝ) : Prop :=
  0 < bform H u u ∧ ∀ v : σ → ℝ, v ≠ 0 → bform H u v = 0 → bform H v v < 0

/-- The directional derivative `∑ i, u i ∂ᵢ f` of a polynomial. -/
noncomputable def dirDeriv [Fintype σ] (u : σ → ℝ) (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i, u i • pderiv i f

/-- The Hessian matrix `(∂ᵢ ∂ⱼ f (w))ᵢⱼ` of a polynomial `f` at the point `w`. -/
noncomputable def hessAt (f : MvPolynomial σ ℝ) (w : σ → ℝ) : Matrix σ σ ℝ :=
  Matrix.of fun i j => eval w (pderiv i (pderiv j f))

/-- The operator `(1 + θ wᵢ ∂ⱼ)` applied to a polynomial `f`. -/
noncomputable def shiftOp (θ : ℝ) (i j : σ) (f : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  f + θ • (X i * pderiv j f)

/-- **`c`-Rayleigh polynomials** (Brändén and Huh, Definition 2.18, with iterated directional
derivatives in nonnegative directions in place of the partial derivatives `∂^α`): `f` has
nonnegative coefficients and, for every iterated directional derivative `g` of `f` in
nonnegative directions, `g (w) ∂ᵢ ∂ⱼ g (w) ≤ c ∂ᵢ g (w) ∂ⱼ g (w)` for all indices `i, j` and all
`w` with nonnegative entries. Since the partial derivatives `∂^α` are among these iterated
directional derivatives, this implies Definition 2.18. -/
def IsRayleigh [Fintype σ] (c : ℝ) (f : MvPolynomial σ ℝ) : Prop :=
  (∀ m, 0 ≤ f.coeff m) ∧
    ∀ us : List (σ → ℝ), (∀ u ∈ us, 0 ≤ u) → ∀ (i j : σ) (w : σ → ℝ), 0 ≤ w →
      eval w (us.foldr dirDeriv f) * eval w (pderiv i (pderiv j (us.foldr dirDeriv f))) ≤
        c * (eval w (pderiv i (us.foldr dirDeriv f)) * eval w (pderiv j (us.foldr dirDeriv f)))

/-- The nonzero vectors with nonnegative entries. -/
def posCone : Set (σ → ℝ) := {w | 0 ≤ w ∧ w ≠ 0}

/-! ### Basic facts -/

theorem coeff_pderiv_nonneg {p : MvPolynomial σ ℝ} (hp : ∀ m, 0 ≤ p.coeff m) (i : σ)
    (m : σ →₀ ℕ) : 0 ≤ (pderiv i p).coeff m := by
  rw [coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)

theorem eval_dirDeriv [Fintype σ] (u w : σ → ℝ) (f : MvPolynomial σ ℝ) :
    eval w (dirDeriv u f) = ∑ i, u i * eval w (pderiv i f) := by
  simp [dirDeriv, map_sum, smul_eval]

/-- A homogeneous polynomial of degree zero has vanishing partial derivatives. -/
theorem pderiv_eq_zero_of_isHomogeneous_zero {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous 0)
    (j : σ) : pderiv j p = 0 := by
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp), pderiv_C]

/-- A homogeneous polynomial of degree zero, a constant, is stable. -/
theorem isStable_of_isHomogeneous_zero {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous 0) : IsStable f := by
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hf)]
  by_cases h0 : f.coeff 0 = 0
  · left
    rw [h0, C_0]
  · right
    intro z
    rw [aeval_C]
    simpa using h0

/-- A linear form with nonnegative coefficients is stable. -/
theorem isStable_of_isHomogeneous_one {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous 1) (hc : ∀ m, 0 ≤ p.coeff m) : IsStable p := by
  by_cases h0 : p = 0
  · exact Or.inl h0
  refine Or.inr fun z hz => ?_
  set c : Fin n → ℝ := fun k => (pderiv k p).coeff 0 with hcdef
  have he : p = ∑ k, X k * C (c k) := by
    have h := hp.sum_X_mul_pderiv
    rw [one_smul] at h
    conv_lhs => rw [← h]
    exact Finset.sum_congr rfl fun k _ => congrArg (X k * ·)
      (totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hp.pderiv))
  have hc0 : ∀ k, 0 ≤ c k := fun k => coeff_pderiv_nonneg hc k 0
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (by rw [he]; simp [hall])
  rw [he] at hz
  have him := congrArg Complex.im hz
  simp only [map_sum, map_mul, aeval_X, aeval_C, Function.comp_apply, Complex.im_sum,
    Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
    zero_add, Complex.zero_im] at him
  have hpos : 0 < ∑ k, (z k : ℂ).im * c k :=
    Finset.sum_pos' (fun k _ => mul_nonneg (z k).im_pos.le (hc0 k))
      ⟨k, Finset.mem_univ _, mul_pos (z k).im_pos (lt_of_le_of_ne (hc0 k) (Ne.symm hk))⟩
  linarith

/-- Linear functionals of the coefficients are continuous on `H n d`. -/
theorem continuous_linearMap_val {n d : ℕ} (φ : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ) :
    Continuous fun f : H n d => φ f.1 :=
  IsModuleTopology.continuous_of_linearMap
    (φ ∘ₗ (homogeneousSubmodule (Fin n) ℝ d).subtype : H n d →ₗ[ℝ] ℝ)

end MathlibExt.Combinatorics.Lorentzian
