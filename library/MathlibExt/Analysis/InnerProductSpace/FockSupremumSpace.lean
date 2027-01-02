/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.Seminorm.Norm
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import MathlibExt.Analysis.InnerProductSpace.FockSpace

/-!
# Gaussian supremum Bargmann–Fock space

`gaussianSupremumSpace` consists of entire functions with bounded Gaussian weighted values.
`gaussianSupNorm` measures their supremum. For parameter one, the kernel functions of the
coefficient model have the same norm in both spaces.
-/

public section

namespace MathlibExt.Analysis.InnerProductSpace.FockSpace

open scoped _root_.lp ENNReal

noncomputable section

variable (α : {a : ℝ // 0 < a})

private def weight : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) :=
  LinearMap.mulLeft ℂ (fun z : ℂ => (Real.exp (-α.val * ‖z‖ ^ 2 / 2) : ℂ))

private theorem norm_weight (f : ℂ → ℂ) (z : ℂ) :
    ‖weight α f z‖ = Real.exp (-α.val * ‖z‖ ^ 2 / 2) * ‖f z‖ := by
  simp only [weight, LinearMap.mulLeft_apply, Pi.mul_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- For positive real `α`, the Bargmann–Fock space of entire functions on `ℂ` bounded
after multiplication by the Gaussian `exp (-α |z|² / 2)`.

Source: K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*,
Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §1, arXiv p. 3
(not read; unverified). -/
def gaussianSupremumSpace : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ Memℓp (weight α f) ∞}
  zero_mem' := ⟨differentiable_const _, by rw [map_zero]; exact zero_memℓp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, by rw [map_add]; exact hf.2.add hg.2⟩
  smul_mem' c f hf :=
    ⟨(differentiable_const c).mul hf.1, by rw [map_smul]; exact hf.2.const_smul c⟩

/-- For positive `α`, membership means that `f` is entire and the weighted absolute values
have a common real upper bound. This is Mathlib’s `memℓp_infty_iff` applied to the
Gaussian multiple of `f`.

Source: K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*,
Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §1, arXiv p. 3
(not read; unverified). -/
theorem mem_gaussianSupremumSpace_iff (f : ℂ → ℂ) :
    f ∈ gaussianSupremumSpace α ↔ Differentiable ℂ f ∧
      BddAbove (Set.range fun z => Real.exp (-α.val * ‖z‖ ^ 2 / 2) * ‖f z‖) := by
  change Differentiable ℂ f ∧ Memℓp (weight α f) ∞ ↔ _
  simp only [memℓp_infty_iff, norm_weight]

private def weightedEmbedding : gaussianSupremumSpace α →ₗ[ℂ] lp (fun _ : ℂ => ℂ) ∞ where
  toFun f := ⟨weight α f.val, f.property.2⟩
  map_add' f g := Subtype.ext (map_add (weight α) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (weight α) c f.val)

variable {α}

/-- The Gaussian supremum norm on the space with positive parameter `α`, bundled as a
seminorm. Its kernel is trivial by `gaussianSupNorm_eq_zero_iff`.

Source: K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*,
Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §1, arXiv p. 3
(not read; unverified). -/
def gaussianSupNorm : Seminorm ℂ (gaussianSupremumSpace α) :=
  (normSeminorm ℂ (lp (fun _ : ℂ => ℂ) ∞)).comp (weightedEmbedding α)

/-- The norm of a member is the supremum of its weighted absolute values over all of `ℂ`.
This is Mathlib’s `lp.norm_eq_ciSup` applied to the weighted embedding.

Source: K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space*,
Bull. Amer. Math. Soc. (N.S.) 26 (1992), 322–328, arXiv:math/9204238v1, §1, arXiv p. 3
(not read; unverified). -/
theorem gaussianSupNorm_eq_ciSup (f : gaussianSupremumSpace α) :
    gaussianSupNorm f = ⨆ z : ℂ, Real.exp (-α.val * ‖z‖ ^ 2 / 2) * ‖f.val z‖ := by
  change ‖weightedEmbedding α f‖ = _
  rw [lp.norm_eq_ciSup]
  exact iSup_congr fun z => norm_weight α f.val z

/-- The value of a member at `z` is bounded in norm by the reciprocal Gaussian at `z`
times its Gaussian supremum norm. This follows from Mathlib’s `lp.norm_apply_le_norm`
at `∞`, using `Real.exp_neg` and `inv_mul_le_iff₀` with `Real.exp_pos` to move the
Gaussian factor across the inequality. -/
theorem norm_apply_le_gaussianSupNorm (f : gaussianSupremumSpace α) (z : ℂ) :
    ‖f.val z‖ ≤ Real.exp (α.val * ‖z‖ ^ 2 / 2) * gaussianSupNorm f := by
  have h : Real.exp (-α.val * ‖z‖ ^ 2 / 2) * ‖f.val z‖ ≤ gaussianSupNorm f := by
    rw [← norm_weight]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (weightedEmbedding α f) z
  rwa [neg_mul, neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h

/-- The Gaussian supremum norm vanishes exactly on the zero function. -/
theorem gaussianSupNorm_eq_zero_iff (f : gaussianSupremumSpace α) :
    gaussianSupNorm f = 0 ↔ f = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    funext z
    simpa [h] using norm_apply_le_gaussianSupNorm f z
  · rintro rfl
    exact map_zero gaussianSupNorm

private theorem weighted_eval_le (z w : ℂ) :
    Real.exp (-(1 : ℝ) * ‖z‖ ^ 2 / 2) * ‖fockEval z (fockKernel w)‖ ≤ ‖fockKernel w‖ := by
  rw [neg_mul, one_mul, neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm]
  exact norm_fockEval_le z _

/-- The kernel at `w` in the coefficient model defines a member of the Gaussian supremum
space with parameter one. -/
theorem fockKernel_mem_gaussianSupremumSpace (w : ℂ) :
    (fun z => fockEval z (fockKernel w)) ∈ gaussianSupremumSpace ⟨1, one_pos⟩ := by
  rw [mem_gaussianSupremumSpace_iff]
  constructor
  · simp_rw [fockEval, inner_fockKernel_fockKernel]
    exact (differentiable_id.mul (differentiable_const _)).cexp
  · refine ⟨‖fockKernel w‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact weighted_eval_le z w

/-- For parameter one, the Gaussian supremum norm of the kernel function at `w` equals the
Hilbert space norm of its coefficient vector. -/
theorem gaussianSupNorm_fockKernel (w : ℂ) :
    gaussianSupNorm (α := ⟨1, one_pos⟩) ⟨_, fockKernel_mem_gaussianSupremumSpace w⟩ =
      ‖fockKernel w‖ := by
  apply le_antisymm
  · rw [gaussianSupNorm_eq_ciSup]
    exact ciSup_le fun z => weighted_eval_le z w
  · let f : gaussianSupremumSpace ⟨1, one_pos⟩ := ⟨_, fockKernel_mem_gaussianSupremumSpace w⟩
    have h := norm_apply_le_gaussianSupNorm f w
    change ‖fockEval w (fockKernel w)‖ ≤ Real.exp (1 * ‖w‖ ^ 2 / 2) * gaussianSupNorm f at h
    rw [fockEval_fockKernel, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← norm_sq_fockKernel, sq, one_mul, ← norm_fockKernel] at h
    exact le_of_mul_le_mul_left h (by rw [norm_fockKernel]; exact Real.exp_pos _)

end

end MathlibExt.Analysis.InnerProductSpace.FockSpace
