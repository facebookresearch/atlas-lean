/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite
import MathlibExt.Analysis.ODE.LinearFlow

/-!
# The stable subspace of a linear differential equation

Let $A$ be a continuous linear operator on a finite-dimensional complex normed space $E$. The
solution of $x' = A x$ with $x(0) = v$ is $x(t) = e^{tA} v$. This file determines the initial
values $v$ whose solution tends to $0$ as $t \to +\infty$: they are exactly the vectors of the sum
of the maximal generalized eigenspaces of $A$ at the eigenvalues with negative real part, and the
convergence is then exponentially fast. This sum is the stable subspace of $A$. The operator $A$ is
arbitrary: some solutions may grow while others decay.

On a finite-dimensional real normed space the same characterization holds through the
complexification: the orbit of `v` tends to `0` if and only if `1 ⊗ v` lies in the stable subspace
of the complexified operator.

The whole-space case is already in the library for real square matrices: for such a matrix `A`,
`MathlibExt.Analysis.ODE.LinearDifferentialStability.linear_differential_stability_criterion` shows
that every eigenvalue of `A` has negative real part if and only if every solution of `x' = A x` on
`t > 0` tends to `0`, and `Matrix.IsHurwitz.exists_norm_exp_smul_mulVec_le` gives, in that case,
`M, α > 0` with `‖exp (t • A) *ᵥ v‖ ≤ M * exp (-(α * t)) * ‖v‖` for all `t ≥ 0` and all `v`.

## Conventions

* Time is real, also when the space is complex: $e^{tA}$ is `NormedSpace.exp (t • A)` with `t : ℝ`,
  the exponential being taken in the algebra of continuous linear operators, and $e^{tA} v$ is its
  value at $v$.
* A solution of $x' = A x$ on $[0, \infty)$ is a function `x` of a real variable such that
  `HasDerivWithinAt x (A (x t)) (Ici 0) t` for every `t ≥ 0`: the derivative is the usual one for
  `t > 0` and the right derivative at `0`. In particular `x` is continuous on $[0, \infty)$, from
  the right at `0`. Nothing is assumed about its values at negative times.
* For an operator $A$ on a real space $V$, "negative real part" refers to the eigenvalues of the
  complexified operator `A.baseChange ℂ` on `ℂ ⊗[ℝ] V`, which need not be real: the condition on
  `v : V` is that `1 ⊗ₜ v` lies in the stable subspace of this operator. For a real matrix, the
  condition is on the matrix and the vector with their entries seen in `ℂ`.

## Main definitions

* `MetaMathlibExt.stableSubspace f`: for an endomorphism `f` of a complex vector space, the sum of
  its maximal generalized eigenspaces at the complex numbers with negative real part.

## Main results

In the first four items `A` is a continuous linear operator on a finite-dimensional complex normed
space; the last three are on a finite-dimensional real normed space and for a real square matrix.

* `MetaMathlibExt.tfae_mem_stableSubspace`: the orbit $e^{tA} v$ tends to $0$ if and only if $v$
  lies in the stable subspace, if and only if $\|e^{tA} v\| \le C e^{-ct}$ for all $t \ge 0$, for
  some $C \ge 0$ and $c > 0$.
* `MetaMathlibExt.exists_norm_exp_smul_apply_le_of_mem_stableSubspace`: the constants can be chosen
  uniformly on the stable subspace, with $C$ multiplying $\|v\|$.
* `MetaMathlibExt.tendsto_zero_iff_mem_stableSubspace`: a solution of $x' = A x$ on $[0, \infty)$
  tends to $0$ if and only if $x(0)$ lies in the stable subspace.
* `MetaMathlibExt.mem_stableSubspace_iff_exists_solution`: the stable subspace consists of the
  initial values of the solutions on $[0, \infty)$ that tend to $0$.
* `MetaMathlibExt.tfae_tmul_mem_stableSubspace`,
  `MetaMathlibExt.tendsto_zero_iff_tmul_mem_stableSubspace`: the corresponding statements on a
  finite-dimensional real normed space.
* `MetaMathlibExt.tendsto_zero_iff_ofReal_mem_stableSubspace`: the statement on solutions for a
  real square matrix.

## Implementation notes

The definition of `stableSubspace` ranges over all complex numbers with negative real part; the
ones that are not eigenvalues contribute the zero subspace
(`MetaMathlibExt.stableSubspace_eq_iSup_hasEigenvalue`).

To show that an orbit tending to $0$ starts in the stable subspace, consider the vectors in the sum
of the generalized eigenspaces with $\operatorname{Re} \mu \ge 0$ whose orbit tends to $0$. They
form an invariant subspace. If it were nonzero, it would contain an eigenvector $w$, with
eigenvalue $\mu$, and $e^{tA} w = e^{t \mu} w \to 0$ would force $\operatorname{Re} \mu < 0$; this
contradicts the independence of the generalized eigenspaces.

The private theorem `complex_semigroup_bound` of `MathlibExt.Analysis.ODE.LinearizedStability`
proves, for a finite type `ι` and a continuous linear operator `f` on `ι → ℂ` whose eigenvalues all
have negative real part, `M, α > 0` with `‖exp (t • f) v‖ ≤ M * exp (-(α * t)) * ‖v‖` for all
`t ≥ 0` and all `v`; it is private, so this file proves its own bounds.
-/

@[expose] public section

open Filter Module Set Topology
open scoped Nat TensorProduct

namespace MetaMathlibExt

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The stable subspace of an endomorphism `f` of a complex vector space: the sum of the maximal
generalized eigenspaces of `f` at the complex numbers `μ` with `μ.re < 0`. -/
def stableSubspace (f : End ℂ V) : Submodule ℂ V :=
  ⨆ μ : ℂ, ⨆ _ : μ.re < 0, f.maxGenEigenspace μ

/-- The maximal generalized eigenspace at a complex number with negative real part is contained in
the stable subspace. -/
lemma maxGenEigenspace_le_stableSubspace (f : End ℂ V) {μ : ℂ} (hμ : μ.re < 0) :
    f.maxGenEigenspace μ ≤ stableSubspace f :=
  le_iSup₂_of_le μ hμ le_rfl

/-- The stable subspace is contained in a subspace `p` if and only if `p` contains the maximal
generalized eigenspace at every complex number with negative real part. -/
lemma stableSubspace_le_iff {f : End ℂ V} {p : Submodule ℂ V} :
    stableSubspace f ≤ p ↔ ∀ μ : ℂ, μ.re < 0 → f.maxGenEigenspace μ ≤ p :=
  iSup₂_le_iff

/-- The stable subspace is the sum of the maximal generalized eigenspaces at the eigenvalues with
negative real part. -/
lemma stableSubspace_eq_iSup_hasEigenvalue (f : End ℂ V) :
    stableSubspace f = ⨆ μ : ℂ, ⨆ _ : f.HasEigenvalue μ ∧ μ.re < 0, f.maxGenEigenspace μ := by
  refine le_antisymm (stableSubspace_le_iff.2 fun μ hμ => ?_)
    (iSup₂_le fun μ hμ => maxGenEigenspace_le_stableSubspace f hμ.2)
  by_cases h : f.maxGenEigenspace μ = ⊥
  · exact h.le.trans bot_le
  · have hev : f.HasUnifEigenvalue μ ⊤ := h
    exact le_iSup₂_of_le (f := fun (μ : ℂ) (_ : f.HasEigenvalue μ ∧ μ.re < 0) =>
      f.maxGenEigenspace μ) μ ⟨hev.lt zero_lt_one, hμ⟩ le_rfl

/-- The stable subspace of `f` is invariant under `f`. -/
lemma apply_mem_stableSubspace (f : End ℂ V) {v : V} (hv : v ∈ stableSubspace f) :
    f v ∈ stableSubspace f := by
  have h : stableSubspace f ≤ (stableSubspace f).comap f :=
    stableSubspace_le_iff.2 fun μ hμ _ hw => maxGenEigenspace_le_stableSubspace f hμ
      (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hw)
  exact h hv

/-- The sum of the maximal generalized eigenspaces at the `μ` with `0 ≤ μ.re`, a complement of
`stableSubspace f` in finite dimension. -/
private def nonnegSubspace (f : End ℂ V) : Submodule ℂ V :=
  ⨆ μ : ℂ, ⨆ _ : 0 ≤ μ.re, f.maxGenEigenspace μ

private lemma maxGenEigenspace_le_nonnegSubspace (f : End ℂ V) {μ : ℂ} (hμ : 0 ≤ μ.re) :
    f.maxGenEigenspace μ ≤ nonnegSubspace f :=
  le_iSup₂_of_le (f := fun (μ : ℂ) (_ : 0 ≤ μ.re) => f.maxGenEigenspace μ) μ hμ le_rfl

private lemma apply_mem_nonnegSubspace (f : End ℂ V) {v : V} (hv : v ∈ nonnegSubspace f) :
    f v ∈ nonnegSubspace f := by
  have h : nonnegSubspace f ≤ (nonnegSubspace f).comap f :=
    iSup₂_le fun μ hμ _ hw => maxGenEigenspace_le_nonnegSubspace f hμ
      (End.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) μ hw)
  exact h hv

private lemma disjoint_stableSubspace (f : End ℂ V) :
    Disjoint (stableSubspace f) (nonnegSubspace f) :=
  f.independent_maxGenEigenspace.disjoint_biSup_biSup (s := {μ : ℂ | μ.re < 0})
    (t := {μ : ℂ | 0 ≤ μ.re}) (Set.disjoint_left.2 fun _ (h : _ < _) (h' : _ ≤ _) => h'.not_gt h)

private lemma stableSubspace_sup [FiniteDimensional ℂ V] (f : End ℂ V) :
    stableSubspace f ⊔ nonnegSubspace f = ⊤ := by
  rw [eq_top_iff, ← f.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun μ => ?_
  rcases lt_or_ge μ.re 0 with h | h
  · exact (maxGenEigenspace_le_stableSubspace f h).trans le_sup_left
  · exact (maxGenEigenspace_le_nonnegSubspace f h).trans le_sup_right

end Algebra

section Complex

/-- A function bounded in norm by `C * exp (-(c * t))` for all `t ≥ 0`, where `c > 0`, tends to `0`
as `t → ∞`. -/
private lemma tendsto_of_bound {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {C c : ℝ} (hc : 0 < c)
    (h : ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ C * Real.exp (-(c * t))) : Tendsto f atTop (𝓝 0) := by
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono h) ?_
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hc)).const_mul C

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Let `A` be a continuous linear operator on a finite-dimensional complex normed space. If
`(A - μ • 1) ^ k` maps `v` to `0`, where `1` is the identity operator, then for every real `t` the
operator exponential `NormedSpace.exp (t • A)` maps `v` to the scalar `Complex.exp (t * μ)`
times the sum over `j < k` of `(t ^ j / j!) • ((A - μ • 1) ^ j) v`. -/
lemma exp_smul_apply_of_pow_sub_apply_eq_zero (A : E →L[ℂ] E) {μ : ℂ} {k : ℕ} {v : E}
    (hv : ((A - μ • 1) ^ k) v = 0) (t : ℝ) :
    NormedSpace.exp (t • A) v = Complex.exp (t * μ) •
      ∑ j ∈ Finset.range k, ((t : ℂ) ^ j / (j ! : ℂ)) • ((A - μ • 1) ^ j) v := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  set N : E →L[ℂ] E := A - μ • 1 with hN
  have hsplit : t • A = ((t : ℂ) * μ) • (1 : E →L[ℂ] E) + (t : ℂ) • N := by
    rw [hN, smul_sub, smul_smul, add_sub_cancel]
    ext w
    simp
  have hcomm : Commute (((t : ℂ) * μ) • (1 : E →L[ℂ] E)) ((t : ℂ) • N) :=
    (Commute.one_left _).smul_left _
  have hscalar : NormedSpace.exp (((t : ℂ) * μ) • (1 : E →L[ℂ] E)) =
      Complex.exp (t * μ) • (1 : E →L[ℂ] E) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      Algebra.algebraMap_eq_smul_one, Complex.exp_eq_exp_ℂ]
  have hsum : NormedSpace.exp ((t : ℂ) • N) v =
      ∑ j ∈ Finset.range k, ((t : ℂ) ^ j / (j ! : ℂ)) • (N ^ j) v := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • N)).mapL
      (ContinuousLinearMap.apply ℂ E v)
    refine h1.unique ?_
    have h2 : ∀ j, ContinuousLinearMap.apply ℂ E v (((j ! : ℂ)⁻¹) • ((t : ℂ) • N) ^ j) =
        ((t : ℂ) ^ j / (j ! : ℂ)) • (N ^ j) v := by
      intro j
      rw [ContinuousLinearMap.apply_apply, smul_pow, smul_smul, div_eq_inv_mul]
      rfl
    simp_rw [h2]
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 (Finset.mem_range.not.1 hj))
    rw [add_comm k i, pow_add N, mul_apply_eq_comp, hv, map_zero, smul_zero]
  let : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ (E →L[ℂ] E)
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, hscalar, mul_apply_eq_comp, hsum]
  rfl

/-- Let `A` be a continuous linear operator on a finite-dimensional complex normed space. If `μ` has
negative real part and `v` lies in the maximal generalized eigenspace of `A` at `μ`, then the orbit
of `v` is bounded in norm by `C * exp (-(c * t))` for all real `t ≥ 0`, for some `C ≥ 0` and
`c > 0`. -/
private lemma exists_bound_of_mem_maxGenEigenspace (A : E →L[ℂ] E) {μ : ℂ} (hμ : μ.re < 0) {v : E}
    (hv : v ∈ End.maxGenEigenspace (A : E →ₗ[ℂ] E) μ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t)) := by
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hv
  have hk' : ((A - μ • 1) ^ k) v = 0 := by
    rw [← hk]
    have : ((A - μ • 1 : E →L[ℂ] E) : E →ₗ[ℂ] E) = (A : E →ₗ[ℂ] E) - μ • 1 := rfl
    rw [← this, ← ContinuousLinearMap.toLinearMap_pow]
    rfl
  set δ : ℝ := -μ.re / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨∑ j ∈ Finset.range k, (δ ^ j)⁻¹ * ‖((A - μ • 1) ^ j) v‖, δ,
    Finset.sum_nonneg fun j _ => by positivity, hδ0, fun t ht => ?_⟩
  rw [exp_smul_apply_of_pow_sub_apply_eq_zero A hk' t, norm_smul, Complex.norm_exp]
  have hre : ((t : ℂ) * μ).re = -(δ * t) + -(δ * t) := by
    rw [Complex.re_ofReal_mul, hδ]; ring
  have hterm : ∀ j ∈ Finset.range k, ‖((t : ℂ) ^ j / (j ! : ℂ)) • ((A - μ • 1) ^ j) v‖ ≤
      Real.exp (δ * t) * ((δ ^ j)⁻¹ * ‖((A - μ • 1) ^ j) v‖) := by
    intro j _
    have h1 : t ^ j / (j ! : ℝ) ≤ Real.exp (δ * t) * (δ ^ j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hδ0 j)]
      calc t ^ j / (j ! : ℝ) * δ ^ j = (δ * t) ^ j / (j ! : ℝ) := by rw [mul_pow]; ring
        _ ≤ _ := Real.pow_div_factorial_le_exp _ (mul_nonneg hδ0.le ht) j
    rw [norm_smul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    simpa [abs_of_nonneg ht] using h1
  calc Real.exp ((t : ℂ) * μ).re * ‖_‖
      ≤ Real.exp ((t : ℂ) * μ).re * ∑ j ∈ Finset.range k,
        Real.exp (δ * t) * ((δ ^ j)⁻¹ * ‖((A - μ • 1) ^ j) v‖) :=
        mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ hterm) (Real.exp_pos _).le
    _ = _ := by
      rw [hre, Real.exp_add, ← Finset.mul_sum, Real.exp_neg]
      field_simp

/-- For a continuous linear operator `A` on a finite-dimensional complex normed space, the subspace
of the vectors whose orbit under `exp (t • A)`, for real `t`, tends to `0` as `t → ∞`. -/
private def decaying (A : E →L[ℂ] E) : Submodule ℂ E where
  carrier := {v | Tendsto (fun t : ℝ => NormedSpace.exp (t • A) v) atTop (𝓝 0)}
  add_mem' {v w} hv hw := by simpa using Tendsto.add hv hw
  zero_mem' := by simp
  smul_mem' a v hv := by simpa using Tendsto.const_smul hv a

/-- Let `A` be a continuous linear operator on a finite-dimensional complex normed space. Every
vector whose orbit under `exp (t • A)`, for real `t`, tends to `0` as `t → ∞` lies in the stable
subspace of `A`. -/
private lemma decaying_le_stableSubspace (A : E →L[ℂ] E) :
    decaying A ≤ stableSubspace (A : End ℂ E) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  set U : Submodule ℂ E := nonnegSubspace (A : End ℂ E)
  have hinvD : ∀ v ∈ decaying A, A v ∈ decaying A := by
    intro v hv
    have h := (A.continuous.tendsto 0).comp hv
    rw [map_zero] at h
    refine h.congr fun t => ?_
    have hc : Commute A (NormedSpace.exp (t • A)) := ((Commute.refl A).smul_right t).exp_right
    exact DFunLike.congr_fun hc.eq v
  have hSD : stableSubspace (A : End ℂ E) ≤ decaying A :=
    stableSubspace_le_iff.2 fun μ hμ v hv => by
      obtain ⟨C, c, -, hc, h⟩ := exists_bound_of_mem_maxGenEigenspace A hμ hv
      exact tendsto_of_bound hc h
  have hbot : decaying A ⊓ U = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(decaying A ⊓ U) := Submodule.nontrivial_iff_ne_bot.2 hne
    let g : End ℂ ↥(decaying A ⊓ U) := (A : End ℂ E).restrict
      fun v hv => ⟨hinvD v hv.1, apply_mem_nonnegSubspace _ hv.2⟩
    obtain ⟨μ, hμ⟩ := End.exists_eigenvalue g
    obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
    have hAw : A (w : E) = μ • (w : E) := congrArg Subtype.val hw.apply_eq_smul
    have hw0 : (w : E) ≠ 0 := fun h => hw.2 (Subtype.ext h)
    have horb : ∀ t : ℝ, NormedSpace.exp (t • A) (w : E) = Complex.exp (t * μ) • (w : E) := by
      intro t
      rw [exp_smul_apply_of_pow_sub_apply_eq_zero A (k := 1) (μ := μ) (by simp [hAw]) t]
      simp
    have hre : μ.re < 0 := by
      by_contra! hre
      have hlim : Tendsto (fun t : ℝ => ‖NormedSpace.exp (t • A) (w : E)‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.1 w.2.1
      refine (norm_pos_iff.2 hw0).not_ge (ge_of_tendsto hlim ?_)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [horb, norm_smul, Complex.norm_exp, Complex.re_ofReal_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg ht hre))
    have hwS : (w : E) ∈ stableSubspace (A : End ℂ E) :=
      maxGenEigenspace_le_stableSubspace _ hre
        (End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.2 hAw))
    exact hw0 (Submodule.disjoint_def.1 (disjoint_stableSubspace (A : End ℂ E)) _ hwS w.2.2)
  intro v hv
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1
    ((stableSubspace_sup (A : End ℂ E)).symm ▸ Submodule.mem_top (x := v))
  have hw' : w ∈ decaying A ⊓ U :=
    ⟨by simpa using (decaying A).sub_mem hv (hSD hu), hw⟩
  rw [hbot, Submodule.mem_bot] at hw'
  simpa [hw'] using hu

/-- **Characterization of the stable subspace.** Let `A` be a continuous linear operator on a
finite-dimensional complex normed space and `v` a vector. The following are equivalent:

1. `exp (t • A) v` tends to `0` as the real number `t` tends to `+∞`;
2. `v` lies in the sum of the maximal generalized eigenspaces of `A` at the complex numbers with
  negative real part;
3. there are `C ≥ 0` and `c > 0` such that `‖exp (t • A) v‖ ≤ C * exp (-(c * t))` for all
  `t ≥ 0`. -/
theorem tfae_mem_stableSubspace (A : E →L[ℂ] E) (v : E) :
    List.TFAE [
      Tendsto (fun t : ℝ => NormedSpace.exp (t • A) v) atTop (𝓝 0),
      v ∈ stableSubspace (A : End ℂ E),
      ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t))] := by
  tfae_have 1 → 2 := fun h => decaying_le_stableSubspace A h
  tfae_have 3 → 1 := fun ⟨C, c, _, hc, h⟩ => tendsto_of_bound hc h
  tfae_have 2 → 3 := by
    intro hv
    let p : Submodule ℂ E :=
      { carrier := {v | ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
          ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t))}
        zero_mem' := ⟨0, 1, le_rfl, one_pos, fun t _ => by simp⟩
        smul_mem' := by
          rintro a w ⟨C, c, hC, hc, h⟩
          refine ⟨‖a‖ * C, c, by positivity, hc, fun t ht => ?_⟩
          rw [map_smul, norm_smul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg a)
        add_mem' := by
          rintro w₁ w₂ ⟨C₁, c₁, hC₁, hc₁, h₁⟩ ⟨C₂, c₂, hC₂, hc₂, h₂⟩
          refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun t ht => ?_⟩
          rw [map_add, add_mul]
          refine (norm_add_le _ _).trans (add_le_add ((h₁ t ht).trans ?_) ((h₂ t ht).trans ?_)) <;>
          · gcongr
            simp }
    have hp : stableSubspace (A : End ℂ E) ≤ p :=
      stableSubspace_le_iff.2 fun μ hμ w hw => exists_bound_of_mem_maxGenEigenspace A hμ hw
    exact hp hv
  tfae_finish

/-- **Uniform exponential decay on the stable subspace.** For a continuous linear operator `A` on
a finite-dimensional complex normed space, there are `C ≥ 0` and `c > 0` such that
`‖exp (t • A) v‖ ≤ C * exp (-(c * t)) * ‖v‖` for all `v` in the stable subspace of `A` and all
`t ≥ 0`. -/
theorem exists_norm_exp_smul_apply_le_of_mem_stableSubspace (A : E →L[ℂ] E) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ v ∈ stableSubspace (A : End ℂ E), ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t)) * ‖v‖ := by
  let b := Module.finBasis ℂ (stableSubspace (A : End ℂ E))
  have hb := fun i => ((tfae_mem_stableSubspace A (b i : E)).out 2 3).1 (b i).2
  choose C c hC hc h using hb
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ : ℝ, (∀ i, c₀ ≤ c i) ∧ 0 < c₀ :=
    ((eventually_all.2 fun i => (eventually_le_nhds (hc i)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  let r := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨∑ i, ‖r i‖ * C i, c₀, Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg (r i)) (hC i),
    hc₀', fun v hv t ht => ?_⟩
  have hv' : v = ∑ i, r i ⟨v, hv⟩ • (b i : E) := by
    have := congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)
    rw [Submodule.coe_sum] at this
    exact this.symm
  conv_lhs => rw [hv', map_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, norm_smul]
  calc ‖r i ⟨v, hv⟩‖ * ‖NormedSpace.exp (t • A) (b i : E)‖
      ≤ (‖r i‖ * ‖v‖) * (C i * Real.exp (-(c₀ * t))) := by
        refine mul_le_mul ((r i).le_opNorm _) ((h i t ht).trans ?_) (norm_nonneg _) (by positivity)
        have := hC i
        have := hc₀ i
        gcongr
    _ = _ := by ring

end Complex

section Solution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For a continuous linear operator `A` on a real Banach space, the orbit of `v` under
`exp (t • A)` has the derivative `A (exp (t • A) v)` at every real `t`. This is
`MathlibExt.Analysis.ODE.LinearFlow.hasDerivAt_linearFlow`, with the flow written out. -/
private lemma hasDerivAt_exp_smul_apply [CompleteSpace V] (A : V →L[ℝ] V) (v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t :=
  MathlibExt.Analysis.ODE.LinearFlow.hasDerivAt_linearFlow A v t

/-- Let `A` be a continuous linear operator on a real Banach space. A solution of `x' = A x` on
`[0, ∞)`, with a right derivative at `0`, is given by `x t = exp (t • A) (x 0)` for `t ≥ 0`. -/
private lemma eq_exp_smul_apply [CompleteSpace V] (A : V →L[ℝ] V) {x : ℝ → V}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A (x t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • A) (x 0) := by
  let : NormedAlgebra ℚ (V →L[ℝ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℝ] V)
  have hy : ∀ s, 0 ≤ s →
      HasDerivWithinAt (fun s : ℝ => NormedSpace.exp ((-s) • A) (x s)) 0 (Ici 0) s := by
    intro s hs
    have h1 := ((hasDerivAt_exp_smul_const A (-s)).scomp s (hasDerivAt_neg s)).hasDerivWithinAt
      (s := Ici 0)
    simpa using h1.clm_apply (hx s hs)
  have h := constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun s hs => ((hy s hs.1).continuousWithinAt).mono Icc_subset_Ici_self)
    (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.2 hs.1)) t (right_mem_Icc.2 ht)
  have hinv : NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _), ← add_smul]
    simp
  have h2 := congrArg (fun w => NormedSpace.exp (t • A) w) h
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero] at h2
  have h3 := DFunLike.congr_fun hinv (x t)
  rw [mul_apply_eq_comp, h2] at h3
  exact h3.symm

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Let `A` be a continuous linear operator on a real Banach space `V`, `B` a continuous linear
operator on a complex Banach space `W` and `j : V → W` a continuous real-linear map with
`j (A v) = B (j v)` for all `v`. Then `j (exp (t • A) v) = exp (t • B) (j v)` for all real `t` and
all `v`. -/
private lemma map_exp_smul_apply [CompleteSpace V] [CompleteSpace W] {A : V →L[ℝ] V}
    {B : W →L[ℂ] W} (j : V →L[ℝ] W) (hj : ∀ v, j (A v) = B (j v)) (t : ℝ) (v : V) :
    j (NormedSpace.exp (t • A) v) = NormedSpace.exp (t • B) (j v) := by
  have hpow : ∀ n : ℕ, j (((t • A) ^ n) v) = ((t • B) ^ n) (j v) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← ih]; simp [hj]
  have hA := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).mapL
    (ContinuousLinearMap.apply ℝ V v)).mapL j
  have hB := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • B)).mapL
    (ContinuousLinearMap.apply ℂ W (j v))
  refine hA.unique ?_
  refine hB.congr_fun fun n => ?_
  simp only [ContinuousLinearMap.apply_apply, map_smul, hpow]
  rw [← Complex.coe_smul]
  simp

/-- Let `V` be a finite-dimensional real normed space, `W` a finite-dimensional complex normed
space, `A` and `B` continuous linear operators on `V` and `W`, and `j : V → W` an injective
continuous real-linear map with `j (A v) = B (j v)` for all `v`. For a vector `v` of `V`, the orbit
`exp (t • A) v` tends to `0` as `t → ∞` if and only if `j v` lies in the stable subspace of `B`, if
and only if `‖exp (t • A) v‖ ≤ C * exp (-(c * t))` for all `t ≥ 0`, for some `C ≥ 0` and
`c > 0`. -/
private lemma tfae_of_injective [FiniteDimensional ℝ V] [FiniteDimensional ℂ W] {A : V →L[ℝ] V}
    {B : W →L[ℂ] W} (j : V →L[ℝ] W) (hj : ∀ v, j (A v) = B (j v)) (hinj : Function.Injective j)
    (v : V) :
    List.TFAE [
      Tendsto (fun t : ℝ => NormedSpace.exp (t • A) v) atTop (𝓝 0),
      j v ∈ stableSubspace (B : End ℂ W),
      ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t))] := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  tfae_have 1 → 2 := by
    intro h
    refine ((tfae_mem_stableSubspace B (j v)).out 1 2).1 ?_
    have h' := (j.continuous.tendsto 0).comp h
    rw [map_zero] at h'
    exact h'.congr fun t => map_exp_smul_apply j hj t v
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨C, c, hC, hc, hb⟩ := ((tfae_mem_stableSubspace B (j v)).out 2 3).1 h
    obtain ⟨K, -, hK⟩ := (j : V →ₗ[ℝ] W).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
    refine ⟨K * C, c, by positivity, hc, fun t ht => ?_⟩
    calc ‖NormedSpace.exp (t • A) v‖ ≤ K * ‖j (NormedSpace.exp (t • A) v)‖ := by
          simpa using hK.le_mul_dist (NormedSpace.exp (t • A) v) 0
      _ ≤ K * (C * Real.exp (-(c * t))) := by
          rw [map_exp_smul_apply j hj]
          exact mul_le_mul_of_nonneg_left (hb t ht) K.2
      _ = _ := by ring
  tfae_have 3 → 1 := fun ⟨C, c, _, hc, h⟩ => tendsto_of_bound hc h
  tfae_finish

/-- **Characterization of the decaying orbits over the reals.** Let `A` be a continuous linear
operator on a finite-dimensional real normed space `V` and `v` a vector. The following are
equivalent:

1. `exp (t • A) v` tends to `0` as `t` tends to `+∞`;
2. `1 ⊗ v` lies in the stable subspace of the complexification of `A`, acting on `ℂ ⊗[ℝ] V`;
3. there are `C ≥ 0` and `c > 0` such that `‖exp (t • A) v‖ ≤ C * exp (-(c * t))` for all
  `t ≥ 0`. -/
theorem tfae_tmul_mem_stableSubspace [FiniteDimensional ℝ V] (A : V →L[ℝ] V) (v : V) :
    List.TFAE [
      Tendsto (fun t : ℝ => NormedSpace.exp (t • A) v) atTop (𝓝 0),
      (1 : ℂ) ⊗ₜ[ℝ] v ∈ stableSubspace ((A : V →ₗ[ℝ] V).baseChange ℂ),
      ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
        ‖NormedSpace.exp (t • A) v‖ ≤ C * Real.exp (-(c * t))] := by
  let e := (Module.finBasis ℂ (ℂ ⊗[ℝ] V)).equivFun
  let : NormedAddCommGroup (ℂ ⊗[ℝ] V) :=
    NormedAddCommGroup.induced (ℂ ⊗[ℝ] V) (Fin (finrank ℂ (ℂ ⊗[ℝ] V)) → ℂ) e e.injective
  let : NormedSpace ℂ (ℂ ⊗[ℝ] V) := NormedSpace.induced ℂ (ℂ ⊗[ℝ] V) _ e
  let j : V →ₗ[ℝ] ℂ ⊗[ℝ] V :=
    { toFun := fun v => (1 : ℂ) ⊗ₜ[ℝ] v
      map_add' := TensorProduct.tmul_add _
      map_smul' := fun r v => by
        change (1 : ℂ) ⊗ₜ[ℝ] (r • v) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] v)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Complex.real_smul, smul_eq_mul] }
  have hj : Function.Injective j := fun v w h => by
    let b := Module.finBasis ℝ V
    refine b.ext_elem fun i => Complex.ofReal_injective ?_
    simpa [j, Module.Basis.baseChange_repr_tmul] using
      congrArg (fun z => (b.baseChange ℂ).repr z i) h
  exact tfae_of_injective (B := LinearMap.toContinuousLinearMap ((A : V →ₗ[ℝ] V).baseChange ℂ))
    (LinearMap.toContinuousLinearMap j) (fun v => (LinearMap.baseChange_tmul _ _ _).symm) hj v

/-- Let `A` be a continuous linear operator on a finite-dimensional real normed space and `x` a
solution of `x' = A x` on `[0, ∞)`, with a right derivative at `0`. Then `x t` tends to `0` as
`t → ∞` if and only if `1 ⊗ x 0` lies in the stable subspace of the complexification of `A`. -/
theorem tendsto_zero_iff_tmul_mem_stableSubspace [FiniteDimensional ℝ V] (A : V →L[ℝ] V)
    {x : ℝ → V} (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) ↔
      (1 : ℂ) ⊗ₜ[ℝ] x 0 ∈ stableSubspace ((A : V →ₗ[ℝ] V).baseChange ℂ) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  refine Iff.trans ?_ ((tfae_tmul_mem_stableSubspace A (x 0)).out 1 2)
  exact tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht => eq_exp_smul_apply A hx ht)

/-- Let `M` be a real square matrix and `x` a solution of `x' = M x` on `[0, ∞)`, with a right
derivative at `0`. Then `x t` tends to `0` as `t → ∞` if and only if `x 0`, seen as a complex
vector, lies in the stable subspace of `M`, seen as a complex matrix. -/
theorem tendsto_zero_iff_ofReal_mem_stableSubspace {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {x : ℝ → n → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (M.mulVec (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) ↔
      (fun i => (x 0 i : ℂ)) ∈ stableSubspace (M.map ((↑) : ℝ → ℂ)).toLin' := by
  let A : (n → ℝ) →L[ℝ] (n → ℝ) := LinearMap.toContinuousLinearMap M.toLin'
  let B : (n → ℂ) →L[ℂ] (n → ℂ) :=
    LinearMap.toContinuousLinearMap (M.map ((↑) : ℝ → ℂ)).toLin'
  let j : (n → ℝ) →L[ℝ] (n → ℂ) :=
    ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hj : ∀ v, j (A v) = B (j v) := by
    intro v
    ext i
    simp [j, A, B, Matrix.mulVec, dotProduct]
  have hinj : Function.Injective j := fun v w h => by
    ext i
    exact Complex.ofReal_injective (congrFun h i)
  refine Iff.trans ?_ ((tfae_of_injective j hj hinj (x 0)).out 1 2)
  exact tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht => eq_exp_smul_apply A hx ht)

variable [FiniteDimensional ℂ W]

/-- For a continuous linear operator `B` on a finite-dimensional complex normed space and a real
number `t`, the exponentials of `t • B` as a complex-linear and as a real-linear operator take the
same values. -/
private lemma exp_smul_restrictScalars_apply (B : W →L[ℂ] W) (t : ℝ) (w : W) :
    NormedSpace.exp (t • B.restrictScalars ℝ) w = NormedSpace.exp (t • B) w := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  exact map_exp_smul_apply (ContinuousLinearMap.id ℝ W) (fun _ => rfl) t w

/-- Let `A` be a continuous linear operator on a finite-dimensional complex normed space. A
solution of `x' = A x` on `[0, ∞)`, with a right derivative at `0`, is given by
`x t = exp (t • A) (x 0)` for `t ≥ 0`. -/
lemma eq_exp_smul_apply_of_hasDerivWithinAt (A : W →L[ℂ] W) {x : ℝ → W}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A (x t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • A) (x 0) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  rw [← exp_smul_restrictScalars_apply]
  exact eq_exp_smul_apply (A.restrictScalars ℝ) hx ht

/-- For a continuous linear operator `A` on a finite-dimensional complex normed space, the orbit of
`v` under `exp (t • A)` has the derivative `A (exp (t • A) v)` at every real `t`. -/
private lemma hasDerivAt_exp_smul_apply_complex (A : W →L[ℂ] W) (v : W) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) v) (A (NormedSpace.exp (t • A) v)) t := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have h := hasDerivAt_exp_smul_apply (A.restrictScalars ℝ) v t
  simp only [exp_smul_restrictScalars_apply] at h
  exact h

/-- Let `A` be a continuous linear operator on a finite-dimensional complex normed space and `x` a
solution of `x' = A x` on `[0, ∞)`, with a right derivative at `0`. Then `x t` tends to `0` as
`t → ∞` if and only if `x 0` lies in the stable subspace of `A`. -/
theorem tendsto_zero_iff_mem_stableSubspace (A : W →L[ℂ] W) {x : ℝ → W}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (A (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 0) ↔ x 0 ∈ stableSubspace (A : End ℂ W) := by
  refine Iff.trans ?_ ((tfae_mem_stableSubspace A (x 0)).out 1 2)
  exact tendsto_congr' ((eventually_ge_atTop 0).mono fun t ht =>
    eq_exp_smul_apply_of_hasDerivWithinAt A hx ht)

/-- For a continuous linear operator `A` on a finite-dimensional complex normed space, a vector
lies in the stable subspace of `A` if and only if it is the initial value of some solution of
`x' = A x` on `[0, ∞)`, with a right derivative at `0`, that tends to `0` as `t → ∞`. -/
theorem mem_stableSubspace_iff_exists_solution (A : W →L[ℂ] W) (v : W) :
    v ∈ stableSubspace (A : End ℂ W) ↔
      ∃ x : ℝ → W, x 0 = v ∧ (∀ t, 0 ≤ t → HasDerivWithinAt x (A (x t)) (Ici 0) t) ∧
        Tendsto x atTop (𝓝 0) := by
  constructor
  · intro hv
    exact ⟨fun t => NormedSpace.exp (t • A) v, by simp,
      fun t _ => (hasDerivAt_exp_smul_apply_complex A v t).hasDerivWithinAt,
      ((tfae_mem_stableSubspace A v).out 1 2).2 hv⟩
  · rintro ⟨x, rfl, hx, h⟩
    exact (tendsto_zero_iff_mem_stableSubspace A hx).1 h

end Solution

end MetaMathlibExt
