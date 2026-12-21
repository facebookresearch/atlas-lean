/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Quantum adiabatic evolution and the instantaneous spectral gap

Let `E` be a finite-dimensional complex Hilbert space and `H : ℝ → (E →L[ℂ] E)` a path of
Hermitian operators, used on `s ∈ [0, 1]` (`IsHermitianC2Path`: Hermitian for every `s` and `C²`
on `[0, 1]`), for example the linear interpolation `H(s) = (1 - s) H₀ + s H₁`
(`linearInterpolation`). For each `s`:

* `groundEnergy (H s)` is the smallest eigenvalue `E₀(s)` of `H(s)`, `groundSpace (H s)` the
  ground-state eigenspace `ker(H(s) - E₀(s))`, and `groundProjection (H s)` the orthogonal
  projector `P₀(s)` onto it;
* `spectralGap (H s)` is the instantaneous spectral gap `Δ(s) = min(σ(H(s)) \ {E₀(s)}) - E₀(s)`,
  and `minSpectralGap H` is `Δ_min = min_{s ∈ [0, 1]} Δ(s)`.

For a run time `T > 0`, the rescaled Schrödinger adiabatic evolution `ψ_T` solves
`i ψ_T'(s) = T H(s) ψ_T(s)` on `[0, 1]` from a unit vector in the ground space of `H(0)`
(`IsAdiabaticEvolution`), and the adiabatic error is `‖(I - P₀(1)) ψ_T(1)‖`
(`adiabaticError`).

The results proved here check the definitions: `E₀` is an eigenvalue below every other one
(`hasEigenvalue_groundEnergy`, `groundEnergy_le`), the gap is positive when there is a second
eigenvalue (`spectralGap_pos`), the evolution keeps unit norm (`IsAdiabaticEvolution.norm_eq_one`)
and is determined by its initial vector (`IsAdiabaticEvolution.eqOn`), and the adiabatic error is
`√(1 - ‖P₀(1) ψ_T(1)‖²)` (`IsAdiabaticEvolution.adiabaticError_eq`). The existence of the evolution
is not proved here.

## References

* S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with
  applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II.
* E. Farhi, J. Goldstone, S. Gutmann and M. Sipser, *Quantum computation by adiabatic
  evolution*, MIT-CTP-2936 (2000); J. Roland and N. J. Cerf, *Quantum search by local adiabatic
  evolution*, Phys. Rev. A 65 (2002), 042308 (read in arXiv:quant-ph/0107015), section
  "Adiabatic theorem", equations (2), (3) and (11).
-/

namespace MetaMathlibExt.QuantumAdiabaticEvolution

open Module.End Set Filter Topology

@[expose] public noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Ground-state energy.** The smallest eigenvalue `E₀` of a Hermitian operator `A` on a
finite-dimensional complex Hilbert space: the infimum of the real eigenvalues of `A`. For a
Hermitian `A` on a nonzero space this is an eigenvalue, below every other one
(`hasEigenvalue_groundEnergy`, `groundEnergy_le`).

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and
(3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen,
M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum
computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`. -/
public def groundEnergy (A : E →L[ℂ] E) : ℝ :=
  sInf {μ : ℝ | HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)}

/-- **Ground space.** The ground-state eigenspace `ker(A - E₀ I)` of an operator `A`, with `E₀`
its ground-state energy (`groundEnergy`).

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and
(3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen,
M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum
computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`. -/
public def groundSpace (A : E →L[ℂ] E) : Submodule ℂ E :=
  eigenspace (A : E →ₗ[ℂ] E) (groundEnergy A : ℂ)

/-- **Ground-state projector.** The orthogonal projector `P₀` onto the ground space
`ker(A - E₀ I)` of an operator `A` (`groundSpace`).

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and
(3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen,
M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum
computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`. -/
public def groundProjection (A : E →L[ℂ] E) : E →L[ℂ] E :=
  (groundSpace A).starProjection

/-- **Instantaneous spectral gap.** For a Hermitian operator `A` with ground-state energy `E₀`
(`groundEnergy`), the gap `Δ = min(σ(A) \ {E₀}) - E₀` between `E₀` and the next eigenvalue. In
finite dimension `E₀` is isolated in the spectrum as soon as `A` has another eigenvalue, and
then `Δ > 0` (`spectralGap_pos`); without a second eigenvalue the infimum of the empty set is `0`
and the value carries no meaning.

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and
(3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen,
M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum
computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`. -/
public def spectralGap (A : E →L[ℂ] E) : ℝ :=
  sInf ({μ : ℝ | HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)} \ {groundEnergy A}) - groundEnergy A

/-- **Minimum spectral gap.** For a path `H` of operators, `Δ_min = min_{s ∈ [0, 1]} Δ(s)`, the
infimum over `s ∈ [0, 1]` of the instantaneous spectral gaps `Δ(s)` of `H(s)` (`spectralGap`).
It is a minimum when `s ↦ Δ(s)` is continuous on `[0, 1]`.

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equations (2) and
(3), for the instantaneous eigenvalues `E₀ ≤ E₁ ≤ ⋯` and the minimum gap `min (E₁ - E₀)`; S. Jansen,
M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with applications to quantum
computation*, J. Math. Phys. 48 (2007), 102111, Section I, for the ground state of `H(s)`. -/
public def minSpectralGap (H : ℝ → E →L[ℂ] E) : ℝ :=
  ⨅ s : Icc (0 : ℝ) 1, spectralGap (H s)

/-- **`C²` paths of Hermitian operators.** A path `H : ℝ → (E →L[ℂ] E)` of operators on a
finite-dimensional complex Hilbert space is a `C²` Hermitian path on `[0, 1]` when every `H(s)`
is Hermitian and `s ↦ H(s)` is twice continuously differentiable on `[0, 1]`.

Source: S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with
applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II. -/
public structure IsHermitianC2Path (H : ℝ → E →L[ℂ] E) : Prop where
  /-- Every `H(s)` is Hermitian. -/
  isSymmetric : ∀ s, (H s : E →ₗ[ℂ] E).IsSymmetric
  /-- The path is `C²` on `[0, 1]`. -/
  contDiffOn : ContDiffOn ℝ 2 H (Icc 0 1)

/-- **Linear interpolation of Hamiltonians.** The path `H(s) = (1 - s) H₀ + s H₁` from an initial
Hamiltonian `H₀` to a problem Hamiltonian `H₁`.

Source: J. Roland and N. J. Cerf, *Quantum search by local adiabatic evolution*, Phys. Rev. A 65
(2002), 042308 (read in arXiv:quant-ph/0107015), section "Adiabatic theorem", equation (11),
restating E. Farhi, J. Goldstone, S. Gutmann and M. Sipser, *Quantum computation by adiabatic
evolution*, MIT-CTP-2936 (2000). -/
public def linearInterpolation (H₀ H₁ : E →L[ℂ] E) (s : ℝ) : E →L[ℂ] E :=
  ((1 - s : ℝ) : ℂ) • H₀ + ((s : ℝ) : ℂ) • H₁

/-- **Rescaled Schrödinger adiabatic evolution.** For a path `H` of operators and a run time
`T > 0`, the function `ψ : ℝ → E` is the rescaled Schrödinger adiabatic evolution `ψ_T` when on
`[0, 1]` it solves `i ψ'(s) = T H(s) ψ(s)`, that is `ψ'(s) = -i T H(s) ψ(s)` (derivatives within
`[0, 1]`), and its initial vector `ψ(0)` is a unit vector in the ground space of `H(0)`, the range
of the ground-state projector `P₀(0)`. When `H` is continuous on `[0, 1]`, the solution with a given
initial vector is unique on `[0, 1]` (`IsAdiabaticEvolution.eqOn`).

Source: S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with
applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II. -/
public structure IsAdiabaticEvolution (H : ℝ → E →L[ℂ] E) (T : ℝ) (ψ : ℝ → E) : Prop where
  /-- The run time is positive. -/
  T_pos : 0 < T
  /-- The rescaled Schrödinger equation on `[0, 1]`. -/
  hasDerivWithinAt : ∀ s ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt ψ (-(Complex.I * (T : ℂ)) • H s (ψ s)) (Icc 0 1) s
  /-- The initial vector lies in the ground space of `H(0)`. -/
  mem_groundSpace : ψ 0 ∈ groundSpace (H 0)
  /-- The initial vector is a unit vector. -/
  norm_zero_eq_one : ‖ψ 0‖ = 1

/-- **Adiabatic error.** For a path `H` of operators and a state path `ψ`, the adiabatic error
`‖(I - P₀(1)) ψ(1)‖` at the endpoint `s = 1`, with `P₀(1)` the ground-state projector of `H(1)`.
When every `H(s)` is Hermitian and `ψ` is the adiabatic evolution, it equals
`√(1 - ‖P₀(1) ψ(1)‖²)` (`IsAdiabaticEvolution.adiabaticError_eq`).

Source: S. Jansen, M.-B. Ruskai and R. Seiler, *Bounds for the adiabatic approximation with
applications to quantum computation*, J. Math. Phys. 48 (2007), 102111, Sections I and II. -/
public def adiabaticError (H : ℝ → E →L[ℂ] E) (ψ : ℝ → E) : ℝ :=
  ‖ψ 1 - groundProjection (H 1) (ψ 1)‖

/-! ### The ground-state energy and the gap -/

private theorem finite_realEigenvalues (A : E →L[ℂ] E) :
    {μ : ℝ | HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)}.Finite :=
  (finite_hasEigenvalue (A : E →ₗ[ℂ] E)).preimage Complex.ofReal_injective.injOn

private theorem nonempty_realEigenvalues [Nontrivial E] {A : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) :
    {μ : ℝ | HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)}.Nonempty := by
  obtain ⟨μ, hμ⟩ := exists_eigenvalue (A : E →ₗ[ℂ] E)
  refine ⟨μ.re, ?_⟩
  have hconj := hA.conj_eigenvalue_eq_self hμ
  have hre : ((μ.re : ℝ) : ℂ) = μ := Complex.conj_eq_iff_re.mp hconj
  simpa only [Set.mem_ofPred_eq, hre] using hμ

/-- **The ground-state energy is an eigenvalue.** A Hermitian operator on a nonzero
finite-dimensional complex Hilbert space has its ground-state energy as an eigenvalue. -/
public theorem hasEigenvalue_groundEnergy [Nontrivial E] {A : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric) :
    HasEigenvalue (A : E →ₗ[ℂ] E) (groundEnergy A : ℂ) :=
  (nonempty_realEigenvalues hA).csInf_mem (finite_realEigenvalues A)

/-- **The ground-state energy is the smallest eigenvalue.** Every real eigenvalue of an operator
`A` is at least its ground-state energy. -/
public theorem groundEnergy_le {A : E →L[ℂ] E} {μ : ℝ}
    (hμ : HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)) : groundEnergy A ≤ μ :=
  csInf_le (finite_realEigenvalues A).bddBelow hμ

/-- **The gap is positive.** If an operator `A` has a real eigenvalue other than its ground-state
energy `E₀`, its spectral gap `Δ` is positive and `E₀ + Δ` is the smallest real eigenvalue of `A`
other than `E₀`. -/
public theorem spectralGap_pos {A : E →L[ℂ] E} {μ : ℝ}
    (hμ : HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)) (hne : μ ≠ groundEnergy A) :
    0 < spectralGap A ∧
      HasEigenvalue (A : E →ₗ[ℂ] E) ((groundEnergy A + spectralGap A : ℝ) : ℂ) ∧
      ∀ ν : ℝ, HasEigenvalue (A : E →ₗ[ℂ] E) (ν : ℂ) → ν ≠ groundEnergy A →
        groundEnergy A + spectralGap A ≤ ν := by
  have hfin := (finite_realEigenvalues A).subset
    (sdiff_subset (t := ({groundEnergy A} : Set ℝ)))
  have hmem := (show ({μ : ℝ | HasEigenvalue (A : E →ₗ[ℂ] E) (μ : ℂ)} \ {groundEnergy A}).Nonempty
    from ⟨μ, hμ, hne⟩).csInf_mem hfin
  obtain ⟨hev, hneq⟩ := hmem
  have hle := groundEnergy_le hev
  refine ⟨?_, ?_, ?_⟩
  · rw [spectralGap, sub_pos]
    exact lt_of_le_of_ne hle (Ne.symm hneq)
  · rw [spectralGap, add_sub_cancel]
    exact hev
  · intro ν hν hνne
    rw [spectralGap, add_sub_cancel]
    exact csInf_le hfin.bddBelow ⟨hν, hνne⟩

/-! ### The adiabatic evolution -/

omit [FiniteDimensional ℂ E] in
/-- **The evolution keeps unit norm.** For a path of Hermitian operators, the rescaled
Schrödinger adiabatic evolution has norm `1` on `[0, 1]`. -/
public theorem IsAdiabaticEvolution.norm_eq_one {H : ℝ → E →L[ℂ] E}
    (hH : ∀ s, (H s : E →ₗ[ℂ] E).IsSymmetric) {T : ℝ} {ψ : ℝ → E}
    (hψ : IsAdiabaticEvolution H T ψ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ‖ψ s‖ = 1 := by
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t => (inner ℂ (ψ t) (ψ t) : ℂ)) 0 (Icc 0 1) x := by
    intro x hx
    have h := (hψ.hasDerivWithinAt x hx).inner ℂ (hψ.hasDerivWithinAt x hx)
    convert h using 1
    have hsym : inner ℂ ((H x) (ψ x)) (ψ x) = inner ℂ (ψ x) ((H x) (ψ x)) := hH x (ψ x) (ψ x)
    rw [inner_smul_right, inner_smul_left, hsym]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hcont : ContinuousOn (fun t => (inner ℂ (ψ t) (ψ t) : ℂ)) (Icc 0 1) :=
    fun x hx => (hderiv x hx).continuousWithinAt
  have hconst := constant_of_has_deriv_right_zero hcont (fun x hx =>
    (hderiv x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc_left hx.1))) s hs
  have h0 := hψ.norm_zero_eq_one
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h0] at hconst
  have hsq : ‖ψ s‖ ^ 2 = 1 := by
    have h := hconst
    norm_cast at h
    simpa using h
  have hnn := norm_nonneg (ψ s)
  nlinarith [sq_nonneg (‖ψ s‖ - 1), sq_nonneg (‖ψ s‖ + 1)]

omit [FiniteDimensional ℂ E] in
/-- **Uniqueness of the evolution.** For a path of operators continuous on `[0, 1]`, two
solutions of the rescaled Schrödinger equation on `[0, 1]` with the same initial vector agree on
`[0, 1]`. -/
public theorem IsAdiabaticEvolution.eqOn {H : ℝ → E →L[ℂ] E} (hH : ContinuousOn H (Icc 0 1))
    {T : ℝ} {ψ φ : ℝ → E} (hψ : IsAdiabaticEvolution H T ψ) (hφ : IsAdiabaticEvolution H T φ)
    (h0 : ψ 0 = φ 0) : EqOn ψ φ (Icc 0 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  set K : NNReal := Real.toNNReal (|T| * max C 0) with hK
  have hlip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K
      (fun x : E => (-(Complex.I * (T : ℂ))) • H t x) univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub, norm_smul]
    have hnorm : ‖-(Complex.I * (T : ℂ))‖ = |T| := by simp
    rw [hnorm]
    have hop : ‖H t (x - y)‖ ≤ max C 0 * ‖x - y‖ :=
      ((H t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hC t (Ico_subset_Icc_self ht)).trans (le_max_left _ _))
          (norm_nonneg _))
    rw [hK, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (le_max_right _ _)), mul_assoc]
    exact mul_le_mul_of_nonneg_left hop (abs_nonneg _)
  have hcontOf : ∀ {χ : ℝ → E}, IsAdiabaticEvolution H T χ → ContinuousOn χ (Icc 0 1) :=
    fun hχ x hx => (hχ.hasDerivWithinAt x hx).continuousWithinAt
  have hderivOf : ∀ {χ : ℝ → E}, IsAdiabaticEvolution H T χ → ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt χ ((fun x : E => (-(Complex.I * (T : ℂ))) • H t x) (χ t)) (Ici t) t :=
    fun hχ t ht => (hχ.hasDerivWithinAt t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))
  exact ODE_solution_unique_of_mem_Icc_right hlip (hcontOf hψ) (hderivOf hψ)
    (fun _ _ => mem_univ _) (hcontOf hφ) (hderivOf hφ) (fun _ _ => mem_univ _) h0

/-- **The adiabatic error.** For a path of Hermitian operators, the adiabatic error of the
rescaled Schrödinger adiabatic evolution is `√(1 - ‖P₀(1) ψ(1)‖²)`. -/
public theorem IsAdiabaticEvolution.adiabaticError_eq {H : ℝ → E →L[ℂ] E}
    (hH : ∀ s, (H s : E →ₗ[ℂ] E).IsSymmetric) {T : ℝ} {ψ : ℝ → E}
    (hψ : IsAdiabaticEvolution H T ψ) :
    adiabaticError H ψ = Real.sqrt (1 - ‖groundProjection (H 1) (ψ 1)‖ ^ 2) := by
  have hnorm := hψ.norm_eq_one hH (right_mem_Icc.mpr zero_le_one)
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (ψ 1) (groundSpace (H 1))
  have horth : (groundSpace (H 1))ᗮ.starProjection (ψ 1) =
      ψ 1 - groundProjection (H 1) (ψ 1) := by
    rw [groundProjection, Submodule.starProjection_orthogonal_val]
  rw [horth, hnorm, one_pow] at hpyth
  rw [adiabaticError, ← Real.sqrt_sq (norm_nonneg _)]
  congr 1
  rw [groundProjection] at *
  linarith

omit [FiniteDimensional ℂ E] in
/-- **Linear interpolation is a `C²` Hermitian path.** If `H₀` and `H₁` are Hermitian, the
linear interpolation `H(s) = (1 - s) H₀ + s H₁` is a `C²` Hermitian path on `[0, 1]`. -/
public theorem isHermitianC2Path_linearInterpolation {H₀ H₁ : E →L[ℂ] E}
    (h₀ : (H₀ : E →ₗ[ℂ] E).IsSymmetric) (h₁ : (H₁ : E →ₗ[ℂ] E).IsSymmetric) :
    IsHermitianC2Path (linearInterpolation H₀ H₁) where
  isSymmetric s := by
    have h0 := h₀.smul (c := ((1 - s : ℝ) : ℂ)) (Complex.conj_ofReal _)
    have h1 := h₁.smul (c := ((s : ℝ) : ℂ)) (Complex.conj_ofReal _)
    simpa [linearInterpolation] using h0.add h1
  contDiffOn := by
    apply ContDiff.contDiffOn
    have hc : ContDiff ℝ 2 (fun s : ℝ => ((s : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff
    have hc' : ContDiff ℝ 2 (fun s : ℝ => ((1 - s : ℝ) : ℂ)) :=
      hc.comp (contDiff_const.sub contDiff_id)
    exact (hc'.smul contDiff_const).add (hc.smul contDiff_const)

end

end MetaMathlibExt.QuantumAdiabaticEvolution
