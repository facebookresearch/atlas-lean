/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import MathlibExt.Analysis.Distribution.CoulombIntegrability
import MathlibExt.Analysis.Distribution.GaussianSchwartz
import PhyslibExt.Chemistry.FiniteEnsembles

/-!
# Contracted Cartesian Gaussian basis functions

One centre and one Cartesian monomial are shared by every term of a contraction.
The shell degree labels that monomial, not an angular-momentum eigenstate. The physical
parameters are a nonempty family of primitives with positive exponents and real coefficients.
The Cartesian shell count `(L + 1) * (L + 2) / 2` agrees with the spherical count `2 * L + 1`
at degrees zero and one, but gives six rather than five at degree two.
The definitions also allow empty sums, repeated exponents, and arbitrary real parameters.
Neither normalization of the contraction nor linear independence is automatic.

For positive exponents the contraction is Schwartz and belongs to `H¹`. A Gaussian envelope
controls its tails. The nuclear-attraction and electron-repulsion integrals converge absolutely
for contractions at arbitrary centres.
For spherical orbitals the angular factor may be the restriction of any real or complex
homogeneous polynomial of degree `ℓ`, not only a solid harmonic. If `n - 1 = ℓ + 2*q` for some
`q : ℕ` and `ζ > 0`, the orbital extends to a Schwartz function. In contrast, the `2s` factor
`c * ρ * exp (-ζ*ρ²)` with `c ≠ 0` is not differentiable at zero.

Sources: S. F. Boys, *Electronic wave functions. I. A general method of calculation for the
stationary states of any molecular system*, [Proc. R. Soc. Lond. A **200** (1950),
542–554](https://doi.org/10.1098/rspa.1950.0036);
Y. Cao et al., *Quantum Chemistry in the Age of Quantum Computing*,
[Appendix A, Eqs. (88)–(90)](https://arxiv.org/abs/1812.09976v2);
T. Tamayo-Mendoza et al., *Automatic Differentiation in Quantum Chemistry with Applications
to Fully Variational Hartree–Fock*,
[section “Fully Variational Hartree–Fock”](https://doi.org/10.1021/acscentsci.7b00586).
-/

@[expose] public section

noncomputable section

namespace Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

open MeasureTheory
open scoped ContDiff SchwartzMap

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The unnormalized Cartesian primitive at `r` is
`(r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n * Real.exp (-α * ‖r - A‖ ^ 2)`,
where `‖·‖` is the Euclidean norm. The formula is defined for every real `α`. -/
def primitiveCartesianGaussian (l m n : ℕ) (α : ℝ) (A r : ℝ³) : ℝ :=
  (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n * Real.exp (-α * ‖r - A‖ ^ 2)

/-- A contraction sums primitives with a common centre and angular part, weighted by `c k`.
For tabulated coefficients `d k` multiplying normalized primitives with normalization factors
`N k`, pass `c k = d k * N k`. The sum also allows `K = 0` and arbitrary real exponents. -/
def contractedCartesianGaussian {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (A r : ℝ³) : ℝ :=
  ∑ k, c k * primitiveCartesianGaussian l m n (α k) A r

/-- Simultaneous translation preserves a primitive for every real exponent. -/
theorem primitive_translate (l m n : ℕ) (α : ℝ) (A r v : ℝ³) :
    primitiveCartesianGaussian l m n α (A + v) (r + v) =
      primitiveCartesianGaussian l m n α A r := by
  simp [primitiveCartesianGaussian]

/-- Simultaneous translation preserves any finite contraction, without sign assumptions. -/
theorem contracted_translate {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (A r v : ℝ³) :
    contractedCartesianGaussian l m n α c (A + v) (r + v) =
      contractedCartesianGaussian l m n α c A r := by
  simp [contractedCartesianGaussian, primitive_translate]

/-- Inversion about the centre acts on a primitive by the parity of its total Cartesian
degree, for every real exponent. -/
theorem primitive_inversion (l m n : ℕ) (α : ℝ) (A r : ℝ³) :
    primitiveCartesianGaussian l m n α A (2 • A - r) =
      (-1) ^ (l + m + n) * primitiveCartesianGaussian l m n α A r := by
  rw [primitiveCartesianGaussian, show (2 : ℕ) • A - r - A = -(r - A) by abel, norm_neg,
    primitiveCartesianGaussian]
  have h (x : ℝ) (k : ℕ) : (-x) ^ k = (-1) ^ k * x ^ k := by rw [← mul_pow, neg_one_mul]
  simp only [PiLp.neg_apply, pow_add]
  rw [h _ l, h _ m, h _ n]
  ring

/-- Inversion gives the same shell parity for any real contraction coefficients and exponents. -/
theorem contracted_inversion {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α c A (2 • A - r) =
      (-1) ^ (l + m + n) * contractedCartesianGaussian l m n α c A r := by
  simp only [contractedCartesianGaussian, primitive_inversion, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If at least one angular exponent is positive, the primitive vanishes at its centre,
regardless of the real orbital exponent. -/
theorem primitive_at_center {l m n : ℕ} (h : 0 < l + m + n) (α : ℝ) (A : ℝ³) :
    primitiveCartesianGaussian l m n α A A = 0 := by
  simp [primitiveCartesianGaussian]
  omega

/-- An unnormalized `s` primitive is strictly positive at every point for any real exponent. -/
theorem primitive_s_pos (α : ℝ) (A r : ℝ³) : 0 < primitiveCartesianGaussian 0 0 0 α A r := by
  simp [primitiveCartesianGaussian, Real.exp_pos]

/-- The number of Cartesian angular triples with sum `L` is `(L + 1) * (L + 2) / 2`. -/
theorem cartesianShell_card (L : ℕ) :
    (Finset.Nat.antidiagonalTuple 3 L).card = (L + 1) * (L + 2) / 2 := by
  rw [Chemistry.FiniteEnsembles.card_antidiagonalTuple 3 L, show 3 + L - 1 = L + 2 by omega,
    Nat.choose_symm_add, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Every contraction of positive degree vanishes at its centre, for any real parameters. -/
theorem contracted_at_center {K l m n : ℕ} (h : 0 < l + m + n) (α c : Fin K → ℝ) (A : ℝ³) :
    contractedCartesianGaussian l m n α c A A = 0 := by
  simp [contractedCartesianGaussian, primitive_at_center h]

/-- For a single primitive the contraction is the weighted primitive, for all real data. -/
theorem contracted_single (l m n : ℕ) (α c : Fin 1 → ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α c A r =
      c 0 * primitiveCartesianGaussian l m n (α 0) A r := by
  simp [contractedCartesianGaussian]

/-- With fixed exponents, contraction preserves linear combinations
of real coefficient vectors pointwise, including for the empty contraction. -/
theorem contracted_linear {K : ℕ} (l m n : ℕ) (α c e : Fin K → ℝ) (a b : ℝ) (A r : ℝ³) :
    contractedCartesianGaussian l m n α (fun k ↦ a * c k + b * e k) A r =
      a * contractedCartesianGaussian l m n α c A r +
        b * contractedCartesianGaussian l m n α e A r := by
  simp only [contractedCartesianGaussian, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private theorem angular_temperate (l m n : ℕ) (A : ℝ³) :
    (fun r : ℝ³ ↦ (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n).HasTemperateGrowth := by
  have hc (i : Fin 3) : (fun r : ℝ³ ↦ (r - A) i).HasTemperateGrowth :=
    ((EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasTemperateGrowth).comp
      (show (fun r : ℝ³ ↦ r - A).HasTemperateGrowth by fun_prop)
  exact (((hc 0).pow l).mul ((hc 1).pow m)).mul ((hc 2).pow n)

private theorem gaussian_schwartz {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ f : 𝓢(ℝ³, ℝ), ∀ r, f r = Real.exp (-α * ‖r - A‖ ^ 2) := by
  obtain ⟨g, hg⟩ := MathlibExt.Analysis.Distribution.GaussianSchwartzWanted.gaussian_mem_schwartz
    (E := ℝ³)
  let e := (LinearEquiv.smulOfUnit (M := ℝ³) (Units.mk0 (Real.sqrt α)
    (Real.sqrt_pos.2 hα).ne')).toContinuousLinearEquiv
  refine ⟨(SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g).compSubConstCLM ℝ A, fun r ↦ ?_⟩
  change g (Real.sqrt α • (r - A)) = _
  rw [hg, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hα.le]
  ring_nf

/-- Positive orbital exponent makes each unnormalized Cartesian primitive a Schwartz function:
all its derivatives decay faster than every inverse power. No normalization is needed. -/
theorem primitive_schwartz (l m n : ℕ) {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ f : 𝓢(ℝ³, ℝ), ⇑f = primitiveCartesianGaussian l m n α A := by
  obtain ⟨g, hg⟩ := gaussian_schwartz hα A
  refine ⟨SchwartzMap.smulLeftCLM ℝ
    (fun r : ℝ³ ↦ (r - A) 0 ^ l * (r - A) 1 ^ m * (r - A) 2 ^ n) g, funext fun r ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply (angular_temperate l m n A), hg]
  rfl

/-- When `α > 0`, there exists a positive constant `N > 0` such that
`∫ r, (N * primitiveCartesianGaussian l m n α A r) ^ 2 = 1`. -/
theorem primitive_normalization (l m n : ℕ) {α : ℝ} (hα : 0 < α) (A : ℝ³) :
    ∃ N > 0, ∫ r, (N * primitiveCartesianGaussian l m n α A r) ^ 2 = 1 := by
  obtain ⟨g, hg⟩ := primitive_schwartz l m n hα A
  rw [← hg]
  let I := ∫ r, g r ^ 2
  have hI : 0 < I := by
    apply integral_pos_of_integrable_nonneg_ne_zero (μ := volume) (f := fun r ↦ g r ^ 2)
      (g.continuous.pow 2)
      ((g.memLp 2 (by norm_num)).integrable_sq) (fun _ ↦ sq_nonneg _) (x := A + WithLp.toLp 2 (fun _ ↦ 1))
    rw [congrFun hg, primitiveCartesianGaussian, add_sub_cancel_left]
    simp [Real.exp_ne_zero]
  refine ⟨(Real.sqrt I)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hI), ?_⟩
  simp_rw [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hI.le]
  exact inv_mul_cancel₀ hI.ne'

/-- For positive exponents, any finite real contraction is Schwartz on three-dimensional
space. Neither nonzero coefficients nor distinct exponents are required. -/
theorem contracted_schwartz {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (A : ℝ³) : ∃ f : 𝓢(ℝ³, ℝ), ⇑f = contractedCartesianGaussian l m n α c A := by
  choose g hg using fun k ↦ primitive_schwartz l m n (hα k) A
  refine ⟨∑ k, c k • g k, funext fun r ↦ ?_⟩
  simp only [sum_apply, smul_apply, smul_eq_mul, contractedCartesianGaussian]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hg k]

private theorem schwartz_h1 (f : 𝓢(ℝ³, ℝ)) :
    MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On Set.univ f := by
  simp only [MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On, Measure.restrict_univ]
  refine ⟨f.memLp 2 (by norm_num), fun i ↦ ?_⟩
  let v := EuclideanSpace.single i (1 : ℝ)
  let g := LineDeriv.lineDerivOp v f
  refine ⟨g, g.memLp 2 (by norm_num), fun φ hφ ↦ ?_⟩
  simp only [Measure.restrict_univ]
  exact f.integral_mul_lineDerivOp_right_eq_neg_left (hφ.2.1.toSchwartzMap hφ.1) v

/-- On all of three-dimensional space a finite contraction with positive exponents belongs
to `H¹`: the function and its weak first partial derivatives are square integrable. -/
theorem contracted_memH1 {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (hα : ∀ k, 0 < α k)
    (A : ℝ³) : MathlibExt.Analysis.PDE.EllipticRegularityWanted.MemH1On Set.univ
      (contractedCartesianGaussian l m n α c A) := by
  obtain ⟨f, hf⟩ := contracted_schwartz l m n α c hα A
  rw [← hf]
  exact schwartz_h1 f

/-- A Cartesian primitive is smooth in position for every real exponent. -/
theorem primitive_contDiff (l m n : ℕ) (α : ℝ) (A : ℝ³) :
    ContDiff ℝ ∞ (primitiveCartesianGaussian l m n α A) := by
  have hs : ContDiff ℝ ∞ (fun r : ℝ³ ↦ ‖r - A‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq ℝ³).1.comp (contDiff_id.sub contDiff_const)
  exact (angular_temperate l m n A).1.mul ((contDiff_const.mul hs).exp)

/-- An `s`-type Cartesian primitive has zero first derivative at its centre for every real
exponent. -/
theorem primitive_s_fderiv_center (α : ℝ) (A : ℝ³) :
    fderiv ℝ (primitiveCartesianGaussian 0 0 0 α A) A = 0 := by
  have h : HasFDerivAt (fun r : ℝ³ ↦ ‖r - A‖ ^ 2) (0 : ℝ³ →L[ℝ] ℝ) A := by
    simpa using ((hasFDerivAt_id A).sub_const A).norm_sq
  have he := ((h.const_mul (-α)).exp).fderiv
  rw [show primitiveCartesianGaussian 0 0 0 α A = (fun r ↦ Real.exp (-α * ‖r - A‖ ^ 2)) from
    funext fun r ↦ by simp [primitiveCartesianGaussian]]
  simpa using he

/-- A contraction with arbitrary real parameters is smooth, hence continuous in position. -/
theorem contracted_contDiff {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ) (A : ℝ³) :
    ContDiff ℝ ∞ (contractedCartesianGaussian l m n α c A) := by
  exact ContDiff.sum fun k _ ↦ contDiff_const.mul (primitive_contDiff l m n (α k) A)

/-- With positive primitive exponents, the absolute value of a contraction is bounded
by `C * exp (-b * ‖r - A‖²)` for positive `b, C`. For the empty sum both may be one. -/
theorem contracted_gaussian_bound {K : ℕ} (l m n : ℕ) (α c : Fin K → ℝ)
    (hα : ∀ k, 0 < α k) (A : ℝ³) : ∃ b > 0, ∃ C > 0, ∀ r,
      |contractedCartesianGaussian l m n α c A r| ≤ C * Real.exp (-b * ‖r - A‖ ^ 2) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun r ↦ by
      simpa [contractedCartesianGaussian] using (Real.exp_pos (-‖r - A‖ ^ 2)).le⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ α ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let b := α i / 2
  have hb : 0 < b := half_pos (hα i)
  have hβ (k : Fin K) : 0 < α k - b := by
    have := hi k (Finset.mem_univ _)
    dsimp [b]
    linarith [hα i]
  obtain ⟨f, hf⟩ := contracted_schwartz l m n (fun k ↦ α k - b) c hβ A
  refine ⟨b, hb, _, add_pos_of_nonneg_of_pos (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) f)
    zero_lt_one, fun r ↦ ?_⟩
  have heq : contractedCartesianGaussian l m n α c A r = f r * Real.exp (-b * ‖r - A‖ ^ 2) := by
    rw [congrFun hf r, contractedCartesianGaussian, contractedCartesianGaussian, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [primitiveCartesianGaussian, mul_assoc, ← Real.exp_add]
    ring_nf
  rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact (f.norm_le_seminorm ℝ r).trans (by linarith)

/-- The nuclear-attraction integrand of two Cartesian contractions with positive exponents
is integrable for every nuclear position `R`, including an orbital centre. -/
theorem nuclearAttraction_integrable {K₁ K₂ : ℕ} (l₁ m₁ n₁ l₂ m₂ n₂ : ℕ)
    (α₁ c₁ : Fin K₁ → ℝ) (α₂ c₂ : Fin K₂ → ℝ) (h₁ : ∀ k, 0 < α₁ k) (h₂ : ∀ k, 0 < α₂ k)
    (A B R : ℝ³) : Integrable (fun r ↦ contractedCartesianGaussian l₁ m₁ n₁ α₁ c₁ A r *
      contractedCartesianGaussian l₂ m₂ n₂ α₂ c₂ B r * ‖r - R‖⁻¹) := by
  obtain ⟨f, hf⟩ := contracted_schwartz l₁ m₁ n₁ α₁ c₁ h₁ A
  obtain ⟨g, hg⟩ := contracted_schwartz l₂ m₂ n₂ α₂ c₂ h₂ B
  rw [← hf, ← hg]
  exact MathlibExt.Analysis.Distribution.schwartz_invNorm_integrable f g R

/-- The electron-repulsion integrand of four Cartesian contractions with positive exponents
is integrable, without any separation condition on their centres. On the null diagonal
`{r₁ = r₂}`, the total inverse gives `‖r₁ - r₂‖⁻¹ = 0`. -/
theorem electronRepulsion_integrable {K₁ K₂ K₃ K₄ : ℕ} (l₁ m₁ n₁ l₂ m₂ n₂ l₃ m₃ n₃ l₄ m₄ n₄ : ℕ)
    (α₁ c₁ : Fin K₁ → ℝ) (α₂ c₂ : Fin K₂ → ℝ) (α₃ c₃ : Fin K₃ → ℝ) (α₄ c₄ : Fin K₄ → ℝ)
    (h₁ : ∀ k, 0 < α₁ k) (h₂ : ∀ k, 0 < α₂ k) (h₃ : ∀ k, 0 < α₃ k) (h₄ : ∀ k, 0 < α₄ k)
    (A B C D : ℝ³) : Integrable (fun p : ℝ³ × ℝ³ ↦
      (contractedCartesianGaussian l₁ m₁ n₁ α₁ c₁ A p.1 *
        contractedCartesianGaussian l₂ m₂ n₂ α₂ c₂ B p.1) *
      (contractedCartesianGaussian l₃ m₃ n₃ α₃ c₃ C p.2 *
        contractedCartesianGaussian l₄ m₄ n₄ α₄ c₄ D p.2 * ‖p.1 - p.2‖⁻¹)) := by
  obtain ⟨f, hf⟩ := contracted_schwartz l₁ m₁ n₁ α₁ c₁ h₁ A
  obtain ⟨g, hg⟩ := contracted_schwartz l₂ m₂ n₂ α₂ c₂ h₂ B
  obtain ⟨h, hh⟩ := contracted_schwartz l₃ m₃ n₃ α₃ c₃ h₃ C
  obtain ⟨j, hj⟩ := contracted_schwartz l₄ m₄ n₄ α₄ c₄ h₄ D
  rw [← hf, ← hg, ← hh, ← hj]
  exact MathlibExt.Analysis.Distribution.schwartz_coulombKernel_integrable f g h j

private theorem polynomial_temperate {𝕜 : Type*} [RCLike 𝕜] (P : MvPolynomial (Fin 3) 𝕜) :
    (fun r : ℝ³ ↦ MvPolynomial.eval (fun i ↦ (r i : 𝕜)) P).HasTemperateGrowth := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using
      (show (fun _ : ℝ³ ↦ c).HasTemperateGrowth by fun_prop)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((RCLike.ofRealCLM (K := 𝕜)).hasTemperateGrowth.comp
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasTemperateGrowth)

/-- Let the angular factor be the restriction to the unit sphere of a real or complex homogeneous
polynomial `P` of degree `ℓ`. For each `q : ℕ` and `ζ > 0`, multiplying this factor by
`N * ρ^(ℓ + 2*q) * exp (-ζ*ρ²)` gives a Schwartz extension across zero. Harmonicity of `P`
is not required. -/
theorem spherical_schwartz_of_isHomogeneous {𝕜 : Type*} [RCLike 𝕜] (P : MvPolynomial (Fin 3) 𝕜)
    {ℓ : ℕ} (hP : P.IsHomogeneous ℓ) (q : ℕ) (N : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ f : 𝓢(ℝ³, 𝕜), ∀ r ≠ 0, f r = (N * ‖r‖ ^ (ℓ + 2 * q) * Real.exp (-ζ * ‖r‖ ^ 2)) •
      MvPolynomial.eval (fun i ↦ ((‖r‖⁻¹ * r i : ℝ) : 𝕜)) P := by
  obtain ⟨g, hg⟩ := gaussian_schwartz hζ 0
  let p (r : ℝ³) := ((N * (‖r‖ ^ 2) ^ q : ℝ) : 𝕜) * MvPolynomial.eval (fun i ↦ (r i : 𝕜)) P
  have hp₀ : (fun r : ℝ³ ↦ N * (‖r‖ ^ 2) ^ q).HasTemperateGrowth :=
    (show (fun _ : ℝ³ ↦ N).HasTemperateGrowth by fun_prop).mul
      ((Function.hasTemperateGrowth_norm_sq ℝ³).pow q)
  have hp : p.HasTemperateGrowth :=
    ((RCLike.ofRealCLM (K := 𝕜)).hasTemperateGrowth.comp hp₀).mul (polynomial_temperate P)
  refine ⟨SchwartzMap.smulLeftCLM 𝕜 p (g.postcompCLM RCLike.ofRealCLM), fun r hr ↦ ?_⟩
  rw [SchwartzMap.smulLeftCLM_apply_apply hp, SchwartzMap.postcompCLM_apply,
    RCLike.ofRealCLM_apply, hg, sub_zero, RCLike.real_smul_eq_coe_mul]
  have he := hP.eval_smul ((‖r‖⁻¹ : ℝ) : 𝕜) (fun i ↦ (r i : 𝕜))
  simp only [Pi.smul_def, smul_eq_mul, RCLike.ofReal_inv] at he
  simp only [RCLike.ofReal_mul, he, smul_eq_mul, p, pow_add, pow_mul, RCLike.ofReal_pow,
    RCLike.ofReal_inv, inv_pow]
  field_simp [RCLike.ofReal_eq_zero.not.mpr (norm_ne_zero_iff.mpr hr)]

/-- The `n = 2, ℓ = 0` spherical radial factor times any nonzero constant angular value
is not differentiable at the origin, for every real exponent (including positive ones). -/
theorem spherical_two_s_not_differentiable (ζ : ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ DifferentiableAt ℝ (fun r : ℝ³ ↦ ‖r‖ * (c * Real.exp (-ζ * ‖r‖ ^ 2))) 0 := by
  intro h
  let w (r : ℝ³) := c * Real.exp (-ζ * ‖r‖ ^ 2)
  have hw : DifferentiableAt ℝ w 0 := by
    have hs : DifferentiableAt ℝ (fun r : ℝ³ ↦ ‖r‖ ^ 2) 0 :=
      (Function.hasTemperateGrowth_norm_sq ℝ³).1.differentiable (by simp) 0
    dsimp [w]
    fun_prop
  have hw₀ (r : ℝ³) : w r ≠ 0 := mul_ne_zero hc (Real.exp_ne_zero _)
  have hd := h.fun_mul (hw.fun_inv (hw₀ 0))
  apply not_differentiableAt_norm_zero ℝ³
  convert hd using 1
  funext r
  exact (mul_inv_cancel_right₀ (hw₀ r) ‖r‖).symm

/-- Shell degree is not an angular-momentum eigenvalue assertion: `x²` is not an eigenvector
of the squared orbital angular momentum on Cartesian polynomials (in units `ℏ = 1`).
Here `J i j = xᵢ ∂ⱼ - xⱼ ∂ᵢ`; the angular operator is the negative sum of their squares. -/
theorem cartesian_x_sq_not_angular_eigenvector :
    let J (i j : Fin 3) (p : MvPolynomial (Fin 3) ℝ) :=
      MvPolynomial.X i * MvPolynomial.pderiv j p - MvPolynomial.X j * MvPolynomial.pderiv i p
    let p : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0 ^ 2
    ¬ ∃ c : ℝ, -(J 0 1 (J 0 1 p) + J 0 2 (J 0 2 p) + J 1 2 (J 1 2 p)) =
      MvPolynomial.C c * p := by
  dsimp only
  rintro ⟨c, hc⟩
  have hv := congrArg (MvPolynomial.eval ![(0 : ℝ), 1, 0]) hc
  norm_num [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_mul,
    Pi.single_apply] at hv

end Domains.Chemistry.QuantumChemistry.ContractedGaussianBasis

end
