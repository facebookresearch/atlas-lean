/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.LinearAlgebra.Matrix.SpectralRadiusMulComm

/-!
# Basic reproduction number of generalized contact matrices

In an SEIR model on population groups, indexed by age alone or by age together with further
attributes such as socioeconomic status, with group sizes $N_a > 0$, transmissibility
$\Phi \ge 0$, rate of becoming infectious $\Psi \ne 0$ and recovery rate $\Gamma > 0$, the
next-generation matrix method gives $\mathcal R_0 = (\Phi / \Gamma) \rho(\tilde G)$, where
$\tilde G = R_G N_G^{-1}$ is the contact matrix weighted by the group sizes. Refine the groups by
one more attribute into subgroups of sizes $N_{i\alpha} > 0$ that add up to the group sizes. If
mixing across the added attribute is random, with subgroup contacts
$(R_G)_{i\alpha, j\beta} = R_{ij} N_{i\alpha} N_{j\beta} / (N_i N_j)$, the refinement leaves the
spectral radius, and so $\mathcal R_0$, unchanged.

## Main results

* `r0_seir_eq_div_mul_spectralRadius`: for positive group sizes, `Φ ≥ 0`, `Ψ ≠ 0` and `Γ > 0`, the
  basic reproduction number of the next-generation matrix method (`NextGenerationMatrix.R0`) for
  the new-infection and transition matrices of the SEIR model at the disease-free equilibrium is
  `Φ / Γ` times the spectral radius of `diagonal N * G * (diagonal N)⁻¹`, whose entries are
  `G a b * N a / N b`.
* `spectralRadius_eq_of_randomMixing`: for positive group and subgroup sizes, with the subgroup
  sizes adding up to the group sizes, random mixing across the added attribute gives the refined
  and the aggregated weighted contact matrices the same spectral radius.

The monotonicity of the spectral radius under a general refinement is stated in
`WantedExt.Biology.Epidemiology.GeneralizedContactMatricesWanted`.
-/

public section

open Matrix
open scoped Pointwise

namespace MathlibExt.Biology.Epidemiology.GeneralizedContactMatrices

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

-- Scaling a complex matrix scales its spectral radius by the norm of the scalar.
private theorem spectralRadius_smul {m : Type*} [Fintype m] (c : ℂ)
    (M : Matrix m m ℂ) : spectralRadius ℂ (c • M) = ‖c‖₊ * spectralRadius ℂ M := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [spectrum.spectralRadius_zero]
  have hspec : spectrum ℂ (c • M) = (Units.mk0 c hc) • spectrum ℂ M :=
    spectrum.unit_smul_eq_smul M (Units.mk0 c hc)
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec, ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun k hk => ?_) (iSup₂_le fun k hk => ?_)
  · rcases hk with ⟨k', hk', rfl⟩ | hk
    · refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M ∪ {0}) =>
        (‖c‖₊ : ENNReal) * ‖k‖₊) k' (Or.inl hk'))
      simp
    · rw [Set.mem_singleton_iff.mp hk]
      simp
  · rcases hk with hk | hk
    · refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ (Units.mk0 c hc) • spectrum ℂ M ∪ {0}) =>
        (‖k‖₊ : ENNReal)) (c * k) (Or.inl ⟨k, hk, rfl⟩))
      simp
    · rw [Set.mem_singleton_iff.mp hk]
      simp

-- The spectral radius of a matrix whose only nonzero rows are the first block.
private theorem spectralRadius_fromBlocks_zero {m p : Type*} [Fintype m] [Fintype p]
    (K : Matrix m m ℂ) (B : Matrix m p ℂ) :
    spectralRadius ℂ (fromBlocks K B (0 : Matrix p m ℂ) (0 : Matrix p p ℂ)) =
      spectralRadius ℂ K := by
  classical
  have hspec : spectrum ℂ (fromBlocks K B (0 : Matrix p m ℂ) (0 : Matrix p p ℂ)) ∪ {0} =
      spectrum ℂ K ∪ {0} := by
    ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_zero, Polynomial.IsRoot.def,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero]
    constructor
    · rintro (⟨h | h⟩ | h)
      · exact Or.inl h
      · exact Or.inr (pow_eq_zero_iff'.mp h).1
      · exact Or.inr h
    · rintro (h | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
  simp only [spectralRadius, quasispectrum_eq_spectrum_union_zero, hspec]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Basic reproduction number of a generalized contact matrix.** Consider an SEIR model on
population groups $a$ of a finite set, of sizes $N_a > 0$:

$$\dot S_a = -\Lambda_a S_a, \quad \dot E_a = \Lambda_a S_a - \Psi E_a, \quad
\dot I_a = \Psi E_a - \Gamma I_a, \quad \dot R_a = \Gamma I_a, \qquad
\Lambda_a = \Phi \sum_b G_{ab} \frac{I_b}{N_b},$$

where $G_{ab}$ is the mean number of contacts an individual of group $a$ has with group $b$ per
unit time, $\Phi$ the transmissibility, $\Psi$ the rate of becoming infectious and $\Gamma$ the
recovery rate. Write $N_G = \mathrm{diag}(N_a)$, $R_G = N_G G$ for the matrix of total contacts
between groups, which is symmetric when contacts are reciprocal (the identities below do not need
this), and $\tilde G = R_G N_G^{-1}$, so that $\tilde G_{ab} = G_{ab} N_a / N_b$. At the
disease-free equilibrium $S_a = N_a$, the infected compartments, the $E_a$ followed by the $I_a$,
have new-infection matrix $F$ and transition matrix $V$ given in blocks by

$$F = \begin{pmatrix} 0 & \Phi \tilde G \\ 0 & 0 \end{pmatrix}, \qquad
V = \begin{pmatrix} \Psi I & 0 \\ -\Psi I & \Gamma I \end{pmatrix}.$$

If $\Phi \ge 0$, $\Psi \ne 0$ and $\Gamma > 0$, the basic reproduction number of the
next-generation matrix method, the spectral radius $\rho(F V^{-1})$, is

$$\mathcal R_0 = \frac{\Phi}{\Gamma} \rho(\tilde G).$$

Groups may be indexed by age alone, with the age-only contact matrix $C$ in place of $G$, which
gives $\mathcal R_0 = (\Phi / \Gamma) \rho(\tilde C)$ with $\tilde C = R N^{-1}$, or by age
together with further attributes such as socioeconomic status, with the generalized contact
matrix flattened to a square matrix over all the groups.

Source: Derived here from the repository page [Basic reproduction number of generalized contact
matrices](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/age-structured-transmission-and-contact-matrices/basic-reproduction-number-of-generalized-contact-matrices.md),
which credits [A. Manna, L. Dall'Amico, M. Tizzoni, M. Karsai and N. Perra, *Generalized contact
matrices allow integrating socioeconomic variables into epidemic models* (Results (Generalized
contact matrices, Epidemic model Eq. (1), Spectral properties of generalized contact matrices
and the basic reproductive number, Theorem 1 and the random-mixing
corollary))][manna2024generalized] (not read; unverified). -/
theorem r0_seir_eq_div_mul_spectralRadius (G : Matrix ι ι ℝ) {N : ι → ℝ} (hN : ∀ a, 0 < N a)
    {Φ Ψ Γ : ℝ} (hΦ : 0 ≤ Φ) (hΨ : Ψ ≠ 0) (hΓ : 0 < Γ) :
    (∀ a b, (diagonal N * G * (diagonal N)⁻¹) a b = G a b * N a / N b) ∧
      R0 (fromBlocks 0 (Φ • (diagonal N * G * (diagonal N)⁻¹)) 0 0)
          (fromBlocks (Ψ • 1) 0 (-(Ψ • 1)) (Γ • 1)) =
        Φ / Γ *
          (spectralRadius ℂ ((diagonal N * G * (diagonal N)⁻¹).map (algebraMap ℝ ℂ))).toReal := by
  have hNinv : (diagonal N)⁻¹ = diagonal fun b => (N b)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    have h : (fun b => (N b)⁻¹ * N b) = fun _ => (1 : ℝ) :=
      funext fun b => inv_mul_cancel₀ (hN b).ne'
    rw [diagonal_mul_diagonal, h, diagonal_one]
  set Gt := diagonal N * G * (diagonal N)⁻¹ with hGt
  refine ⟨fun a b => ?_, ?_⟩
  · rw [hGt, hNinv, mul_diagonal, diagonal_mul, div_eq_mul_inv]
    ring
  have hVinv : (fromBlocks (Ψ • (1 : Matrix ι ι ℝ)) 0 (-(Ψ • (1 : Matrix ι ι ℝ)))
      (Γ • (1 : Matrix ι ι ℝ)))⁻¹ =
      fromBlocks (Ψ⁻¹ • (1 : Matrix ι ι ℝ)) 0 (Γ⁻¹ • (1 : Matrix ι ι ℝ))
        (Γ⁻¹ • (1 : Matrix ι ι ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    simp [fromBlocks_multiply, smul_smul, hΨ, hΓ.ne']
  have hK : fromBlocks (0 : Matrix ι ι ℝ) (Φ • Gt) (0 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ) *
      fromBlocks (Ψ⁻¹ • (1 : Matrix ι ι ℝ)) 0 (Γ⁻¹ • (1 : Matrix ι ι ℝ))
        (Γ⁻¹ • (1 : Matrix ι ι ℝ)) =
      fromBlocks ((Φ / Γ) • Gt) ((Φ / Γ) • Gt) (0 : Matrix ι ι ℝ) (0 : Matrix ι ι ℝ) := by
    rw [fromBlocks_multiply]
    congr 1 <;> simp [smul_smul, div_eq_mul_inv, mul_comm]
  have hzero : (0 : Matrix ι ι ℝ).map (algebraMap ℝ ℂ) = 0 := Matrix.map_zero _ (map_zero _)
  rw [R0, hVinv, hK, fromBlocks_map, hzero, spectralRadius_fromBlocks_zero, Matrix.map_smul',
    spectralRadius_smul, ENNReal.toReal_mul]
  · congr 1
    rw [ENNReal.coe_toReal, coe_nnNorm, Complex.coe_algebraMap, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΦ hΓ.le)]
  · intro x y
    simp

/-- **Equality under random mixing across an added attribute.** Let age groups $i$ of a finite
set have sizes $N_i > 0$ and total contacts $R_{ij}$ between them, and refine each group $i$ by
one more attribute into subgroups $(i, \alpha)$, with $\alpha$ in a finite set, of sizes
$N_{i\alpha} > 0$ that add up to the group sizes: with $N = \mathrm{diag}(N_i)$ and
$N_G = \mathrm{diag}(N_{i\alpha})$, $\sum_{\alpha, \beta} (N_G)_{i\alpha, j\beta} = N_{ij}$.
Suppose that mixing across the added attribute is random, that is, the total contacts between
subgroups are proportional to the product of the subgroup sizes:
$(R_G)_{i\alpha, j\beta} = R_{ij} N_{i\alpha} N_{j\beta} / (N_i N_j)$. Then the weighted contact
matrices $\tilde G = R_G N_G^{-1}$ and $\tilde C = R N^{-1}$ have the same spectral radius,
$\rho(\tilde G) = \rho(\tilde C)$, so the refinement leaves
$\mathcal R_0 = (\Phi / \Gamma) \rho(\tilde G)$ unchanged. These subgroup contacts also satisfy
the refinement condition $\sum_{\alpha, \beta} (R_G)_{i\alpha, j\beta} = R_{ij}$. Neither
statement needs symmetry or nonnegativity of $R$.

Source: Derived here from the repository page [Basic reproduction number of generalized contact
matrices](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/sir-seir-and-sis-models/compartmental-models-and-reproduction-numbers/age-structured-transmission-and-contact-matrices/basic-reproduction-number-of-generalized-contact-matrices.md),
which credits [A. Manna, L. Dall'Amico, M. Tizzoni, M. Karsai and N. Perra, *Generalized contact
matrices allow integrating socioeconomic variables into epidemic models* (Results (Generalized
contact matrices, Epidemic model Eq. (1), Spectral properties of generalized contact matrices
and the basic reproductive number, Theorem 1 and the random-mixing
corollary))][manna2024generalized] (not read; unverified). -/
theorem spectralRadius_eq_of_randomMixing {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A]
    [DecidableEq A] (R : Matrix K K ℝ) (N : K → ℝ) (RG : Matrix (K × A) (K × A) ℝ)
    (NG : K × A → ℝ) (hN : ∀ i, 0 < N i) (hNG : ∀ p, 0 < NG p)
    (hsum : ∀ i j, ∑ α, ∑ β, diagonal NG (i, α) (j, β) = diagonal N i j)
    (hmix : ∀ i α j β, RG (i, α) (j, β) = R i j * NG (i, α) * NG (j, β) / (N i * N j)) :
    (∀ i j, ∑ α, ∑ β, RG (i, α) (j, β) = R i j) ∧
      spectralRadius ℂ ((RG * (diagonal NG)⁻¹).map (algebraMap ℝ ℂ)) =
        spectralRadius ℂ ((R * (diagonal N)⁻¹).map (algebraMap ℝ ℂ)) := by
  -- `R_G N_G⁻¹ = P (R N⁻¹) Q` with `Q P = 1`.
  set P : Matrix (K × A) K ℝ := Matrix.of fun p i => if p.1 = i then NG p / N i else 0 with hP
  set Q : Matrix K (K × A) ℝ := Matrix.of fun j p => if j = p.1 then 1 else 0 with hQ
  have hrow (i : K) : ∑ α, NG (i, α) = N i := by
    have h := hsum i i
    simp only [diagonal_apply, Prod.mk.injEq, true_and] at h
    simpa [Finset.sum_ite_eq] using h
  refine ⟨fun i j => ?_, ?_⟩
  · have h1 : ∑ α, ∑ β, RG (i, α) (j, β) =
        R i j / (N i * N j) * (∑ α, NG (i, α)) * (∑ β, NG (j, β)) := by
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hmix]
      ring
    rw [h1, hrow, hrow]
    field_simp [(hN i).ne', (hN j).ne']
  have hNinv : (diagonal N)⁻¹ = diagonal fun j => (N j)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    have h : (fun j => (N j)⁻¹ * N j) = fun _ => (1 : ℝ) :=
      funext fun j => inv_mul_cancel₀ (hN j).ne'
    rw [diagonal_mul_diagonal, h, diagonal_one]
  have hNGinv : (diagonal NG)⁻¹ = diagonal fun q => (NG q)⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_
    have h : (fun q => (NG q)⁻¹ * NG q) = fun _ => (1 : ℝ) :=
      funext fun q => inv_mul_cancel₀ (hNG q).ne'
    rw [diagonal_mul_diagonal, h, diagonal_one]
  have hCQ (i : K) (q : K × A) : (R * (diagonal N)⁻¹ * Q) i q = R i q.1 * (N q.1)⁻¹ := by
    rw [hNinv, Matrix.mul_apply, Finset.sum_eq_single q.1]
    · simp [hQ, mul_diagonal]
    · intro l _ hl
      simp [hQ, hl]
    · simp
  have hfac : RG * (diagonal NG)⁻¹ = P * (R * (diagonal N)⁻¹ * Q) := by
    ext ⟨i, α⟩ ⟨j, β⟩
    rw [hNGinv, mul_diagonal, hmix, Matrix.mul_apply, Finset.sum_eq_single i, hCQ]
    · simp only [hP, Matrix.of_apply, ite_true]
      have := hNG (j, β)
      have := hN i
      have := hN j
      field_simp
    · intro k _ hk
      simp [hP, Ne.symm hk]
    · simp
  have hQP : Q * P = 1 := by
    ext j i
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j]
    · by_cases h : j = i
      · subst h
        simp only [hQ, hP, Matrix.of_apply, Matrix.one_apply_eq, ite_true, one_mul]
        rw [← Finset.sum_div, hrow, div_self (hN j).ne']
      · simp [hQ, hP, h]
    · intro x _ hx
      exact Finset.sum_eq_zero fun β _ => by simp [hQ, Ne.symm hx]
    · simp
  set Ct := R * (diagonal N)⁻¹
  rw [hfac, Matrix.map_mul, Matrix.spectralRadius_mul_comm, ← Matrix.map_mul, Matrix.mul_assoc,
    hQP, Matrix.mul_one]

end MathlibExt.Biology.Epidemiology.GeneralizedContactMatrices
