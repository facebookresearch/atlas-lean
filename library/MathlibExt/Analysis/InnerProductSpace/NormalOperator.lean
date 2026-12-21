/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Normal operators on finite-dimensional inner product spaces

A linear operator `T` on a finite-dimensional inner product space over `ℝ` or `ℂ` is normal when
it commutes with its adjoint (`IsStarNormal T`, the star of a linear endomorphism being its
adjoint). This file proves the basic properties of normal operators from Section 7A of Axler's
*Linear Algebra Done Right* and the complex spectral theorem of Section 7B.

## Main results

* `LinearMap.IsStarNormal.range_eq_range_adjoint`: a normal operator and its adjoint have the
  same range.
* `LinearMap.IsStarNormal.isCompl_ker_range`: the kernel and the range of a normal operator are
  complementary subspaces.
* `LinearMap.IsStarNormal.apply_eq_smul_iff_adjoint_apply_eq_smul`: a normal operator and its
  adjoint have the same eigenvectors, with conjugate eigenvalues.
* `LinearMap.IsStarNormal.inner_eq_zero_of_hasEigenvector`: eigenvectors of a normal operator for
  distinct eigenvalues are orthogonal.
* `LinearMap.isStarNormal_tfae_complex`: the complex spectral theorem. An operator on a complex
  finite-dimensional inner product space is normal if and only if it has a diagonal matrix with
  respect to some orthonormal basis, if and only if the space has an orthonormal basis of
  eigenvectors of the operator.

## References

* Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, results 7.21, 7.22
  and 7.31.
-/

@[expose] public section

open Module Module.End
open scoped ComplexConjugate InnerProductSpace

namespace LinearMap

section RCLike

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- For a normal operator `T`, `T v` and `T⋆ v` have the same inner square. -/
private theorem IsStarNormal.inner_self_apply_eq {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) (v : E) :
    ⟪T v, T v⟫_𝕜 = ⟪adjoint T v, adjoint T v⟫_𝕜 := by
  have h : adjoint T (T v) = T (adjoint T v) := by
    have := congr($(hT.star_comm_self) v)
    simpa [star_eq_adjoint, mul_apply_eq_comp] using this
  rw [← adjoint_inner_left T v (T v), h, ← adjoint_inner_right]

/-- A normal operator and its adjoint have the same kernel. -/
private theorem IsStarNormal.apply_eq_zero_iff {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) (v : E) :
    T v = 0 ↔ adjoint T v = 0 := by
  rw [← inner_self_eq_zero (𝕜 := 𝕜), IsStarNormal.inner_self_apply_eq hT, inner_self_eq_zero]

private theorem IsStarNormal.ker_adjoint_eq_ker {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) :
    (adjoint T).ker = T.ker :=
  Submodule.ext fun v => (IsStarNormal.apply_eq_zero_iff hT v).symm

/-- A normal operator minus a scalar multiple of the identity is normal. -/
private theorem IsStarNormal.sub_smul_one {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) (c : 𝕜) :
    IsStarNormal (T - c • (1 : E →ₗ[𝕜] E)) := by
  refine ⟨?_⟩
  rw [star_sub, star_smul, star_one]
  have h1 : ∀ (a : 𝕜) (S : E →ₗ[𝕜] E), Commute (a • (1 : E →ₗ[𝕜] E)) S :=
    fun a S => (Commute.one_left S).smul_left a
  exact ((hT.star_comm_self).sub_right (h1 c _).symm).sub_left
    ((h1 _ _).sub_right (h1 _ _))

/-- **The range of a normal operator equals the range of its adjoint.** Let $V$ be a
finite-dimensional inner product space over $\mathbb{R}$ or $\mathbb{C}$ and let $T$ be a normal
operator on $V$, that is, $T T^* = T^* T$, where $T^*$ is the adjoint of $T$. Then
$\operatorname{range} T = \operatorname{range} T^*$.

Source: Axler, *Linear Algebra Done Right*, 4th ed., 7.21(b), p. 237,
for nonzero $V$; the case $V = \{0\}$ is derived here. -/
theorem IsStarNormal.range_eq_range_adjoint {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) :
    T.range = (adjoint T).range := by
  rw [← orthogonal_ker T, ← IsStarNormal.ker_adjoint_eq_ker hT, orthogonal_ker, adjoint_adjoint]

/-- **The kernel and range of a normal operator are complementary.** Let $V$ be a
finite-dimensional inner product space over $\mathbb{R}$ or $\mathbb{C}$ and let $T$ be a normal
operator on $V$, that is, $T T^* = T^* T$, where $T^*$ is the adjoint of $T$. Then $V$ is the
direct sum of the null space and the range of $T$: $V = \operatorname{null} T \oplus
\operatorname{range} T$, meaning that these two subspaces intersect only in $0$ and together
span $V$.

Source: Axler, *Linear Algebra Done Right*, 4th ed., 7.21(c), p. 237,
for nonzero $V$; the case $V = \{0\}$ is derived here. -/
theorem IsStarNormal.isCompl_ker_range {T : E →ₗ[𝕜] E} (hT : IsStarNormal T) :
    IsCompl T.ker T.range := by
  rw [IsStarNormal.range_eq_range_adjoint hT, ← orthogonal_ker]
  exact Submodule.isCompl_orthogonal _

/-- **A normal operator and its adjoint have the same eigenvectors.** Let $V$ be a
finite-dimensional inner product space over $\mathbb{F} = \mathbb{R}$ or $\mathbb{C}$ and let
$T$ be a normal operator on $V$, that is, $T T^* = T^* T$, where $T^*$ is the adjoint of $T$.
Then for every $v \in V$ and every $\lambda \in \mathbb{F}$, $T v = \lambda v$ if and only if
$T^* v = \bar{\lambda} v$.

Source: Axler, *Linear Algebra Done Right*, 4th ed., 7.21(e), p. 237,
for nonzero $V$; the case $V = \{0\}$ is derived here. -/
theorem IsStarNormal.apply_eq_smul_iff_adjoint_apply_eq_smul {T : E →ₗ[𝕜] E}
    (hT : IsStarNormal T) (v : E) (μ : 𝕜) :
    T v = μ • v ↔ adjoint T v = conj μ • v := by
  have h := IsStarNormal.apply_eq_zero_iff (IsStarNormal.sub_smul_one hT μ) v
  rw [← star_eq_adjoint, star_sub, star_smul, star_one, star_eq_adjoint] at h
  simpa [sub_eq_zero] using h

/-- Vectors in eigenspaces of a normal operator for distinct eigenvalues are orthogonal. -/
private theorem IsStarNormal.inner_eq_zero_of_mem_eigenspace {T : E →ₗ[𝕜] E}
    (hT : IsStarNormal T) {α β : 𝕜} (hαβ : α ≠ β) {u v : E} (hu : u ∈ eigenspace T α)
    (hv : v ∈ eigenspace T β) : ⟪u, v⟫_𝕜 = 0 := by
  rw [mem_eigenspace_iff] at hu hv
  have hv' := (IsStarNormal.apply_eq_smul_iff_adjoint_apply_eq_smul hT v β).mp hv
  have h := adjoint_inner_right T u v
  rw [hv', hu, inner_smul_right, inner_smul_left] at h
  have hne : conj β - conj α ≠ 0 :=
    sub_ne_zero.mpr fun h' => hαβ ((starRingEnd 𝕜).injective h').symm
  have : (conj β - conj α) * ⟪u, v⟫_𝕜 = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.mp this).resolve_left hne

/-- **Eigenvectors of a normal operator for distinct eigenvalues are orthogonal.** Let $V$ be a
finite-dimensional inner product space over $\mathbb{R}$ or $\mathbb{C}$ and let $T$ be a normal
operator on $V$, that is, $T T^* = T^* T$, where $T^*$ is the adjoint of $T$. If $u$ is an
eigenvector of $T$ for the eigenvalue $\alpha$ and $v$ is an eigenvector of $T$ for the
eigenvalue $\beta$, with $\alpha \ne \beta$, then $\langle u, v \rangle = 0$.

Source: Axler, *Linear Algebra Done Right*, 4th ed., 7.22, p. 238,
for nonzero $V$; the case $V = \{0\}$ is derived here. -/
theorem IsStarNormal.inner_eq_zero_of_hasEigenvector {T : E →ₗ[𝕜] E} (hT : IsStarNormal T)
    {α β : 𝕜} {u v : E} (hu : HasEigenvector T α u) (hv : HasEigenvector T β v) (hαβ : α ≠ β) :
    ⟪u, v⟫_𝕜 = 0 :=
  IsStarNormal.inner_eq_zero_of_mem_eigenspace hT hαβ hu.1 hv.1

/-- The eigenspaces of a normal operator form an orthogonal family. -/
private theorem IsStarNormal.orthogonalFamily_eigenspaces {T : E →ₗ[𝕜] E}
    (hT : IsStarNormal T) :
    OrthogonalFamily 𝕜 (fun μ => eigenspace T μ) fun μ => (eigenspace T μ).subtypeₗᵢ := by
  rintro μ ν hμν ⟨v, hv⟩ ⟨w, hw⟩
  exact IsStarNormal.inner_eq_zero_of_mem_eigenspace hT hμν hv hw

/-- A normal operator maps the orthogonal complement of each of its eigenspaces into itself. -/
private theorem IsStarNormal.invariant_orthogonalComplement_eigenspace {T : E →ₗ[𝕜] E}
    (hT : IsStarNormal T) (μ : 𝕜) (v : E) (hv : v ∈ (eigenspace T μ)ᗮ) :
    T v ∈ (eigenspace T μ)ᗮ := by
  intro w hw
  have hw' :=
    (IsStarNormal.apply_eq_smul_iff_adjoint_apply_eq_smul hT w μ).mp (mem_eigenspace_iff.mp hw)
  rw [← adjoint_inner_left, hw', inner_smul_left, hv w hw, mul_zero]

end RCLike

section Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The eigenspaces of a normal operator on a complex finite-dimensional inner product space
span the whole space. -/
private theorem IsStarNormal.orthogonalComplement_iSup_eigenspaces_eq_bot {T : E →ₗ[ℂ] E}
    (hT : IsStarNormal T) : (⨆ μ, eigenspace T μ)ᗮ = ⊥ := by
  have hK : ∀ v ∈ (⨆ μ, eigenspace T μ)ᗮ, T v ∈ (⨆ μ, eigenspace T μ)ᗮ := by
    intro v hv
    rw [← Submodule.iInf_orthogonal] at hv ⊢
    exact T.iInf_invariant (IsStarNormal.invariant_orthogonalComplement_eigenspace hT) v hv
  have hnone : ∀ μ, eigenspace (T.restrict hK) μ = ⊥ := fun μ =>
    eigenspace_restrict_eq_bot hK
      ((Submodule.isOrtho_orthogonal_right _).mono_left (le_iSup _ _)).disjoint
  by_contra hne
  have : Nontrivial (⨆ μ, eigenspace T μ)ᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨μ, hμ⟩ := exists_eigenvalue (T.restrict hK)
  exact hasEigenvalue_iff.mp hμ (hnone μ)

/-- **Complex spectral theorem.** Let $V$ be a finite-dimensional inner product space over
$\mathbb{C}$, of dimension $n$, and let $T$ be an operator on $V$, with adjoint $T^*$. The
following are equivalent:

1. $T$ is normal, that is, $T T^* = T^* T$;
2. $T$ has a diagonal matrix with respect to some orthonormal basis $e_1, \dots, e_n$ of $V$;
3. $V$ has an orthonormal basis $e_1, \dots, e_n$ consisting of eigenvectors of $T$.

Source: Axler, *Linear Algebra Done Right*, 4th ed., 7.31 (complex spectral theorem),
p. 246, for nonzero $V$; the case $V = \{0\}$ is derived here. -/
theorem isStarNormal_tfae_complex (T : E →ₗ[ℂ] E) :
    List.TFAE
      [IsStarNormal T,
        ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
          (toMatrix b.toBasis b.toBasis T).IsDiag,
        ∃ b : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E,
          ∀ i, ∃ μ : ℂ, HasEigenvector T μ (b i)] := by
  classical
  tfae_have 1 → 3 := by
    intro hT
    have hOF : OrthogonalFamily ℂ (fun μ : Eigenvalues T => eigenspace T μ)
        fun μ => (eigenspace T μ).subtypeₗᵢ :=
      (IsStarNormal.orthogonalFamily_eigenspaces hT).comp Subtype.coe_injective
    have hbot : (⨆ μ : Eigenvalues T, eigenspace T μ)ᗮ = ⊥ :=
      show (⨆ μ : { μ // eigenspace T μ ≠ ⊥ }, eigenspace T μ)ᗮ = ⊥ by
        rw [iSup_ne_bot_subtype, IsStarNormal.orthogonalComplement_iSup_eigenspaces_eq_bot hT]
    have hint : DirectSum.IsInternal fun μ : Eigenvalues T => eigenspace T μ :=
      hOF.isInternal_iff.mpr hbot
    exact ⟨hint.subordinateOrthonormalBasis rfl hOF, fun i =>
      ⟨_, hint.subordinateOrthonormalBasis_subordinate rfl i hOF,
        (hint.subordinateOrthonormalBasis rfl hOF).orthonormal.ne_zero i⟩⟩
  tfae_have 3 → 2 := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun i j hij => ?_⟩
    obtain ⟨μ, hμ⟩ := hb j
    simp [toMatrix_apply, mem_eigenspace_iff.mp hμ.1, hij]
  tfae_have 2 → 3 := by
    rintro ⟨b, hb⟩
    refine ⟨b, fun j => ⟨toMatrix b.toBasis b.toBasis T j j, ?_, b.orthonormal.ne_zero j⟩⟩
    rw [mem_eigenspace_iff]
    conv_lhs => rw [← b.toBasis.sum_repr (T (b j))]
    rw [Finset.sum_eq_single j]
    · simp [toMatrix_apply]
    · intro i _ hij
      have h : toMatrix b.toBasis b.toBasis T i j = 0 := hb hij
      rw [toMatrix_apply, OrthonormalBasis.coe_toBasis] at h
      rw [h, zero_smul]
    · simp
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩
    choose μ hμ using hb
    have hT : ∀ i, T (b i) = μ i • b i := fun i => mem_eigenspace_iff.mp (hμ i).1
    have hTa : ∀ i, adjoint T (b i) = conj (μ i) • b i := by
      intro i
      refine InnerProductSpace.ext_inner_left_basis b.toBasis fun j => ?_
      rw [OrthonormalBasis.coe_toBasis, adjoint_inner_right, hT, inner_smul_left,
        inner_smul_right, b.inner_eq_ite]
      split_ifs with h
      · subst h; rfl
      · simp
    refine ⟨b.toBasis.ext fun i => ?_⟩
    simp only [OrthonormalBasis.coe_toBasis, mul_apply_eq_comp, star_eq_adjoint, hT, hTa,
      map_smul, smul_smul, mul_comm]
  tfae_finish

end Complex

end LinearMap
