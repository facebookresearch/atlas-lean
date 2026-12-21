/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.AdjoinRoot

/-! # Symmetric factors of a square matrix over a field

On each cyclic polynomial module, the top coefficient of the reduced representative gives a
nondegenerate symmetric product pairing. Their orthogonal sum makes the given endomorphism
self-adjoint without assuming its characteristic polynomial splits or dividing by two.
-/

public section

open Polynomial Module Finset

namespace Matrix
namespace SymmetricFactors

variable {K : Type*} [Field K]

-- The highest possible coefficient sees every nonzero cyclic vector: multiply its
-- reduced representative by a power of X just short of the modulus degree.
private lemma monic_functional {f : K[X]} (hf : f.Monic) :
    ∃ L : AdjoinRoot f →ₗ[K] K, ∀ z ≠ 0, ∃ y, L (z * y) ≠ 0 := by
  let red := AdjoinRoot.modByMonicHom hf
  refine ⟨(lcoeff K (f.natDegree - 1)).comp red, ?_⟩
  intro z hz
  let p := red z
  have mkp : AdjoinRoot.mk f p = z := AdjoinRoot.mk_leftInverse hf z
  have np : p ≠ 0 := by intro eq; apply hz; rw [← mkp, eq, map_zero]
  have lt : p.degree < f.degree := by
    obtain ⟨u, hu⟩ := AdjoinRoot.mk_surjective z
    change (red z).degree < _; rw [← hu]; exact degree_modByMonic_lt u hf
  have hn : p.natDegree < f.natDegree := natDegree_lt_natDegree np lt
  let k := f.natDegree - 1 - p.natDegree
  have top : p.natDegree + k = f.natDegree - 1 := by dsimp [k]; omega
  have e : (p * X ^ k).degree < f.degree := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree np, degree_eq_natDegree hf.ne_zero,
      ← Nat.cast_add]
    exact_mod_cast (show p.natDegree + k < f.natDegree by omega)
  refine ⟨AdjoinRoot.mk f (X ^ k), ?_⟩
  change (red (z * AdjoinRoot.mk f (X ^ k))).coeff (f.natDegree - 1) ≠ 0
  rw [← mkp, ← map_mul, show red (AdjoinRoot.mk f (p * X ^ k)) = _ from
    AdjoinRoot.modByMonicHom_mk hf _, (modByMonic_eq_self_iff hf).mpr e, ← top, coeff_mul_X_pow,
    coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr np

private lemma cyclic_functional {f : K[X]} (hf : f ≠ 0) :
    ∃ L : (K[X] ⧸ Ideal.span {f}) →ₗ[K] K, ∀ z ≠ 0, ∃ y, L (z * y) ≠ 0 := by
  classical
  rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_normalize f)]
  exact monic_functional (monic_normalize hf)

private lemma balanced_form {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →ₗ[K] V) : ∃ B : LinearMap.BilinForm K V, B.IsSymm ∧ B.Nondegenerate ∧
      ∀ v w, B (F v) w = B v (F w) := by
  classical
  obtain ⟨I, hI, p, hp, e, ⟨D⟩⟩ := Module.equiv_directSum_of_isTorsion
    (Module.AEval.isTorsion_of_finiteDimensional K V F)
  let Q (i : I) := K[X] ⧸ Ideal.span ({p i ^ e i} : Set K[X])
  let W := (i : I) → Q i
  let G : Module.AEval' F ≃ₗ[K[X]] W := D.trans (DirectSum.linearEquivFunOnFintype K[X] I Q)
  let U : V ≃ₗ[K] W := (Module.AEval'.of F).trans (G.restrictScalars K)
  have shift (v : V) : U (F v) = (X : K[X]) • U v := by
    change G (Module.AEval'.of F (F v)) = (X : K[X]) • G (Module.AEval'.of F v)
    rw [← Module.AEval'.X_smul_of, map_smul]
  choose L hL using fun i ↦ cyclic_functional (pow_ne_zero (e i) (hp i).ne_zero)
  let φ : W →ₗ[K] K := ∑ i, (L i).comp (LinearMap.proj i)
  let B := ((LinearMap.mul K W).compr₂ φ).compl₁₂ U.toLinearMap U.toLinearMap
  have formula (v w : V) : B v w = ∑ i, L i (U v i * U w i) := by
    change φ (U v * U w) = _; simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply]; rfl
  have sym : LinearMap.BilinForm.IsSymm B := ⟨fun v w ↦ by rw [formula, formula]; simp [mul_comm]⟩
  have sep : B.SeparatingLeft := by
    intro v hv; by_contra hn
    have hne : U v ≠ 0 := fun h ↦ hn (U.map_eq_zero_iff.mp h)
    obtain ⟨i, hi⟩ : ∃ i, U v i ≠ 0 := by
      by_contra! hall; exact hne (funext hall)
    obtain ⟨y, hy⟩ := hL i _ hi
    have eq := hv (U.symm (Pi.single i y))
    rw [formula, U.apply_symm_apply] at eq
    apply hy; convert eq using 1; symm
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  refine ⟨B, sym, LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft sep, ?_⟩
  intro v w; rw [formula, formula, shift, shift]; apply sum_congr rfl; intro i _
  congr 1; change ((X : K[X]) • U v i) * U w i = U v i * ((X : K[X]) • U w i)
  rw [smul_mul_assoc, mul_smul_comm]

end SymmetricFactors

/-- **A symmetric invertible intertwiner between a matrix and its transpose.**
For every square matrix $A$ over a field, there is an invertible symmetric matrix $G$
with $GA=A^{\mathsf T}G$. No splitting or characteristic restriction is required.

Source: O. Taussky and H. Zassenhaus, *On the similarity transformation between a matrix and
its transpose*, Pacific Journal of Mathematics 9 (1959), 893–896, Theorem 1, p. 893,
doi:10.2140/pjm.1959.9.893 (https://msp.org/pjm/1959/9-3/pjm-v9-n3-p25-s.pdf). -/
theorem exists_isSymm_isUnit_intertwiner_transpose {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι K) :
    ∃ G : Matrix ι ι K, G.IsSymm ∧ IsUnit G ∧ G * A = Aᵀ * G := by
  obtain ⟨B, hs, hn, hF⟩ := SymmetricFactors.balanced_form A.toLin'
  refine ⟨B.toMatrix', LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr hs, ?_, ?_⟩
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr; apply isUnit_iff_ne_zero.mpr
    apply LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mp
    simpa only [Matrix.toBilin'_toMatrix'] using hn
  · have eq : B.compRight A.toLin' = B.compLeft A.toLin' := by
      apply LinearMap.ext; intro v; apply LinearMap.ext; intro w; exact (hF v w).symm
    simpa only [LinearMap.BilinForm.toMatrix'_compRight, LinearMap.BilinForm.toMatrix'_compLeft,
      LinearMap.toMatrix'_toLin'] using congrArg LinearMap.BilinForm.toMatrix' eq

/-- **Factorization into two symmetric matrices with invertible first factor.**
Every square matrix over a field is $ST$ with $S$ symmetric and invertible and $T$ symmetric.
The input matrix can be singular, and the field may have characteristic two.

Source: derived from O. Taussky and H. Zassenhaus, *On the similarity transformation between a
matrix and its transpose*, Pacific Journal of Mathematics 9 (1959), 893–896, Theorem 1 and
(1)–(4), p. 893, doi:10.2140/pjm.1959.9.893
(https://msp.org/pjm/1959/9-3/pjm-v9-n3-p25-s.pdf), by taking $S=G^{-1}$ and $T=GA$. -/
theorem exists_mul_isSymm_isUnit_left {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι K) : ∃ S T : Matrix ι ι K, S.IsSymm ∧ IsUnit S ∧ T.IsSymm ∧ A = S * T := by
  obtain ⟨G, hs, hu, eq⟩ := exists_isSymm_isUnit_intertwiner_transpose A
  refine ⟨G⁻¹, G * A, ?_, isUnit_nonsing_inv_iff.mpr hu, ?_, ?_⟩
  · rw [IsSymm, transpose_nonsing_inv, hs.eq]
  · rw [IsSymm, transpose_mul, hs.eq, ← eq]
  · rw [← Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det G).mp hu),
      Matrix.one_mul]

end Matrix
