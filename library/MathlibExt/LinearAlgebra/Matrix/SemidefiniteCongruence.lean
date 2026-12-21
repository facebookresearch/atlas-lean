/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Simultaneous diagonalization with a semidefinite form

On the kernel of a positive semidefinite form, restrict the second form. The obstruction to
simultaneous diagonalization is precisely a vector in the radical of that restriction which is
not in the radical of the second form on the whole space. For singular matrices this criterion
is stated in block coordinates by Jiang and Li; its coordinate-free form and the proof below are
derived here. The positive-definite congruence theorem is used only on a complement of the
kernel.

## Main results

* `Matrix.exists_congr_isDiag_iff_restricted_radical`: a kernel criterion allowing both matrices
  to be singular.
-/

public section

open Module LinearMap Submodule
open MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted

namespace Matrix

variable {V ι n : Type*} [AddCommGroup V] [Module ℝ V]

private theorem diag_iff_ortho [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (F : LinearMap.BilinForm ℝ V) : (F.toMatrix b).IsDiag ↔ F.IsOrthoᵢ b := by
  simp only [IsDiag, LinearMap.isOrthoᵢ_def, LinearMap.BilinForm.toMatrix_apply]
  exact ⟨fun h _ _ hij ↦ h hij, fun h i j hij ↦ h i j hij⟩

-- A change of basis by an invertible matrix realizes the corresponding congruence of forms.
private theorem congr_basis [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V)
    {P : Matrix ι ι ℝ} (hP : IsUnit P) :
    ∃ v : Basis ι ℝ V, ∀ F : LinearMap.BilinForm ℝ V, F.toMatrix v = Pᵀ * F.toMatrix b * P := by
  let e := P.toLinearEquiv b ((isUnit_iff_isUnit_det P).mp hP)
  let v := b.map e
  have h : b.toMatrix v = P := by
    change b.toMatrix ((toLin b b P) ∘ b) = P
    rw [← LinearMap.toMatrix_eq_basisToMatrix, LinearMap.toMatrix_toLin]
  exact ⟨v, fun F ↦ h ▸ (F.toMatrix_mul_basis_toMatrix b v).symm⟩

private theorem kernel_iff_form [Fintype n] [DecidableEq n] {A : Matrix n n ℝ} (hA : A.IsSymm) :
    A.mulVecLin.ker = A.toBilin'.ker := by
  ext x
  change A *ᵥ x = 0 ↔ A.toBilin' x = 0
  have h (y) : A.toBilin' x y = y ⬝ᵥ A *ᵥ x :=
    (isSymm_toBilin'_iff_isSymm.mpr hA).eq x y |>.trans (toBilin'_apply' A y x)
  constructor
  · intro hx; apply LinearMap.ext; intro y
    change A.toBilin' x y = 0
    rw [h, hx, dotProduct_zero]
  · intro hx; funext i
    simpa only [single_dotProduct, one_mul, Pi.zero_apply, LinearMap.zero_apply] using
      (h (Pi.single i 1)).symm.trans (LinearMap.congr_fun hx _)

-- In a common orthogonal basis, a nonzero coordinate of a vector in ker A can occur only at a
-- basis vector in ker A. Testing those basis vectors already determines the entire B-functional.
private theorem radical_of_diagonal [Finite ι] (b : Basis ι ℝ V) (F G : LinearMap.BilinForm ℝ V)
    (hf : F.IsSymm) (hg : G.IsSymm) (hF : F.IsOrthoᵢ b) (hG : G.IsOrthoᵢ b) :
    F.ker ⊓ G.orthogonal F.ker = F.ker ⊓ G.ker := by
  classical
  let _ := Fintype.ofFinite ι
  have coord (H : LinearMap.BilinForm ℝ V) (hH : H.IsOrthoᵢ b) (i : ι) (x : V) :
      H (b i) x = b.repr x i * H (b i) (b i) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    rw [Finset.sum_eq_single i, map_smul, smul_eq_mul]
    · intro j _ hji; rw [map_smul, hH hji.symm, smul_zero]
    · simp
  apply le_antisymm
  · rintro x ⟨hx, ho⟩; refine ⟨hx, b.ext fun i ↦ ?_⟩
    change G x (b i) = 0
    rw [hg.eq]
    by_cases hk : b i ∈ F.ker
    · exact ho (b i) hk
    · have hn : F (b i) (b i) ≠ 0 := by
        intro h; apply hk; apply b.ext; intro j
        by_cases hj : i = j
        · subst j; exact h
        · exact hF hj
      have ha : F (b i) x = 0 := (hf.eq _ _).trans (LinearMap.congr_fun hx _)
      rw [coord F hF] at ha
      rw [coord G hG, (mul_eq_zero.mp ha).resolve_right hn, zero_mul]
  · rintro x ⟨hx, h⟩; refine ⟨hx, fun y _ ↦ ?_⟩
    exact (hg.eq _ _).trans (LinearMap.congr_fun h _)

-- The dimension formula for a possibly degenerate form puts a complement to K inside K^⊥.
private theorem split_radical [FiniteDimensional ℝ V] (G : LinearMap.BilinForm ℝ V)
    (K : Submodule ℝ V)
    (h : K ⊓ G.orthogonal K = K ⊓ G.ker) :
    ∃ W : Submodule ℝ V, IsCompl K W ∧ W ≤ G.orthogonal K := by
  let O := G.orthogonal K
  have hdim := BilinForm.finrank_add_finrank_orthogonal' (B := G) K
  have hs := Submodule.finrank_sup_add_finrank_inf_eq K O
  have hKO : K ⊔ O = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change _ + finrank ℝ (K ⊓ G.orthogonal K : Submodule ℝ V) = _ at hs
    rw [h] at hs
    change finrank ℝ K + finrank ℝ O = _ at hdim
    exact Nat.add_right_cancel (hs.trans hdim)
  obtain ⟨W, hd, hW⟩ := IsModularLattice.exists_disjoint_and_sup_eq
    (inf_le_right : K ⊓ O ≤ O)
  have hle : W ≤ O := hW ▸ le_sup_right
  refine ⟨W, IsCompl.of_eq ?_ ?_, hle⟩
  · apply le_antisymm _ bot_le
    intro x hx; exact hd.le_bot ⟨⟨hx.1, hle hx.2⟩, hx.2⟩
  · calc K ⊔ W = K ⊔ ((K ⊓ O) ⊔ W) := by rw [← sup_assoc, sup_inf_self]
         _ = ⊤ := by rw [hW, hKO]

-- Glue orthogonal bases for two mutually orthogonal complementary subspaces.
private theorem glue_ortho {K W : Submodule ℝ V} (h : IsCompl K W)
    {a j : Type*} (k : Basis a ℝ K) (w : Basis j ℝ W) (F : LinearMap.BilinForm ℝ V)
    (hs : F.IsSymm) (hk : (F.restrict K).IsOrthoᵢ k) (hw : (F.restrict W).IsOrthoᵢ w)
    (ho : ∀ x ∈ K, ∀ y ∈ W, F x y = 0) :
    F.IsOrthoᵢ ((k.prod w).map (K.prodEquivOfIsCompl W h)) := by
  simp only [isOrthoᵢ_def] at hk hw ⊢
  intro i j hij
  cases i with
  | inl i => cases j with
    | inl j => simpa using hk i j (fun he ↦ hij (he ▸ rfl))
    | inr j => simpa using ho (k i) (k i).property (w j) (w j).property
  | inr i => cases j with
    | inl j => simpa [hs.eq (w i : V) (k j)] using ho (k j) (k j).property (w i) (w i).property
    | inr j => simpa using hw i j (fun he ↦ hij (he ▸ rfl))

/-- **Simultaneous diagonalization by congruence with a semidefinite form.** Let $A$ be a real
positive semidefinite matrix, $B$ a real symmetric matrix of the same size, and $K=\ker A$.
There is an invertible real matrix $P$ such that $P^{\mathsf T}AP$ and $P^{\mathsf T}BP$ are
diagonal if and only if the radical of $B$ restricted to $K$ is $K\cap\ker B$.

Source: R. Jiang and D. Li, *Simultaneous Diagonalization of Matrices and Its Applications in
Quadratically Constrained Quadratic Programming*, SIAM J. Optim. 26 (2016), no. 3, 1649–1668,
DOI 10.1137/15M1023920, Lemma 5, (1)–(2), and Theorem 6, p. 1653, read in the
[author-hosted copy](https://rjjiang.github.io/papers/SIOPT_SD.pdf#page=5), for two singular
symmetric matrices in their block form. When $A$ is positive semidefinite the block $A_1$ there
is positive definite, so their Jordan-form condition always holds and their criterion reduces to
the vanishing (or absence) of the coupling block $B_2$, which in those coordinates is the radical
equality stated here. The coordinate-free formulation and its proof are derived here. -/
theorem exists_congr_isDiag_iff_restricted_radical [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.IsSymm) :
    (∃ P : Matrix n n ℝ, IsUnit P ∧ (Pᵀ * A * P).IsDiag ∧ (Pᵀ * B * P).IsDiag) ↔
      let K := A.mulVecLin.ker
      K ⊓ B.toBilin'.orthogonal K = K ⊓ B.mulVecLin.ker := by
  classical
  let F := A.toBilin'
  let G := B.toBilin'
  let e := Pi.basisFun ℝ n
  have hf : F.IsSymm := isSymm_toBilin'_iff_isSymm.mpr hA.isHermitian.isSymm
  have hg : G.IsSymm := isSymm_toBilin'_iff_isSymm.mpr hB
  have hF : F.toMatrix e = A := by simp [F, e, BilinForm.toMatrix_basisFun]
  have hG : G.toMatrix e = B := by simp [G, e, BilinForm.toMatrix_basisFun]
  dsimp only
  rw [kernel_iff_form hA.isHermitian.isSymm, kernel_iff_form hB]
  constructor
  · rintro ⟨P, hP, hPA, hPB⟩
    obtain ⟨b, hb⟩ := congr_basis e hP
    apply radical_of_diagonal b F G hf hg
    · apply (diag_iff_ortho b F).mp; rwa [hb, hF]
    · apply (diag_iff_ortho b G).mp; rwa [hb, hG]
  · intro h
    let K := F.ker
    obtain ⟨W, hc, ho⟩ := split_radical G K h
    have hgK : LinearMap.IsSymm (G.restrict K) := ⟨fun x y ↦ hg.eq x.val y.val⟩
    obtain ⟨k, hk⟩ := BilinForm.exists_orthogonal_basis hgK
    let w := Module.finBasis ℝ W
    have hfW : (F.restrict W).IsSymm := ⟨fun x y ↦ hf.eq x.val y.val⟩
    have hgW : (G.restrict W).IsSymm := ⟨fun x y ↦ hg.eq x.val y.val⟩
    have hpd : ((F.restrict W).toMatrix w).PosDef := by
      apply ((F.restrict W).posDef_toQuadraticMap_iff_matrix w hfW).mp
      intro x hx
      change 0 < A.toBilin' (x : n → ℝ) (x : n → ℝ)
      rw [toBilin'_apply']
      have nx : A *ᵥ (x : n → ℝ) ≠ 0 := by
        intro hAx; apply hx; apply Subtype.ext
        have hK : (x : n → ℝ) ∈ K := by
          change (x : n → ℝ) ∈ A.toBilin'.ker
          rw [← kernel_iff_form hA.isHermitian.isSymm]; exact hAx
        exact hc.disjoint.le_bot ⟨hK, x.property⟩
      have hn := hA.dotProduct_mulVec_nonneg (x : n → ℝ)
      have hz := hA.dotProduct_mulVec_zero_iff (x := (x : n → ℝ))
      simp only [star_trivial] at hn hz
      exact hn.lt_of_ne fun he ↦ nx (hz.mp he.symm)
    obtain ⟨P, hP, hpG, hpF⟩ := simultaneous_diagonalization_posDef
      ((G.restrict W).toMatrix w) ((F.restrict W).toMatrix w)
      ((BilinForm.isSymm_toMatrix_iff_isSymm w).mpr hgW) hpd
    obtain ⟨v, hv⟩ := congr_basis w hP
    have hvF : (F.restrict W).IsOrthoᵢ v := by
      apply (diag_iff_ortho v _).mp; rw [hv, hpF]; exact isDiag_one
    have hvG : (G.restrict W).IsOrthoᵢ v := by apply (diag_iff_ortho v _).mp; rwa [hv]
    let z := (k.prod v).map (K.prodEquivOfIsCompl W hc)
    have hFk (x : K) (y : n → ℝ) : F x y = 0 := LinearMap.congr_fun x.property y
    have hzF : F.IsOrthoᵢ z := glue_ortho hc k v F hf (fun i j _ ↦ hFk (k i) _) hvF
      (fun x hx y _ ↦ hFk ⟨x, hx⟩ y)
    have hzG : G.IsOrthoᵢ z := glue_ortho hc k v G hg hk hvG (fun x hx _ hy ↦ ho hy x hx)
    let t := z.indexEquiv e
    let b := z.reindex t
    let C := e.toMatrix b
    let _ := e.invertibleToMatrix b
    have diag (L : LinearMap.BilinForm ℝ (n → ℝ)) (hL : L.IsOrthoᵢ z) :
        (Cᵀ * L.toMatrix e * C).IsDiag := by
      change ((e.toMatrix b)ᵀ * L.toMatrix e * e.toMatrix b).IsDiag
      rw [BilinForm.toMatrix_mul_basis_toMatrix]
      apply (diag_iff_ortho b L).mpr
      intro i j hij
      change L (z.reindex t i) (z.reindex t j) = 0
      rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hL (t.symm.injective.ne hij)
    refine ⟨C, isUnit_of_invertible C, ?_, ?_⟩
    · simpa only [hF] using diag F hzF
    · simpa only [hG] using diag G hzG

end Matrix
