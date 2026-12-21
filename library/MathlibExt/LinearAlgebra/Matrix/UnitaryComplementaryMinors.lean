/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.Compound
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Order.Preorder.Finite

/-!
# Complementary eigenvalue minors for a normal matrix

Given a unitary eigenbasis, the product of the shifts by a selected set of eigenvalues has a
minor supported entirely on the complementary eigenvectors. Replacing each complementary
minor of the eigenbasis by the conjugate of its dual minor introduces a row and a column
shuffle sign. The signs cancel for principal minors but need not cancel for mixed minors.
-/

namespace Matrix

open Set.powersetCard Polynomial Unitary

noncomputable section

-- Take determinants after filling the missing columns with columns of the identity.
private theorem block_unitary_complement {m l : ℕ} (U : unitaryGroup (Fin m ⊕ Fin l) ℂ) :
    U.val.toBlocks₂₂.det = U.val.det * star U.val.toBlocks₁₁.det := by
  let I : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℂ := 1
  -- Left multiplication acts on each column separately; on the left columns use U Uᴴ = 1.
  have hmul : U.val * fromCols U.valᴴ.toCols₁ I.toCols₂ =
      fromCols I.toCols₁ U.val.toCols₂ := by
    rw [mul_fromCols]
    change fromCols (U.val * U.valᴴ).toCols₁ (U.val * 1).toCols₂ = _
    rw [show U.val * U.valᴴ = 1 from U.property.2, mul_one]
  have hleft : fromCols U.valᴴ.toCols₁ I.toCols₂ =
      fromBlocks U.val.toBlocks₁₁ᴴ 0 U.val.toBlocks₁₂ᴴ 1 := by
    ext (i | i) (j | j) : 1 <;> simp [I, Matrix.one_apply, toBlocks₁₁, toBlocks₁₂]
  have hright : fromCols I.toCols₁ U.val.toCols₂ =
      fromBlocks 1 U.val.toBlocks₁₂ 0 U.val.toBlocks₂₂ := by
    ext (i | i) (j | j) : 1 <;> simp [I, Matrix.one_apply, toBlocks₁₂, toBlocks₂₂]
  change U.val.toBlocks₂₂.det = U.val.det * star U.val.toBlocks₁₁.det
  rw [hleft, hright] at hmul
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    det_one, mul_one, one_mul, det_conjTranspose] using (congrArg det hmul).symm

variable {m l : ℕ}

private abbrev orderedCompl :=
  (Set.powersetCard.compl (show m + l = Fintype.card (Fin (m + l)) by simp)).symm

private lemma disjoint_orderedCompl (s : Set.powersetCard (Fin (m + l)) m) :
    Disjoint s.val (orderedCompl s).val := by
  change Disjoint s.val s.valᶜ
  exact disjoint_compl_right

private def subsetPerm (s : Set.powersetCard (Fin (m + l)) m) : Equiv.Perm (Fin (m + l)) :=
  permOfDisjoint (disjoint_orderedCompl s)

private lemma subsetPerm_sign (s : Set.powersetCard (Fin (m + l)) m) :
    (subsetPerm s).sign = Set.powersetCard.sign s :=
  (sign_eq_permOfDisjoint_sign (by simp) s (orderedCompl s) (disjoint_orderedCompl s)).symm

private def subsetShuffle (s : Set.powersetCard (Fin (m + l)) m) :
    Fin m ⊕ Fin l ≃ Fin (m + l) :=
  finSumFinEquiv.trans (subsetPerm s)

-- In a full subset of `Fin k`, an element's increasing rank is the element itself.
private lemma fullRank {k : ℕ} (s : Set.powersetCard (Fin k) k) (x : s.val) :
    (orderIsoOfFin s).symm x = x.val := by
  have h : (fun i ↦ ((orderIsoOfFin s) i).val) = id :=
    (show StrictMono (fun i ↦ ((orderIsoOfFin s) i).val) from (orderIsoOfFin s).strictMono).eq_id
  simpa only [OrderIso.apply_symm_apply, id_eq] using (congrFun h ((orderIsoOfFin s).symm x)).symm

private lemma subsetShuffle_inl (s : Set.powersetCard (Fin (m + l)) m) (i : Fin m) :
    subsetShuffle s (.inl i) = ofFinEmbEquiv.symm s i := by
  simp only [subsetShuffle, subsetPerm, permOfDisjoint, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply fullRank

private lemma subsetShuffle_inr (s : Set.powersetCard (Fin (m + l)) m) (i : Fin l) :
    subsetShuffle s (.inr i) = ofFinEmbEquiv.symm (orderedCompl s) i := by
  simp only [subsetShuffle, subsetPerm, permOfDisjoint, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply fullRank

private lemma det_subsetShuffle {R : Type*} [CommRing R] (A : Matrix (Fin (m + l)) (Fin (m + l)) R)
    (J I : Set.powersetCard (Fin (m + l)) m) :
    (A.submatrix (subsetShuffle J) (subsetShuffle I)).det =
      ((Set.powersetCard.sign J : ℤ) : R) * ((Set.powersetCard.sign I : ℤ) : R) * A.det := by
  change (((A.submatrix id (subsetPerm I)).submatrix (subsetPerm J) id).submatrix
    finSumFinEquiv finSumFinEquiv).det = _
  rw [det_submatrix_equiv_self, det_permute, det_permute', subsetPerm_sign, subsetPerm_sign,
    mul_assoc]

-- Shuffle the row and column sets independently, retaining the sign of each permutation.
private lemma complementary_minor
    (I J : Set.powersetCard (Fin (m + l)) m) (U : unitaryGroup (Fin (m + l)) ℂ) :
    let c := (Set.powersetCard.compl (show m + l = Fintype.card (Fin (m + l)) by simp)).symm
    compound l U.val (c J) (c I) = ((Set.powersetCard.sign J : ℤ) : ℂ) *
      ((Set.powersetCard.sign I : ℤ) : ℂ) * U.val.det * star (compound m U.val J I) := by
  let V : unitaryGroup (Fin m ⊕ Fin l) ℂ :=
    ⟨U.val.submatrix (subsetShuffle J) (subsetShuffle I), submatrix_equiv_mem_unitary.mpr U.prop⟩
  have h₁ : V.val.toBlocks₁₁.det = compound m U.val J I := by
    rw [compound_apply]
    congr 1
    ext i j
    exact congrArg₂ U.val (subsetShuffle_inl J i) (subsetShuffle_inl I j)
  have h₂ : V.val.toBlocks₂₂.det = compound l U.val (orderedCompl J) (orderedCompl I) := by
    rw [compound_apply]
    congr 1
    ext i j
    exact congrArg₂ U.val (subsetShuffle_inr J i) (subsetShuffle_inr I j)
  simpa only [h₁, h₂, show V.val.det = _ from det_subsetShuffle U.val J I] using
    block_unitary_complement V

private lemma spectral_gap_minor (I J K : Set.powersetCard (Fin (m + l)) m)
    (U : unitaryGroup (Fin (m + l)) ℂ) (d : Fin (m + l) → ℂ)
    (A : Matrix (Fin (m + l)) (Fin (m + l)) ℂ) (hA : A = U.val * diagonal d * (star U).val) :
    compound l (aeval A (∏ i ∈ I.val, (X - C (d i)))) (orderedCompl J) (orderedCompl K) =
      compound l U.val (orderedCompl J) (orderedCompl I) *
        star (compound l U.val (orderedCompl K) (orderedCompl I)) *
        ∏ j ∈ I.valᶜ, ∏ i ∈ I.val, (d j - d i) := by
  classical
  let p : ℂ[X] := ∏ i ∈ I.val, (X - C (d i))
  let g (j : Fin (m + l)) : ℂ := ∏ i ∈ I.val, (d j - d i)
  let Cj := ofFinEmbEquiv.symm (orderedCompl J)
  let Ck := ofFinEmbEquiv.symm (orderedCompl K)
  let Ci := ofFinEmbEquiv.symm (orderedCompl I)
  have h0 (j : Fin (m + l)) (hj : j ∈ I.val) : g j = 0 :=
    Finset.prod_eq_zero hj (sub_self _)
  have hdiag : aeval (diagonal d) p = diagonal g := by
    rw [show diagonal d = diagonalAlgHom (n := Fin (m + l)) ℂ d by rfl, aeval_algHom_apply]
    apply congrArg diagonal
    funext j
    rw [aeval_pi_apply₂, aeval_def]
    simp [p, g, Polynomial.eval_prod]
  have he : aeval A p = U.val * diagonal g * (star U).val := by
    rw [show A = (conjStarAlgAut ℂ _ U) (diagonal d) from hA, aeval_algHom_apply, hdiag]
    rfl
  -- Summands on I vanish: the shifted spectral polynomial has a factor d_j − d_j.
  have hsum (f : Fin (m + l) → ℂ) (hf : ∀ j ∈ I.val, f j = 0) : ∑ j, f j = ∑ r, f (Ci r) := by
    rw [← Finset.sum_add_sum_compl I.val f, Finset.sum_eq_zero hf, zero_add]
    change ∑ j ∈ (orderedCompl I).val, f j = _
    rw [← Finset.sum_finset_coe]
    exact ((orderIsoOfFin (orderedCompl I)).toEquiv.sum_comp (fun j => f j.val)).symm
  -- The restricted product now factors into three square matrices, not a sum of minors.
  have hblock : (aeval A p).submatrix Cj Ck =
      U.val.submatrix Cj Ci * diagonal (g ∘ Ci) * (U.val.submatrix Ck Ci)ᴴ := by
    rw [he]
    ext x y : 1
    simp only [submatrix_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, submatrix_apply, Function.comp_apply, conjTranspose_apply]
    apply hsum (fun j => U.val (Cj x) j * g j * star (U.val (Ck y) j))
    intro j hj
    simp [h0 j hj]
  change ((aeval A p).submatrix Cj Ck).det = _
  rw [hblock, det_mul, det_mul, det_conjTranspose, det_diagonal]
  have hprod : (∏ r, g (Ci r)) = ∏ j ∈ I.valᶜ, g j := by
    change _ = ∏ j ∈ (orderedCompl I).val, g j
    rw [← Finset.prod_finset_coe g (orderedCompl I).val]
    exact (orderIsoOfFin (orderedCompl I)).toEquiv.prod_comp (fun j => g j.val)
  change _ * (∏ r, g (Ci r)) * _ = _
  rw [hprod]
  change _ * _ * _ = (U.val.submatrix Cj Ci).det * star (U.val.submatrix Ck Ci).det * _
  ac_rfl

/-- **Generalized eigenvector–eigenvalue identity for ordered minors.**
Let $A=U\operatorname{diag}(d)U^*$ with $U$ unitary, and choose three $m$-element subsets
$I,J,K$ of the indices. Put $p_I(x)=\prod_{i\in I}(x-d_i)$. With both index lists increasing,
the $(J^c,K^c)$ minor of $p_I(A)$ equals the conjugate of the $(J,I)$ minor of $U$ times its
$(K,I)$ minor, the product of $d_j-d_i$ for $i\in I$ and $j\notin I$, and the sign
$\varepsilon_J\varepsilon_K$. Here $\varepsilon_S$ is the sign of moving $S$ to the front,
preserving the order within $S$ and its complement. The sign is one when $J=K$.

Source: P. B. Denton, S. J. Parke, T. Tao and X. Zhang, *Eigenvectors from eigenvalues: a survey
of a basic identity in linear algebra*, Bull. Amer. Math. Soc. 59 (2022), 31–58
(https://doi.org/10.1090/bull/1722), read in
[arXiv:1908.03795v3](https://arxiv.org/pdf/1908.03795v3), §2.7, Proposition 17 and (24),
pp. 14–15, crediting Y. Q. Tang. The printed identity for $1\le m<n$ omits the shuffle sign
for unequal row and column sets in increasing order. The signed formula and the empty- and
full-set cases are derived here. -/
public theorem unitary_eigenvalue_complementary_minor {m l : ℕ}
    (I J K : Set.powersetCard (Fin (m + l)) m) (U : unitaryGroup (Fin (m + l)) ℂ)
    (d : Fin (m + l) → ℂ) (A : Matrix (Fin (m + l)) (Fin (m + l)) ℂ)
    (hA : A = U.val * diagonal d * (star U).val) :
    let c := (Set.powersetCard.compl (show m + l = Fintype.card (Fin (m + l)) by simp)).symm
    compound l (aeval A (∏ i ∈ I.val, (X - C (d i)))) (c J) (c K) =
      ((Set.powersetCard.sign J : ℤ) : ℂ) * ((Set.powersetCard.sign K : ℤ) : ℂ) *
        star (compound m U.val J I) * compound m U.val K I *
          ∏ j ∈ I.valᶜ, ∏ i ∈ I.val, (d j - d i) := by
  dsimp only
  rw [spectral_gap_minor I J K U d A hA,
    complementary_minor I J U,
    complementary_minor I K U]
  simp only [star_mul, star_star, star_intCast]
  have hdet : U.val.det * star U.val.det = 1 := (det_of_mem_unitary U.prop).2
  have hsgn : ((Set.powersetCard.sign I : ℤ) : ℂ) * ((Set.powersetCard.sign I : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Set.powersetCard.sign I) with h | h <;> simp [h]
  calc
    _ = (U.val.det * star U.val.det) *
        (((Set.powersetCard.sign I : ℤ) : ℂ) * ((Set.powersetCard.sign I : ℤ) : ℂ)) *
        (((Set.powersetCard.sign J : ℤ) : ℂ) * ((Set.powersetCard.sign K : ℤ) : ℂ) *
          star (compound m U.val J I) * compound m U.val K I *
          ∏ j ∈ I.valᶜ, ∏ i ∈ I.val, (d j - d i)) := by ring
    _ = _ := by rw [hdet, hsgn, one_mul, one_mul]

end

end Matrix
