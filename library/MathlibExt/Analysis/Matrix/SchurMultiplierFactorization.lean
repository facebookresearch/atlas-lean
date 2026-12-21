/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Data.Matrix.Basis

/-!
# Contractive Schur multipliers and Hilbert-space factorizations

The off-diagonal block of a correlation matrix is exactly a matrix of pairwise inner products of
two families of unit vectors. We construct such a positive completion from the scalar multiplier
bound by extending a positive real trace functional, not by assuming complete contractivity.
-/

namespace Matrix
namespace MultiplierFactor

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ComplexConjugate

private abbrev M (ι : Type*) := Matrix ι ι ℂ

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def block (X : Matrix ι κ ℂ) := fromBlocks 1 X Xᴴ 1

private lemma block_iff (X : Matrix ι κ ℂ) : (block X).PosSemidef ↔ ‖X‖ ≤ 1 := by
  let : Invertible (1 : M ι) := invertibleOne
  rw [block, PosDef.fromBlocks₁₁ X 1 (PosDef.one : (1 : M ι).PosDef)]
  simp only [inv_one, Matrix.mul_one, ← nonneg_iff_posSemidef, sub_nonneg]
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _ (posSemidef_conjTranspose_mul_self X).nonneg,
    l2_opNorm_conjTranspose_mul_self]; constructor <;> intro h <;>
    nlinarith [norm_nonneg X, sq_nonneg (‖X‖ - 1)]

-- These are the known entries of the desired Gram matrix: the diagonal and the two cross-blocks.
private def edge {ι κ : Type*} : ι ⊕ κ → ι ⊕ κ → Prop
  | .inl i, .inl j => i = j
  | .inr i, .inr j => i = j
  | _, _ => True

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
private lemma flip {i j : ι ⊕ κ} (h : edge i j) : edge j i := by
  cases i <;> cases j <;> simp_all [edge]

private def sparse (X : M (ι ⊕ κ)) := ∀ i j, ¬edge i j → X i j = 0

omit [Fintype ι] [Fintype κ] in
private lemma sparse_id : sparse (1 : M (ι ⊕ κ)) := by
  rintro (i | i) (j | j) h <;> simp_all [edge]

omit [Fintype ι] [Fintype κ] in
private lemma sparse_one_diag_block (Y : M (ι ⊕ κ)) (hy : sparse Y)
    (herm : Y.IsHermitian) (hd : ∀ i, Y i i = 1) : Y = block Y.toBlocks₁₂ := by
  ext (i | i) (j | j)
  · change _ = (1 : M ι) i j
    by_cases h : i = j
    · subst j; simp [hd]
    · rw [Matrix.one_apply_ne h]; exact hy _ _ h
  · rfl
  · exact (congrFun (congrFun herm.eq (.inr i)) (.inl j)).symm
  · change _ = (1 : M κ) i j
    by_cases h : i = j
    · subst j; simp [hd]
    · rw [Matrix.one_apply_ne h]; exact hy _ _ h

omit [Fintype ι] [Fintype κ] in
private lemma block_hadamard (S X : Matrix ι κ ℂ) : block S ⊙ block X = block (S ⊙ X) := by
  ext (i | i) (j | j) <;> simp [block, Matrix.one_apply, conjTranspose_apply, mul_comm]

private lemma congr_entry {β : Type*} [Fintype β] [DecidableEq β] (v : β → ℂ) (X : M β)
    (i j : β) : (diagonal v * X * (diagonal v)ᴴ) i j = v i * X i j * star (v j) := by
  simp [diagonal_conjTranspose, mul_diagonal, diagonal_mul]

-- Normalize a positive test matrix by its diagonal. A positive diagonal is enough here; the
-- following lemma removes this temporary condition by adding εI.
private lemma strict_test (S : Matrix ι κ ℂ) (contr : ∀ X : Matrix ι κ ℂ, ‖S ⊙ X‖ ≤ ‖X‖)
    (Y : M (ι ⊕ κ)) (hy : sparse Y) (p : Y.PosSemidef) (hp : ∀ i, 0 < (Y i i).re) :
    (block S ⊙ Y).PosSemidef := by
  classical
  let d (i) : ℂ := Real.sqrt (Y i i).re
  have ds (i) : d i * star (d i) = Y i i := by
    have h := Complex.nonneg_iff.mp (p.diag_nonneg (i := i))
    simp only [d, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h.1]; exact Complex.ext rfl h.2
  have dn (i) : d i ≠ 0 := by simpa [d] using (Real.sqrt_pos.mpr (hp i)).ne'
  let b (i) := (d i)⁻¹
  let K := diagonal b * Y * (diagonal b)ᴴ
  have kp : K.PosSemidef := p.mul_mul_conjTranspose_same _
  have entry (i j) : K i j = b i * Y i j * star (b j) := congr_entry ..
  have ks : sparse K := fun i j h ↦ by simp [entry, hy i j h]
  have kd (i) : K i i = 1 := by rw [entry, ← ds]; simp [b, dn]
  have form := sparse_one_diag_block K ks kp.isHermitian kd
  let X := K.toBlocks₁₂
  have xp : (block X).PosSemidef := form ▸ kp
  have sp := (block_iff (S ⊙ X)).mpr ((contr X).trans ((block_iff X).mp xp))
  rw [← block_hadamard, ← form] at sp
  have back : diagonal d * (block S ⊙ K) * (diagonal d)ᴴ = block S ⊙ Y := by
    ext i j; rw [congr_entry, hadamard_apply, entry, hadamard_apply]
    simp [b, star_inv₀, dn, mul_comm, mul_left_comm, mul_assoc]
  rw [← back]; exact sp.mul_mul_conjTranspose_same _

private lemma sparse_test (S : Matrix ι κ ℂ) (contr : ∀ X : Matrix ι κ ℂ, ‖S ⊙ X‖ ≤ ‖X‖)
    (Y : M (ι ⊕ κ)) (hy : sparse Y) (p : Y.PosSemidef) : (block S ⊙ Y).PosSemidef := by
  let L (t : ℝ) := block S ⊙ (Y + t • (1 : M (ι ⊕ κ)))
  have cont : Continuous L := continuous_matrix fun i j ↦ continuous_const.mul
    ((continuous_const.add (continuous_id.smul continuous_const)).matrix_elem i j)
  have good (t : ℝ) (ht : 0 < t) : (L t).PosSemidef := by
    apply strict_test S contr
    · intro i j hij; simp [Matrix.add_apply, Matrix.smul_apply, hy i j hij, sparse_id i j hij]
    · exact p.add (PosSemidef.one.smul ht.le)
    · intro i; have hi := (Complex.nonneg_iff.mp (p.diag_nonneg (i := i))).1
      simp [Matrix.add_apply, Matrix.smul_apply]; linarith
  have ht : Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds (L 0)) :=
    (cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h := isClosed_setOfPred_posSemidef.mem_of_tendsto ht
    (Filter.mem_of_superset self_mem_nhdsWithin fun t ht ↦ good t ht)
  simpa [L] using h

private def eval {β : Type*} [Fintype β] (W : M β) : M β →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ∑ j, W i j * X i j
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' t X := by simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

private lemma eval_single {β : Type*} [Fintype β] [DecidableEq β] (W : M β) (i j : β) :
    eval W (single i j 1) = W i j := by
  classical
  simp [eval, single_apply, ite_and, mul_ite, Finset.sum_ite_irrel]

private lemma eval_star {β : Type*} [Fintype β] (W X : M β) (h : W.IsHermitian) :
    eval W (star X) = star (eval W X) := by
  have e (i j) : W i j = star (W j i) := (congrFun (congrFun h.eq i) j).symm
  change (∑ i, ∑ j, W i j * star (X j i)) = _
  conv_lhs => rw [Finset.sum_comm]
  simp only [eval, LinearMap.coe_mk, AddHom.coe_mk, star_sum, star_mul]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; rw [e j i, mul_comm]

private def domain (ι κ : Type*) : Submodule ℝ (selfAdjoint (M (ι ⊕ κ))) where
  carrier := {X | sparse X.val}
  zero_mem' := fun _ _ _ ↦ rfl
  add_mem' := fun {X Y} hx hy i j h ↦ by
    change X.val i j + Y.val i j = 0; rw [hx i j h, hy i j h, add_zero]
  smul_mem' := fun r X hx i j h ↦ by change r • X.val i j = 0; rw [hx i j h, smul_zero]

-- Scalar M. Riesz extension on the real space of Hermitian matrices. Scalar identities in the
-- specified subspace dominate each Hermitian matrix, so cofinality does not require a limit.
private lemma positive_extension (S : Matrix ι κ ℂ) (contr : ∀ X : Matrix ι κ ℂ, ‖S ⊙ X‖ ≤ ‖X‖) :
    ∃ F : M (ι ⊕ κ) →ₗ[ℂ] ℂ, (∀ X : M (ι ⊕ κ), X.PosSemidef → 0 ≤ F X) ∧
      (∀ X : M (ι ⊕ κ), F (star X) = star (F X)) ∧
      (∀ X : M (ι ⊕ κ), sparse X → F X = eval (block S) X) := by
  classical
  have parts {X : M (ι ⊕ κ)} (h : sparse X) :
      sparse (realPart X : M (ι ⊕ κ)) ∧ sparse (imaginaryPart X : M (ι ⊕ κ)) := by
    constructor <;> intro i j hij <;>
      simp [realPart_apply_coe, imaginaryPart_apply_coe, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, star_eq_conjTranspose, conjTranspose_apply, h i j hij,
        h j i (mt flip hij)]
  let H := selfAdjoint (M (ι ⊕ κ))
  let W := block S
  have hw : W.IsHermitian := by simp [W, block, IsHermitian, fromBlocks_conjTranspose]
  let g₀ := eval W
  let cone : PointedCone ℝ H := {
    carrier := {X | X.val.PosSemidef}
    zero_mem' := PosSemidef.zero
    add_mem' := fun hx hy ↦ hx.add hy
    smul_mem' := fun ⟨_, hr⟩ _ hx ↦ hx.smul hr }
  let f : H →ₗ.[ℝ] ℝ := ⟨domain ι κ, {
    toFun := fun X ↦ (g₀ X.val.val).re
    map_add' := by
      intro x y; change (g₀ (x.val.val + y.val.val)).re = _; rw [map_add, Complex.add_re]
    map_smul' := by
      intro r x; change (g₀ (r • x.val.val)).re = _
      rw [← Complex.coe_smul, map_smul]; simp [smul_eq_mul, Complex.mul_re] }⟩
  have pos (X : f.domain) (hp : (X : H) ∈ cone) : 0 ≤ f X := by
    have e := sparse_test S contr _ X.property hp
    have h := (Complex.nonneg_iff.mp (e.dotProduct_mulVec_nonneg 1)).1
    simpa [g₀, W, f, eval, mulVec, dotProduct] using h
  have cofinal (Y : H) : ∃ X : f.domain, X.val + Y ∈ cone := by
    let D := algebraMap ℝ (M (ι ⊕ κ)) ‖Y.val‖
    have sd : IsSelfAdjoint D := by simp [D, IsSelfAdjoint, Algebra.algebraMap_eq_smul_one]
    refine ⟨⟨⟨D, sd⟩, ?_⟩, ?_⟩
    · intro i j hij; simp [D, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, sparse_id i j hij]
    · change (D + Y.val).PosSemidef
      apply nonneg_iff_posSemidef.mp; rw [add_comm, ← neg_le_iff_add_nonneg]
      exact IsSelfAdjoint.neg_algebraMap_norm_le_self Y.val Y.property
  obtain ⟨g, agree, positive⟩ := riesz_extension cone f pos cofinal
  let F := Module.Dual.extendRCLike (𝕜 := ℂ) (g.comp realPart)
  have reF (X : M (ι ⊕ κ)) : (F X).re = g (realPart X) :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) (g.comp realPart) X
  have imF (X : M (ι ⊕ κ)) : (F X).im = g (imaginaryPart X) := by
    change RCLike.im (F X) = _
    rw [show RCLike.im (F X) = -g (realPart (Complex.I • X)) from
      Module.Dual.im_extendRCLike_apply (𝕜 := ℂ) (g.comp realPart) X, realPart_I_smul,
      map_neg, neg_neg]
  have onH (X : H) : F X.val = (g X : ℂ) := by
    apply Complex.ext <;> simp [reF, imF]
  refine ⟨F, ?_, ?_, ?_⟩
  · intro X hX
    let Y : H := ⟨X, hX.isHermitian.isSelfAdjoint⟩
    rw [show F X = (g Y : ℂ) from onH Y]; exact_mod_cast positive Y hX
  · intro X
    have eq := realPart_add_I_smul_imaginaryPart X
    conv_lhs => rw [← eq, star_add, star_smul, (realPart X).property.star_eq,
      (imaginaryPart X).property.star_eq]
    conv_rhs => rw [← eq]
    simp [map_add, map_smul, star_add, onH, RCLike.star_def]
  · intro X hx
    have hh (Y : H) (hy : sparse Y.val) : F Y.val = g₀ Y.val := by
      rw [onH, show g Y = (g₀ Y.val).re from agree ⟨Y, hy⟩]
      have hr := eval_star W Y.val hw; rw [Y.property.star_eq] at hr
      exact Complex.conj_eq_iff_re.mp hr.symm
    rw [← realPart_add_I_smul_imaginaryPart X]; change F _ = g₀ _
    rw [map_add, map_add, map_smul, map_smul, hh _ (parts hx).1, hh _ (parts hx).2]

omit [DecidableEq ι] in
private lemma complete (S : Matrix ι κ ℂ) (contr : ∀ X : Matrix ι κ ℂ, ‖S ⊙ X‖ ≤ ‖X‖) :
    ∃ D : M (ι ⊕ κ), D.PosSemidef ∧ (∀ i, D i i = 1) ∧ D.toBlocks₁₂ = S := by
  classical
  obtain ⟨F, pos, herm, agree⟩ := positive_extension S contr
  let D (i j : ι ⊕ κ) := F (single i j 1)
  have he : IsHermitian D := by
    ext i j; change star (F (single j i 1)) = F (single i j 1)
    rw [← herm, star_eq_conjTranspose, conjTranspose_single, star_one]
  have expand (X : M (ι ⊕ κ)) : F X = ∑ i, ∑ j, X i j * D i j := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp only [map_sum]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show single i j (X i j) = X i j • single i j (1 : ℂ) by rw [smul_single]; simp, map_smul]
    rfl
  have entry (i j : ι ⊕ κ) (h : edge i j) : D i j = block S i j := by
    have e : sparse (single i j (1 : ℂ)) := by
      intro a b hn; by_cases ha : i = a <;> by_cases hb : j = b <;> simp_all
    exact (agree _ e).trans (eval_single (block S) i j)
  refine ⟨D, posSemidef_iff_dotProduct_mulVec.mpr ⟨he, fun x ↦ ?_⟩,
    fun i ↦ (entry i i (by cases i <;> rfl)).trans (by cases i <;> simp [block]), ?_⟩
  · have p := posSemidef_vecMulVec_self_star (star x)
    rw [star_star] at p; have hp := pos _ p; rw [expand] at hp
    convert hp using 1; simp only [dotProduct, mulVec, Finset.mul_sum, vecMulVec_apply]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  · ext i j; exact entry (.inl i) (.inr j) trivial

omit [DecidableEq ι] [DecidableEq κ] in
private lemma to_vectors (S : Matrix ι κ ℂ) (D : M (ι ⊕ κ)) (p : D.PosSemidef)
    (diag : ∀ i, D i i = 1) (cross : D.toBlocks₁₂ = S) :
    ∃ u : ι → EuclideanSpace ℂ (ι ⊕ κ), ∃ v : κ → EuclideanSpace ℂ (ι ⊕ κ),
      (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ ∀ i j, S i j = inner ℂ (u i) (v j) := by
  classical
  let T := CFC.sqrt D
  have tg : Tᴴ * T = D := by
    rw [show Tᴴ = T from (CFC.sqrt_nonneg D).isSelfAdjoint.star_eq]
    exact CFC.sqrt_mul_sqrt_self D p.nonneg
  let z (i : ι ⊕ κ) := WithLp.toLp 2 (T.col i)
  have g (i j) : inner ℂ (z i) (z j) = D i j := by
    rw [← tg, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  have n (i) : ‖z i‖ ≤ 1 := by
    have h := g i i; rw [diag, inner_self_eq_norm_sq_to_K] at h
    rw [RCLike.ofReal_eq_complex_ofReal] at h
    have k : ‖z i‖ ^ 2 = 1 := by exact_mod_cast h
    nlinarith [sq_nonneg (‖z i‖ - 1)]
  exact ⟨z ∘ Sum.inl, z ∘ Sum.inr, fun i ↦ n _, fun j ↦ n _, fun i j ↦
    (congrFun (congrFun cross i) j).symm.trans (g (.inl i) (.inr j)).symm⟩

omit [DecidableEq ι] in
private lemma of_vectors (S : Matrix ι κ ℂ) (u : ι → EuclideanSpace ℂ (ι ⊕ κ))
    (v : κ → EuclideanSpace ℂ (ι ⊕ κ)) (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1)
    (cross : ∀ i j, S i j = inner ℂ (u i) (v j)) (X : Matrix ι κ ℂ) : ‖S ⊙ X‖ ≤ ‖X‖ := by
  classical
  let z := Sum.elim u v
  let G := gram ℂ z
  let D := G + diagonal (fun i ↦ 1 - G i i)
  have gp := posSemidef_gram ℂ z
  have n (i) : ‖z i‖ ≤ 1 := by cases i with | inl i => exact hu i | inr j => exact hv j
  have dp : D.PosSemidef := by
    apply gp.add; apply PosSemidef.diagonal; intro i; apply sub_nonneg.mpr
    change inner ℂ (z i) (z i) ≤ 1; rw [inner_self_eq_norm_sq_to_K]
    rw [RCLike.ofReal_eq_complex_ofReal]
    exact_mod_cast (show ‖z i‖ ^ 2 ≤ 1 by nlinarith [n i, norm_nonneg (z i)])
  have diag (i) : D i i = 1 := by simp [D]
  have edge₁₂ (i j) : D (.inl i) (.inr j) = S i j := by simp [D, G, z, cross]
  have edge₂₁ (i j) : D (.inr j) (.inl i) = star (S i j) := by
    rw [← edge₁₂]; exact (congrFun (congrFun dp.isHermitian.eq (.inr j)) (.inl i)).symm
  have iden (Y : Matrix ι κ ℂ) : D ⊙ block Y = block (S ⊙ Y) := by
    ext (i | i) (j | j) <;>
      simp [block, Matrix.one_apply, edge₁₂, edge₂₁, conjTranspose_apply, mul_comm]
    all_goals by_cases h : i = j <;> simp_all
  have unit (Y : Matrix ι κ ℂ) (h : ‖Y‖ ≤ 1) : ‖S ⊙ Y‖ ≤ 1 := by
    apply (block_iff _).mp; rw [← iden]; exact dp.hadamard ((block_iff _).mpr h)
  by_cases h : X = 0
  · simp [h]
  have pos := norm_pos_iff.mpr h
  let a : ℂ := (‖X‖⁻¹ : ℝ)
  have na : ‖a‖ = ‖X‖⁻¹ := by simp [a]
  have e := unit (a • X) (by rw [norm_smul, na, inv_mul_cancel₀ pos.ne'])
  rw [hadamard_smul, norm_smul, na, inv_mul_eq_div, div_le_one pos] at e
  exact e

end MultiplierFactor

open scoped Matrix.Norms.L2Operator in
/-- **Finite Schur multiplier factorization.** Entrywise multiplication by $S$ is contractive
in the Euclidean operator norm exactly when $S_{ij}=\langle u_i,v_j\rangle$ for two families
of vectors of length at most one. The realizing space has one coordinate per row and per column.

Source: E. Christensen, *The Schur multiplier norm and its dual norm*, preprint,
[arXiv:2505.24670v1, Theorem 1.2, pp. 2–3](https://arxiv.org/pdf/2505.24670v1#page=2), quoting
Pisier [12, Theorem 5.1] or Paulsen [11, Theorem 8.7] (neither read). The following paragraph
bounds the dimension by the total number of rows and columns. The fixed coordinate space of
dimension exactly $m+n$ and the empty-index cases are proved here. The inner product is
linear in the second entry in Lean. -/
public theorem hadamard_contractive_iff_exists_inner {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι κ ℂ) :
    (∀ X : Matrix ι κ ℂ, ‖S ⊙ X‖ ≤ ‖X‖) ↔
      ∃ u : ι → EuclideanSpace ℂ (ι ⊕ κ), ∃ v : κ → EuclideanSpace ℂ (ι ⊕ κ),
        (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ ∀ i j, S i j = inner ℂ (u i) (v j) := by
  classical
  constructor
  · intro h
    obtain ⟨D, p, d, e⟩ := MultiplierFactor.complete S h
    exact MultiplierFactor.to_vectors S D p d e
  · rintro ⟨u, v, hu, hv, e⟩; exact MultiplierFactor.of_vectors S u v hu hv e

end Matrix
