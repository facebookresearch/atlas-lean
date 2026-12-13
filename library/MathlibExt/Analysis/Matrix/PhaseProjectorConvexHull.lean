/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Combination
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import MathlibExt.LinearAlgebra.Matrix.GramIsometry
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The convex hull of phase multiples of rank-one projections

A repeated diagonal block in a positive semidefinite completion is a common Gram matrix for
two column families. Its trace supplies the total weight in a convex decomposition of the
off-diagonal block.
-/

open Finset Submodule WithLp
open scoped ComplexOrder MatrixOrder ComplexConjugate

namespace Matrix.PhaseProjector

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private abbrev proj {ι : Type*} (v : ι → ℂ) : M ι := vecMulVec v (star v)

private noncomputable def mass {ι : Type*} [Fintype ι] (v : ι → ℂ) := ∑ i, Complex.normSq (v i)

private def atoms (ι : Type*) [Fintype ι] : Set (M ι) :=
  {A | ∃ (z : ℂ) (v : ι → ℂ), ‖z‖ = 1 ∧ mass v = 1 ∧ z • proj v = A}

private def feasible {ι : Type*} [Fintype ι] (Y : M ι) :=
  ∃ X : M ι, X.PosSemidef ∧ X.trace = 1 ∧ (fromBlocks X Y Yᴴ X).PosSemidef

private lemma trace_proj {ι} [Fintype ι] (v : ι → ℂ) : (proj v).trace = (mass v : ℂ) := by
  simp [trace, Matrix.diag, proj, vecMulVec, mass, Complex.mul_conj]

private lemma atom_ok {ι} [Fintype ι] : atoms ι ⊆ {Y | feasible Y} := by
  rintro _ ⟨z, v, hz, hm, rfl⟩
  refine ⟨proj v, posSemidef_vecMulVec_self_star _, by rw [trace_proj, hm, Complex.ofReal_one], ?_⟩
  let h : ι ⊕ ι → ℂ := Sum.elim (fun i ↦ z * v i) v
  have zc : z * conj z = 1 := by rw [Complex.mul_conj', hz]; norm_num
  have e : fromBlocks (proj v) (z • proj v) (z • proj v)ᴴ (proj v) = proj h := by
    ext (i | i) (j | j) <;> simp [proj, h, vecMulVec, conjTranspose_apply, RCLike.star_def] <;>
      ring_nf
    linear_combination -(v i * conj (v j)) * zc
  rw [e]; exact posSemidef_vecMulVec_self_star _

private lemma feasible_convex {ι} [Fintype ι] : Convex ℝ {Y : M ι | feasible Y} := by
  rintro Y ⟨X, hX, tX, hB⟩ Y' ⟨X', hX', tX', hB'⟩ a b ha hb hab
  refine ⟨a • X + b • X', (hX.smul ha).add (hX'.smul hb), ?_, ?_⟩
  · simp only [trace_add, trace_smul, tX, tX', Complex.real_smul, mul_one]
    exact_mod_cast hab
  · convert (hB.smul ha).add (hB'.smul hb) using 1
    simp [conjTranspose_add, conjTranspose_smul, fromBlocks_add, fromBlocks_smul]

private lemma unitary_match {ι κ : Type*} [Fintype κ] [DecidableEq κ] (L R : Matrix κ ι ℂ)
    (h : Lᴴ * L = Rᴴ * R) : ∃ U : Matrix κ κ ℂ, U ∈ unitaryGroup κ ℂ ∧ U * L = R := by
  classical
  let l (i : ι) : EuclideanSpace ℂ κ := toLp 2 (L.col i)
  let r (i : ι) : EuclideanSpace ℂ κ := toLp 2 (R.col i)
  have gram_eq (D : Matrix κ ι ℂ) : gram ℂ (fun i ↦ toLp 2 (D.col i)) = Dᴴ * D := by
    ext i j
    simp [gram_apply, EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, mul_comm, col]
  obtain ⟨e, he⟩ := (gram_eq_iff_exists_linearIsometryEquiv_span l r).mp
    ((gram_eq L).trans (h.trans (gram_eq R).symm))
  -- Equal Gram matrices identify the spans even when the columns are dependent.
  let f := (span ℂ (Set.range r)).subtypeₗᵢ.comp e.toLinearIsometry
  let u := LinearIsometryEquiv.ofSurjective f.extend
    ((LinearMap.injective_iff_surjective (f := f.extend.toLinearMap)).mp f.extend.injective)
  let B := EuclideanSpace.basisFun κ ℂ
  let U := u.toMatrix B.toBasis B.toBasis
  refine ⟨U, u.toMatrix_mem_unitaryGroup B B, ?_⟩
  ext k j
  have app : u (l j) = r j :=
    (f.extend_apply ⟨l j, subset_span (Set.mem_range_self j)⟩).trans (he j)
  have vec := u.toLinearEquiv.toLinearMap.toMatrix_mulVec_repr B.toBasis B.toBasis (l j)
  have col (y : EuclideanSpace ℂ κ) : (B.toBasis.repr y : κ → ℂ) = ⇑y := by ext i; rfl
  rw [col, col] at vec
  change U *ᵥ (L.col j) = ⇑(u (l j)) at vec
  rw [app] at vec; exact congrFun vec k

private lemma split_block {ι : Type*} [Fintype ι] {X Y : M ι}
    (h : (fromBlocks X Y Yᴴ X).PosSemidef) :
    ∃ (L R : Matrix (ι ⊕ ι) ι ℂ), Lᴴ * L = X ∧ Rᴴ * R = X ∧ Lᴴ * R = Y := by
  classical
  obtain ⟨T, ht⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  let L := T.submatrix id Sum.inl
  let R := T.submatrix id Sum.inr
  have b : fromBlocks X Y Yᴴ X = fromBlocks (Lᴴ * L) (Lᴴ * R) (Rᴴ * L) (Rᴴ * R) := by
    have e : T = fromCols L R := by ext i (j | j) <;> rfl
    calc _ = Tᴴ * T := ht
         _ = _ := by
           conv_lhs =>
             rw [e, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
  exact ⟨L, R, congrArg (fun D ↦ D.toBlocks₁₁) b.symm,
    congrArg (fun D ↦ D.toBlocks₂₂) b.symm, congrArg (fun D ↦ D.toBlocks₁₂) b.symm⟩

private lemma spectral_compress {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : Matrix κ ι ℂ) (U : unitaryGroup κ ℂ) : ∃ (z : κ → ℂ) (w : κ → ι → ℂ),
    (∀ j, ‖z j‖ = 1) ∧ Lᴴ * L = ∑ j, proj (w j) ∧ Lᴴ * (U : M κ) * L = ∑ j, z j • proj (w j) := by
  obtain ⟨P, hP, d, hd⟩ :=
    exists_unitary_diagonal_of_isStarNormal (M := (U : M κ)) (by infer_instance)
  let V : unitaryGroup κ ℂ := ⟨P, hP⟩
  change (V : M κ)ᴴ * (U : M κ) * (V : M κ) = diagonal d at hd
  have e₁ : (V : M κ) * (V : M κ)ᴴ = 1 := Unitary.coe_mul_star_self V
  have hdu : diagonal d ∈ unitaryGroup κ ℂ := hd ▸ (star V * U * V).property
  have unit (j) : ‖d j‖ = 1 := by
    have eq := congrArg (fun A : M κ ↦ A j j) (mem_unitaryGroup_iff'.mp hdu)
    have en : conj (d j) * d j = 1 := by simpa [Matrix.mul_diagonal] using eq
    have en' := congrArg Complex.re en
    rw [Complex.conj_mul'] at en'
    simp only [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at en'
    nlinarith [norm_nonneg (d j)]
  -- In the unitary eigenbasis each conjugated row yields one rank-one term.
  let Z := (V : M κ)ᴴ * L
  let w := fun j i ↦ conj (Z j i)
  have ZL : Zᴴ * Z = Lᴴ * L := by
    dsimp only [Z]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Lᴴ * (((V : M κ) * (V : M κ)ᴴ) * L) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [e₁, Matrix.one_mul]
  have Zd : Zᴴ * diagonal d * Z = Lᴴ * (U : M κ) * L := by
    rw [← hd]; dsimp only [Z]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Lᴴ * (((V : M κ) * (V : M κ)ᴴ) * ((U : M κ) * (((V : M κ) * (V : M κ)ᴴ) * L))) := by
           simp only [Matrix.mul_assoc]
         _ = _ := by rw [e₁, Matrix.one_mul, Matrix.one_mul, Matrix.mul_assoc]
  refine ⟨d, w, unit, ?_, ?_⟩
  · rw [← ZL]; ext i j
    simp [w, proj, vecMulVec, Matrix.sum_apply, Matrix.mul_apply, RCLike.star_def]
  · rw [← Zd]; ext i j; rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj,
      vecMulVec_apply, w, Pi.star_apply, conjTranspose_apply, RCLike.star_def,
      starRingEnd_self_apply]
    apply sum_congr rfl; intro k _; ring

private lemma scale_mass {ι : Type*} [Fintype ι] (a : ℝ) (v : ι → ℂ) :
    mass (a • v) = a ^ 2 * mass v := by
  simp [mass, Pi.smul_apply, Complex.real_smul, Complex.normSq_mul, ← Finset.mul_sum, pow_two]

private lemma scale_proj {ι : Type*} (a : ℝ) (v : ι → ℂ) : proj (a • v) = a ^ 2 • proj v := by
  ext i j; simp [proj, vecMulVec, Complex.real_smul, Pi.smul_apply, RCLike.star_def]; ring

private lemma normalized {ι : Type*} [Fintype ι] (w : ι → ℂ) (hp : 0 < mass w) :
    ∃ v : ι → ℂ, mass v = 1 ∧ mass w • proj v = proj w := by
  let c := (Real.sqrt (mass w))⁻¹
  have he : c ^ 2 * mass w = 1 := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨c • w, (scale_mass c w).trans he, ?_⟩
  rw [scale_proj, smul_smul, mul_comm, he, one_smul]

private lemma reverse_dir {ι : Type*} [Fintype ι] {Y : M ι} (h : feasible Y) :
    Y ∈ convexHull ℝ (atoms ι) := by
  classical
  obtain ⟨X, _, tr, hB⟩ := h
  obtain ⟨L, R, el, er, ey⟩ := split_block hB
  obtain ⟨U, hU, hu⟩ := unitary_match L R (el.trans er.symm)
  obtain ⟨z, w, hz, ex, ew⟩ := spectral_compress L ⟨U, hU⟩
  have xx := el.symm.trans ex
  have yy : Y = ∑ j, z j • proj (w j) := by rw [← ey, ← hu, ← Matrix.mul_assoc]; exact ew
  have sums : ∑ j, mass (w j) = 1 := by
    have trace := (congrArg Matrix.trace xx).symm.trans tr
    simp only [trace_sum, trace_proj, ← Complex.ofReal_sum] at trace; exact_mod_cast trace
  have hn j : 0 ≤ mass (w j) := sum_nonneg fun i _ ↦ Complex.normSq_nonneg _
  have pos_exists : ∃ j, 0 < mass (w j) := by
    by_contra! no
    have eq j := le_antisymm (no j) (hn j); simp [eq] at sums
  -- Reuse one unit vector for the zero-weight terms.
  obtain ⟨j₀, hpos⟩ := pos_exists
  obtain ⟨v₀, hm₀, _⟩ := normalized _ hpos
  have choose_v (j) : ∃ v : ι → ℂ, mass v = 1 ∧ mass (w j) • proj v = proj (w j) := by
    rcases (hn j).eq_or_lt with eq | lt
    · have hw : w j = 0 := by
        ext i
        have e := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ Complex.normSq_nonneg (w j i))).mp
          eq.symm i (mem_univ i)
        exact Complex.normSq_eq_zero.mp e
      exact ⟨v₀, hm₀, by simp [hw, mass, proj]⟩
    · exact normalized _ lt
  choose v hm hv using choose_v
  apply mem_convexHull_of_exists_fintype (s := atoms ι) (fun j ↦ mass (w j))
    (fun j ↦ z j • proj (v j)) hn sums (fun j ↦ ⟨z j, v j, hz j, hm j, rfl⟩)
  rw [yy]; apply sum_congr rfl; intro j _; rw [smul_comm, hv]

/-- **A trace-one block completion characterizes the convex hull of phased rank-one projections.**

Let $Y$ be a complex square matrix. Then $Y$ belongs to the real convex hull of all matrices
$\zeta vv^*$ with $|\zeta|=1$ and $\sum_i|v_i|^2=1$ if and only if there exists a positive
semidefinite $X$ with trace one such that

$$\begin{pmatrix}X&Y\\Y^*&X\end{pmatrix}\succeq0.$$

The diagonal blocks are equal, $X$ may be singular, and $Y$ need not be Hermitian.

Source: S. Friedland and C.-K. Li, *On semidefinite programming characterizations of the
numerical radius and its dual norm*, SIAM Journal on Matrix Analysis and Applications 45
(2024), no. 3, 1414–1428, [DOI](https://doi.org/10.1137/23M160356X), read in
[arXiv:2308.07287v2](https://arxiv.org/pdf/2308.07287v2#page=6), (3.2) and Theorem 3.1,
p. 6, with its proof on p. 7. The empty index case is proved here. -/
public theorem mem_convexHull_iff_block_completion {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℂ) :
    Y ∈ convexHull ℝ {A : Matrix ι ι ℂ | ∃ (ζ : ℂ) (v : ι → ℂ), ‖ζ‖ = 1 ∧
      (∑ i, Complex.normSq (v i)) = 1 ∧ ζ • vecMulVec v (star v) = A} ↔
    ∃ X : Matrix ι ι ℂ, X.PosSemidef ∧ X.trace = 1 ∧ (fromBlocks X Y Yᴴ X).PosSemidef := by
  change Y ∈ convexHull ℝ (atoms ι) ↔ feasible Y
  exact ⟨fun h ↦ convexHull_min (atom_ok (ι := ι)) feasible_convex h, reverse_dir⟩

end Matrix.PhaseProjector
