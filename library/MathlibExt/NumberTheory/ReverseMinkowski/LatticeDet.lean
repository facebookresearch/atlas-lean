/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Determinants of lattices

For a discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space `E`, the
determinant `latticeDet L` is `√(det G)`, where `G` is the Gram matrix of the basis
`Module.finBasis ℤ L`. This file shows that this does not depend on the basis and proves the
basic invariance properties of the determinant.

## Main results

* `latticeDet_eq_of_basis`: `latticeDet L = √(det (Gram b))` for every `ℤ`-basis `b` of `L`;
* `latticeDet_pos`, `latticeDet_bot`: the determinant of a lattice is positive, and the trivial
  lattice has determinant `1`;
* `latticeDet_span`: the `ℤ`-span of a finite `ℝ`-linearly independent family `v` is a lattice of
  determinant `√(det (Gram v))`, and `latticeDet_span_singleton`: `det (ℤ y) = ‖y‖` for `y ≠ 0`;
* `latticeDet_map_linearIsometry`, `latticeDet_map_linearIsometryEquiv`,
  `latticeDet_comap_subtype`: invariance under linear isometries and under moving a lattice into
  a subspace containing it;
* `latticeDet_map_smul`: scaling by `c ≠ 0` multiplies the determinant by `|c| ^ rank`;
* `latticeDet_map_linearMap`, `latticeDet_eq_covolume`: for a full-rank lattice,
  `det (A L) = |det A| det L`, and `latticeDet L` is the covolume of `L`.

Along the way we record the Gram-matrix identities that the later files use: the change of
basis formula `gram_eq_transpose_mul_mul` and the block formula `det_gram_sum_elim`, which
computes the Gram determinant of a concatenated family through an orthogonal projection.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024; arXiv:1611.05979v6, Section 2.1 (numbering of arXiv v6) (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real Submodule
open scoped RealInnerProductSpace

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Let $E$ be a real inner product space, $v = (v_i)_{i \in I}$ a family of vectors indexed by a
finite set $I$, and $e : J \to I$ a bijection from a finite set $J$. Then
$\det G(v \circ e) = \det G(v)$, where $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram
matrix of a family $v$. -/
theorem det_gram_comp_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (v : ι → E) (e : κ ≃ ι) :
    (Matrix.gram ℝ (v ∘ e)).det = (Matrix.gram ℝ v).det := by
  rw [← Matrix.submatrix_gram, Matrix.det_submatrix_equiv_self]

/-- **Change of family.** Let $E$ be a real inner product space, $v = (v_i)_{i \in I}$ a family
indexed by a finite set $I$, $M = (M_{ij})$ a real matrix with rows indexed by $I$ and columns by a
set $J$, and $w = (w_j)_{j \in J}$ a family with $w_j = \sum_i M_{ij} v_i$ for every $j$. Then
$G(w) = M^T G(v) M$, where $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram matrix of a
family $v$. -/
theorem gram_eq_transpose_mul_mul {ι κ : Type*} [Fintype ι] (v : ι → E) (M : Matrix ι κ ℝ)
    (w : κ → E) (hw : ∀ j, w j = ∑ i, M i j • v i) :
    Matrix.gram ℝ w = M.transpose * Matrix.gram ℝ v * M := by
  ext j k
  simp only [Matrix.gram_apply, hw, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Integral change of family.** Let $E$ be a real inner product space, $v = (v_i)_{i \in I}$ and
$w = (w_i)_{i \in I}$ two families indexed by a finite set $I$, and $M = (M_{ij})$ a square integer
matrix indexed by $I$ with $w_j = \sum_i M_{ij} v_i$ for every $j$. Then
$\det G(w) = (\det M)^2 \det G(v)$, where $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram
matrix of a family $v$. -/
theorem det_gram_eq_of_int_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → E)
    (M : Matrix ι ι ℤ) (hw : ∀ j, w j = ∑ i, M i j • v i) :
    (Matrix.gram ℝ w).det = ((M.det : ℤ) : ℝ) ^ 2 * (Matrix.gram ℝ v).det := by
  have h := gram_eq_transpose_mul_mul v (M.map fun x ↦ (x : ℝ)) w (fun j ↦ by
    rw [hw j]
    simp [Int.cast_smul_eq_zsmul])
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Int.cast_det]
  ring

/-- **Block formula, orthogonal case.** Let $E$ be a real inner product space and
$a = (a_i)_{i \in I}$, $c = (c_j)_{j \in J}$ two families indexed by finite sets with
$\langle a_i, c_j\rangle = 0$ for all $i$ and $j$. Then the concatenated family $(a, c)$ has
$\det G(a, c) = \det G(a) \det G(c)$, where $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the
Gram matrix of a family $v$. -/
theorem det_gram_sum_elim_of_orthogonal {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : ι → E) (c : κ → E) (h : ∀ i j, ⟪a i, c j⟫ = 0) :
    (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det * (Matrix.gram ℝ c).det := by
  have : Matrix.gram ℝ (Sum.elim a c) =
      Matrix.fromBlocks (Matrix.gram ℝ a) 0 0 (Matrix.gram ℝ c) := by
    ext (i | i) (j | j)
    · simp [Matrix.gram_apply]
    · simp [Matrix.gram_apply, h]
    · simp [Matrix.gram_apply, real_inner_comm (a j) (c i), h]
    · simp [Matrix.gram_apply]
  rw [this, Matrix.det_fromBlocks_zero₂₁]

/-- Let $E$ be a real inner product space with an orthonormal basis $(o_i)_{i \in I}$ indexed by a
finite set $I$, and let $v = (v_i)_{i \in I}$ be a family indexed by the same set. Then
$\det G(v) = (\det V)^2$, where $V$ is the square matrix whose $j$-th column holds the coordinates
of $v_j$ in the basis $o$, and $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram matrix of a
family $v$. -/
theorem det_gram_eq_det_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (o : OrthonormalBasis ι ℝ E)
    (v : ι → E) : (Matrix.gram ℝ v).det = (o.toBasis.det v) ^ 2 := by
  have h := Matrix.gram_eq_conjTranspose_mul o v
  dsimp only at h
  have hm : o.toBasis.toMatrix v = Matrix.of fun i j ↦ o.repr (v j) i := by
    ext i j
    simp [Basis.toMatrix_apply]
  rw [h, Matrix.det_mul, Matrix.det_conjTranspose, Basis.det_apply, hm]
  simp [sq]

variable [FiniteDimensional ℝ E]

/-- **Block formula.** Let $E$ be a finite-dimensional real inner product space,
$a = (a_i)_{i \in I}$ and $c = (c_j)_{j \in J}$ two families indexed by finite sets, $U$ the real
span of the $a_i$, and $\pi$ the orthogonal projection of $E$ onto $U^\perp$. Then
$\det G(a, c) = \det G(a) \det G(\pi c)$, where $(a, c)$ is the concatenated family,
$\pi c = (\pi(c_j))_{j \in J}$, and $G(v) = (\langle v_i, v_j\rangle)_{i,j}$ denotes the Gram matrix
of a family $v$. -/
theorem det_gram_sum_elim {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι → E) (c : κ → E) :
    (Matrix.gram ℝ (Sum.elim a c)).det = (Matrix.gram ℝ a).det *
      (Matrix.gram ℝ (fun j ↦ (span ℝ (Set.range a))ᗮ.starProjection (c j))).det := by
  set K := span ℝ (Set.range a)
  set d : κ → E := fun j ↦ Kᗮ.starProjection (c j) with hd
  have hmem : ∀ j, c j - d j ∈ K := fun j ↦ by simp [d]
  choose α hα using fun j ↦ (mem_span_range_iff_exists_fun ℝ).1 (hmem j)
  let T : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks 1 (Matrix.of fun i j ↦ α j i) 0 1
  have hT : ∀ j, Sum.elim a c j = ∑ k, T k j • Sum.elim a d k := by
    rintro (j | j)
    · simp [T, Fintype.sum_sum_type, Matrix.one_apply]
    · have h1 : ∑ k : ι, T (Sum.inl k) (Sum.inr j) • Sum.elim a d (Sum.inl k) = c j - d j := by
        rw [← hα j]
        simp [T]
      have h2 : ∑ k : κ, T (Sum.inr k) (Sum.inr j) • Sum.elim a d (Sum.inr k) = d j := by
        simp [T, Matrix.one_apply]
      rw [Fintype.sum_sum_type, h1, h2]
      simp
  rw [gram_eq_transpose_mul_mul _ T _ hT, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_gram_sum_elim_of_orthogonal a d ?_]
  · simp [T, Matrix.det_fromBlocks_zero₂₁]
  · intro i j
    exact Submodule.inner_right_of_mem_orthogonal (subset_span (Set.mem_range_self i))
      (starProjection_apply_mem _ _)

end Gram

section Span

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- Let $V$ be a normed abelian group and $L \subseteq V$ a subgroup with a $\mathbb{Z}$-basis
$(b_i)_{i \in I}$. Then $L$ is the subgroup of $V$ generated by the vectors $b_i$. -/
theorem span_range_basis_coe (L : Submodule ℤ V) {ι : Type*} (b : Basis ι ℤ L) :
    span ℤ (Set.range fun i ↦ (b i : V)) = L := by
  have h := congrArg (Submodule.map L.subtype) b.span_eq
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h
  exact h

/-- Let $V$ be a real normed space and $v = (v_i)_{i \in I}$ a family indexed by a finite set and
linearly independent over $\mathbb{R}$. Then the subgroup $\{\sum_i a_i v_i : a_i \in \mathbb{Z}\}$
generated by the $v_i$ is discrete. -/
theorem discreteTopology_span_of_linearIndependent {ι : Type*} [Finite ι] {v : ι → V}
    (hv : LinearIndependent ℝ v) : DiscreteTopology (span ℤ (Set.range v)) := by
  set U := span ℝ (Set.range v)
  let bU : Basis ι ℝ U := Basis.span hv
  have hbU : ∀ i, (bU i : V) = v i := fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  have hspan : span ℤ (Set.range v) =
      (span ℤ (Set.range bU)).map (U.subtype.restrictScalars ℤ) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    simp [Function.comp_def, hbU]
  have hmem : ∀ x : span ℤ (Set.range v), ∃ y : span ℤ (Set.range bU), ((y : U) : V) = x := by
    rintro ⟨x, hx⟩
    rw [hspan] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨⟨y, hy⟩, rfl⟩
  choose g hg using hmem
  refine DiscreteTopology.of_continuous_injective (f := g) ?_ ?_
  · refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    exact continuous_subtype_val.congr fun x ↦ (hg x).symm
  · intro x y hxy
    apply Subtype.ext
    rw [← hg x, ← hg y, hxy]

end Span

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule. Then the rank of $L$ as a $\mathbb{Z}$-module equals the dimension of its
real span $\operatorname{span}_{\mathbb{R}} L$. -/
theorem finrank_eq_finrank_span (L : Submodule ℤ E) [DiscreteTopology L] :
    finrank ℤ L = finrank ℝ (span ℝ (L : Set E)) := by
  have h := Real.finrank_eq_int_finrank_of_discrete (s := (L : Set E)) (by rwa [span_eq])
  rw [Set.finrank, Set.finrank, span_eq] at h
  exact h.symm

/-- Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, and $(b_i)_{i \in I}$ a $\mathbb{Z}$-basis of $L$ indexed by a finite set.
Then the vectors $b_i$ are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_real_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*}
    [Finite ι] (b : Basis ι ℤ L) : LinearIndependent ℝ (fun i ↦ (b i : E)) := by
  have := Fintype.ofFinite ι
  rw [linearIndependent_iff_card_eq_finrank_span]
  have h1 : span ℝ (Set.range fun i ↦ (b i : E)) = span ℝ (L : Set E) := by
    rw [← span_span_of_tower ℤ, span_range_basis_coe L b]
  rw [Set.finrank, h1, ← finrank_eq_finrank_span, finrank_eq_card_basis b]

/-- Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, and $(b_i)_{i \in I}$ a $\mathbb{Z}$-basis of $L$ indexed by a finite set.
Then the Gram matrix $(\langle b_i, b_j\rangle)_{i,j}$ has positive determinant. -/
theorem det_gram_pos_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) : 0 < (Matrix.gram ℝ (fun i ↦ (b i : E))).det :=
  (Matrix.posDef_gram_of_linearIndependent (linearIndependent_real_of_basis L b)).det_pos

/-- **Basis independence of the determinant.** Let $E$ be a finite-dimensional real inner product
space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule, and $(b_i)_{i \in I}$ any
$\mathbb{Z}$-basis of $L$ indexed by a finite set. Then
$\det L = \sqrt{\det (\langle b_i, b_j\rangle)_{i,j}}$, where $\det L$ is the determinant of $L$,
defined with one fixed $\mathbb{Z}$-basis of $L$. -/
theorem latticeDet_eq_of_basis (L : Submodule ℤ E) [DiscreteTopology L] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) :
    latticeDet L = √(Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
  rw [latticeDet_eq_sqrt_det_gram]
  congr 1
  set b₀ := finBasis ℤ L
  let e : Fin (finrank ℤ L) ≃ ι := b₀.indexEquiv b
  let b' := b.reindex e.symm
  have h1 : (Matrix.gram ℝ (fun i ↦ (b' i : E))).det =
      (Matrix.gram ℝ (fun i ↦ (b i : E))).det := by
    have : (fun i ↦ (b' i : E)) = (fun i ↦ (b i : E)) ∘ e := by
      ext i
      simp [b']
    rw [this, det_gram_comp_equiv]
  rw [← h1]
  let M : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) ℤ := b₀.toMatrix b'
  have hM : ∀ j, (b' j : E) = ∑ i, M i j • (b₀ i : E) := by
    intro j
    conv_lhs => rw [← b₀.sum_toMatrix_smul_self b' j]
    rw [Submodule.coe_sum]
    rfl
  have hmul : M.det * (b'.toMatrix b₀).det = 1 := by
    rw [← Matrix.det_mul, b₀.toMatrix_mul_toMatrix_flip b', Matrix.det_one]
  have hdet : IsUnit M.det := isUnit_iff_exists_inv.2 ⟨_, hmul⟩
  rw [det_gram_eq_of_int_matrix _ _ M hM]
  rcases Int.isUnit_iff.1 hdet with h | h <;> simp [h]

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule. Then $\det L > 0$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_pos (L : Submodule ℤ E) [DiscreteTopology L] : 0 < latticeDet L := by
  rw [latticeDet_eq_sqrt_det_gram]
  exact Real.sqrt_pos.2 (det_gram_pos_of_basis L _)

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ any
$\mathbb{Z}$-submodule. Then $\det L \ge 0$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_nonneg (L : Submodule ℤ E) : 0 ≤ latticeDet L := by
  unfold latticeDet
  split_ifs <;> positivity

/-- Let $E$ be a finite-dimensional real inner product space and $L \subseteq E$ a
$\mathbb{Z}$-submodule that is not discrete. Then $\det L = 0$, by the convention in the definition
of the determinant of a lattice. -/
theorem latticeDet_of_not_discreteTopology {L : Submodule ℤ E} (h : ¬ DiscreteTopology L) :
    latticeDet L = 0 := by
  simp [latticeDet, h]

/-- Let $E$ be a finite-dimensional real inner product space. Then the zero lattice has determinant
$\det \{0\} = 1$, where $\det$ denotes the determinant of a lattice (the square root of the
determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a
$\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_bot : latticeDet (⊥ : Submodule ℤ E) = 1 := by
  rw [latticeDet_eq_of_basis ⊥ (Basis.empty (⊥ : Submodule ℤ E) : Basis (Fin 0) ℤ _)]
  simp

/-- **Determinant of a span.** Let $E$ be a finite-dimensional real inner product space and
$v = (v_i)_{i \in I}$ a family indexed by a finite set and linearly independent over $\mathbb{R}$,
and let $L = \{\sum_i a_i v_i : a_i \in \mathbb{Z}\}$ be the subgroup it generates. Then
$\det L = \sqrt{\det (\langle v_i, v_j\rangle)_{i,j}}$, where $\det$ denotes the determinant of a
lattice (the square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the
zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_span {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → E}
    (hv : LinearIndependent ℝ v) :
    latticeDet (span ℤ (Set.range v)) = √(Matrix.gram ℝ v).det := by
  have := discreteTopology_span_of_linearIndependent hv
  have hvZ : LinearIndependent ℤ v := hv.restrict_scalars' ℤ
  rw [latticeDet_eq_of_basis _ (Basis.span hvZ)]
  simp [Basis.span_apply]

/-- Let $E$ be a finite-dimensional real inner product space and $y \in E$ with $y \neq 0$. Then the
lattice $\mathbb{Z} y = \{ay : a \in \mathbb{Z}\}$ has determinant
$\det \mathbb{Z} y = \lVert y\rVert$, where $\det$ denotes the determinant of a lattice (the square
root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and
$0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_span_singleton {y : E} (hy : y ≠ 0) :
    latticeDet (span ℤ {y}) = ‖y‖ := by
  classical
  have hliR : LinearIndependent ℝ (fun _ : Fin 1 ↦ y) := linearIndependent_unique_iff.2 hy
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ y) := hliR.restrict_scalars' ℤ
  have hrange : span ℤ (Set.range fun _ : Fin 1 ↦ y) = span ℤ {y} := by
    rw [Set.range_const]
  have : DiscreteTopology (span ℤ {y}) := by
    have h := discreteTopology_span_of_linearIndependent hliR
    rwa [hrange] at h
  let b : Basis (Fin 1) ℤ (span ℤ {y}) := (Basis.span hli).map (LinearEquiv.ofEq _ _ hrange)
  have hb : ∀ i, (b i : E) = y := fun i ↦ by
    simp [b, Basis.span_apply]
  rw [latticeDet_eq_of_basis _ b, Matrix.det_unique]
  simp [Matrix.gram, hb]

section Map

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Let $E$ and $F$ be real inner product spaces, $f : E \to F$ a real linear map, and
$L \subseteq E$ a $\mathbb{Z}$-submodule with a $\mathbb{Z}$-basis $(b_i)_{i \in I}$. Then the image
$f(L)$ is the subgroup of $F$ generated by the vectors $f(b_i)$. -/
theorem map_eq_span_range (L : Submodule ℤ E) (f : E →ₗ[ℝ] F) {ι : Type*} (b : Basis ι ℤ L) :
    L.map (f.restrictScalars ℤ) = span ℤ (Set.range fun i ↦ f (b i)) := by
  conv_lhs => rw [← span_range_basis_coe L b]
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

omit [FiniteDimensional ℝ F] in
/-- Let $E$ be a finite-dimensional and $F$ any real inner product space, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule, and $f : E \to F$ an injective real linear map. Then $f(L)$ is discrete. -/
theorem discreteTopology_map (L : Submodule ℤ E) [DiscreteTopology L] (f : E →ₗ[ℝ] F)
    (hf : Function.Injective f) : DiscreteTopology (L.map (f.restrictScalars ℤ)) := by
  rw [map_eq_span_range L f (finBasis ℤ L)]
  exact discreteTopology_span_of_linearIndependent
    ((linearIndependent_real_of_basis L _).map' f (LinearMap.ker_eq_bot.2 hf))

omit [FiniteDimensional ℝ F] in
/-- Let $E$ be a finite-dimensional and $F$ any real inner product space, $L \subseteq E$ a
$\mathbb{Z}$-submodule, and $f : E \to F$ an injective real linear map such that $f(L)$ is discrete.
Then $L$ is discrete. -/
theorem discreteTopology_of_map (L : Submodule ℤ E) (f : E →ₗ[ℝ] F) (hf : Function.Injective f)
    [DiscreteTopology (L.map (f.restrictScalars ℤ))] : DiscreteTopology L := by
  have h : (L.map (f.restrictScalars ℤ)).comap (f.restrictScalars ℤ) = L :=
    Submodule.comap_map_eq_of_injective (f := f.restrictScalars ℤ) hf L
  have := ZLattice.comap_discreteTopology ℝ (L.map (f.restrictScalars ℤ))
    (e := f) f.continuous_of_finiteDimensional hf
  rw [← h]
  exact this

/-- Let $E$ and $F$ be finite-dimensional real inner product spaces, $L \subseteq E$ a discrete
$\mathbb{Z}$-submodule with a $\mathbb{Z}$-basis $(b_i)_{i \in I}$ indexed by a finite set, and
$f : E \to F$ an injective real linear map. Then
$\det f(L) = \sqrt{\det (\langle f(b_i), f(b_j)\rangle)_{i,j}}$, where $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_map_of_injective (L : Submodule ℤ E) [DiscreteTopology L] (f : E →ₗ[ℝ] F)
    (hf : Function.Injective f) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ L) :
    latticeDet (L.map (f.restrictScalars ℤ)) = √(Matrix.gram ℝ (fun i ↦ f (b i))).det := by
  rw [map_eq_span_range L f b]
  exact latticeDet_span ((linearIndependent_real_of_basis L b).map' f (LinearMap.ker_eq_bot.2 hf))

/-- **Invariance under a linear isometry.** Let $E$ and $F$ be finite-dimensional real inner product
spaces and $f : E \to F$ a linear isometry, not necessarily onto. Then $\det f(L) = \det L$ for
every $\mathbb{Z}$-submodule $L \subseteq E$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_map_linearIsometry (L : Submodule ℤ E) (f : E →ₗᵢ[ℝ] F) :
    latticeDet (L.map (f.toLinearMap.restrictScalars ℤ)) = latticeDet L := by
  by_cases h : DiscreteTopology L
  · rw [latticeDet_map_of_injective L f.toLinearMap f.injective (finBasis ℤ L),
      latticeDet_eq_sqrt_det_gram]
    congr 2
    ext i j
    simp [Matrix.gram_apply]
  · have h' : ¬ DiscreteTopology (L.map (f.toLinearMap.restrictScalars ℤ)) := fun h' ↦
      h (discreteTopology_of_map L f.toLinearMap f.injective)
    rw [latticeDet_of_not_discreteTopology h, latticeDet_of_not_discreteTopology h']

/-- **Invariance under an isometric isomorphism.** Let $E$ and $F$ be finite-dimensional real inner
product spaces and $e : E \to F$ a linear isometry onto $F$. Then $\det e(L) = \det L$ for every
$\mathbb{Z}$-submodule $L \subseteq E$, where $\det$ denotes the determinant of a lattice (the
square root of the determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice,
and $0$ for a $\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_map_linearIsometryEquiv (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] F) :
    latticeDet (L.map (e.toLinearMap.restrictScalars ℤ)) = latticeDet L :=
  latticeDet_map_linearIsometry L e.toLinearIsometry

end Map

/-- **Moving a lattice into a subspace.** Let $E$ be a finite-dimensional real inner product space,
$W \subseteq E$ a real subspace, and $L \subseteq W$ a $\mathbb{Z}$-submodule. Then $L$, regarded as
a $\mathbb{Z}$-submodule of the inner product space $W$, has the same determinant as $L$ in $E$,
where $\det$ denotes the determinant of a lattice (the square root of the determinant of the Gram
matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that
is not discrete). -/
theorem latticeDet_comap_subtype (W : Submodule ℝ E) (L : Submodule ℤ E)
    (hL : L ≤ W.restrictScalars ℤ) :
    latticeDet (L.comap (W.subtype.restrictScalars ℤ)) = latticeDet L := by
  have h : (L.comap (W.subtype.restrictScalars ℤ)).map (W.subtype.restrictScalars ℤ) = L :=
    Submodule.map_comap_eq_self fun x hx ↦ LinearMap.mem_range.2 ⟨⟨x, hL hx⟩, rfl⟩
  conv_rhs => rw [← h]
  exact (latticeDet_map_linearIsometry _ W.subtypeₗᵢ).symm

/-- **Scaling.** Let $E$ be a finite-dimensional real inner product space, $L \subseteq E$ a
$\mathbb{Z}$-submodule, and $c \neq 0$ a real number. Then $\det (cL) = |c|^k \det L$, where
$cL = \{cy : y \in L\}$, $k$ is the rank of $L$ as a $\mathbb{Z}$-module, and $\det$ denotes the
determinant of a lattice (the square root of the determinant of the Gram matrix of a
$\mathbb{Z}$-basis); both sides are $0$ when $L$ is not discrete. -/
theorem latticeDet_map_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    latticeDet (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      |c| ^ finrank ℤ L * latticeDet L := by
  have hinj : Function.Injective (c • LinearMap.id : E →ₗ[ℝ] E) := fun x y hxy ↦ by
    simpa [hc] using hxy
  by_cases h : DiscreteTopology L
  · rw [latticeDet_map_of_injective L _ hinj (finBasis ℤ L), latticeDet_eq_sqrt_det_gram]
    have hg : Matrix.gram ℝ (fun i ↦ (c • LinearMap.id : E →ₗ[ℝ] E) (finBasis ℤ L i)) =
        c ^ 2 • Matrix.gram ℝ (fun i ↦ (finBasis ℤ L i : E)) := by
      ext i j
      simp [Matrix.gram_apply, real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hg, Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity),
      show (c ^ 2) ^ finrank ℤ L = (|c| ^ finrank ℤ L) ^ 2 by rw [← sq_abs c]; ring,
      Real.sqrt_sq (by positivity)]
  · have h' : ¬ DiscreteTopology
        (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) := fun h' ↦
      h (discreteTopology_of_map L _ hinj)
    rw [latticeDet_of_not_discreteTopology h, latticeDet_of_not_discreteTopology h', mul_zero]

/-- **Image of a full-rank lattice under a linear map.** Let $E$ be a finite-dimensional real inner
product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule of full rank (its real span is
$E$), and $A : E \to E$ a linear map with $\det A \neq 0$. Then $\det A(L) = |\det A| \det L$, where
$\det$ denotes the determinant of a lattice (the square root of the determinant of the Gram matrix
of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_map_linearMap (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : E →ₗ[ℝ] E) (hA : LinearMap.det A ≠ 0) :
    latticeDet (L.map (A.restrictScalars ℤ)) = |LinearMap.det A| * latticeDet L := by
  have hinj : Function.Injective A :=
    LinearMap.ker_eq_bot.1 (by_contra fun h ↦ hA (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h))
  set b := finBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  rw [latticeDet_map_of_injective L A hinj b, latticeDet_eq_sqrt_det_gram]
  have hM : ∀ j, A (b j) = ∑ i, (LinearMap.toMatrix bR bR A) i j • (b i : E) := by
    intro j
    conv_lhs => rw [← bR.sum_repr (A (b j))]
    simp [LinearMap.toMatrix_apply, bR]
  rw [gram_eq_transpose_mul_mul _ _ _ hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix,
    show LinearMap.det A * (Matrix.gram ℝ fun i ↦ (b i : E)).det * LinearMap.det A =
      LinearMap.det A ^ 2 * (Matrix.gram ℝ fun i ↦ (b i : E)).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- **Image of a full-rank lattice under a linear isomorphism.** Let $E$ be a finite-dimensional
real inner product space, $L \subseteq E$ a discrete $\mathbb{Z}$-submodule of full rank (its real
span is $E$), and $A : E \to E$ an invertible linear map. Then $\det A(L) = |\det A| \det L$, where
$\det$ denotes the determinant of a lattice (the square root of the determinant of the Gram matrix
of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a $\mathbb{Z}$-submodule that is not
discrete). -/
theorem latticeDet_map_linearEquiv (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (A : E ≃ₗ[ℝ] E) :
    latticeDet (L.map ((A : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      |LinearMap.det (A : E →ₗ[ℝ] E)| * latticeDet L :=
  latticeDet_map_linearMap L _ A.isUnit_det'.ne_zero

/-- **Determinant and covolume.** Let $E$ be a finite-dimensional real inner product space, with its
volume measure, and $L \subseteq E$ a discrete $\mathbb{Z}$-submodule of full rank (its real span is
$E$). Then $\det L$ is the covolume of $L$, the volume of a fundamental domain for the action of $L$
on $E$ by translations, where $\det$ denotes the determinant of a lattice (the square root of the
determinant of the Gram matrix of a $\mathbb{Z}$-basis; $1$ for the zero lattice, and $0$ for a
$\mathbb{Z}$-submodule that is not discrete). -/
theorem latticeDet_eq_covolume [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : latticeDet L = ZLattice.covolume L := by
  set b := finBasis ℤ L
  have hr : finrank ℝ E = finrank ℤ L := (ZLattice.rank ℝ L).symm
  let o : OrthonormalBasis (Fin (finrank ℤ L)) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hr)
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [MeasureTheory.measure_congr
      (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis MeasureTheory.volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped]
  have h := ZLattice.covolume_eq_det_mul_measureReal L MeasureTheory.volume b o.toBasis
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_one, mul_one] at h
  rw [latticeDet_eq_sqrt_det_gram, det_gram_eq_det_sq o, Real.sqrt_sq_eq_abs]
  exact Eq.trans rfl h.symm

end MathlibExt.GeometryOfNumbers
