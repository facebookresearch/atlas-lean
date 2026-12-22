/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.GaussianGraphicalModel
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import MathlibExt.LinearAlgebra.Matrix.FischerDeterminant

/-!
# Networked partial correlation

Let `S` be a positive definite covariance matrix with concentration matrix `K = S⁻¹ = (κ_uv)`.
The concentration graph `concentrationGraph S` has an edge `{u, v}` when `κ_uv ≠ 0`. The weight
`pathWeight S p` of a path `p` with vertex set `P` is `(-1)^{|P| + 1} |S_PP| ∏ κ_uv` over the
edges of the path; these are the weights in Jones and West's decomposition of a covariance `σ_xy`
with `x ≠ y` over the paths from `x` to `y`, and `σ_xx` is the weight of the one-vertex path. The
principal minor `|S_PP|` is also `|K_P̄P̄| / |K|` (`det_submatrix_eq_det_inv_compl_div`).

For a single edge `{x, y}` with `R` the other variables, the covariance matrix is written in two
blocks, `S` on `Fin 2 ⊕ κ` with the pair as the coordinates `0, 1` of the first block. Then the
weight of the single-edge path, the networked partial covariance, is the partial covariance
`σ_xy·R` divided by `1 - ρ²`, where `ρ` is the vector correlation between the pair and `R`
(`networkedPartialCovariance_eq`); the vector alienation coefficient `λ = 1 - ρ²` lies in `(0, 1]`.
The networked partial covariance vanishes exactly when the edge is absent, has the sign of the
partial covariance, is at least as large in absolute value, and equals it when the pair is
uncorrelated with `R`; its normalized version, the networked partial correlation, is the partial
correlation `-κ_xy / √(κ_xx κ_yy)` divided by `1 - ρ²`.

## Main definitions

* `concentrationGraph S`: the graph implied by the concentration matrix.
* `pathWeight S p`: the weight of a path.
* `vectorAlienation S`, `vectorCorrelation S`: Hotelling's vector alienation coefficient and
  Rozeboom's vector correlation between the two blocks of coordinates.
* `partialCovariance S`, `networkedPartialCovariance S`, `networkedPartialCorrelation S`.

## Main results

* `pathWeight_nil`, `sum_pathWeight_self`: the one-vertex path has weight `σ_xx`.
* `det_submatrix_eq_det_inv_compl_div`: `|S_PP| = |K_P̄P̄| / |K|`.
* `vectorAlienation_mem_Ioc`: `0 < λ ≤ 1` for a positive definite matrix.
* `pathWeight_cons_nil`: the weight of the single-edge path is the networked partial covariance.
* `networkedPartialCovariance_eq`: Theorem 3.1 of Roverato and Castelo (not read; unverified).
* `networkedPartialCovariance_eq_zero_iff`, `sign_networkedPartialCovariance`,
  `abs_partialCovariance_le_abs_networkedPartialCovariance`,
  `networkedPartialCovariance_eq_of_toBlocks₁₂_eq_zero`, `networkedPartialCorrelation_eq`.

## References

* [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
  analysis of genetic interactions* (Sections 2 and 3)
  (not read; unverified)][roverato2016networked], the arXiv preprint, version 3.
-/

@[expose] public section

open Matrix SimpleGraph Real

namespace MathlibExt.Probability.Statistics.NetworkedPartialCorrelation

open MathlibExt.Probability.Statistics.GaussianGraphicalModel

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The concentration graph.** For a square matrix $\Sigma$ indexed by a finite set $V$, with
inverse $K = \Sigma^{-1} = (\kappa_{uv})$, the concentration graph is the simple graph on $V$ in
which distinct vertices $u$ and $v$ are adjacent when $\kappa_{uv} \ne 0$ or $\kappa_{vu} \ne 0$;
for a symmetric $\Sigma$, when $\kappa_{uv} \ne 0$ (`concentrationGraph_adj`). For a singular
$\Sigma$, Mathlib's inverse is the zero matrix and the graph has no edges. It is the graph that
`Cslib.MachineLearning.GraphicalModels.PoissonMarkovNetwork.markovGraph` assigns to $\Sigma^{-1}$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.1) (not read; unverified)][roverato2016networked],
where a concentration matrix implies every graph containing these edges. -/
noncomputable def concentrationGraph (S : Matrix V V ℝ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => S⁻¹ u v ≠ 0

/-- **Edges of the concentration graph of a symmetric matrix.** Let $\Sigma$ be a symmetric square
matrix indexed by a finite set $V$, with inverse $K = \Sigma^{-1} = (\kappa_{uv})$. Then vertices
$u$ and $v$ are adjacent in the concentration graph if and only if $u \ne v$ and
$\kappa_{uv} \ne 0$.

Source: derived here. -/
theorem concentrationGraph_adj {S : Matrix V V ℝ} (hS : S.IsHermitian) {u v : V} :
    (concentrationGraph S).Adj u v ↔ u ≠ v ∧ S⁻¹ u v ≠ 0 := by
  have h := hS.inv.apply u v
  simp only [star_trivial] at h
  rw [concentrationGraph, fromRel_adj, h, or_self]

/-- **The concentration graph carries the concentration matrix.** For every square matrix
$\Sigma$ indexed by a finite set $V$, the entries $\kappa_{uv}$ of $K = \Sigma^{-1}$ vanish for all
distinct vertices $u, v$ that are not adjacent in the concentration graph.

Source: derived here. -/
theorem isSupportedOn_concentrationGraph (S : Matrix V V ℝ) :
    IsSupportedOn (concentrationGraph S) S⁻¹ := by
  intro u v huv hadj
  by_contra h
  exact hadj ((fromRel_adj _ u v).2 ⟨huv, Or.inl h⟩)

/-- **Path weights.** Let $\Sigma$ be a square matrix indexed by a finite set $V$, with inverse
$K = \Sigma^{-1} = (\kappa_{uv})$, and let $\pi$ be a walk in a simple graph on $V$, with vertex
set $P$. The weight of $\pi$ is

$$w(\pi, \Sigma) = (-1)^{|P| + 1}\, |\Sigma_{PP}| \prod_{(u, v)} \kappa_{uv},$$

where $|\Sigma_{PP}|$ is the determinant of the principal submatrix of $\Sigma$ on $P$ and the
product runs over the consecutive pairs of vertices of $\pi$; for a path these are its edges. For
a singular $\Sigma$, Mathlib's inverse is the zero matrix, so a walk with an edge has weight
$0$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.2, Eq. (1))
(not read; unverified)][roverato2016networked]. -/
noncomputable def pathWeight (S : Matrix V V ℝ) {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    ℝ :=
  (-1) ^ (p.support.toFinset.card + 1) *
    (S.submatrix ((↑) : p.support.toFinset → V) (↑)).det *
    (p.darts.map fun d => S⁻¹ d.toProd.1 d.toProd.2).prod

/-- **The weight of a one-vertex path.** Let $\Sigma = (\sigma_{uv})$ be a square matrix indexed
by a finite set $V$, let $G$ be a simple graph on $V$ and let $x \in V$. The weight
(`pathWeight`) of the one-vertex path $\langle x \rangle$ is $\sigma_{xx}$.

Source: derived here. -/
theorem pathWeight_nil (S : Matrix V V ℝ) (G : SimpleGraph V) (x : V) :
    pathWeight S (Walk.nil : G.Walk x x) = S x x := by
  -- The sign `(-1)^(1 + 1)` is `1`, the minor is the `1 × 1` matrix `(σ_xx)` and the product over
  -- the edges is empty.
  have : Subsingleton (Walk.nil : G.Walk x x).support.toFinset :=
    ⟨fun a b => Subtype.ext <| by
      have ha := a.2
      have hb := b.2
      simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton] at ha hb
      rw [ha, hb]⟩
  rw [pathWeight, det_eq_elem_of_subsingleton _ ⟨x, by simp⟩]
  simp [Walk.support_nil, Walk.darts_nil]

/-- **The covariance decomposition for one variable.** Let $\Sigma = (\sigma_{uv})$ be a square
matrix indexed by a finite set $V$, let $G$ be a simple graph on $V$ and let $x \in V$. Then the
sum of the weights (`pathWeight`) of the paths from $x$ to $x$ in $G$ is $\sigma_{xx}$; the
one-vertex path $\langle x \rangle$ is the only path from $x$ to $x$.

Source: derived here. -/
theorem sum_pathWeight_self (S : Matrix V V ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ p : G.Path x x, pathWeight S p.1 = S x x := by
  rw [Fintype.sum_eq_single Path.nil fun p hp => absurd p.loop_eq hp]
  exact pathWeight_nil S G x

end Graph

/-! ### Two blocks of coordinates -/

section Blocks

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The vector alienation coefficient.** For a square matrix $\Sigma$ indexed by the disjoint
union of finite sets $A$ and $B$, with diagonal blocks $\Sigma_{AA}$ and $\Sigma_{BB}$, the vector
alienation coefficient between $A$ and $B$ is
$\lambda_{A.B} = |\Sigma| / (|\Sigma_{AA}|\, |\Sigma_{BB}|)$. For disjoint subsets $A$ and $B$
of the variables, it is computed from the submatrix of the covariance matrix on $A \cup B$. When
a diagonal block is singular, Lean's convention $t / 0 = 0$ makes it $0$.

Source claims: For a positive definite covariance matrix, Roverato and Castelo state
$\lambda_{A.B} = \prod_i (1 - \varrho_i^2)$ over the canonical correlations $\varrho_i$ between
$X_A$ and $X_B$ (Section 2.3, Eq. (5), citing Mardia, Kent and Bibby and Timm)
(not read; unverified).

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.3) (not read; unverified)][roverato2016networked],
after Hotelling. -/
noncomputable def vectorAlienation (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  S.det / (S.toBlocks₁₁.det * S.toBlocks₂₂.det)

/-- **The vector correlation.** For a square matrix $\Sigma$ indexed by the disjoint union of
finite sets $A$ and $B$, with vector alienation coefficient $\lambda_{A.B}$
(`vectorAlienation`), the vector correlation between $A$ and $B$ is
$\rho_{A.B} = \sqrt{1 - \lambda_{A.B}}$, with the real square root ($\sqrt t = 0$ for $t < 0$).

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.3, Eq. (6))
(not read; unverified)][roverato2016networked], after Rozeboom. -/
noncomputable def vectorCorrelation (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) : ℝ :=
  √(1 - vectorAlienation S)

-- The determinant of a positive definite matrix factors through the Schur complement.
private theorem det_eq_det_toBlocks₂₂_mul {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    S.det = S.toBlocks₂₂.det *
      (S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁).det := by
  have hD : S.toBlocks₂₂.PosDef := hS.submatrix Sum.inr_injective
  let := hD.isUnit.invertible
  conv_lhs => rw [← fromBlocks_toBlocks S]
  rw [det_fromBlocks₂₂, invOf_eq_nonsing_inv]

/-- **The vector alienation coefficient lies in $(0, 1]$.** For a positive definite matrix
$\Sigma$ indexed by the disjoint union of finite sets $A$ and $B$, the vector alienation
coefficient between $A$ and $B$ satisfies $0 < \lambda_{A.B} \le 1$, and the vector correlation
satisfies $1 - \rho_{A.B}^2 = \lambda_{A.B}$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.3, the remark after Eq. (7))
(not read; unverified)][roverato2016networked], which notes that $0 \le \rho < 1$ for positive
definite covariance matrices. -/
theorem vectorAlienation_mem_Ioc {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosDef) :
    vectorAlienation S ∈ Set.Ioc 0 1 ∧ 1 - vectorCorrelation S ^ 2 = vectorAlienation S := by
  -- The upper bound is Fischer's inequality `|Σ| ≤ |Σ_AA| |Σ_BB|`.
  have h11 : 0 < S.toBlocks₁₁.det := (hS.submatrix Sum.inl_injective).det_pos
  have h22 : 0 < S.toBlocks₂₂.det := (hS.submatrix Sum.inr_injective).det_pos
  have hsymm : S.toBlocks₂₁ = S.toBlocks₁₂ᴴ := by
    ext i j
    have := hS.isHermitian.apply (.inr i) (.inl j)
    simp only [star_trivial] at this
    simp only [toBlocks₁₂, toBlocks₂₁, conjTranspose_apply, of_apply, star_trivial]
    exact this.symm
  have hM : (fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₁₂ᴴ S.toBlocks₂₂).PosSemidef := by
    rw [← hsymm, fromBlocks_toBlocks]
    exact hS.posSemidef
  have hF := fischer_det_fromBlocks_le hM
  rw [← hsymm, fromBlocks_toBlocks] at hF
  have hpos : 0 < vectorAlienation S := div_pos hS.det_pos (mul_pos h11 h22)
  have hle : vectorAlienation S ≤ 1 := by
    rw [vectorAlienation, div_le_one (mul_pos h11 h22)]
    exact hF
  refine ⟨⟨hpos, hle⟩, ?_⟩
  rw [vectorCorrelation, sq_sqrt (by linarith)]
  ring

end Blocks

/-! ### Principal minors of the inverse -/

section Minors

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Principal minors of a matrix and of its inverse.** Let $\Sigma$ be a positive definite
matrix indexed by a finite set $V$, with inverse $K = \Sigma^{-1}$, and let $P \subseteq V$ with
complement $\bar P = V \setminus P$. Then $|\Sigma_{PP}| = |K_{\bar P \bar P}| / |K|$, where
$|K_{\emptyset\emptyset}| = 1$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.2, Eq. (2))
(not read; unverified)][roverato2016networked], after Jones and West, stated there for the vertex
sets $P$ of paths; the identity for every $P$ is derived here. -/
theorem det_submatrix_eq_det_inv_compl_div {S : Matrix V V ℝ} (hS : S.PosDef) (P : Finset V) :
    (S.submatrix ((↑) : P → V) (↑)).det =
      (S⁻¹.submatrix ((↑) : (Pᶜ : Finset V) → V) (↑)).det / S⁻¹.det := by
  -- List the variables outside `P` first, those of `P` second.
  let f : {a // a ∉ P} ⊕ {a // a ∈ P} ≃ V := (Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ P))
  let T := S.submatrix f f
  have hT : T.PosDef := hS.submatrix f.injective
  have h22 : T.toBlocks₂₂ = S.submatrix ((↑) : P → V) (↑) := by
    ext i j
    rfl
  have h11 : T⁻¹.toBlocks₁₁ = S⁻¹.submatrix ((↑) : {a // a ∉ P} → V) (↑) := by
    rw [inv_submatrix_equiv]
    ext i j
    rfl
  set C := T.toBlocks₁₁ - T.toBlocks₁₂ * T.toBlocks₂₂⁻¹ * T.toBlocks₂₁ with hCdef
  have hX : (T⁻¹.toBlocks₁₁).PosDef := hT.inv.submatrix Sum.inl_injective
  have hdetX : (T⁻¹.toBlocks₁₁).det = C.det⁻¹ := by
    have hXC : (T⁻¹.toBlocks₁₁)⁻¹ = C := inv_toBlocks₁₁_inv hT
    rw [← hXC, det_nonsing_inv, Ring.inverse_eq_inv, inv_inv]
  have hC : 0 < C.det := by
    have := hX.det_pos
    rw [hdetX] at this
    exact inv_pos.mp this
  have hdetT : T.det = T.toBlocks₂₂.det * C.det := det_eq_det_toBlocks₂₂_mul hT
  have hTS : T.det = S.det := det_submatrix_equiv_self f S
  have hcompl : (S⁻¹.submatrix ((↑) : (Pᶜ : Finset V) → V) (↑)).det =
      (T⁻¹.toBlocks₁₁).det := by
    rw [← det_submatrix_equiv_self
      (Equiv.subtypeEquivRight fun x => Finset.mem_compl (s := P) (a := x)) (T⁻¹.toBlocks₁₁), h11]
    rfl
  rw [hcompl, hdetX, det_nonsing_inv, Ring.inverse_eq_inv, ← hTS, hdetT, h22]
  field_simp

end Minors

/-! ### A pair of variables and the rest -/

section Pair

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Partial covariance of a pair given the other variables.** For a square matrix $\Sigma$
indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and $1$ of the first block,
the partial covariance $\sigma_{xy \cdot R}$ is the $(x, y)$ entry of
$\Sigma_{PP \cdot R} = \Sigma_{PP} - \Sigma_{PR} \Sigma_{RR}^{-1} \Sigma_{RP}$, $P = \{x, y\}$.
For a singular $\Sigma_{RR}$, Mathlib's inverse is the zero matrix and this is $\sigma_{xy}$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 2.1) (not read; unverified)][roverato2016networked]. -/
noncomputable def partialCovariance (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) : ℝ :=
  (S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁) 0 1

/-- **The networked partial covariance.** For a square matrix $\Sigma$ indexed by
$\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and $1$ of the first block and
$K = \Sigma^{-1}$, the networked partial covariance is the weight
$\omega_{xy \cdot (R)} = -|\Sigma_{PP}|\, \kappa_{xy}$ of the single-edge path
$\langle x, y \rangle$, $P = \{x, y\}$ (`pathWeight_cons_nil`). For a singular $\Sigma$,
Mathlib's inverse is the zero matrix and this is $0$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to
the analysis of genetic interactions* (Section 3) (not read; unverified)][roverato2016networked]. -/
noncomputable def networkedPartialCovariance (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) : ℝ :=
  -(S.toBlocks₁₁.det * S⁻¹ (.inl 0) (.inl 1))

/-- **The networked partial correlation.** For a square matrix $\Sigma$ indexed by
$\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and $1$ of the first block, the networked
partial correlation is
$\psi_{xy \cdot (R)} = \omega_{xy \cdot (R)} / \sqrt{\sigma_{xx \cdot R}\, \sigma_{yy \cdot R}}$,
where $\omega_{xy \cdot (R)}$ is the networked partial covariance and $\sigma_{xx \cdot R}$,
$\sigma_{yy \cdot R}$ are the diagonal entries of
$\Sigma_{PP \cdot R} = \Sigma_{PP} - \Sigma_{PR} \Sigma_{RR}^{-1} \Sigma_{RP}$, $P = \{x, y\}$.
It has the form of the partial correlation `partialCorrelation`, with $\omega_{xy \cdot (R)}$ in
place of $\sigma_{xy \cdot R}$. With the real square root ($\sqrt t = 0$ for $t < 0$) and Lean's
convention $t / 0 = 0$, it is $0$ when $\sigma_{xx \cdot R}\, \sigma_{yy \cdot R} \le 0$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, Eq. (9))
(not read; unverified)][roverato2016networked]. -/
noncomputable def networkedPartialCorrelation (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) : ℝ :=
  let C := S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁
  networkedPartialCovariance S / √(C 0 0 * C 1 1)

/-- **The weight of a single-edge path.** Let $\Sigma$ be a square matrix indexed by
$\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and $1$ of the first block, and let
$G$ be a simple graph in which $x$ and $y$ are adjacent. Then the weight of the single-edge path
$\langle x, y \rangle$ (`pathWeight`) is the networked partial covariance
$-|\Sigma_{PP}|\, \kappa_{xy}$, $P = \{x, y\}$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to
the analysis of genetic interactions* (Section 3 and the proof of Theorem 3.1 in Appendix
A) (not read; unverified)][roverato2016networked]. -/
theorem pathWeight_cons_nil (S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ)
    {G : SimpleGraph (Fin 2 ⊕ κ)} (h : G.Adj (.inl 0) (.inl 1)) :
    pathWeight S (Walk.cons h Walk.nil) = networkedPartialCovariance S := by
  have hP : (Walk.cons h Walk.nil).support.toFinset = {Sum.inl 0, Sum.inl 1} := by
    simp [Walk.support_cons, Walk.support_nil]
  -- The two vertices of the edge, listed as the first block.
  let e : Fin 2 ≃ (Walk.cons h Walk.nil).support.toFinset :=
    Equiv.ofBijective (fun i => ⟨Sum.inl i, by rw [hP]; fin_cases i <;> simp⟩) ⟨by
      intro i j hij
      simpa using congrArg Subtype.val hij, by
      rintro ⟨v, hv⟩
      rw [hP] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩⟩
  have hdet : (S.submatrix ((↑) : (Walk.cons h Walk.nil).support.toFinset → _) (↑)).det =
      S.toBlocks₁₁.det := by
    rw [← det_submatrix_equiv_self e]
    rfl
  have hcard : (Walk.cons h Walk.nil).support.toFinset.card = 2 := by
    rw [hP]
    simp
  rw [pathWeight, hdet, hcard, networkedPartialCovariance]
  simp only [Walk.darts_cons, Walk.darts_nil, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  ring

-- The Schur complement, its determinant and the vector alienation coefficient, in terms of the
-- first diagonal block `A` of the concentration matrix.
private theorem schur_facts {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ} (hS : S.PosDef) :
    let C := S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁
    let A := S⁻¹.toBlocks₁₁
    0 < A.det ∧ C.det = A.det⁻¹ ∧ C 0 1 = -A 0 1 / A.det ∧
      vectorAlienation S = C.det / S.toBlocks₁₁.det := by
  intro C A
  have hA : A.PosDef := hS.inv.submatrix Sum.inl_injective
  have hd : 0 < A.det := hA.det_pos
  have hCA : C = A⁻¹ := (inv_toBlocks₁₁_inv hS).symm
  have hD : 0 < S.toBlocks₂₂.det := (hS.submatrix Sum.inr_injective).det_pos
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [hCA, det_nonsing_inv, Ring.inverse_eq_inv]
  · have he : A⁻¹ = A.det⁻¹ • !![A 1 1, -A 0 1; -A 1 0, A 0 0] := by
      rw [inv_def, Ring.inverse_eq_inv, adjugate_fin_two]
    rw [hCA, he]
    simp only [Matrix.smul_apply, smul_eq_mul, of_apply, cons_val_zero, cons_val_one]
    field_simp
  · rw [vectorAlienation, det_eq_det_toBlocks₂₂_mul hS]
    field_simp
    rfl

/-- **The networked partial covariance as an inflated partial covariance.** Let $\Sigma$ be a
positive definite matrix indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and
$1$ of the first block. Then the networked partial covariance, the weight of the single-edge
path $\langle x, y \rangle$, is

$$\omega_{xy \cdot (R)} = \frac{\sigma_{xy \cdot R}}{1 - \rho^2_{\{x, y\}.R}},$$

where $\sigma_{xy \cdot R}$ is the partial covariance of $x$ and $y$ given $R$ and
$\rho_{\{x, y\}.R}$ is the vector correlation between $\{x, y\}$ and $R$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, Theorem 3.1, Eq. (8))
(not read; unverified)][roverato2016networked], stated there for the pairs $\{x, y\}$ that are edges
of a graph implied by $\Sigma^{-1}$; the statement for every pair is derived here. -/
theorem networkedPartialCovariance_eq {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ} (hS : S.PosDef) :
    networkedPartialCovariance S = partialCovariance S / (1 - vectorCorrelation S ^ 2) := by
  obtain ⟨hd, hdetC, h01, hlam⟩ := schur_facts hS
  rw [(vectorAlienation_mem_Ioc hS).2, hlam, hdetC, networkedPartialCovariance, partialCovariance,
    h01]
  have h11 : 0 < S.toBlocks₁₁.det := (hS.submatrix Sum.inl_injective).det_pos
  change -(S.toBlocks₁₁.det * S⁻¹.toBlocks₁₁ 0 1) = _
  field_simp

/-- **The networked partial covariance vanishes exactly on missing edges.** For a positive
definite matrix $\Sigma$ indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and
$1$ of the first block, the networked partial covariance $\omega_{xy \cdot (R)}$ is $0$ if and
only if $x$ and $y$ are not adjacent in the concentration graph of $\Sigma$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, after Theorem 3.1)
(not read; unverified)][roverato2016networked], which states that it vanishes when the edge is
missing; the converse is derived here. -/
theorem networkedPartialCovariance_eq_zero_iff {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ}
    (hS : S.PosDef) :
    networkedPartialCovariance S = 0 ↔ ¬ (concentrationGraph S).Adj (.inl 0) (.inl 1) := by
  have h11 : 0 < S.toBlocks₁₁.det := (hS.submatrix Sum.inl_injective).det_pos
  have hsym := hS.inv.isHermitian.apply (.inl 0) (.inl 1)
  simp only [star_trivial] at hsym
  rw [concentrationGraph, fromRel_adj, networkedPartialCovariance, neg_eq_zero,
    mul_eq_zero, hsym]
  simp [h11.ne']

/-- **The networked partial covariance has the sign of the partial covariance.** For a positive
definite matrix $\Sigma$ indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and
$1$ of the first block, the networked partial covariance $\omega_{xy \cdot (R)}$ and the partial
covariance $\sigma_{xy \cdot R}$ have the same sign ($-1$, $0$ or $1$).

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, after Theorem 3.1)
(not read; unverified)][roverato2016networked]. -/
theorem sign_networkedPartialCovariance {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ}
    (hS : S.PosDef) :
    SignType.sign (networkedPartialCovariance S) = SignType.sign (partialCovariance S) := by
  obtain ⟨⟨hpos, -⟩, hρ⟩ := vectorAlienation_mem_Ioc hS
  rw [networkedPartialCovariance_eq hS, hρ, div_eq_mul_inv, sign_mul,
    sign_pos (inv_pos.2 hpos), mul_one]

/-- **The networked partial covariance is at least the partial covariance in absolute value.**
For a positive definite matrix $\Sigma$ indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the
coordinates $0$ and $1$ of the first block,
$|\sigma_{xy \cdot R}| \le |\omega_{xy \cdot (R)}|$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, after Theorem 3.1)
(not read; unverified)][roverato2016networked]. -/
theorem abs_partialCovariance_le_abs_networkedPartialCovariance
    {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ} (hS : S.PosDef) :
    |partialCovariance S| ≤ |networkedPartialCovariance S| := by
  obtain ⟨⟨hpos, hle⟩, hρ⟩ := vectorAlienation_mem_Ioc hS
  rw [networkedPartialCovariance_eq hS, hρ, abs_div, abs_of_pos hpos]
  exact le_div_self (abs_nonneg _) hpos hle

/-- **A pair uncorrelated with the rest.** Let $\Sigma$ be a positive definite matrix indexed by
$\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and $1$ of the first block, such that
$\Sigma_{PR} = 0$ for $P = \{x, y\}$: the pair is uncorrelated with the other variables. Then the
vector correlation between $\{x, y\}$ and $R$ is $0$ and the networked partial covariance equals
the partial covariance, $\omega_{xy \cdot (R)} = \sigma_{xy \cdot R}$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to the
analysis of genetic interactions* (Section 3, item (b) after Theorem 3.1)
(not read; unverified)][roverato2016networked], stated there for a pair disconnected from the rest
of the graph. -/
theorem networkedPartialCovariance_eq_of_toBlocks₁₂_eq_zero
    {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ} (hS : S.PosDef) (h : S.toBlocks₁₂ = 0) :
    vectorCorrelation S = 0 ∧ networkedPartialCovariance S = partialCovariance S := by
  have h11 : 0 < S.toBlocks₁₁.det := (hS.submatrix Sum.inl_injective).det_pos
  have h22 : 0 < S.toBlocks₂₂.det := (hS.submatrix Sum.inr_injective).det_pos
  have hlam : vectorAlienation S = 1 := by
    rw [vectorAlienation, ← fromBlocks_toBlocks S, h, det_fromBlocks_zero₁₂]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₂]
    field_simp
  have hρ : vectorCorrelation S = 0 := by
    rw [vectorCorrelation, hlam, sub_self, sqrt_zero]
  refine ⟨hρ, ?_⟩
  rw [networkedPartialCovariance_eq hS, hρ]
  simp

/-- **The networked partial correlation as an inflated partial correlation.** For a positive
definite matrix $\Sigma$ indexed by $\{x, y\} \sqcup R$, with $x$ and $y$ the coordinates $0$ and
$1$ of the first block and $K = \Sigma^{-1} = (\kappa_{uv})$, the networked partial correlation
is

$$\psi_{xy \cdot (R)} = \frac{\rho_{xy \cdot R}}{1 - \rho^2_{\{x, y\}.R}},$$

where $\rho_{xy \cdot R}$ is the partial correlation of $x$ and $y$ given $R$ (`partialCorrelation`;
it is $-\kappa_{xy} / \sqrt{\kappa_{xx}\, \kappa_{yy}}$ by `partialCorrelation_eq`) and
$\rho_{\{x, y\}.R}$ is the vector correlation between $\{x, y\}$ and $R$.

Source: [A. Roverato and R. Castelo, *The networked partial correlation and its application to
the analysis of genetic interactions* (Section 3, Eq. (9), and Section 2.3, Eq.
(4)) (not read; unverified)][roverato2016networked]. -/
theorem networkedPartialCorrelation_eq {S : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ}
    (hS : S.PosDef) :
    networkedPartialCorrelation S = partialCorrelation S / (1 - vectorCorrelation S ^ 2) := by
  rw [networkedPartialCorrelation, networkedPartialCovariance_eq hS, partialCorrelation,
    partialCovariance]
  ring

end Pair

end MathlibExt.Probability.Statistics.NetworkedPartialCorrelation
