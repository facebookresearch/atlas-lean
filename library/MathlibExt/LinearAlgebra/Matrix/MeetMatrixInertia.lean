/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import MathlibExt.LinearAlgebra.Matrix.SylvesterInertia
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-!
# Meet matrices on finite semilattices

Recovering a function from its Möbius weights expresses its meet matrix as a diagonal
congruence by the poset zeta matrix. A linear extension makes the latter triangular with
diagonal one. Sylvester's law then counts signs of eigenvalues, not the eigenvalues themselves.
-/

open Matrix Finset

namespace Matrix.MeetMatrix

/-- **Meet matrix of a real function on a meet-semilattice.**

Its entry at row $x$ and column $y$ is $f(x\wedge y)$.

Source: P. Ilmonen and V. Kaarnioja, *Generalized eigenvalue problems for meet and join
matrices on semilattices*, Linear Algebra and its Applications 536 (2018), 250–273,
[DOI](https://doi.org/10.1016/j.laa.2017.09.023), read in
[arXiv:1705.05169v2, §§2.1 and 2.3](https://arxiv.org/pdf/1705.05169v2#page=2), pp. 2–4.
The paper indexes a finite subset of a nonempty ambient poset and permits complex data. The
entry formula on the whole index type, with real data and no nonemptiness condition, is
defined here. -/
@[expose] public def ofFunction {P : Type*} [SemilatticeInf P] (f : P → ℝ) : Matrix P P ℝ :=
  fun x y ↦ f (x ⊓ y)

/-- **Möbius weight of a real function at an element of a finite poset.**

Sum $\mu(u,x)f(u)$ over $u\le x$, using the Möbius function of the indexing poset itself.

Source: P. Ilmonen and V. Kaarnioja, *Generalized eigenvalue problems for meet and join
matrices on semilattices*, Linear Algebra and its Applications 536 (2018), 250–273,
[DOI](https://doi.org/10.1016/j.laa.2017.09.023), read in
[arXiv:1705.05169v2, §2.3, (2), p. 4](https://arxiv.org/pdf/1705.05169v2#page=4).
This is the intrinsic transform when the index set is the entire finite poset, not the grouped
weights from a larger ambient poset. -/
@[expose] public noncomputable def mobiusWeight {P : Type*} [Fintype P] [PartialOrder P]
    [DecidableEq P] [DecidableLE P] [LocallyFiniteOrder P] (f : P → ℝ) (x : P) : ℝ :=
  ∑ u with u ≤ x, IncidenceAlgebra.mu ℝ u x * f u

private noncomputable abbrev Z (P : Type*) [PartialOrder P] [DecidableLE P] : Matrix P P ℝ :=
  fun x u ↦ IncidenceAlgebra.zeta ℝ u x

/- Summing the Möbius weights over the elements below `x` recovers `f x`. -/
private theorem recover {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P] [DecidableLE P]
    [LocallyFiniteOrder P] (f : P → ℝ) (x : P) : (∑ u with u ≤ x, mobiusWeight f u) = f x := by
  calc
    _ = ∑ v, ∑ u ∈ Icc v x, IncidenceAlgebra.mu ℝ v u * f v := by
      unfold mobiusWeight
      apply sum_comm'
      intro u v
      simp [and_comm]
    _ = f x := by simp [← sum_mul, IncidenceAlgebra.sum_Icc_mu_right, ite_mul]

/- The zeta matrix of a finite partial order has determinant one. -/
private theorem zeta_det (P : Type*) [Fintype P] [PartialOrder P] [DecidableLE P] [DecidableEq P] :
    (Z P).det = 1 := by
  let : Fintype (LinearExtension P) := ‹Fintype P›
  let : DecidableEq (LinearExtension P) := ‹DecidableEq P›
  let M : Matrix (LinearExtension P) (LinearExtension P) ℝ := Z P
  have hM : M.IsLowerTriangular := by
    intro i j hij
    exact IncidenceAlgebra.apply_eq_zero_of_not_le
      (fun h ↦ hij.not_ge ((toLinearExtension (α := P)).monotone h)) _
  exact (Matrix.det_of_isLowerTriangular M hM).trans
    (Finset.prod_eq_one fun i _ ↦ IncidenceAlgebra.zeta_of_le (le_refl (α := P) i))

/- A matrix congruent to a real diagonal matrix has as many positive, negative and zero
 eigenvalues, counted with multiplicity, as there are diagonal entries of the respective signs. -/
private theorem counts_of_zdz {P : Type*} [Fintype P] [DecidableEq P] {A : Matrix P P ℝ}
    (hA : A.IsHermitian) (w : P → ℝ) (E : Matrix P P ℝ) (hE : IsUnit E.det)
    (hAE : A = E * diagonal w * E.transpose) :
    (univ.filter (fun i => 0 < hA.eigenvalues i)).card = (univ.filter (fun i => 0 < w i)).card ∧
    (univ.filter (fun i => hA.eigenvalues i < 0)).card = (univ.filter (fun i => w i < 0)).card ∧
    (univ.filter (fun i => hA.eigenvalues i = 0)).card = (univ.filter (fun i => w i = 0)).card := by
  have hD := isHermitian_diagonal w
  obtain ⟨hpos, hneg, hzero⟩ := MetaMathlibExt.sylvester_law_of_inertia hD hA E.transpose
    (by simpa only [det_transpose] using hE) (by simpa only [transpose_transpose] using hAE)
  have hroots : univ.val.map hD.eigenvalues = univ.val.map w := calc
    _ = (diagonal w).charpoly.roots := hD.roots_charpoly_eq_eigenvalues.symm
    _ = _ := by
      rw [charpoly_diagonal, Polynomial.roots_prod]
      · simp
      · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hcount (p : ℝ → Prop) [DecidablePred p] :
      (univ.filter (fun i => p (hD.eigenvalues i))).card =
        (univ.filter (fun i => p (w i))).card := by
    simpa only [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map,
      Function.comp_def] using congrArg (fun s : Multiset ℝ => (s.filter p).card) hroots
  exact ⟨hpos.symm.trans (hcount (0 < ·)), hneg.symm.trans (hcount (· < 0)),
    hzero.symm.trans (hcount (· = 0))⟩

private theorem factor {P : Type*} [Fintype P] [SemilatticeInf P]
    [DecidableEq P] [DecidableLE P] [LocallyFiniteOrder P] (f : P → ℝ) :
    ofFunction f = Z P * diagonal (mobiusWeight f) * (Z P)ᵀ := by
  ext x y
  rw [Matrix.mul_apply]
  change f (x ⊓ y) = _
  rw [← recover f (x ⊓ y), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Z, IncidenceAlgebra.zeta_apply,
    le_inf_iff]
  by_cases hx : u ≤ x <;> by_cases hy : u ≤ y <;> simp [hx, hy]

private theorem meet_hermitian {P : Type*} [SemilatticeInf P] (f : P → ℝ) :
    (ofFunction f).IsHermitian := by
  ext x y
  simp [ofFunction, Matrix.conjTranspose_apply, inf_comm]

/-- **Zeta factorization and determinant of a meet matrix.**

For a finite meet-semilattice, let $M_{xy}=f(x\wedge y)$ and $Z_{xu}=1$ if $u\le x$, zero
otherwise. Then $M=Z\operatorname{diag}(g)Z^T$, where $g$ is the Möbius transform of $f$.
One has $\det Z=1$ and $\det M=\prod_x g(x)$; zero weights are allowed.

Source: P. Ilmonen and V. Kaarnioja, *Generalized eigenvalue problems for meet and join
matrices on semilattices*, Linear Algebra and its Applications 536 (2018), 250–273,
[DOI](https://doi.org/10.1016/j.laa.2017.09.023), read in
[arXiv:1705.05169v2, Proposition 2.1, (1)–(2), p. 4](https://arxiv.org/pdf/1705.05169v2#page=4).
They state the factorization for a finite meet-closed subset of a locally finite meet-semilattice
with least element, referring to B. V. R. Bhat [16, Theorem 12], not consulted here. We take
the indexing semilattice itself and real data. The determinant conclusion without a prescribed
enumeration, including the empty case, is proved here. -/
public theorem factorization_det {P : Type*} [Fintype P] [SemilatticeInf P] [DecidableEq P]
    [DecidableLE P] [LocallyFiniteOrder P] (f : P → ℝ) :
    let E : Matrix P P ℝ := fun x u ↦ IncidenceAlgebra.zeta ℝ u x
    ofFunction f = E * diagonal (mobiusWeight f) * E.transpose ∧
      E.det = 1 ∧ (ofFunction f).det = ∏ x, mobiusWeight f x := by
  refine ⟨factor f, zeta_det P, ?_⟩
  rw [factor f, det_mul, det_mul, det_transpose, zeta_det, det_diagonal, one_mul, mul_one]

/-- **The inertia of a meet matrix is the sign count of its Möbius weights.**

Count the positive, negative and zero eigenvalues of the real symmetric meet matrix with
multiplicity. Each count equals the number of Möbius weights of the same sign. Congruence
does not assert equality of the eigenvalues and the weights as multisets.

Source: P. Ilmonen and V. Kaarnioja, *Generalized eigenvalue problems for meet and join
matrices on semilattices*, Linear Algebra and its Applications 536 (2018), 250–273,
[DOI](https://doi.org/10.1016/j.laa.2017.09.023), read in
[arXiv:1705.05169v2](https://arxiv.org/pdf/1705.05169v2#page=4), Proposition 2.1, p. 4,
which refers to B. V. R. Bhat [16, Theorem 12], not consulted here. Remark 2.2 records the
definiteness criteria. The full three inertia counts, including singular matrices and the
empty case, are proved here. -/
public theorem inertia {P : Type*} [Fintype P] [SemilatticeInf P] [DecidableEq P]
    [DecidableLE P] [LocallyFiniteOrder P] (f : P → ℝ) :
    let hM : (ofFunction f).IsHermitian := by
      ext x y
      simp [ofFunction, Matrix.conjTranspose_apply, inf_comm]
    let g := mobiusWeight f
    (univ.filter (fun x ↦ 0 < hM.eigenvalues x)).card = (univ.filter (fun x ↦ 0 < g x)).card ∧
      (univ.filter (fun x ↦ hM.eigenvalues x < 0)).card = (univ.filter (fun x ↦ g x < 0)).card ∧
      (univ.filter (fun x ↦ hM.eigenvalues x = 0)).card = (univ.filter (fun x ↦ g x = 0)).card := by
  exact counts_of_zdz (meet_hermitian f) (mobiusWeight f) (Z P)
    (by rw [zeta_det]; exact isUnit_one) (factor f)

end Matrix.MeetMatrix
