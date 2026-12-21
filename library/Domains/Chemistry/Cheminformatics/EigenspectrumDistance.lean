/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Cheminformatics.CoulombMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.GetD
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import MathlibExt.Analysis.InnerProductSpace.HoffmanWielandt

/-!
# Eigenspectrum distance between molecules

Rupp, Tkatchenko, Müller and von Lilienfeld compare two molecules through the eigenvalues of their
Coulomb matrices: each list of eigenvalues is sorted by decreasing absolute value, the
shorter list is padded with zeros, and the distance is the Euclidean distance between the two
lists. This file defines that distance for real square matrices indexed by any finite types, with
a rule for eigenvalues of equal absolute value (the larger value first), and proves its basic
properties.

The spectrum of a matrix `M` is the multiset `M.charpoly.roots` of real roots of its
characteristic polynomial, with multiplicity. For a real symmetric matrix, such as a Coulomb
matrix, it is the multiset of its eigenvalues (`magnitudeSortedSpectrum_of_isSymm`); for every
real square matrix its elements are the real eigenvalues of `Matrix.toLin' M`
(`mem_magnitudeSortedSpectrum_iff`). No choice of eigenvectors enters the definitions.

## Main definitions

* `MagnitudeOrder`: decreasing absolute value, ties broken by decreasing value.
* `magnitudeSortedSpectrum M`: the spectrum of `M` as a list sorted by `MagnitudeOrder`.
* `eigenspectrumDistance M M'`: the Euclidean distance between the two sorted spectra, each
  padded with zeros to length `max n n'`.

## Main results

* `eq_magnitudeSortedSpectrum_iff`: the sorted spectrum is the only list of the spectrum sorted
  by `MagnitudeOrder`; `crossing_two_orders`: without the tie rule there are two such lists.
* `eigenspectrumDistance_pseudometric`: nonnegativity, `d M M = 0`, symmetry and the triangle
  inequality, for matrices of any sizes.
* `eigenspectrumDistance_submatrix`, `eigenspectrumDistance_coulombMatrix`: invariance under
  relabelling, and under isometries applied to the nuclear positions.
* `eigenspectrumDistance_eq_zero_of_roots_eq`: matrices with the same spectrum are at distance
  zero.
* `continuousWithinAt_eigenspectrumDistance_of_nodup`,
  `continuousWithinAt_eigenspectrumDistance_of_posDef`: continuity within the real symmetric
  matrices where the absolute values of the eigenvalues are pairwise distinct, and at positive
  definite matrices; `continuousAt_eigenspectrumDistance_coulombMatrix`: continuity in the
  charges and pairwise distinct positions at every configuration whose Coulomb matrix is of one of
  these two kinds.
* `magnitudeSortedSpectrum_crossing`, `not_continuousWithinAt_eigenspectrumDistance_crossing`,
  `not_continuousAt_eigenspectrumDistance_coulombMatrix`: for one explicit family $M_b$ of real
  symmetric $3 \times 3$ matrices with diagonal entries $a > 0$, in which two eigenvalues of
  opposite sign cross in absolute value at $b = a/\sqrt 2$, two coordinates of the sorted spectrum
  swap there and the distance is not continuous; for $0 < b < 3a$ the matrix $M_b$ is the Coulomb
  matrix of three equal charges at the vertices of an isosceles triangle, so the distance is not
  continuous in the nuclear positions either.
* `coulombMatrix_equilateral`: weakly coupled equilateral configurations of three equal charges
  have a repeated positive eigenvalue and are points of continuity.

## Implementation notes

The continuity proofs apply the Hoffman–Wielandt inequality for Hermitian matrices
(`MathlibExt.Analysis.InnerProductSpace.HoffmanWielandtWanted.hoffman_wielandt_hermitian`) to the
complexifications of real symmetric matrices: the eigenvalues in decreasing order then depend
continuously on the matrix, and where the absolute values are pairwise distinct, or all
eigenvalues are positive, one permutation sorts the eigenvalues of every nearby symmetric matrix
by `MagnitudeOrder`.

## References

* [M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von Lilienfeld, *Fast and Accurate Modeling
  of Molecular Atomization Energies with Machine Learning* (p. 2, the paragraph after
  Eq. (1))][rupp2011fast]
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.EigenspectrumDistance

open Matrix Polynomial Filter Topology

/-- **Order by decreasing absolute value, ties by decreasing value.** For real numbers $a$ and
$b$, $a$ comes no later than $b$ in this order when $|b| < |a|$, or when $|a| = |b|$ and
$b \le a$.

Source: introduced here, for the eigenvalue order of [M. Rupp, A. Tkatchenko, K.-R. Müller and
O. A. von Lilienfeld, *Fast and Accurate Modeling of Molecular Atomization Energies with Machine
Learning* (p. 2, the paragraph after Eq. (1))][rupp2011fast], which is stated there as sorting by
decreasing absolute value, with no rule for equal absolute values. -/
def MagnitudeOrder (a b : ℝ) : Prop := |b| < |a| ∨ |a| = |b| ∧ b ≤ a

noncomputable instance instDecidableRelMagnitudeOrder : DecidableRel MagnitudeOrder :=
  Classical.decRel _

instance instIsTransMagnitudeOrder : IsTrans ℝ MagnitudeOrder where
  trans a b c hab hbc := by
    rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with k | ⟨k, k'⟩
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨h.trans k, k'.trans h'⟩

instance instAntisymmMagnitudeOrder : Std.Antisymm MagnitudeOrder where
  antisymm a b hab hba := by
    rcases hab with h | ⟨h, h'⟩ <;> rcases hba with k | ⟨k, k'⟩
    · exact absurd (h.trans k) (lt_irrefl _)
    · exact absurd h (by rw [k]; exact lt_irrefl _)
    · exact absurd k (by rw [h]; exact lt_irrefl _)
    · exact le_antisymm k' h'

instance instTotalMagnitudeOrder : Std.Total MagnitudeOrder where
  total a b := by
    rcases lt_trichotomy |a| |b| with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases le_total a b with k | k
      · exact Or.inr (Or.inr ⟨h.symm, k⟩)
      · exact Or.inl (Or.inr ⟨h, k⟩)
    · exact Or.inl (Or.inl h)

variable {ι κ μ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

/-- **Magnitude-sorted spectrum of a real square matrix.** For a real square matrix $M$ indexed
by a finite type, the list of the real roots of its characteristic polynomial $\det(X I - M)$,
each repeated as often as its multiplicity, sorted by decreasing absolute value and, among
roots of equal absolute value, by decreasing value.

Source: introduced here, for the eigenvalue lists of [M. Rupp, A. Tkatchenko, K.-R. Müller and
O. A. von Lilienfeld, *Fast and Accurate Modeling of Molecular Atomization Energies with Machine
Learning* (p. 2, the paragraph after Eq. (1))][rupp2011fast], which are defined there for Coulomb
matrices, with the eigenvalues sorted by decreasing absolute value and no rule for equal absolute
values. -/
noncomputable def magnitudeSortedSpectrum (M : Matrix ι ι ℝ) : List ℝ :=
  M.charpoly.roots.sort MagnitudeOrder

/-- **Eigenspectrum distance.** For real square matrices $M$ and $M'$ indexed by finite types
with $n$ and $n'$ elements, let $N = \max(n, n')$, and let
$\epsilon = (\epsilon_1, \dots, \epsilon_N)$ and $\epsilon' = (\epsilon'_1, \dots, \epsilon'_N)$
be the lists of the real roots of the characteristic polynomials of $M$ and $M'$, each root
repeated as often as its multiplicity, sorted by decreasing absolute value and, among roots of
equal absolute value, by decreasing value, each list padded with zeros to length $N$.
Then

$$d(M, M') = \sqrt{\sum_{I = 1}^{N} (\epsilon_I - \epsilon'_I)^2}.$$

Source: introduced here, for the distance of [M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von
Lilienfeld, *Fast and Accurate Modeling of Molecular Atomization Energies with Machine Learning*
(p. 2, the paragraph after Eq. (1))][rupp2011fast], which is defined there between the Coulomb
matrices of two molecules, with their eigenvalues sorted by decreasing absolute value, no rule for
equal absolute values, and the shorter eigenvalue list padded with zeros. -/
noncomputable def eigenspectrumDistance (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) : ℝ :=
  √(∑ I ∈ Finset.range (max (Fintype.card ι) (Fintype.card κ)),
    ((magnitudeSortedSpectrum M).getD I 0 - (magnitudeSortedSpectrum M').getD I 0) ^ 2)

@[simp]
theorem coe_magnitudeSortedSpectrum (M : Matrix ι ι ℝ) :
    (magnitudeSortedSpectrum M : Multiset ℝ) = M.charpoly.roots :=
  Multiset.sort_eq _ _

theorem pairwise_magnitudeSortedSpectrum (M : Matrix ι ι ℝ) :
    (magnitudeSortedSpectrum M).Pairwise MagnitudeOrder :=
  Multiset.pairwise_sort _ _

/-- **The tie rule determines the sorted spectrum.** For a real square matrix $M$ indexed by a
finite type and a list $\ell = (\ell_1, \dots, \ell_k)$ of real numbers, $\ell$ is the
magnitude-sorted spectrum of $M$ if and only if $\ell$ lists the real roots of the characteristic
polynomial of $M$, each as often as its multiplicity, and for all $i < j$ either
$|\ell_j| < |\ell_i|$, or $|\ell_i| = |\ell_j|$ and $\ell_j \le \ell_i$. Here the magnitude-sorted
spectrum of a real square matrix is the list of the real roots of its characteristic polynomial,
each repeated as often as its multiplicity, sorted by decreasing absolute value, ties broken by
decreasing value.

Source: derived here. -/
theorem eq_magnitudeSortedSpectrum_iff {M : Matrix ι ι ℝ} {l : List ℝ} :
    l = magnitudeSortedSpectrum M ↔
      (l : Multiset ℝ) = M.charpoly.roots ∧ l.Pairwise MagnitudeOrder := by
  constructor
  · rintro rfl
    exact ⟨coe_magnitudeSortedSpectrum M, pairwise_magnitudeSortedSpectrum M⟩
  · rintro ⟨hl, hp⟩
    refine List.Perm.eq_of_pairwise' hp (pairwise_magnitudeSortedSpectrum M) ?_
    rw [← Multiset.coe_eq_coe, hl, coe_magnitudeSortedSpectrum]

theorem length_magnitudeSortedSpectrum_le (M : Matrix ι ι ℝ) :
    (magnitudeSortedSpectrum M).length ≤ Fintype.card ι := by
  rw [magnitudeSortedSpectrum, Multiset.length_sort]
  exact (Polynomial.card_roots' _).trans (charpoly_natDegree_eq_dim M).le

theorem length_magnitudeSortedSpectrum {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (magnitudeSortedSpectrum M).length = Fintype.card ι := by
  rw [magnitudeSortedSpectrum, Multiset.length_sort,
    (isHermitian_iff_isSymm.mpr hM).roots_charpoly_eq_eigenvalues]
  simp

/-- **The entries are the real eigenvalues.** For a real square matrix $M$ indexed by a finite type
$\iota$ and a real number $x$, $x$ occurs in the magnitude-sorted spectrum of $M$ if and only if $x$
is an eigenvalue of the linear map $v \mapsto M v$ of $\mathbb{R}^\iota$. Here the magnitude-sorted
spectrum of a real square matrix is the list of the real roots of its characteristic polynomial,
each repeated as often as its multiplicity, sorted by decreasing absolute value, ties broken by
decreasing value.

Source: derived here. -/
theorem mem_magnitudeSortedSpectrum_iff {M : Matrix ι ι ℝ} {x : ℝ} :
    x ∈ magnitudeSortedSpectrum M ↔ Module.End.HasEigenvalue (Matrix.toLin' M) x := by
  rw [magnitudeSortedSpectrum, Multiset.mem_sort, Polynomial.mem_roots (charpoly_monic M).ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']

/-- **The sorted spectrum of a real symmetric matrix.** Let $M$ be a real symmetric matrix indexed
by a finite type $\iota$ with $n$ elements, and let $(\lambda_i)_{i \in \iota}$ be the eigenvalues
of $M$ attached to the orthonormal eigenbasis $(v_i)_{i \in \iota}$ that the spectral theorem gives,
so that $M v_i = \lambda_i v_i$. Then the magnitude-sorted spectrum of $M$ has exactly $n$ entries,
and every real number occurs in it as often as it occurs among the $\lambda_i$. Here the
magnitude-sorted spectrum of a real square matrix is the list of the real roots of its
characteristic polynomial, each repeated as often as its multiplicity, sorted by decreasing absolute
value, ties broken by decreasing value.

Source: derived here. -/
theorem magnitudeSortedSpectrum_of_isSymm {M : Matrix ι ι ℝ} (hM : M.IsSymm) :
    (magnitudeSortedSpectrum M).length = Fintype.card ι ∧
      (magnitudeSortedSpectrum M : Multiset ℝ) =
        Multiset.map (isHermitian_iff_isSymm.mpr hM).eigenvalues Finset.univ.val := by
  refine ⟨length_magnitudeSortedSpectrum hM, ?_⟩
  rw [coe_magnitudeSortedSpectrum, (isHermitian_iff_isSymm.mpr hM).roots_charpoly_eq_eigenvalues,
    RCLike.ofReal_real_eq_id, Function.id_comp]

theorem getD_magnitudeSortedSpectrum_of_le (M : Matrix ι ι ℝ) {I : ℕ}
    (hI : Fintype.card ι ≤ I) : (magnitudeSortedSpectrum M).getD I 0 = 0 :=
  List.getD_eq_default _ _ ((length_magnitudeSortedSpectrum_le M).trans hI)

theorem eigenspectrumDistance_eq_sqrt_sum (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) {N : ℕ}
    (hN : max (Fintype.card ι) (Fintype.card κ) ≤ N) :
    eigenspectrumDistance M M' = √(∑ I ∈ Finset.range N,
      ((magnitudeSortedSpectrum M).getD I 0 - (magnitudeSortedSpectrum M').getD I 0) ^ 2) := by
  rw [eigenspectrumDistance]
  congr 1
  refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun I _ hI => ?_
  simp only [Finset.mem_range, not_lt, max_le_iff] at hI
  rw [getD_magnitudeSortedSpectrum_of_le M hI.1, getD_magnitudeSortedSpectrum_of_le M' hI.2]
  simp

/-- The spectrum padded with zeros, as a point of Euclidean space. -/
private noncomputable def padded (M : Matrix ι ι ℝ) (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun I => (magnitudeSortedSpectrum M).getD I 0

private theorem eigenspectrumDistance_eq_dist (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) {N : ℕ}
    (hN : max (Fintype.card ι) (Fintype.card κ) ≤ N) :
    eigenspectrumDistance M M' = dist (padded M N) (padded M' N) := by
  rw [eigenspectrumDistance_eq_sqrt_sum M M' hN, EuclideanSpace.dist_eq, Finset.sum_range]
  simp [padded, Real.dist_eq, sq_abs]

theorem eigenspectrumDistance_nonneg (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) :
    0 ≤ eigenspectrumDistance M M' :=
  Real.sqrt_nonneg _

@[simp]
theorem eigenspectrumDistance_self (M : Matrix ι ι ℝ) : eigenspectrumDistance M M = 0 := by
  simp [eigenspectrumDistance]

theorem eigenspectrumDistance_comm (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) :
    eigenspectrumDistance M M' = eigenspectrumDistance M' M := by
  unfold eigenspectrumDistance
  rw [max_comm]
  congr 1
  exact Finset.sum_congr rfl fun I _ => by ring

theorem eigenspectrumDistance_triangle (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ)
    (M'' : Matrix μ μ ℝ) :
    eigenspectrumDistance M M'' ≤ eigenspectrumDistance M M' + eigenspectrumDistance M' M'' := by
  set N := max (Fintype.card ι) (max (Fintype.card κ) (Fintype.card μ))
  rw [eigenspectrumDistance_eq_dist M M'' (N := N) (by omega),
    eigenspectrumDistance_eq_dist M M' (N := N) (by omega),
    eigenspectrumDistance_eq_dist M' M'' (N := N) (by omega)]
  exact dist_triangle _ _ _

/-- **The eigenspectrum distance is a pseudometric.** For real square matrices $M$, $M'$ and $M''$
indexed by finite types, $d(M, M') \ge 0$, $d(M, M) = 0$, $d(M, M') = d(M', M)$ and
$d(M, M'') \le d(M, M') + d(M', M'')$. Here the magnitude-sorted spectrum of a real square matrix is
the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, sorted by decreasing absolute value, ties broken by decreasing value, and $d(A, B)$ is
the eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean distance between their
magnitude-sorted spectra, each padded with zeros to the larger of the two sizes.

Source: derived here. -/
theorem eigenspectrumDistance_pseudometric (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ)
    (M'' : Matrix μ μ ℝ) :
    0 ≤ eigenspectrumDistance M M' ∧ eigenspectrumDistance M M = 0 ∧
      eigenspectrumDistance M M' = eigenspectrumDistance M' M ∧
      eigenspectrumDistance M M'' ≤ eigenspectrumDistance M M' + eigenspectrumDistance M' M'' :=
  ⟨eigenspectrumDistance_nonneg M M', eigenspectrumDistance_self M, eigenspectrumDistance_comm M M',
    eigenspectrumDistance_triangle M M' M''⟩

theorem magnitudeSortedSpectrum_submatrix (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    magnitudeSortedSpectrum (M.submatrix e e) = magnitudeSortedSpectrum M := by
  have h : (M.submatrix e e).charpoly = M.charpoly := by
    simpa [reindex_apply] using charpoly_reindex e.symm M
  rw [magnitudeSortedSpectrum, h, magnitudeSortedSpectrum]

/-- **Invariance under relabelling.** For real square matrices $M$ and $M'$ indexed by finite types
$\iota$ and $\kappa$, and bijections $e : \iota' \to \iota$ and $e' : \kappa' \to \kappa$ from
finite types, the relabelled matrices $\tilde M = (M_{e(i) e(j)})_{i, j \in \iota'}$ and
$\tilde M' = (M'_{e'(k) e'(l)})_{k, l \in \kappa'}$ satisfy $d(\tilde M, \tilde M') = d(M, M')$.
Here the magnitude-sorted spectrum of a real square matrix is the list of the real roots of its
characteristic polynomial, each repeated as often as its multiplicity, sorted by decreasing absolute
value, ties broken by decreasing value, and $d(A, B)$ is the eigenspectrum distance of real square
matrices $A$ and $B$, the Euclidean distance between their magnitude-sorted spectra, each padded
with zeros to the larger of the two sizes.

Source: derived here. -/
theorem eigenspectrumDistance_submatrix (M : Matrix ι ι ℝ) (M' : Matrix κ κ ℝ) (e : ι' ≃ ι)
    (e' : κ' ≃ κ) :
    eigenspectrumDistance (M.submatrix e e) (M'.submatrix e' e') =
      eigenspectrumDistance M M' := by
  rw [eigenspectrumDistance, eigenspectrumDistance, magnitudeSortedSpectrum_submatrix,
    magnitudeSortedSpectrum_submatrix, Fintype.card_congr e, Fintype.card_congr e']

/-- **Equal spectra are at distance zero.** If the characteristic polynomials of real square
matrices $M$ and $M'$, indexed by finite types, have the same real roots with the same
multiplicities, then $d(M, M') = 0$, whether or not $M = M'$. Here the magnitude-sorted spectrum of
a real square matrix is the list of the real roots of its characteristic polynomial, each repeated
as often as its multiplicity, sorted by decreasing absolute value, ties broken by decreasing value,
and $d(A, B)$ is the eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean
distance between their magnitude-sorted spectra, each padded with zeros to the larger of the two
sizes.

Source: derived here. -/
theorem eigenspectrumDistance_eq_zero_of_roots_eq {M : Matrix ι ι ℝ} {M' : Matrix κ κ ℝ}
    (h : M.charpoly.roots = M'.charpoly.roots) : eigenspectrumDistance M M' = 0 := by
  simp [eigenspectrumDistance, magnitudeSortedSpectrum, h]

theorem magnitudeOrder_of_le_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    MagnitudeOrder a b := by
  rcases hab.lt_or_eq with h | h
  · exact Or.inl (by rw [abs_of_nonneg hb, abs_of_nonneg (hb.trans hab)]; exact h)
  · exact Or.inr ⟨by rw [h], hab⟩

theorem magnitudeSortedSpectrum_eq_sort_ge {M : Matrix ι ι ℝ}
    (h : ∀ x ∈ M.charpoly.roots, 0 ≤ x) :
    magnitudeSortedSpectrum M = M.charpoly.roots.sort (· ≥ ·) := by
  symm
  rw [eq_magnitudeSortedSpectrum_iff]
  refine ⟨Multiset.sort_eq _ _, ?_⟩
  refine (Multiset.pairwise_sort M.charpoly.roots (· ≥ ·)).imp_of_mem fun {a b} _ hb hab => ?_
  exact magnitudeOrder_of_le_of_nonneg (h b ((Multiset.mem_sort _).mp hb)) hab

section Continuity

variable {n : ℕ}

private theorem isHermitian_map_ofReal {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (A.map (algebraMap ℝ ℂ)).IsHermitian :=
  (isHermitian_iff_isSymm.mpr hA).map _ fun x => by simp

/-- The eigenvalues of a real symmetric matrix in decreasing order, through its
complexification. -/
private noncomputable def hwEig {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) : Fin n → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_map_ofReal hA)).eigenvalues
    finrank_euclideanSpace_fin

private theorem hwEig_antitone {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Antitone (hwEig hA) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

private theorem map_hwEig {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    Multiset.map (hwEig hA) Finset.univ.val = A.charpoly.roots := by
  have hH := isHermitian_map_ofReal hA
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  apply Multiset.map_injective Complex.ofReal_injective
  have h1 := hT.roots_charpoly_eq_eigenvalues finrank_euclideanSpace_fin
  have h2 := hT.roots_charpoly_eq_eigenvalues finrank_euclideanSpace
  have h3 := hH.roots_charpoly_eq_eigenvalues₀
  have h4 := charpoly_map A (algebraMap ℝ ℂ)
  have h5 := (isHermitian_iff_isSymm.mpr hA).splits_charpoly.roots_map (algebraMap ℝ ℂ)
  rw [Multiset.map_map]
  calc Multiset.map (Complex.ofReal ∘ hwEig hA) Finset.univ.val
      = (toEuclideanLin (A.map (algebraMap ℝ ℂ))).charpoly.roots := h1.symm
    _ = (A.map (algebraMap ℝ ℂ)).charpoly.roots := h2.trans h3.symm
    _ = Multiset.map Complex.ofReal A.charpoly.roots := by rw [h4, h5]; rfl

private theorem hw_real {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ∑ i, (hwEig hA i - hwEig hB i) ^ 2 ≤ ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  have h := MathlibExt.Analysis.InnerProductSpace.HoffmanWielandtWanted.hoffman_wielandt_hermitian
    _ _ (isHermitian_map_ofReal hA) (isHermitian_map_ofReal hB)
  simp only at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp [← Complex.ofReal_sub, Complex.normSq_ofReal, sq]

/-- An eigenvalue of a real matrix near a real symmetric one, with value `0` off the
symmetric matrices. -/
private noncomputable def eigAt (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if h : A.IsSymm then hwEig h k else 0

private theorem eigAt_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (k : Fin n) :
    eigAt k A = hwEig hA k := by
  simp [eigAt, hA]

private theorem tendsto_frobenius (M : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun A : Matrix (Fin n) (Fin n) ℝ => √(∑ i, ∑ j, (A i j - M i j) ^ 2)) (𝓝 M)
      (𝓝 0) := by
  have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => √(∑ i, ∑ j, (A i j - M i j) ^ 2)) :=
    by fun_prop
  simpa using hc.tendsto M

private theorem tendsto_eigAt {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (k : Fin n) :
    Tendsto (eigAt k) (𝓝[{A | A.IsSymm}] M) (𝓝 (hwEig hM k)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    ((tendsto_frobenius M).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with A hA
  rw [eigAt_of_isSymm hA, Real.dist_eq]
  apply Real.abs_le_sqrt
  calc (hwEig hA k - hwEig hM k) ^ 2 ≤ ∑ i, (hwEig hA i - hwEig hM i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (hwEig hA i - hwEig hM i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    _ ≤ _ := hw_real hA hM

private theorem magnitudeSortedSpectrum_eq_ofFn {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (π : Equiv.Perm (Fin n))
    (h : ∀ ⦃i j : Fin n⦄, i < j → MagnitudeOrder (hwEig hA (π i)) (hwEig hA (π j))) :
    magnitudeSortedSpectrum A = List.ofFn (hwEig hA ∘ π) := by
  symm
  rw [eq_magnitudeSortedSpectrum_iff, List.pairwise_ofFn]
  refine ⟨?_, h⟩
  rw [← map_hwEig hA, ← Fin.univ_val_map, ← Multiset.map_map, Multiset.map_univ_val_equiv]

private theorem eigenspectrumDistance_le_of_sorted {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm) (π : Equiv.Perm (Fin n))
    (hπA : ∀ ⦃i j : Fin n⦄, i < j → MagnitudeOrder (hwEig hA (π i)) (hwEig hA (π j)))
    (hπM : ∀ ⦃i j : Fin n⦄, i < j → MagnitudeOrder (hwEig hM (π i)) (hwEig hM (π j))) :
    eigenspectrumDistance A M ≤ √(∑ i, ∑ j, (A i j - M i j) ^ 2) := by
  rw [eigenspectrumDistance, magnitudeSortedSpectrum_eq_ofFn hA π hπA,
    magnitudeSortedSpectrum_eq_ofFn hM π hπM, max_self, Fintype.card_fin, Finset.sum_range]
  refine Real.sqrt_le_sqrt (le_of_eq_of_le ?_ (hw_real hA hM))
  rw [← Equiv.sum_comp π (fun i => (hwEig hA i - hwEig hM i) ^ 2)]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp

private theorem continuousWithinAt_of_eventually_sorted {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (π : Equiv.Perm (Fin n))
    (hπM : ∀ ⦃i j : Fin n⦄, i < j → MagnitudeOrder (hwEig hM (π i)) (hwEig hM (π j)))
    (hev : ∀ᶠ A in 𝓝[{A | A.IsSymm}] M,
      ∀ ⦃i j : Fin n⦄, i < j → MagnitudeOrder (eigAt (π i) A) (eigAt (π j) A))
    (M' : Matrix κ κ ℝ) :
    ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm} M := by
  have h0 : Tendsto (fun A => eigenspectrumDistance A M) (𝓝[{A | A.IsSymm}] M) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun A => eigenspectrumDistance_nonneg A M) ?_
      ((tendsto_frobenius M).mono_left nhdsWithin_le_nhds)
    filter_upwards [hev, self_mem_nhdsWithin] with A hA' hA
    simp only [eigAt_of_isSymm hA] at hA'
    exact eigenspectrumDistance_le_of_sorted hA hM π hA' hπM
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun A => dist_nonneg) (fun A => ?_) h0
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · linarith [eigenspectrumDistance_triangle A M M']
  · linarith [eigenspectrumDistance_triangle M A M', eigenspectrumDistance_comm M A]

/-- **Continuity where the eigenvalue magnitudes are strictly separated.** Let $M$ be a real
symmetric $n \times n$ matrix whose eigenvalues, counted with multiplicity, have pairwise distinct
absolute values. Then for every real square matrix $M'$ indexed by a finite type, the function
$A \mapsto d(A, M')$ on real $n \times n$ matrices is continuous at $M$ within the set of real
symmetric $n \times n$ matrices. Here the magnitude-sorted spectrum of a real square matrix is the
list of the real roots of its characteristic polynomial, each repeated as often as its multiplicity,
sorted by decreasing absolute value, ties broken by decreasing value, and $d(A, B)$ is the
eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean distance between their
magnitude-sorted spectra, each padded with zeros to the larger of the two sizes.

Source: [M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von Lilienfeld, *Fast and Accurate Modeling
of Molecular Atomization Energies with Machine Learning* (p. 2, criterion (iv) in the paragraph
after Eq. (1))][rupp2011fast] asserts that its distance varies continuously when the nuclear
charges or the distances between the atoms change slightly, without a condition on the eigenvalues;
the statement above is derived here. -/
theorem continuousWithinAt_eigenspectrumDistance_of_nodup {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsSymm) (hgap : (M.charpoly.roots.map (|·|)).Nodup) (M' : Matrix κ κ ℝ) :
    ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm} M := by
  have hinj : Function.Injective fun i => |hwEig hM i| := by
    rw [← map_hwEig hM, Multiset.map_map] at hgap
    exact fun x y h => (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hgap x
      (Finset.mem_univ_val x) y (Finset.mem_univ_val y) h
  set π := Tuple.sortDesc fun i => |hwEig hM i|
  have hanti := Tuple.antitone_sortDesc fun i => |hwEig hM i|
  have hstrict : ∀ ⦃i j : Fin n⦄, i < j → |hwEig hM (π j)| < |hwEig hM (π i)| :=
    fun i j hij => lt_of_le_of_ne (hanti hij.le) fun h => hij.ne' (π.injective (hinj h))
  refine continuousWithinAt_of_eventually_sorted hM π (fun i j hij => Or.inl (hstrict hij)) ?_ M'
  have hev : ∀ i j : Fin n, ∀ᶠ A in 𝓝[{A | A.IsSymm}] M,
      i < j → |eigAt (π j) A| < |eigAt (π i) A| := by
    intro i j
    by_cases hij : i < j
    · filter_upwards [((tendsto_eigAt hM (π j)).abs).eventually_lt
        ((tendsto_eigAt hM (π i)).abs) (hstrict hij)] with A hA _ using hA
    · exact Eventually.of_forall fun A h => absurd h hij
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j => hev i j]
    with A hA i j hij
  exact Or.inl (hA i j hij)

/-- **Positive definite matrices.** Let $M$ be a real symmetric $n \times n$ matrix with
$x^\top M x > 0$ for every nonzero $x \in \mathbb{R}^n$. Then the magnitude-sorted spectrum of $M$
is the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, in non-increasing order, and for every real square matrix $M'$ indexed by a finite
type, the function $A \mapsto d(A, M')$ on real $n \times n$ matrices is continuous at $M$ within
the set of real symmetric $n \times n$ matrices, whether or not $M$ has repeated eigenvalues. Here
the magnitude-sorted spectrum of a real square matrix is the list of the real roots of its
characteristic polynomial, each repeated as often as its multiplicity, sorted by decreasing absolute
value, ties broken by decreasing value, and $d(A, B)$ is the eigenspectrum distance of real square
matrices $A$ and $B$, the Euclidean distance between their magnitude-sorted spectra, each padded
with zeros to the larger of the two sizes.

Source: derived here. -/
theorem continuousWithinAt_eigenspectrumDistance_of_posDef {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (M' : Matrix κ κ ℝ) :
    magnitudeSortedSpectrum M = M.charpoly.roots.sort (· ≥ ·) ∧
      ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm} M := by
  have hroots : ∀ x ∈ M.charpoly.roots, 0 < x := by
    intro x hx
    rw [hM.isHermitian.roots_charpoly_eq_eigenvalues] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hM.eigenvalues_pos i
  refine ⟨magnitudeSortedSpectrum_eq_sort_ge fun x hx => (hroots x hx).le, ?_⟩
  have hMs : M.IsSymm := hM.isHermitian.isSymm
  have hpos : ∀ k, 0 < hwEig hMs k := fun k =>
    hroots _ (by rw [← map_hwEig hMs]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val k))
  refine continuousWithinAt_of_eventually_sorted hMs (Equiv.refl _)
    (fun i j hij => magnitudeOrder_of_le_of_nonneg (hpos j).le (hwEig_antitone hMs hij.le)) ?_
    M'
  filter_upwards [eventually_all.mpr fun k => (tendsto_eigAt hMs k).eventually_const_lt (hpos k),
    self_mem_nhdsWithin] with A hA hAs i j hij
  simp only [Equiv.refl_apply, eigAt_of_isSymm hAs] at hA ⊢
  exact magnitudeOrder_of_le_of_nonneg (hA j).le (hwEig_antitone hAs hij.le)

end Continuity

section Crossing

private theorem pairwise_three {R : ℝ → ℝ → Prop} {x y z : ℝ} (hxy : R x y) (hxz : R x z)
    (hyz : R y z) : [x, y, z].Pairwise R := by
  simp [hxy, hxz, hyz]

private theorem isSymm_crossing (a b : ℝ) :
    (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).IsSymm :=
  Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl

private theorem charpoly_crossing (a b : ℝ) :
    (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
      (X - C (-(a / 2))) * (X - C (7 * a / 4 + √(9 * a ^ 2 / 16 + 2 * b ^ 2))) *
        (X - C (7 * a / 4 - √(9 * a ^ 2 / 16 + 2 * b ^ 2))) := by
  have hr : √(9 * a ^ 2 / 16 + 2 * b ^ 2) ^ 2 = 9 * a ^ 2 / 16 + 2 * b ^ 2 :=
    Real.sq_sqrt (by positivity)
  refine Polynomial.funext fun t => ?_
  rw [eval_charpoly, det_fin_three]
  simp [Matrix.scalar_apply]
  linear_combination (t + a / 2) * hr

private theorem roots_crossing (a b : ℝ) :
    (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.roots =
      ↑[-(a / 2), 7 * a / 4 + √(9 * a ^ 2 / 16 + 2 * b ^ 2),
        7 * a / 4 - √(9 * a ^ 2 / 16 + 2 * b ^ 2)] := by
  rw [charpoly_crossing, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  · rfl
  all_goals first
    | exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    | exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)

private theorem div_sqrt_two_sq (a : ℝ) : (a / √2) ^ 2 = a ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem div_sqrt_two_lt {a : ℝ} (ha : 0 < a) : a / √2 < 3 * a / 2 := by
  have h1 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

private theorem sqrt_crossing_ge (a b : ℝ) (ha : 0 ≤ a) :
    3 * a / 4 ≤ √(9 * a ^ 2 / 16 + 2 * b ^ 2) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith [sq_nonneg b]

private theorem sqrt_crossing_center {a : ℝ} (ha : 0 ≤ a) :
    √(9 * a ^ 2 / 16 + 2 * (a / √2) ^ 2) = 5 * a / 4 := by
  rw [div_sqrt_two_sq, show 9 * a ^ 2 / 16 + 2 * (a ^ 2 / 2) = (5 * a / 4) ^ 2 by ring]
  exact Real.sqrt_sq (by positivity)

/-- **An opposite-sign eigenvalue crossing swaps two coordinates of the sorted spectrum.** For
$a > 0$ and real $b$, let $M_b$ be the real symmetric $3 \times 3$ matrix with every diagonal entry
$a$, the entries $3a/2$ in positions $(1,2)$ and $(2,1)$, and the entries $b$ in positions $(1,3)$,
$(3,1)$, $(2,3)$ and $(3,2)$, and let
$\lambda_\pm(b) = \tfrac{7a}{4} \pm \sqrt{\tfrac{9a^2}{16} + 2b^2}$. Then the magnitude-sorted
spectrum of $M_{a/\sqrt 2}$ is $(3a, a/2, -a/2)$; for $0 \le b < a/\sqrt 2$ that of $M_b$ is
$(\lambda_+(b), \lambda_-(b), -a/2)$, and for $a/\sqrt 2 < b < 3a/2$ it is
$(\lambda_+(b), -a/2, \lambda_-(b))$. Here the magnitude-sorted spectrum of a real square matrix is
the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, sorted by decreasing absolute value, ties broken by decreasing value.

Source: derived here. -/
theorem magnitudeSortedSpectrum_crossing {a : ℝ} (ha : 0 < a) :
    magnitudeSortedSpectrum
        !![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] =
        [3 * a, a / 2, -(a / 2)] ∧
      (∀ b : ℝ, 0 ≤ b → b < a / √2 →
        magnitudeSortedSpectrum !![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] =
          [7 * a / 4 + √(9 * a ^ 2 / 16 + 2 * b ^ 2), 7 * a / 4 - √(9 * a ^ 2 / 16 + 2 * b ^ 2),
            -(a / 2)]) ∧
      (∀ b : ℝ, a / √2 < b → b < 3 * a / 2 →
        magnitudeSortedSpectrum !![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] =
          [7 * a / 4 + √(9 * a ^ 2 / 16 + 2 * b ^ 2), -(a / 2),
            7 * a / 4 - √(9 * a ^ 2 / 16 + 2 * b ^ 2)]) := by
  have hb₀ : 0 < a / √2 := by positivity
  refine ⟨?_, fun b hb hb' => ?_, fun b hb hb' => ?_⟩
  · symm
    rw [eq_magnitudeSortedSpectrum_iff, roots_crossing, sqrt_crossing_center ha.le,
      show 7 * a / 4 + 5 * a / 4 = 3 * a by ring, show 7 * a / 4 - 5 * a / 4 = a / 2 by ring]
    refine ⟨Multiset.coe_eq_coe.mpr ?_, pairwise_three ?_ ?_ ?_⟩
    · exact List.perm_append_comm (l₁ := [3 * a, a / 2]) (l₂ := [-(a / 2)])
    · exact Or.inl (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; linarith)
    · refine Or.inl ?_
      rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      linarith
    · exact Or.inr ⟨(abs_neg _).symm, by linarith⟩
  · set r := √(9 * a ^ 2 / 16 + 2 * b ^ 2)
    have hr : r < 5 * a / 4 := by
      rw [Real.sqrt_lt' (by positivity)]
      have h := pow_lt_pow_left₀ hb' hb two_ne_zero
      rw [div_sqrt_two_sq] at h
      nlinarith
    have hr0 : 3 * a / 4 ≤ r := sqrt_crossing_ge a b ha.le
    symm
    rw [eq_magnitudeSortedSpectrum_iff, roots_crossing]
    refine ⟨Multiset.coe_eq_coe.mpr ?_, pairwise_three ?_ ?_ ?_⟩
    · exact (List.Perm.cons _ (List.Perm.swap (-(a / 2)) _ [])).trans
        (List.Perm.swap (-(a / 2)) _ [_])
    · exact Or.inl (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
    · exact Or.inl (by rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
    · exact Or.inl (by rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
  · set r := √(9 * a ^ 2 / 16 + 2 * b ^ 2)
    have hr : 5 * a / 4 < r := by
      rw [Real.lt_sqrt (by positivity)]
      have h := pow_lt_pow_left₀ hb hb₀.le two_ne_zero
      rw [div_sqrt_two_sq] at h
      nlinarith
    have hr' : r < 9 * a / 4 := by
      rw [Real.sqrt_lt' (by positivity)]
      have h := pow_lt_pow_left₀ hb' (hb₀.trans hb).le two_ne_zero
      nlinarith
    symm
    rw [eq_magnitudeSortedSpectrum_iff, roots_crossing]
    refine ⟨Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _), pairwise_three ?_ ?_ ?_⟩
    · exact Or.inl (by rw [abs_neg, abs_of_pos (by positivity), abs_of_pos (by linarith)]; linarith)
    · refine Or.inl ?_
      rw [abs_of_pos (show 0 < 7 * a / 4 + r by linarith), abs_lt]
      constructor <;> linarith
    · refine Or.inl ?_
      rw [abs_neg, abs_of_pos (show 0 < a / 2 by positivity), abs_lt]
      constructor <;> linarith

/-- **The eigenspectrum distance is discontinuous at an opposite-sign crossing.** For $a > 0$ and
real $b$, let $M_b$ be the real symmetric $3 \times 3$ matrix with every diagonal entry $a$, the
entries $3a/2$ in positions $(1,2)$ and $(2,1)$, and the entries $b$ in positions $(1,3)$, $(3,1)$,
$(2,3)$ and $(3,2)$. Then $d(M_b, M_{a/\sqrt 2}) \ge a$ for every $b$ with $a/\sqrt 2 < b < 3a/2$,
and the function $A \mapsto d(A, M_{a/\sqrt 2})$ on real $3 \times 3$ matrices is not continuous at
$M_{a/\sqrt 2}$ within the set of real symmetric $3 \times 3$ matrices. Here the magnitude-sorted
spectrum of a real square matrix is the list of the real roots of its characteristic polynomial,
each repeated as often as its multiplicity, sorted by decreasing absolute value, ties broken by
decreasing value, and $d(A, B)$ is the eigenspectrum distance of real square matrices $A$ and $B$,
the Euclidean distance between their magnitude-sorted spectra, each padded with zeros to the larger
of the two sizes.

Source: derived here. -/
theorem not_continuousWithinAt_eigenspectrumDistance_crossing {a : ℝ} (ha : 0 < a) :
    (∀ b : ℝ, a / √2 < b → b < 3 * a / 2 →
      a ≤ eigenspectrumDistance (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] :
          Matrix (Fin 3) (Fin 3) ℝ)
        (!![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] :
          Matrix (Fin 3) (Fin 3) ℝ)) ∧
      ¬ ContinuousWithinAt (fun A : Matrix (Fin 3) (Fin 3) ℝ => eigenspectrumDistance A
          (!![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] :
            Matrix (Fin 3) (Fin 3) ℝ))
        {A | A.IsSymm} !![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] := by
  obtain ⟨h0, -, h2⟩ := magnitudeSortedSpectrum_crossing ha
  have hbound : ∀ b : ℝ, a / √2 < b → b < 3 * a / 2 →
      a ≤ eigenspectrumDistance (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] :
          Matrix (Fin 3) (Fin 3) ℝ)
        (!![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] :
          Matrix (Fin 3) (Fin 3) ℝ) := by
    intro b hb hb'
    rw [eigenspectrumDistance, h2 b hb hb', h0, Real.le_sqrt ha.le (by positivity)]
    simp only [Fintype.card_fin, max_self, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    nlinarith [sq_nonneg (7 * a / 4 + √(9 * a ^ 2 / 16 + 2 * b ^ 2) - 3 * a),
      sq_nonneg (7 * a / 4 - √(9 * a ^ 2 / 16 + 2 * b ^ 2) - -(a / 2))]
  refine ⟨hbound, fun hcont => ?_⟩
  have hγ : Continuous fun b : ℝ =>
      (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ) := by
    fun_prop
  have h := (ContinuousWithinAt.comp (x := a / √2) (s := Set.Ioi (a / √2))
    (f := fun b : ℝ => (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ))
    hcont hγ.continuousWithinAt fun b _ => isSymm_crossing a b).tendsto
  simp only [Function.comp_def, eigenspectrumDistance_self] at h
  have hev : ∀ᶠ b in 𝓝[>] (a / √2), a ≤ eigenspectrumDistance
      (!![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ)
      (!![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (div_sqrt_two_lt ha)] with b hb using hbound b hb.1 hb.2
  have := ge_of_tendsto h hev
  linarith

/-- **Without the tie rule the order of the spectrum is not determined.** For $a > 0$, let $M$ be
the real symmetric $3 \times 3$ matrix with every diagonal entry $a$, the entries $3a/2$ in
positions $(1,2)$ and $(2,1)$, and the entries $a/\sqrt 2$ in positions $(1,3)$, $(3,1)$, $(2,3)$
and $(3,2)$. The real roots of its characteristic polynomial, counted with multiplicity, are $3a$,
$a/2$ and $-a/2$; both $(3a, a/2, -a/2)$ and $(3a, -a/2, a/2)$ list them in order of non-increasing
absolute value; the magnitude-sorted spectrum of $M$ is $(3a, a/2, -a/2)$; and the two lists are at
Euclidean distance $a\sqrt 2$ from each other. Here the magnitude-sorted spectrum of a real square
matrix is the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, sorted by decreasing absolute value, ties broken by decreasing value.

Source: derived here. -/
theorem crossing_two_orders {a : ℝ} (ha : 0 < a) :
    (!![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] :
        Matrix (Fin 3) (Fin 3) ℝ).charpoly.roots = ↑[3 * a, a / 2, -(a / 2)] ∧
      (↑[3 * a, -(a / 2), a / 2] : Multiset ℝ) = ↑[3 * a, a / 2, -(a / 2)] ∧
      [3 * a, a / 2, -(a / 2)].Pairwise (fun x y => |y| ≤ |x|) ∧
      [3 * a, -(a / 2), a / 2].Pairwise (fun x y => |y| ≤ |x|) ∧
      magnitudeSortedSpectrum
          !![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] =
        [3 * a, a / 2, -(a / 2)] ∧
      √((3 * a - 3 * a) ^ 2 + (a / 2 - -(a / 2)) ^ 2 + (-(a / 2) - a / 2) ^ 2) = a * √2 := by
  have h0 := (magnitudeSortedSpectrum_crossing ha).1
  refine ⟨by rw [← h0, coe_magnitudeSortedSpectrum], Multiset.coe_eq_coe.mpr
    (List.Perm.cons _ (List.Perm.swap _ _ _)), ?_, ?_, h0, ?_⟩
  · have h1 : |a / 2| = a / 2 := abs_of_pos (by positivity)
    have h2 : |3 * a| = 3 * a := abs_of_pos (by positivity)
    refine pairwise_three ?_ ?_ ?_ <;> simp only [abs_neg, h1, h2] <;> linarith
  · have h1 : |a / 2| = a / 2 := abs_of_pos (by positivity)
    have h2 : |3 * a| = 3 * a := abs_of_pos (by positivity)
    refine pairwise_three ?_ ?_ ?_ <;> simp only [abs_neg, h1, h2] <;> linarith
  · rw [show (3 * a - 3 * a) ^ 2 + (a / 2 - -(a / 2)) ^ 2 + (-(a / 2) - a / 2) ^ 2 =
      a ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-- For `0 < b < a`, the matrix with diagonal `a` and off-diagonal `b` is positive definite, its
sorted spectrum is `[a + 2 * b, a - b, a - b]`, and the distance to any fixed matrix is continuous
there within the symmetric matrices. -/
private theorem equilateral_posDef {a b : ℝ} (hb : 0 < b) (hba : b < a) (M' : Matrix κ κ ℝ) :
    (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).PosDef ∧
      magnitudeSortedSpectrum !![a, b, b; b, a, b; b, b, a] = [a + 2 * b, a - b, a - b] ∧
      ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm}
        !![a, b, b; b, a, b; b, b, a] := by
  have hroots : (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.roots =
      ↑[a + 2 * b, a - b, a - b] := by
    have hc : (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly =
        (X - C (a + 2 * b)) * (X - C (a - b)) * (X - C (a - b)) := by
      refine Polynomial.funext fun t => ?_
      rw [eval_charpoly, det_fin_three]
      simp [Matrix.scalar_apply]
      ring
    rw [hc, roots_mul, roots_mul, roots_X_sub_C, roots_X_sub_C]
    · rfl
    all_goals first
      | exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      | exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)
  have hH : (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr
      (Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  have hpos : (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
    refine hH.posDef_iff_eigenvalues_pos.mpr fun i => ?_
    have hi : hH.eigenvalues i ∈
        (!![a, b, b; b, a, b; b, b, a] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.roots := by
      rw [hH.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    rw [hroots] at hi
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with h | h | h <;> rw [h] <;> linarith
  refine ⟨hpos, ?_, (continuousWithinAt_eigenspectrumDistance_of_posDef hpos M').2⟩
  symm
  rw [eq_magnitudeSortedSpectrum_iff, hroots]
  refine ⟨rfl, pairwise_three ?_ ?_ ?_⟩
  · exact magnitudeOrder_of_le_of_nonneg (by linarith) (by linarith)
  · exact magnitudeOrder_of_le_of_nonneg (by linarith) (by linarith)
  · exact magnitudeOrder_of_le_of_nonneg (by linarith) le_rfl

end Crossing

section Configurations

open CoulombMatrix

/-- **Relabelling the nuclei and moving the molecules isometrically.** Let $\iota$ and $\kappa$ be
finite types, $Z_i$ and $R_i$ ($i \in \iota$) real charges and positions in a metric space $E$,
$Z'_k$ and $R'_k$ ($k \in \kappa$) real charges and positions in a metric space $E'$, $\sigma$ and
$\sigma'$ permutations of $\iota$ and $\kappa$, and $f : E \to F$ and $f' : E' \to F'$ isometries
into metric spaces. Then the distance $d$ between $C(Z \circ \sigma, f \circ R \circ \sigma)$ and
$C(Z' \circ \sigma', f' \circ R' \circ \sigma')$ equals $d(C(Z, R), C(Z', R'))$. The Coulomb matrix
$C(Z, R)$ of nuclei with real charges $Z_i$ at positions $R_i$ in a metric space is the matrix with
diagonal entries $Z_i^{12/5}/2$ and off-diagonal entries $Z_i Z_j / r_{ij}$, where $r_{ij}$ is the
distance between $R_i$ and $R_j$; the positions need not be distinct, two nuclei at the same
position giving the entry $0$, and for a negative charge $Z_i^{12/5}$ is the real power
$|Z_i|^{12/5} \cos(12\pi/5)$. Here the magnitude-sorted spectrum of a real square matrix is the list
of the real roots of its characteristic polynomial, each repeated as often as its multiplicity,
sorted by decreasing absolute value, ties broken by decreasing value, and $d(A, B)$ is the
eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean distance between their
magnitude-sorted spectra, each padded with zeros to the larger of the two sizes.

Source: [M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von Lilienfeld, *Fast and Accurate Modeling
of Molecular Atomization Energies with Machine Learning* (p. 2, criterion (iii) in the paragraph
after Eq. (1))][rupp2011fast] observes that the eigenvalues of the Coulomb matrix are unchanged when
the atoms are renumbered or the molecule is translated or rotated; the statement above is derived
here. -/
theorem eigenspectrumDistance_coulombMatrix {E F E' F' : Type*} [MetricSpace E] [MetricSpace F]
    [MetricSpace E'] [MetricSpace F'] (Z : ι → ℝ) (R : ι → E) (Z' : κ → ℝ) (R' : κ → E')
    (σ : Equiv.Perm ι) (σ' : Equiv.Perm κ) {f : E → F} (hf : Isometry f) {f' : E' → F'}
    (hf' : Isometry f') :
    eigenspectrumDistance (coulombMatrix (Z ∘ σ) (f ∘ R ∘ σ))
        (coulombMatrix (Z' ∘ σ') (f' ∘ R' ∘ σ')) =
      eigenspectrumDistance (coulombMatrix Z R) (coulombMatrix Z' R') := by
  rw [coulombMatrix_isometry _ _ hf, coulombMatrix_isometry _ _ hf', coulombMatrix_relabel,
    coulombMatrix_relabel,
    eigenspectrumDistance_submatrix]

private theorem dist_toLp_three (x y : Fin 3 → ℝ) :
    dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) =
      √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_three, Real.dist_eq, sq_abs]

/-- The vertices `(-β/2, 0, 0)`, `(β/2, 0, 0)` and `(0, h, 0)` of an isosceles triangle. -/
private noncomputable def isoscelesSites (β h : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![-(β / 2), 0, 0], WithLp.toLp 2 ![β / 2, 0, 0], WithLp.toLp 2 ![0, h, 0]]

private theorem continuous_isoscelesSites (β : ℝ) : Continuous (isoscelesSites β) := by
  unfold isoscelesSites
  fun_prop

private theorem coulombMatrix_isoscelesSites {Z a b : ℝ} (hZ : 0 < Z)
    (ha : a = (1 / 2 : ℝ) * Z ^ (12 / 5 : ℝ)) (hb : 0 < b) (hb' : b < 3 * a) :
    coulombMatrix (fun _ : Fin 3 => Z) (isoscelesSites (2 * Z ^ 2 / (3 * a))
        √((Z ^ 2 / b) ^ 2 - (2 * Z ^ 2 / (3 * a)) ^ 2 / 4)) =
      !![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] := by
  have ha0 : 0 < a := by rw [ha]; positivity
  set β := 2 * Z ^ 2 / (3 * a) with hβ
  set ℓ := Z ^ 2 / b with hℓ
  have hβ0 : 0 < β := by positivity
  have hℓ0 : 0 < ℓ := by positivity
  have hℓβ : β / 2 < ℓ := by
    rw [hβ, hℓ, div_div, div_lt_div_iff₀ (by positivity) hb]
    nlinarith [pow_pos hZ 2]
  have hsq : 0 ≤ ℓ ^ 2 - β ^ 2 / 4 := by nlinarith
  have hh : √(ℓ ^ 2 - β ^ 2 / 4) ^ 2 = ℓ ^ 2 - β ^ 2 / 4 := Real.sq_sqrt hsq
  set S := isoscelesSites β √(ℓ ^ 2 - β ^ 2 / 4)
  have d01 : dist (S 0) (S 1) = β := by
    simp only [S, isoscelesSites]
    rw [dist_toLp_three]
    convert Real.sqrt_sq hβ0.le using 2
    simp
    ring
  have d02 : dist (S 0) (S 2) = ℓ := by
    simp only [S, isoscelesSites]
    rw [dist_toLp_three]
    convert Real.sqrt_sq hℓ0.le using 2
    simp
    linear_combination hh
  have d12 : dist (S 1) (S 2) = ℓ := by
    simp only [S, isoscelesSites]
    rw [dist_toLp_three]
    convert Real.sqrt_sq hℓ0.le using 2
    simp
    linear_combination hh
  have e01 : Z * Z / β = 3 * a / 2 := by
    rw [hβ]
    field_simp
  have e02 : Z * Z / ℓ = b := by
    rw [hℓ]
    field_simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coulombMatrix, d01, d02, d12, dist_comm (S 1) (S 0), dist_comm (S 2) (S 0),
      dist_comm (S 2) (S 1), e01, e02, ha]

/-- **The eigenspectrum distance is not continuous in the nuclear positions.** Let $Z > 0$ and
$a = Z^{12/5}/2$, and for points $R'_1, R'_2, R'_3$ of Euclidean three-space let $C(R')$ be the
Coulomb matrix of three nuclei of charge $Z$ at $R'_1, R'_2, R'_3$: the $3 \times 3$ matrix with
every diagonal entry $a$ and off-diagonal entries $Z^2 / r'_{ij}$, where $r'_{ij}$ is the distance
between $R'_i$ and $R'_j$, and with the entry $0$ when $R'_i = R'_j$. There are three distinct
points $R_1, R_2, R_3$ of Euclidean three-space such that $C(R)$ is the real symmetric $3 \times 3$
matrix with every diagonal entry $a$, the entries $3a/2$ in positions $(1,2)$ and $(2,1)$, and the
entries $a/\sqrt 2$ in positions $(1,3)$, $(3,1)$, $(2,3)$ and $(3,2)$, and such that the function
$R' \mapsto d(C(R'), C(R))$, on triples of points of Euclidean three-space with the product
topology, is not continuous at $R$. Here the magnitude-sorted spectrum of a real square matrix is
the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, sorted by decreasing absolute value, ties broken by decreasing value, and $d(A, B)$ is
the eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean distance between their
magnitude-sorted spectra, each padded with zeros to the larger of the two sizes.

Source: derived here. -/
theorem not_continuousAt_eigenspectrumDistance_coulombMatrix {Z a : ℝ} (hZ : 0 < Z)
    (ha : a = (1 / 2 : ℝ) * Z ^ (12 / 5 : ℝ)) :
    ∃ R : Fin 3 → EuclideanSpace ℝ (Fin 3), Function.Injective R ∧
      coulombMatrix (fun _ => Z) R =
        !![a, 3 * a / 2, a / √2; 3 * a / 2, a, a / √2; a / √2, a / √2, a] ∧
      ¬ ContinuousAt (fun R' : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
        eigenspectrumDistance (coulombMatrix (fun _ => Z) R') (coulombMatrix (fun _ => Z) R))
        R := by
  have ha0 : 0 < a := by rw [ha]; positivity
  have hb₀ : 0 < a / √2 := by positivity
  have hb₀' : a / √2 < 3 * a := (div_sqrt_two_lt ha0).trans (by linarith)
  set S : ℝ → Fin 3 → EuclideanSpace ℝ (Fin 3) := fun b =>
    isoscelesSites (2 * Z ^ 2 / (3 * a)) √((Z ^ 2 / b) ^ 2 - (2 * Z ^ 2 / (3 * a)) ^ 2 / 4)
  have hC : ∀ b, 0 < b → b < 3 * a →
      coulombMatrix (fun _ => Z) (S b) = !![a, 3 * a / 2, b; 3 * a / 2, a, b; b, b, a] :=
    fun b hb hb' => coulombMatrix_isoscelesSites hZ ha hb hb'
  have hinj : Function.Injective (S (a / √2)) := by
    intro i j hij
    by_contra hne
    have h1 := congrFun (congrFun (hC _ hb₀ hb₀') i) j
    rw [coulombMatrix_offDiag _ _ hne, hij, dist_self, div_zero] at h1
    fin_cases i <;> fin_cases j <;> simp at hne h1 <;> linarith
  refine ⟨S (a / √2), hinj, hC _ hb₀ hb₀', fun hcont => ?_⟩
  have hS : ContinuousAt S (a / √2) :=
    (continuous_isoscelesSites _).continuousAt.comp
      (((continuousAt_const.div continuousAt_id hb₀.ne').pow 2).sub continuousAt_const).sqrt
  have h := ((hcont.comp hS).tendsto).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (a / √2)))
  simp only [Function.comp_def, eigenspectrumDistance_self] at h
  have hev : ∀ᶠ b in 𝓝[>] (a / √2), a ≤ eigenspectrumDistance
      (coulombMatrix (fun _ => Z) (S b)) (coulombMatrix (fun _ => Z) (S (a / √2))) := by
    filter_upwards [Ioo_mem_nhdsGT (div_sqrt_two_lt ha0)] with b hb
    rw [hC b (hb₀.trans hb.1) (hb.2.trans (by linarith)), hC _ hb₀ hb₀']
    exact (not_continuousWithinAt_eigenspectrumDistance_crossing ha0).1 b hb.1 hb.2
  have := ge_of_tendsto h hev
  linarith

/-- **Weakly coupled equilateral configurations.** Let $Z > 0$ and $r > 0$ with $Z^2/r < a$, where
$a = Z^{12/5}/2$, and let $R_1, R_2, R_3$ be points of a metric space at pairwise distance $r$. Then
the Coulomb matrix $C$ of three nuclei of charge $Z$ at $R_1, R_2, R_3$, the $3 \times 3$ matrix
with every diagonal entry $Z^{12/5}/2 = a$ and every off-diagonal entry $Z^2$ divided by the
distance between the two nuclei, that is $Z^2/r$, is positive definite, its magnitude-sorted
spectrum is $(a + 2b, a - b, a - b)$ with $b = Z^2/r$, so that the eigenvalue $a - b$ is repeated,
and for every real square matrix $M'$ indexed by a finite type, the function $A \mapsto d(A, M')$ on
real $3 \times 3$ matrices is continuous at $C$ within the set of real symmetric $3 \times 3$
matrices. Here the magnitude-sorted spectrum of a real square matrix is the list of the real roots
of its characteristic polynomial, each repeated as often as its multiplicity, sorted by decreasing
absolute value, ties broken by decreasing value, and $d(A, B)$ is the eigenspectrum distance of real
square matrices $A$ and $B$, the Euclidean distance between their magnitude-sorted spectra, each
padded with zeros to the larger of the two sizes.

Source: derived here. -/
theorem coulombMatrix_equilateral {E : Type*} [MetricSpace E] {Z a r : ℝ} (hZ : 0 < Z)
    (hr : 0 < r) (ha : a = (1 / 2 : ℝ) * Z ^ (12 / 5 : ℝ)) (hweak : Z ^ 2 / r < a)
    {R : Fin 3 → E} (hR : ∀ i j, i ≠ j → dist (R i) (R j) = r) (M' : Matrix κ κ ℝ) :
    (coulombMatrix (fun _ => Z) R).PosDef ∧
      magnitudeSortedSpectrum (coulombMatrix (fun _ => Z) R) =
        [a + 2 * (Z ^ 2 / r), a - Z ^ 2 / r, a - Z ^ 2 / r] ∧
      ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm}
        (coulombMatrix (fun _ => Z) R) := by
  have hC : coulombMatrix (fun _ => Z) R =
      !![a, Z ^ 2 / r, Z ^ 2 / r; Z ^ 2 / r, a, Z ^ 2 / r; Z ^ 2 / r, Z ^ 2 / r, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coulombMatrix, hR, ha, sq]
  rw [hC]
  exact equilateral_posDef (by positivity) hweak M'

private theorem continuousAt_coulombMatrix {E : Type*} [MetricSpace E] {n : ℕ} {Z : Fin n → ℝ}
    {R : Fin n → E} (hR : Function.Injective R) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → E) => coulombMatrix p.1 p.2) (Z, R) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  by_cases hij : i = j
  · subst hij
    simp only [coulombMatrix_diag]
    exact (((Real.continuous_rpow_const (by norm_num)).comp
      ((continuous_apply i).comp continuous_fst)).const_mul _).continuousAt
  · simp only [coulombMatrix_offDiag _ _ hij]
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (dist_pos.mpr (hR.ne hij)).ne'

/-- **Continuity in the charges and positions.** For real charges $Z'_1, \dots, Z'_n$ and positions
$R'_1, \dots, R'_n$ in a metric space, let $C(Z', R')$ be the Coulomb matrix of nuclei with these
charges at these positions: the $n \times n$ matrix with diagonal entries $(Z'_i)^{12/5}/2$ and
off-diagonal entries $Z'_i Z'_j / r'_{ij}$, where $r'_{ij}$ is the distance between $R'_i$ and
$R'_j$. The positions need not be distinct, two nuclei at the same position giving the entry $0$,
and for a negative charge $(Z'_i)^{12/5}$ is the real power $|Z'_i|^{12/5} \cos(12\pi/5)$. Let
$Z_1, \dots, Z_n$ be real charges and $R_1, \dots, R_n$ pairwise distinct positions such that
$C(Z, R)$ either has eigenvalues, counted with multiplicity, with pairwise distinct absolute values,
or is positive definite. Then for every real square matrix $M'$ indexed by a finite type, the
function $(Z', R') \mapsto d(C(Z', R'), M')$, on all real charges and all positions, is continuous
at $(Z, R)$ for the product topology. Here the magnitude-sorted spectrum of a real square matrix is
the list of the real roots of its characteristic polynomial, each repeated as often as its
multiplicity, sorted by decreasing absolute value, ties broken by decreasing value, and $d(A, B)$ is
the eigenspectrum distance of real square matrices $A$ and $B$, the Euclidean distance between their
magnitude-sorted spectra, each padded with zeros to the larger of the two sizes.

Source: [M. Rupp, A. Tkatchenko, K.-R. Müller and O. A. von Lilienfeld, *Fast and Accurate Modeling
of Molecular Atomization Energies with Machine Learning* (p. 2, criterion (iv) in the paragraph
after Eq. (1))][rupp2011fast] asserts that its distance varies continuously when the nuclear
charges or the distances between the atoms change slightly, without a condition on the eigenvalues;
the statement above is derived here. -/
theorem continuousAt_eigenspectrumDistance_coulombMatrix {E : Type*} [MetricSpace E] {n : ℕ}
    {Z : Fin n → ℝ} {R : Fin n → E} (hR : Function.Injective R)
    (h : ((coulombMatrix Z R).charpoly.roots.map (|·|)).Nodup ∨ (coulombMatrix Z R).PosDef)
    (M' : Matrix κ κ ℝ) :
    ContinuousAt (fun p : (Fin n → ℝ) × (Fin n → E) =>
      eigenspectrumDistance (coulombMatrix p.1 p.2) M') (Z, R) := by
  have hd : ContinuousWithinAt (fun A => eigenspectrumDistance A M') {A | A.IsSymm}
      (coulombMatrix Z R) := by
    rcases h with h | h
    · exact continuousWithinAt_eigenspectrumDistance_of_nodup (coulombMatrix_isSymm Z R) h M'
    · exact (continuousWithinAt_eigenspectrumDistance_of_posDef h M').2
  exact (continuousWithinAt_univ _ _).mp (ContinuousWithinAt.comp (x := (Z, R))
    (f := fun p : (Fin n → ℝ) × (Fin n → E) => coulombMatrix p.1 p.2) hd
    (continuousAt_coulombMatrix hR).continuousWithinAt fun p _ => coulombMatrix_isSymm p.1 p.2)

end Configurations

end Domains.Chemistry.Cheminformatics.EigenspectrumDistance
