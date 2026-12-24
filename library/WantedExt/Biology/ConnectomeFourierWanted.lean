/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer
public import MathlibExt.Combinatorics.Graph.LaplacianScore

namespace WantedExt.Biology.ConnectomeFourier

open MathlibExt.Analysis.InnerProductSpace.CourantFischer (rayleighForm)
open scoped BigOperators

/-- Let `A` be a symmetric nonnegative adjacency matrix on `N` regions with zero diagonal
and positive degrees, and let `L` be its symmetric normalized connectome Laplacian,
`WeightedGraphSignal.normalized A`. Let `u` be an orthonormal basis of eigenvectors of `L`
with nondecreasing eigenvalues `eigenvalue`, including multiplicities, first eigenvalue zero
and last eigenvalue at most two. No connectivity or spectral gap is assumed. The adjacency
and spectral endpoint hypotheses record the connectome setting; the variational identities
only use the ordered orthonormal eigenbasis. In zero-based indices, for `1 ≤ K < N`, the
retained modes are those at indices `0, …, K - 1`.

For any real activity vector `x`, `u.repr x` is its graph Fourier transform, the vector
of inner products with the modes. Its norm equals that of `x`. Summing the first `K`
coefficients times their modes gives the orthogonal projection `P` of `x` onto the
`K`-dimensional retained span `band`, and `‖x‖² = ‖P‖² + ‖x - P‖²`.

The Dirichlet energy is the Rayleigh form `⟪L x, x⟫` with no norm denominator. The
largest energy on unit vectors in `band` is the eigenvalue at index `K - 1`. Every
`K`-dimensional subspace has a unit vector with energy at least that value. The
retained orthonormal frame also attains the minimum of the sum of the energies over
all orthonormal `K`-frames, at the sum of the first `K` eigenvalues.

Sources: S. Atasoy, I. Donnelly and J. Pearson, *Nature Communications* 7 (2016),
10340, Methods, “Connectome Laplacian and connectome harmonics”, for the use of
Laplacian eigenvectors as connectome harmonics, <https://doi.org/10.1038/ncomms10340>;
W. Huang et al., “A Graph Signal Processing Perspective on Functional Brain Imaging”,
authors' version arXiv:1710.01135v3, §III.A, Definition 1 and equation (1), for the graph
Fourier transform. Derived here: combine orthonormality and Courant–Fischer with
K. Fan's trace variational principle, *PNAS* 36 (1950), 31–35,
<https://doi.org/10.1073/pnas.36.1.31>, as reported by M. S. Moslehian, “Ky Fan
inequalities”, arXiv:1108.1467v2, §3, for the splitting and the two subspace optima. -/
public theorem_wanted graph_fourier_dirichlet_optimality {N K : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (_hA : A.IsSymm) (_hw : ∀ i j, 0 ≤ A i j) (_hdiag : ∀ i, A i i = 0)
    (_hd : ∀ i, 0 < WeightedGraphSignal.degree A i)
    (u : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (eigenvalue : Fin N → ℝ) (hOrder : Monotone eigenvalue)
    (hMode : ∀ i, (WeightedGraphSignal.normalized A).toEuclideanLin (u i) = eigenvalue i • u i)
    (_hzero : eigenvalue ⟨0, by omega⟩ = 0)
    (_htwo : eigenvalue ⟨N - 1, by omega⟩ ≤ 2)
    (x : EuclideanSpace ℝ (Fin N)) :
    let low (j : Fin K) := u (j.castLE hKN.le)
    let band := Submodule.span ℝ (Set.range low)
    let projected := ∑ j : Fin K, (u.repr x) (j.castLE hKN.le) • low j
    let energy := rayleighForm (WeightedGraphSignal.normalized A).toEuclideanLin
    let cutoff := eigenvalue ⟨K - 1, by omega⟩
    let unitEnergies (W : Submodule ℝ (EuclideanSpace ℝ (Fin N))) : Set ℝ :=
      {v | ∃ y ∈ W, ‖y‖ = 1 ∧ energy y = v}
    let energyTrace (w : Fin K → EuclideanSpace ℝ (Fin N)) := ∑ j : Fin K, energy (w j)
    let traceMinimum := ∑ j : Fin K, eigenvalue (j.castLE hKN.le)
    ‖u.repr x‖ = ‖x‖ ∧
      band.starProjection x = projected ∧
      ‖x‖ ^ 2 = ‖projected‖ ^ 2 + ‖x - projected‖ ^ 2 ∧
      Module.finrank ℝ band = K ∧
      IsGreatest (unitEnergies band) cutoff ∧
      (∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin N)), Module.finrank ℝ W = K →
        ∃ y ∈ W, ‖y‖ = 1 ∧ cutoff ≤ energy y) ∧
      Orthonormal ℝ low ∧ energyTrace low = traceMinimum ∧
      ∀ w, Orthonormal ℝ w → traceMinimum ≤ energyTrace w

end WantedExt.Biology.ConnectomeFourier
