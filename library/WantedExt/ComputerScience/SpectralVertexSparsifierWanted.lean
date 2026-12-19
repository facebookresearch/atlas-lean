/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.EndpointMapMultigraph.WeightedLaplacian

/-! # Schur complements and spectral vertex sparsifiers -/

@[expose] public section

namespace EndpointMapMultigraph

/-- The Schur complement of a real matrix onto the terminal set `T`, with the complement
`N = V ∖ T` eliminated. Its inverse has the usual meaning when the principal block on `N`
is invertible. -/
noncomputable def schurComplementOnto {V : Type*} [Fintype V] [DecidableEq V]
    (L : Matrix V V ℝ) (T : Finset V) : Matrix T T ℝ :=
  let N := Finset.univ \ T
  let LTT : Matrix T T ℝ := L.submatrix Subtype.val Subtype.val
  let LTN : Matrix T N ℝ := L.submatrix Subtype.val Subtype.val
  let LNN : Matrix N N ℝ := L.submatrix Subtype.val Subtype.val
  let LNT : Matrix N T ℝ := L.submatrix Subtype.val Subtype.val
  LTT - LTN * LNN⁻¹ * LNT

/-- Writing `S` for the Schur complement of the input Laplacian onto `T` and `L_H` for the
Laplacian of the candidate graph, the candidate graph on `T` is a `(1 ± ε)` spectral vertex
sparsifier when `(1 − ε) S ≼ L_H ≼ (1 + ε) S`. The endpoint maps of the candidate graph take
values in the terminal subtype, so its vertex set is `T`. Loewner inequalities are expressed by
positive semidefinite matrix differences. -/
noncomputable def IsSpectralVertexSparsifier {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (end₁ end₂ : E → V) (w : E → ℝ) (T : Finset V)
    (endH₁ endH₂ : F → T) (wH : F → ℝ) (ε : ℝ) : Prop :=
  let SC := schurComplementOnto (laplacian end₁ end₂ w) T
  let LH := laplacian endH₁ endH₂ wH
  (LH - (1 - ε) • SC).PosSemidef ∧ ((1 + ε) • SC - LH).PosSemidef

/-- **Terminal Schur complements and spectral vertex sparsifiers.** For a finite connected
undirected multigraph with positive real edge weights and a nonempty proper terminal set `T`,
the principal Laplacian block on `N = V ∖ T` is positive definite and invertible. Thus
`schurComplementOnto L T = LTT - LTN * LNN⁻¹ * LNT` is well defined. For `0 < ε < 1`, a
finite weighted graph on exactly `T` is a `(1 ± ε)` spectral vertex sparsifier precisely when
`(1 - ε) SC ≼ LH ≼ (1 + ε) SC`.

Finiteness makes the block matrices finite dimensional. Candidate edge weights are nonnegative;
zero weights may represent absent edges. Parallel edges and loops are allowed by the endpoint-map
representation, with loops contributing zero to the Laplacian.

Sources: Durfee, Gao, Goranci and Peng, *Fully Dynamic Spectral Vertex Sparsifiers and
Applications*, STOC 2019, arXiv:1906.10530; Kyng and Sachdeva, *Approximate Gaussian Elimination
for Laplacians: Fast, Sparse, and Simple*, FOCS 2016, arXiv:1605.02353. -/
public theorem_wanted schurComplement_spectralVertexSparsifier {V E F : Type*}
    [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (end₁ end₂ : E → V) (w : E → ℝ)
    (hconnected : (underlyingGraph end₁ end₂).Connected) (hw : ∀ e, 0 < w e)
    (T : Finset V) (hT : T.Nonempty) (hTproper : T ≠ Finset.univ)
    (endH₁ endH₂ : F → T) (wH : F → ℝ) (hwH : ∀ f, 0 ≤ wH f)
    (ε : ℝ) (hεpos : 0 < ε) (hεlt : ε < 1) :
    let L := laplacian end₁ end₂ w
    let N := Finset.univ \ T
    let LNN : Matrix N N ℝ := L.submatrix Subtype.val Subtype.val
    let SC := schurComplementOnto L T
    let LH := laplacian endH₁ endH₂ wH
    LNN.PosDef ∧ IsUnit LNN ∧
      (IsSpectralVertexSparsifier end₁ end₂ w T endH₁ endH₂ wH ε ↔
        (LH - (1 - ε) • SC).PosSemidef ∧ ((1 + ε) • SC - LH).PosSemidef)

end EndpointMapMultigraph
