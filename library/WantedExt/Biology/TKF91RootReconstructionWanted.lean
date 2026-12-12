/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.TKF91IdentifiabilityWanted
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Consistent explicit root estimator for TKF91 under the big bang condition

Finite DNA sequences use `List (Fin 4)`, as in
`WantedExt.Biology.TKF91IdentifiabilityWanted`, whose TKF91 edge process `IsTKF91` and
explicit inversion formulas (`eta`, `phi`, `psi`, `gamma`) this module reuses.

A phylogeny is a finite rooted tree whose vertices are addressed by the list of child
indices on the path from the root, so that a vertex is a descendant of another exactly when
its address extends it. The TKF91 process on a tree is specified, as in Fan–Roch's
Definition 2, by the law of the states at the vertices: a root law together with
independent edge processes along the edges. Every leaf is at height `hstar`, the source's
Section 2.2 simplification.

Three places where the statement below departs from the source's printed text.

* Its Theorem 1 is printed for any sequence `s_k → 0` of positive numbers. That is too
  strong: if `s_k` decreases so fast that `|∂T^k(s_k)|` stays bounded, the estimator reads
  boundedly many leaves, and for two different root sequences the probability that all of
  those leaves are empty stays bounded below, so the error does not tend to `0`. Consistency
  is stated along the sequences with `|∂T^k(s_k)| → ∞`, which the big bang condition
  provides, and which its own error bound covers.
* Its display (50) is stated here for a nonempty root sequence. The display is assembled
  from Propositions 1 and 2, whose length bound carries a term `C₂ (M + 1) s` absorbed into
  `C₂ M s` only for `M ≥ 1`, and whose sequence bound is stated for `M ∈ Z₊`.
* The sentence before display (50) says that its three constants depend only on `h*`, `µ`
  and `λ`, but the term the display takes from Proposition 2 carries a constant that
  Proposition 2 says depends on `ν` as well, through its Lemma 5. The statement below
  therefore lets the third constant depend on `ν`.
-/

@[expose] public section

namespace WantedExt.Biology.TKF91RootReconstructionWanted

open Filter WantedExt.Biology.TKF91IdentifiabilityWanted
open scoped ENNReal

noncomputable section

/-- A phylogeny: a finite rooted tree with positive edge lengths. A vertex is addressed by the
list of child indices on the path from the root, which is the empty address.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.1 (phylogeny); the address
encoding is introduced here. -/
structure Phylogeny where
  /-- The addresses of the vertices. -/
  vertices : Finset (List ℕ)
  /-- The root is a vertex. -/
  root_mem : [] ∈ vertices
  /-- The parent of a vertex other than the root is a vertex, so every ancestor of a vertex is
  a vertex. -/
  parent_mem : ∀ a ∈ vertices, a ≠ [] → a.dropLast ∈ vertices
  /-- The length of the edge from a vertex's parent to it; its value at the root is unused. -/
  edgeLength : List ℕ → ℝ
  /-- Edge lengths are positive. -/
  edgeLength_pos : ∀ a ∈ vertices, a ≠ [] → 0 < edgeLength a

namespace Phylogeny

variable (T : Phylogeny)

/-- The distance from the root to a vertex: the total length of the edges on the path to it.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.2 (distance to the root). -/
def depth (a : List ℕ) : ℝ := ∑ i ∈ Finset.range a.length, T.edgeLength (a.take (i + 1))

/-- The leaves of `T`: the vertices with no strict descendant.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.1 (leaf set). -/
def leaves : Finset (List ℕ) := T.vertices.filter fun a => ∀ b ∈ T.vertices, a <+: b → b = a

/-- The boundary `∂T(s)` of the truncation of `T` at distance `s > 0` from the root: the points
at distance exactly `s`, each addressed by the vertex at the far end of the edge carrying it.
When every leaf is at distance greater than `s`, as in the taxon-rich setting below, these are
exactly the leaves of the truncation `T(s) = {γ : ℓ_γ ≤ s}`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.2 (truncation). -/
def boundary (s : ℝ) : Finset (List ℕ) :=
  T.vertices.filter fun a => a ≠ [] ∧ T.depth a.dropLast < s ∧ s ≤ T.depth a

end Phylogeny

/-- `T'` is a restriction of `T`: it keeps exactly the points of `T` on a path from the root to
one of its own leaves, which are leaves of `T`, with the edge lengths of `T`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.2 (restriction). -/
def IsRestriction (T' T : Phylogeny) : Prop :=
  T'.leaves ⊆ T.leaves ∧ (∀ a ∈ T'.vertices, T'.edgeLength a = T.edgeLength a) ∧
    ∀ a : List ℕ, a ∈ T'.vertices ↔ a ∈ T.vertices ∧ ∃ x ∈ T'.leaves, a <+: x

/-- **Assumption 1 (taxon-rich setting).** A nested sequence of trees with common root, with
every leaf at height `hstar` and satisfying the big bang condition: for every `s > 0` the
number of points of `∂T^k(s)` tends to infinity. Uniformly bounded height holds with
`h^k = hstar`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Assumption 1 and Section 2.2
("Important simplification": every leaf at height `h*`). -/
structure TaxonRich (hstar : ℝ) where
  /-- The trees of the family. -/
  tree : ℕ → Phylogeny
  /-- Each tree is a restriction of the next one. -/
  nested : ∀ k, IsRestriction (tree k) (tree (k + 1))
  /-- Every leaf of every tree is at height `hstar`. -/
  leaf_height : ∀ k, ∀ x ∈ (tree k).leaves, (tree k).depth x = hstar
  /-- The big bang condition. -/
  bigBang : ∀ s : ℝ, 0 < s → Tendsto (fun k => ((tree k).boundary s).card) atTop atTop

/-- The stationary law `Π` of the TKF91 edge process when `lam < μ`: the length is geometric
with ratio `gamma lam μ`, and the letters are independent with law `π` given the length.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.1 (stationary
distribution). -/
def IsStationaryLaw (lam μ : ℝ) (π : Fin 4 → ℝ) (stat : PMF (List (Fin 4))) : Prop :=
  ∀ x : List (Fin 4), (stat x).toReal =
    (1 - gamma lam μ) * gamma lam μ ^ x.length * ∏ i : Fin x.length, π (x.get i)

/-- **The TKF91 process on a tree**, as the law `Q` of the states at the addresses of `T`: the
root state has law `ι`, and given the state at a vertex the subtrees below it evolve
independently, each child state being obtained from its parent's by running the edge process
`P` for the length of the edge. Equivalently, the states at the vertices have the product law
below; the states at addresses outside `T` are unconstrained.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Definition 2. -/
def IsTreeProcess (P : ℝ → List (Fin 4) → PMF (List (Fin 4))) (T : Phylogeny)
    (ι : PMF (List (Fin 4))) (Q : PMF (List ℕ → List (Fin 4))) : Prop :=
  ∀ y : List ℕ → List (Fin 4),
    Q.toOuterMeasure {f | ∀ a ∈ T.vertices, f a = y a} =
      ι (y []) * ∏ a ∈ T.vertices.erase [], P (T.edgeLength a) (y a.dropLast) (y a)

/-- **Step 1 of the root reconstruction algorithm.** `z` enumerates the `m` points of `∂T(s)`
without repetition and `sel i` is a leaf of `T` below `z i`; the restriction of `T` to the
chosen leaves is the source's `T̃^{k,s}`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, Step 1. -/
structure IsLeafChoice (T : Phylogeny) (s : ℝ) {m : ℕ} (z sel : Fin m → List ℕ) : Prop where
  /-- The enumerated points are exactly the points of `∂T(s)`. -/
  enumerates : Finset.image z Finset.univ = T.boundary s
  /-- Each point of `∂T(s)` is enumerated once. -/
  injective : Function.Injective z
  /-- Each chosen vertex is a leaf. -/
  leaf : ∀ i, sel i ∈ T.leaves
  /-- The `i`-th chosen leaf lies below the `i`-th point of `∂T(s)`. -/
  below : ∀ i, z i <+: sel i

/-- Fan–Roch's explicit formula for the probability `p^σ_x(t)` that the first nucleotide of the
edge process started at `x` is `σ` at time `t`, as a function of the parameters alone. The
wanted result `constructive_initial_state_identifiability` states that it agrees with the
actual probability `firstNucleotideProb P t x σ` of a TKF91 edge process `P`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (6). -/
def firstNucleotideFormula (ν lam μ : ℝ) (π : Fin 4 → ℝ) (t : ℝ) (x : List (Fin 4))
    (σ : Fin 4) : ℝ :=
  π σ * phi ν lam μ t * (1 - eta lam μ t ^ x.length) +
    psi ν lam μ t * (∑ i : Fin x.length, (if x.get i = σ then 1 else 0) * eta lam μ t ^ i.val) +
    π σ * gamma lam μ * eta lam μ t

/-- **Step 2 of the root reconstruction algorithm**: the root sequence-length estimator, the
average over the chosen leaves of the affine inverse of the expected length, rounded to the
nearest integer (`round x` is the unique integer `n` with `n - 1/2 ≤ x < n + 1/2`) and read as
a natural number, a negative value becoming `0`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (4). -/
def lengthEstimate (lam μ hstar : ℝ) {m : ℕ} (X : Fin m → List (Fin 4)) : ℕ :=
  (round ((m : ℝ)⁻¹ * ∑ i, (((X i).length : ℝ) * Real.exp ((μ - lam) * hstar) -
    lam / (μ - lam) * (Real.exp ((μ - lam) * hstar) - 1)))).toNat

/-- **Step 3 of the root reconstruction algorithm**: the conditional frequency estimator, the
average over the chosen leaf states of the first-nucleotide formula at time `t`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (5). -/
def empiricalFreq (ν lam μ : ℝ) (π : Fin 4 → ℝ) {m : ℕ} (X : Fin m → List (Fin 4)) (t : ℝ)
    (σ : Fin 4) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, firstNucleotideFormula ν lam μ π t (X i) σ

/-- The Vandermonde matrix `V` of the root estimator, at the times `t_j = j` for `1 ≤ j ≤ M`
shifted by the height `hstar`: its `(j, i)` entry is `eta lam μ (hstar + t_j) ^ i`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (3) and Step 3. -/
def vandermondeEta (lam μ hstar : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.vandermonde fun j : Fin M => eta lam μ (hstar + (j.val + 1))

/-- The diagonal matrix `Ψ` of the root estimator, with diagonal entries
`psi ν lam μ (hstar + t_j)` at the times `t_j = j` for `1 ≤ j ≤ M`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (3) and Step 3. -/
def psiDiagonal (ν lam μ hstar : ℝ) (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun j : Fin M => psi ν lam μ (hstar + (j.val + 1))

/-- The matrix `U` of the root estimator for an estimated root length `M`: the conditional
frequency estimators at the times `t_j = j`, minus the two stationary-nucleotide terms.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (7). -/
def centredFreqMatrix (ν lam μ : ℝ) (π : Fin 4 → ℝ) (hstar : ℝ) {m : ℕ}
    (X : Fin m → List (Fin 4)) (M : ℕ) : Matrix (Fin M) (Fin 4) ℝ :=
  fun j σ => empiricalFreq ν lam μ π X (j.val + 1) σ -
    π σ * phi ν lam μ (hstar + (j.val + 1)) * (1 - eta lam μ (hstar + (j.val + 1)) ^ M) -
    π σ * gamma lam μ * eta lam μ (hstar + (j.val + 1))

/-- The matrix `V⁻¹ Ψ⁻¹ U` of the root estimator: the estimated nucleotide indicator matrix,
whose `i`-th row the `i`-th letter of the root estimate maximizes.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (8). -/
def rootScore (ν lam μ : ℝ) (π : Fin 4 → ℝ) (hstar : ℝ) {m : ℕ} (X : Fin m → List (Fin 4))
    (M : ℕ) : Matrix (Fin M) (Fin 4) ℝ :=
  (vandermondeEta lam μ hstar M)⁻¹ * (psiDiagonal ν lam μ hstar M)⁻¹ *
    centredFreqMatrix ν lam μ π hstar X M

/-- `F` is a root estimator `F_{k,s}`: on the states of the chosen leaves it returns a sequence
of the estimated length `lengthEstimate` whose `i`-th letter maximizes the `i`-th row of
`rootScore`. The source breaks a tie among the maximizers of a row uniformly at random, so the
statements below quantify over every such `F`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Section 2.3, display (8). -/
def IsRootEstimator (ν lam μ : ℝ) (π : Fin 4 → ℝ) (hstar : ℝ) {m : ℕ}
    (F : (Fin m → List (Fin 4)) → List (Fin 4)) : Prop :=
  ∀ X : Fin m → List (Fin 4), ∃ w : Fin (lengthEstimate lam μ hstar X) → Fin 4,
    F X = List.ofFn w ∧ ∀ (i : Fin (lengthEstimate lam μ hstar X)) (σ : Fin 4),
      rootScore ν lam μ π hstar X (lengthEstimate lam μ hstar X) i σ ≤
        rootScore ν lam μ π hstar X (lengthEstimate lam μ hstar X) i (w i)

open scoped Matrix.Norms.Operator in
/-- The constant `Ĉ = ‖V⁻¹ Ψ⁻¹‖²_{∞→∞}` of the error bound, the square of the largest absolute
row sum of `V⁻¹ Ψ⁻¹`, for sequences of length `M`.

Source: W.-T. L. Fan and S. Roch, arXiv:1707.05711v3, Proposition 2. -/
def invOpNormSq (ν lam μ hstar : ℝ) (M : ℕ) : ℝ :=
  ‖(vandermondeEta lam μ hstar M)⁻¹ * (psiDiagonal ν lam μ hstar M)⁻¹‖ ^ 2

/-- The probability that the estimate from the chosen leaf states is not the root state.

Source: introduced here, for Definition 3 and Theorem 2 of W.-T. L. Fan and S. Roch,
arXiv:1707.05711v3. -/
def errorProb {m : ℕ} (Q : PMF (List ℕ → List (Fin 4))) (sel : Fin m → List ℕ)
    (F : (Fin m → List (Fin 4)) → List (Fin 4)) : ℝ≥0∞ :=
  Q.toOuterMeasure {f | F (fun i => f (sel i)) ≠ f []}

/-- The probability that the estimate from the chosen leaf states is the root state.

Source: introduced here, for Definition 3 of W.-T. L. Fan and S. Roch,
arXiv:1707.05711v3. -/
def correctProb {m : ℕ} (Q : PMF (List ℕ → List (Fin 4))) (sel : Fin m → List ℕ)
    (F : (Fin m → List (Fin 4)) → List (Fin 4)) : ℝ≥0∞ :=
  Q.toOuterMeasure {f | F (fun i => f (sel i)) = f []}

/-- **Consistent explicit root estimator for TKF91 under the big bang condition.** In the
taxon-rich setting of Assumption 1, with the TKF91 process run on each tree from the stationary
law at the root and only the leaf states observed, the explicit estimators of the root
reconstruction algorithm are consistent, and their error obeys a quantitative bound.

The big bang condition provides sequences `s_k → 0` in `(0, hstar/2]` along which
`|∂T^k(s_k)| → ∞`, and along any such sequence the estimators recover the root state with
probability tending to one (Theorem 1, whose printed statement asks only for `s_k → 0`).

Under the stationary root law, for every `ε > 0` the error is at most
`ε + C₁ exp(-C₂ |∂T^k(s)|) + C₃ s` for all `s ∈ (0, hstar/2]` and all `k` (Theorem 2). Started
from a fixed nonempty root sequence `x` of length `M`, it is at most
`2 exp(-C₁ |∂T^k(s)|) + C₂ M s + 8M exp(-|∂T^k(s)| / (8 Ĉ)) + C₃ M² Ĉ s` with
`Ĉ = ‖V⁻¹Ψ⁻¹‖²_{∞→∞}`, where `C₁` and `C₂` depend only on `hstar`, `μ` and `lam`, and `C₃`
also on `ν` (display (50) in the proof of Theorem 2). The source's text before that display
says that all three depend only on `h*`, `µ` and `λ`; it does not prove a `C₃` independent of
`ν`, since its Proposition 2, from which that term comes, carries a constant depending on `ν`.
The empty root sequence is left out, as the module documentation explains.

The estimator is explicit: it averages the first-nucleotide formula `p^σ_x(t)` over the chosen
leaf states and inverts the resulting linear system, rounding the estimated length. Any tie
among the maximizers of a row may be broken arbitrarily.

Source: W.-T. L. Fan and S. Roch, "Statistically consistent and computationally efficient
inference of ancestral DNA sequences in the TKF91 model under dense taxon sampling",
arXiv:1707.05711v3, Assumption 1, Definitions 2–3, Section 2.2 ("Important simplification"),
Section 2.3 (root reconstruction algorithm, displays (3)–(8)), Theorem 1 (consistency),
Theorem 2 and display (50) in its proof, Propositions 1–2,
https://doi.org/10.48550/arXiv.1707.05711; published in Bulletin of Mathematical Biology 82
(2020), 21, https://doi.org/10.1007/s11538-020-00693-3. -/
theorem_wanted consistent_explicit_root_estimator
    (lam μ hstar : ℝ) (hlam : 0 < lam) (hlamμ : lam < μ) (hhstar : 0 < hstar) :
    (∀ A : TaxonRich hstar, ∃ sk : ℕ → ℝ, (∀ k, sk k ∈ Set.Ioc 0 (hstar / 2)) ∧
      Tendsto sk atTop (nhds 0) ∧
      Tendsto (fun k => ((A.tree k).boundary (sk k)).card) atTop atTop) ∧
    (∀ (ν : ℝ) (π : Fin 4 → ℝ), 0 < ν → (∀ σ, 0 ≤ π σ) → ∑ σ, π σ = 1 →
      ∀ P : ℝ → List (Fin 4) → PMF (List (Fin 4)), IsTKF91 P ν lam μ π →
      ∀ stat : PMF (List (Fin 4)), IsStationaryLaw lam μ π stat →
      ∀ (A : TaxonRich hstar) (Q : ℕ → PMF (List ℕ → List (Fin 4))),
        (∀ k, IsTreeProcess P (A.tree k) stat (Q k)) →
      (∀ sk : ℕ → ℝ, (∀ k, sk k ∈ Set.Ioc 0 (hstar / 2)) → Tendsto sk atTop (nhds 0) →
          Tendsto (fun k => ((A.tree k).boundary (sk k)).card) atTop atTop →
        ∀ (m : ℕ → ℕ) (z sel : ∀ k, Fin (m k) → List ℕ),
          (∀ k, IsLeafChoice (A.tree k) (sk k) (z k) (sel k)) →
        ∀ F : (k : ℕ) → (Fin (m k) → List (Fin 4)) → List (Fin 4),
          (∀ k, IsRootEstimator ν lam μ π hstar (F k)) →
          Tendsto (fun k => correctProb (Q k) (sel k) (F k)) atTop (nhds 1)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
        ∀ s ∈ Set.Ioc 0 (hstar / 2), ∀ (k m : ℕ) (z sel : Fin m → List ℕ),
          IsLeafChoice (A.tree k) s z sel →
        ∀ F : (Fin m → List (Fin 4)) → List (Fin 4), IsRootEstimator ν lam μ π hstar F →
          errorProb (Q k) sel F ≤ ENNReal.ofReal (ε +
            C₁ * Real.exp (-C₂ * (((A.tree k).boundary s).card : ℝ)) + C₃ * s)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ ν : ℝ, 0 < ν → ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ π : Fin 4 → ℝ, (∀ σ, 0 ≤ π σ) → ∑ σ, π σ = 1 →
      ∀ P : ℝ → List (Fin 4) → PMF (List (Fin 4)), IsTKF91 P ν lam μ π →
      ∀ (A : TaxonRich hstar) (k : ℕ) (x : List (Fin 4)), x ≠ [] →
      ∀ Q : PMF (List ℕ → List (Fin 4)), IsTreeProcess P (A.tree k) (PMF.pure x) Q →
      ∀ s ∈ Set.Ioc 0 (hstar / 2), ∀ (m : ℕ) (z sel : Fin m → List ℕ),
        IsLeafChoice (A.tree k) s z sel →
      ∀ F : (Fin m → List (Fin 4)) → List (Fin 4), IsRootEstimator ν lam μ π hstar F →
        errorProb Q sel F ≤ ENNReal.ofReal
          (2 * Real.exp (-C₁ * (((A.tree k).boundary s).card : ℝ)) + C₂ * x.length * s +
            8 * x.length * Real.exp (-(((A.tree k).boundary s).card : ℝ) /
              (8 * invOpNormSq ν lam μ hstar x.length)) +
            C₃ * x.length ^ 2 * invOpNormSq ν lam μ hstar x.length * s))

end

end WantedExt.Biology.TKF91RootReconstructionWanted
