/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.TreeHMMSpectral
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Consistency of product-projection spectral learning for tree HMMs

C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large Structured HMMs
for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.3, Theorem 1, and
Appendix D, Theorem 2.

The data are `N` independent observation triples `X 0, …, X (N - 1)`, each distributed as the
first three observations `TreeHMM.obsLaw` of a tree HMM `M`. Algorithm 1 is run on their
empirical law `empiricalLaw`; `TreeHMM.IsAlgorithmOneOutput` allows every choice of top
singular vectors and of whitening eigenvectors. The tensor power step of Algorithm 3 is a
routine `td` with the recovery guarantee `IsRobustDecomposer td c₀ C₀` (constants `c₀ > 0` and
`C₀`), in place of the randomized robust tensor power method, so no probability over random
initializations appears. Columns are matched through permutations `σ u` of the hidden states,
one for each node, and the same permutations serve the estimates of Algorithm 2.

* `consistency` (Theorem 1): under Assumptions 1 and 2, there is `ε(N) → 0` such that the
  probability that every output of Algorithm 1 is within `ε(N)` of the emission matrices, in
  operator norm and up to column permutations, tends to `1`.
* `finiteSample` (Theorem 2): there is a constant `C`, depending only on `c₀` and `C₀`, such
  that, for `0 < δ ≤ 1/2`, `N ≥ C max(…)` samples give, with probability at least `1 - δ`,
  estimates within `ε` of the emission matrices, of the law of the root's first state `z¹ᵣ` and
  the joint law of `(z²ᵣ, z¹ᵣ)` at the root `r`, and, for every node `u` with parent `w`, of the
  joint laws of `(z¹ᵤ, z¹_w)` and of `(z²ᵤ, z²_w, z¹ᵤ)`, all up to one permutation per node.

The exact population identities behind both theorems (path partitioning, product projections
and the projected symmetrization of Lemma 8) are proved in
`Domains.Biology.Omics.TreeHMMSpectral`, and whitened recovery in
`MathlibExt.LinearAlgebra.TensorContraction`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace WantedExt.Biology.TreeHMMSpectralWanted

open Domains.Biology.Omics.TreeHMMSpectral MathlibExt.LinearAlgebra.TensorContraction

/-- **Consistency of product-projection spectral learning for tree HMMs.** Let `M` be a tree
HMM with node set `V`, `m` hidden states and `n` observations per node, such that every
emission matrix `Oᵘ` and every node co-occurrence matrix `P^{u,u}_{2,1}` has rank `m`
(Assumption 1) and, for every node `u` with root-to-`u` path `H_u`, the path co-occurrence
matrix `P^{H_u,H_u}_{1,2}` has rank `m^{|H_u|}` (Assumption 2). Let `td` be a tensor routine
with recovery constants `c₀ > 0` and `C₀`. Let `X 0, X 1, …` be independent measurable random
observation triples on a probability space, each with law `M.obsLaw`. Then there is
`ε(N) → 0` such that, as `N → ∞`, the probability of the following event tends to `1`: for
every output `Ô` of Algorithm 1 on the empirical law of `X 0, …, X (N - 1)` there are
permutations `σ u` of the hidden states with `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ ε(N)` in operator norm for
every node `u`, where `Ôᵘ Π^{σ u}` has `i`-th column the `σ u i`-th column of `Ôᵘ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.3,
Assumptions 1–2 and Theorem 1; A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky,
*Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014),
Theorem 5.1. -/
public theorem_wanted consistency {V : Type*} [Fintype V] [DecidableEq V] {m n : ℕ}
    (M : TreeHMM V m n)
    (hnode : ∀ v, (M.O v).rank = m ∧ (nodeMoment12 M.obsLaw v)ᵀ.rank = m)
    (hpath : ∀ u, (pathMoment12 M.obsLaw (M.path u)).rank = Fintype.card (M.path u → Fin m))
    (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ) {c₀ C₀ : ℝ} (hc₀ : 0 < c₀)
    (htd : IsRobustDecomposer td c₀ C₀)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ObsTriple V n) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun N => P.real {ω | ∀ Ohat : V → Matrix (Fin n) (Fin m) ℝ,
        M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin m),
            ∀ u, IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) (ε N)}) atTop (𝓝 1)

/-- **Finite-sample accuracy of product-projection spectral learning for tree HMMs.** For
recovery constants `c₀ > 0` and `C₀` there is `C > 0` with the following property. Let `M`
be a tree HMM with `D = card V` nodes, `m` hidden states and `n` observations per node, and
`td` a tensor routine with recovery constants `c₀`, `C₀`. Let `σ₁, σ₂, σ₃, π_min > 0` be lower
bounds: `σ₁` on the `m`-th singular value of every `Oᵘ`, `σ₂` on the `m`-th singular value of
every `P^{u,u}_{1,2}`, `σ₃` on the `m^{|H_u|}`-th singular value of every `P^{H_u,H_u}_{1,3}`,
and `π_min` on every probability `πᵘᵢ` of state `i` at node `u` at time `2`. Let
`0 < δ ≤ 1/2`, `ε > 0`, and let `X 0, X 1, …` be independent measurable random observation
triples on a probability space, each with law `M.obsLaw`. If `N` is at least `C` times the
maximum of `D² / (σ₂² σ₃²)`, `m / (σ₁² σ₂²)`, `m² / (σ₁⁶ σ₃⁶ π_min³)`,
`m / (σ₂² σ₁⁸ ε²)` and `m² / (σ₃⁶ σ₁¹⁴ π_min⁴ ε²)`, each times `log (D / δ)`, then with
probability at least `1 - δ` every output `Ô` of Algorithm 1 on the empirical law of
`X 0, …, X (N - 1)` admits permutations `σ u` of the hidden states such that, for every node
`u` and with each estimate computed by Algorithm 2 from `Ô` and the same empirical law:

* `‖Oᵘ - Ôᵘ Π^{σ u}‖ ≤ ε` in operator norm;
* if `u` is the root, the initial-law estimate, read through `σ u`, is within `ε` of the law of
  `z¹ᵤ`, and the pair estimate, read through `σ u` in both indices, is within `ε` in operator
  norm of the joint law of `(z²ᵤ, z¹ᵤ)`;
* if `u` has parent `w`, the initial pair estimate, read through `(σ u, σ w)`, is within `ε` in
  operator norm of the joint law of `(z¹ᵤ, z¹_w)`, and the transition estimate, read through
  `(σ u, σ w, σ u)`, is within `ε` in tensor operator norm of the joint law of
  `(z²ᵤ, z²_w, z¹ᵤ)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D, Theorem 2,
with Algorithm 2 of Appendix A; A. Anandkumar, R. Ge, D. Hsu, S. M. Kakade and M. Telgarsky,
*Tensor decompositions for learning latent variable models*, J. Mach. Learn. Res. 15 (2014),
Theorem 5.1. -/
public theorem_wanted finiteSample (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] [DecidableEq V] {m n : ℕ} (M : TreeHMM V m n)
      (td : (Fin m → Fin m → Fin m → ℝ) → Fin m → Fin m → ℝ), IsRobustDecomposer td c₀ C₀ →
      ∀ σ₁ σ₂ σ₃ πmin δ ε : ℝ, 0 < σ₁ → 0 < σ₂ → 0 < σ₃ → 0 < πmin → 0 < δ → δ ≤ 1 / 2 → 0 < ε →
      (∀ u, IsSingularLowerBound (M.O u) m σ₁) →
      (∀ u, IsSingularLowerBound (nodeMoment12 M.obsLaw u) m σ₂) →
      (∀ u, IsSingularLowerBound (pathMoment13 M.obsLaw (M.path u))
        (Fintype.card (M.path u → Fin m)) σ₃) →
      (∀ u i, πmin ≤ M.nodeStateLaw u i) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → ObsTriple V n), (∀ i, Measurable (X i)) → iIndepFun X P →
        (∀ i x, P.real {ω | X i ω = x} = M.obsLaw x) →
      ∀ N : ℕ, C * Real.log (Fintype.card V / δ) *
          max (max (max ((Fintype.card V : ℝ) ^ 2 / (σ₂ ^ 2 * σ₃ ^ 2)) (m / (σ₁ ^ 2 * σ₂ ^ 2)))
            (max (m ^ 2 / (σ₁ ^ 6 * σ₃ ^ 6 * πmin ^ 3)) (m / (σ₂ ^ 2 * σ₁ ^ 8 * ε ^ 2))))
            (m ^ 2 / (σ₃ ^ 6 * σ₁ ^ 14 * πmin ^ 4 * ε ^ 2)) ≤ N →
        1 - δ ≤ P.real {ω | ∀ Ohat : V → Matrix (Fin n) (Fin m) ℝ,
          M.IsAlgorithmOneOutput td (empiricalLaw (fun i => X i ω) N) Ohat →
          ∃ σ : V → Equiv.Perm (Fin m), ∀ u,
            IsOpNormLE (M.O u - (Ohat u).submatrix id (σ u)) ε ∧
            (u = M.root →
              IsVecNormLE (fun i => rootInitEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u
                (σ u i) - M.initLaw u i) ε ∧
              IsOpNormLE ((rootPairEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) u).submatrix
                (σ u) (σ u) - M.rootPairLaw u) ε) ∧
            ∀ w, M.parent u = some w →
              IsOpNormLE ((initEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u
                w).submatrix (σ u) (σ w) - M.initPairLaw u w) ε ∧
              IsTensorOpNormLE (fun i j k =>
                transEstimate (empiricalLaw (fun i => X i ω) N) (Ohat u) (Ohat w) u w (σ u i)
                  (σ w j) (σ u k) - M.transTripleLaw u w i j k) ε}

end WantedExt.Biology.TreeHMMSpectralWanted
