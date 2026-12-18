/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.Matrix.PosDef
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants
public import Domains.Chemistry.SpectralMolecularGraphTheory.HuckelModel

/-!
# Hall's alternant bond-order matrix theorem

For an alternant hydrocarbon, the Hückel charge–bond-order matrix of the neutral molecule is the
identity plus the sign of the adjacency matrix, and without nonbonding orbitals it is given by
inverse square roots.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Hall's alternant bond-order matrix theorem.** Let $G$ be a finite simple graph that is
bipartite with parts $S$ and its complement, with adjacency matrix $A$, and let $U$ be real
orthogonal and $\mu$ real with $A = U \operatorname{diag}(\mu) U^{\top}$. Let
$P = U \operatorname{diag}(n_i) U^{\top}$, where $n_i$ is $2$, $1$ or $0$ as $\mu_i$ is positive,
zero or negative: the charge–bond-order matrix $2P_+ + P_0$ of the neutral molecule, with $P_+$
and $P_0$ the orthogonal projections onto the sums of the eigenspaces with positive and with zero
eigenvalue. Let
$\operatorname{sgn}(A) = U \operatorname{diag}(\operatorname{sgn} \mu_i) U^{\top}$, where
$\operatorname{sgn} 0 = 0$. Then:

* $P = I + \operatorname{sgn}(A)$;
* $P$ is symmetric, $P_{rr} = 1$ for every vertex $r$, and $P_{rs} = 0$ for distinct vertices
  $r$ and $s$ in the same part;
* if $\det A \ne 0$, then the two parts have the same size, $(P/2)^2 = P/2$, there is a positive
  definite matrix $T$ with $T^2 A^2 = I$, and $P = I + AT$ for every such $T$;
* if $\det A \ne 0$ and $B$ is the block of $A$ with rows indexed by $S$ and columns by its
  complement, there is a positive definite matrix $T$ indexed by $S$ with $T^2 B B^{\top} = I$,
  and every such $T$ has $P_{rs} = (TB)_{rs}$ for all $r \in S$ and $s \notin S$.

A positive definite $T$ with $T^2 M = I$ is the inverse square root $M^{-1/2}$, so the last two
items say that $P = I + A (A^2)^{-1/2}$ and that the bond orders between the two parts are the
entries of $(B B^{\top})^{-1/2} B$.

Sources: [V. Gineityte, *Quasi-classical alternatives in quantum chemistry*, arXiv:1402.6268v1, 2014 (§12, Eqs. (12.1)–(12.2), pp. 54–55)](https://arxiv.org/pdf/1402.6268v1#page=54),
crediting G. G. Hall (Proc. R. Soc. Lond. A 229, 1955), where the charge–bond-order matrix of
an alternant hydrocarbon has diagonal blocks $I$ and off-diagonal blocks $RB$ and $B^{\top} R$
with $R = (B B^{\top})^{-1/2}$;
[E. H. Lieb, M. Loss and R. J. McCann, *Uniform density theorem for the Hubbard model*, arXiv:cond-mat/9304015v1, 1993 (pp. 4–5)](https://arxiv.org/pdf/cond-mat/9304015v1#page=4),
for $P_{rr} = 1$, and $P_{rs} = 0$ for distinct $r$ and $s$ in the same part, also when $A$ is
singular; the cited sources do not prove the identity $P = I + \operatorname{sgn}(A)$. -/
public theorem_wanted hall_bondOrderMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith (S : Set V) (S : Set V)ᶜ →
      IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      chargeBondOrderMatrix U μ = 1 + spectralCalculus U μ realSign ∧
      (chargeBondOrderMatrix U μ).IsSymm ∧
      (∀ r : V, chargeBondOrderMatrix U μ r r = 1) ∧
      (∀ r s : V, r ≠ s → (r ∈ S ↔ s ∈ S) → chargeBondOrderMatrix U μ r s = 0) ∧
      ((G.adjMatrix ℝ).det ≠ 0 →
        S.card = Sᶜ.card ∧
        (∃ T : Matrix V V ℝ, T.PosDef ∧ T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1) ∧
        (∃ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef ∧
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1) ∧
        ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) * ((1 / 2 : ℝ) • chargeBondOrderMatrix U μ) =
          (1 / 2 : ℝ) • chargeBondOrderMatrix U μ ∧
        (∀ T : Matrix V V ℝ, T.PosDef → T * T * (G.adjMatrix ℝ * G.adjMatrix ℝ) = 1 →
          chargeBondOrderMatrix U μ = 1 + G.adjMatrix ℝ * T) ∧
        ∀ T : Matrix {v // v ∈ S} {v // v ∈ S} ℝ, T.PosDef →
          T * T * ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1) *
            ((G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
              (fun v : {v // v ∉ S} => v.1))ᵀ) = 1 →
          ∀ (r : {v // v ∈ S}) (s : {v // v ∉ S}),
            chargeBondOrderMatrix U μ r.1 s.1 =
              (T * (G.adjMatrix ℝ).submatrix (fun v : {v // v ∈ S} => v.1)
                (fun v : {v // v ∉ S} => v.1)) r s)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
