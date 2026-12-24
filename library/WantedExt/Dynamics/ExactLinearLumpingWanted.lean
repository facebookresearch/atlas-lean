/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.ExactLinearLumping

/-!
# Exact linear lumping of rational dynamical systems

For a system $\dot{\mathbf x} = \mathbf f(\mathbf x)$ with rational right-hand side, a matrix of
full row rank is a lumping exactly when its row space is invariant under the Jacobian matrices of
$\mathbf f$, or under any family of matrices spanning the same space; the minimal invariant
subspace containing the observables is the row space of the constrained lumping of least
dimension; a randomly sampled point gives a Jacobian matrix outside the span of earlier
evaluations with high probability; and the randomized sampler and lumping algorithm built on these
facts succeed with probability at least $1 - d\varepsilon$, where $d$ is the dimension of the span
of the Jacobian matrices. This module states that target for the definitions of
`MathlibExt.Dynamics.ExactLinearLumping`.

## Main results

* `WantedExt.Dynamics.ExactLinearLumpingWanted.exactLinearLumping`: the target statement.

The module `MathlibExt.Dynamics.ExactLinearLumping` proves the first item of the target
statement as `IsLumping.isConstrainedLumping_partitionMatrix` and the fourth as
`RationalVectorField.minimalInvariant_jacobian_eq`.

## References

* A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational dynamical
  systems*, arXiv:2201.13373v3, 2022 (not read; unverified).
-/

public section

namespace WantedExt.Dynamics.ExactLinearLumpingWanted

open MathlibExt.Dynamics.ExactLinearLumping Matrix Submodule

open Classical in
/-- **Exact linear lumping of rational dynamical systems.** Let $\mathbf f$ be a rational vector
field on $\mathbb R^n$ (`RationalVectorField`) with domain $U$ and Jacobian matrix $J$, let
$\mathcal J = \{J(\mathbf x) : \mathbf x \in U\}$, and write $\operatorname{rowspan}(L)$ for the
row space of a matrix $L$. Here $\mathbf f = (p_1/q_1, \dots, p_n/q_n)$ with polynomials $p_i$ and
nonzero polynomials $q_i$ in $n$ real variables, $U$ is the set of points where no $q_i$ vanishes,
and $J(\mathbf x)$ is the matrix of partial derivatives of $\mathbf f$ at $\mathbf x \in U$. A
matrix $L \in \mathbb R^{m \times n}$ of rank $m$ is a lumping of
$\dot{\mathbf x} = \mathbf f(\mathbf x)$ if there is a rational vector field $\mathbf g$ on
$\mathbb R^m$ such that, for every $\mathbf x \in U$, the point $L\mathbf x$ lies in the domain of
$\mathbf g$ and $L\,\mathbf f(\mathbf x) = \mathbf g(L\mathbf x)$; for observables $M\mathbf x$ it
is a constrained lumping if moreover every row of $M$ lies in $\operatorname{rowspan}(L)$.

1. If the matrix $L$ of a map $c$ that puts the $n$ variables into $m$ classes, with
   $(L\mathbf x)_j = \sum_{c(i) = j} x_i$ (`partitionMatrix`), is a lumping of
   $\dot{\mathbf x} = \mathbf f(\mathbf x)$ (`IsLumping`), then it is a constrained lumping
   (`IsConstrainedLumping`) for the single observable $x_1 + \dots + x_n$.
2. For every set $B$ of $n \times n$ matrices that spans the same space as $\mathcal J$, a matrix
   $L \in \mathbb R^{m \times n}$ of rank $m$ is a lumping if and only if
   $\operatorname{rowspan}(LA) \subseteq \operatorname{rowspan}(L)$ for every $A \in B$.
3. For observables $M\mathbf x$ with $M \in \mathbb R^{p \times n}$, let $V$ be the smallest
   subspace of row vectors that contains the rows of $M$ and is invariant under every matrix of
   $\mathcal J$ (`minimalInvariant`). A matrix $L$ of rank $m$ with
   $\operatorname{rowspan}(L) = V$ is a constrained lumping, every constrained lumping has
   dimension at least $m$, and every constrained lumping of dimension $m$ has row space $V$.
4. If $J(\mathbf x) = \sum_{k=1}^N c_k(\mathbf x) J_k$ for $\mathbf x \in U$, with constant
   matrices $J_1, \dots, J_N$ and real functions $c_1, \dots, c_N$ that are linearly independent
   on $U$, then for every subspace $W$ of row vectors the smallest subspace that contains $W$ and
   is invariant under every matrix of $\mathcal J$ is the smallest one that contains $W$ and is
   invariant under $J_1, \dots, J_N$.
5. There are points $\mathbf x_1, \dots, \mathbf x_s \in U$ such that, for every subspace $W$ of
   row vectors, the smallest subspace that contains $W$ and is invariant under every matrix of
   $\mathcal J$ is the smallest one that contains $W$ and is invariant under
   $J(\mathbf x_1), \dots, J(\mathbf x_s)$.
6. Let $0 < \varepsilon < 1$, let the numerators and the denominators of $\mathbf f$ have total
   degree at most $D_n$ and $D_d$ respectively, and let $\mathbf x_1, \dots, \mathbf x_k \in U$ be
   points such that $J(\mathbf x_1), \dots, J(\mathbf x_k)$ do not span the space spanned by
   $\mathcal J$. For every integer $N > (D_n + (2k + 1) D_d)/\varepsilon + n D_d$, fewer than a
   fraction $\varepsilon$ of the points of $\{1, \dots, N\}^n$ that lie in $U$ have a Jacobian
   matrix in the span of $J(\mathbf x_1), \dots, J(\mathbf x_k)$.
7. Let $\varepsilon$, $D_n$ and $D_d$ be as in item 6, and let $d$ be the dimension of the span of
   $\mathcal J$. Let the sampler draw $n^2 + 1$ independent points, the $(k+1)$-th uniformly from
   the points of $\{1, \dots, N_k\}^n$ that lie in $U$, where
   $N_k = \lfloor (D_n + (2k + 1) D_d)/\varepsilon + n D_d \rfloor + 1$ (`samplerDraws`), and
   return the points $\mathbf x_1, \dots, \mathbf x_s$ drawn before the first point whose
   Jacobian matrix lies in the span of the Jacobian matrices of the points drawn before it
   (`samplerPoints`). With probability at least $1 - d\varepsilon$, the matrices
   $J(\mathbf x_1), \dots, J(\mathbf x_s)$ span the same space as $\mathcal J$.
8. In the setting of item 7, for observables $M\mathbf x$ with $M \in \mathbb R^{p \times n}$, with
   probability at least $1 - d\varepsilon$ every matrix $L$ of rank $m$ whose row space is the
   smallest subspace that contains the rows of $M$ and is invariant under
   $J(\mathbf x_1), \dots, J(\mathbf x_s)$ is a constrained lumping, and every constrained lumping
   has dimension at least $m$.

Source: A. Jiménez-Pastor, J. P. Jacob and G. Pogudin, *Exact linear reduction for rational
dynamical systems*, arXiv:2201.13373v3, 2022; item 1: Section 2.1, Remark 4; item 2: Section 3,
Lemma 6, with its proof in the Appendix and the criterion credited in Section 2.2 to its reference
20 (not read; unverified); item 3: Section 2.2, Algorithm 1, Remark 7 and Proposition 10; item 4:
Algorithm 1, Step (2), with Remark 7, and Section 3.1, stated there for distinct monomials and for
distinct monomials over a common denominator; item 5: Appendix, proof of Lemma 6; item 6:
Proposition 11 and its proof in the Appendix; item 7: Section 3.3, Algorithm 4 and Proposition 12;
item 8: Section 3.2, Algorithm 3 and Proposition 10 (not read; unverified). Propositions 10 and 12
there state the probability $1 - \varepsilon$; the bound $1 - d\varepsilon$ in items 7 and 8 is
derived here. The uniqueness in item 3, and item 4 for linearly independent rational coefficient
functions, are stated on the ATLAS roadmap page *Exact linear lumping of rational dynamical
systems*; item 4 for arbitrary real coefficient functions is derived here. -/
public theorem_wanted exactLinearLumping {n : ℕ} (F : RationalVectorField n) :
    (∀ (m : ℕ) (c : Fin n → Fin m), IsLumping F (partitionMatrix c) →
      IsConstrainedLumping F (Matrix.of fun (_ : Fin 1) (_ : Fin n) => (1 : ℝ))
        (partitionMatrix c)) ∧
    (∀ B : Set (Matrix (Fin n) (Fin n) ℝ), span ℝ B = span ℝ (F.jacobian '' F.domain) →
      ∀ (m : ℕ) (L : Matrix (Fin m) (Fin n) ℝ), L.rank = m →
        (IsLumping F L ↔ ∀ A ∈ B, span ℝ (Set.range (L * A)) ≤ span ℝ (Set.range L))) ∧
    (∀ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℝ) (m : ℕ) (L : Matrix (Fin m) (Fin n) ℝ),
      L.rank = m →
      span ℝ (Set.range L) = minimalInvariant (F.jacobian '' F.domain) (span ℝ (Set.range M)) →
        IsConstrainedLumping F M L ∧
          (∀ (m' : ℕ) (L' : Matrix (Fin m') (Fin n) ℝ), IsConstrainedLumping F M L' → m ≤ m') ∧
          ∀ L' : Matrix (Fin m) (Fin n) ℝ, IsConstrainedLumping F M L' →
            span ℝ (Set.range L') = span ℝ (Set.range L)) ∧
    (∀ (N : ℕ) (c : Fin N → (Fin n → ℝ) → ℝ) (J : Fin N → Matrix (Fin n) (Fin n) ℝ),
      (∀ x ∈ F.domain, F.jacobian x = ∑ k, c k x • J k) →
      LinearIndependent ℝ (fun k => F.domain.domRestrict (c k)) →
      ∀ W : Submodule ℝ (Fin n → ℝ),
        minimalInvariant (F.jacobian '' F.domain) W = minimalInvariant (Set.range J) W) ∧
    (∃ (s : ℕ) (pts : Fin s → Fin n → ℝ), (∀ l, pts l ∈ F.domain) ∧
      ∀ W : Submodule ℝ (Fin n → ℝ), minimalInvariant (F.jacobian '' F.domain) W =
        minimalInvariant (Set.range fun l => F.jacobian (pts l)) W) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ Dn Dd : ℕ, (∀ i, (F.num i).totalDegree ≤ Dn) →
      (∀ i, (F.den i).totalDegree ≤ Dd) →
      ∀ (k : ℕ) (pts : Fin k → Fin n → ℝ), (∀ l, pts l ∈ F.domain) →
        span ℝ (Set.range fun l => F.jacobian (pts l)) ≠ span ℝ (F.jacobian '' F.domain) →
        ∀ N : ℕ, ((Dn : ℝ) + (2 * k + 1) * Dd) / ε + n * Dd < N →
          (((Finset.univ.filter fun z : Fin n → Fin N =>
              (fun i => ((z i : ℕ) : ℝ) + 1) ∈ F.domain ∧
                F.jacobian (fun i => ((z i : ℕ) : ℝ) + 1) ∈
                  span ℝ (Set.range fun l => F.jacobian (pts l))).card : ℕ) : ℝ) <
            ε * ((Finset.univ.filter fun z : Fin n → Fin N =>
              (fun i => ((z i : ℕ) : ℝ) + 1) ∈ F.domain).card : ℕ)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ Dn Dd : ℕ, (∀ i, (F.num i).totalDegree ≤ Dn) →
      (∀ i, (F.den i).totalDegree ≤ Dd) →
      (1 - (Module.finrank ℝ (span ℝ (F.jacobian '' F.domain)) : ℝ) * ε) *
          ((F.samplerDraws Dn Dd ε).card : ℝ) ≤
        (((F.samplerDraws Dn Dd ε).filter fun z =>
          span ℝ (F.jacobian '' F.samplerPoints z) = span ℝ (F.jacobian '' F.domain)).card : ℝ)) ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ Dn Dd : ℕ, (∀ i, (F.num i).totalDegree ≤ Dn) →
      (∀ i, (F.den i).totalDegree ≤ Dd) → ∀ (p : ℕ) (M : Matrix (Fin p) (Fin n) ℝ),
      (1 - (Module.finrank ℝ (span ℝ (F.jacobian '' F.domain)) : ℝ) * ε) *
          ((F.samplerDraws Dn Dd ε).card : ℝ) ≤
        (((F.samplerDraws Dn Dd ε).filter fun z =>
          ∀ (m : ℕ) (L : Matrix (Fin m) (Fin n) ℝ), L.rank = m →
            span ℝ (Set.range L) =
                minimalInvariant (F.jacobian '' F.samplerPoints z) (span ℝ (Set.range M)) →
              IsConstrainedLumping F M L ∧
                ∀ (m' : ℕ) (L' : Matrix (Fin m') (Fin n) ℝ), IsConstrainedLumping F M L' →
                  m ≤ m').card : ℝ)

end WantedExt.Dynamics.ExactLinearLumpingWanted
