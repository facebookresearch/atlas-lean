/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PowerLawInjectivity
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Determinant criteria for injectivity under power-law kinetics

Wiuf and Feliu characterize when the stoichiometric matrix $A$ of a network of interacting species
is injective over the power-law kinetics with a fixed kinetic order $V$, which precludes multiple
positive steady states in every stoichiometric class: through the Jacobian determinant of the
extended rate function, its expansion in the rate constants, and the signs of the products of
minors $\det(A_{I,J}) \det(V_{J,I})$. The kinetics, injectivity, reduced bases, the extended rate
function and the products of minors are those of `Domains.Biology.Dynamics.PowerLawInjectivity`;
the species formation rate function is the mass-action field with real powers of the network
`network A V` there.

## References

* C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
  multistationarity in networks of interacting species*, arXiv:1202.3621v3: Definition 5.1,
  Propositions 5.2 and 5.3 (Section 5), Definitions 6.1, 6.3 and 6.5 with (6.4) (Section 6),
  Definition 7.1 (Section 7), Theorem 8.1 and Propositions 8.2 and 8.4 (Section 8).
-/

public section

namespace WantedExt.Biology.Dynamics.PowerLawInjectivityWanted

open Domains.Biology.Dynamics.PowerLawInjectivity

/-- **Determinant criterion for injectivity of reaction networks under power-law kinetics** (Wiuf
and Feliu, Theorem 8.1 and Propositions 8.2 and 8.4). Let $A$ be a real $n \times m$ matrix of rank
$s$, the stoichiometric matrix of a network of interacting species, let $V$ be a real $m \times n$
kinetic order with rows $v_j$, and let $\omega^1, \dots, \omega^d$ be a reduced basis of
$\operatorname{im}(A)^\perp$ for the given order of the species. For a rate vector
$\kappa = (k_1, \dots, k_m)$, let $f_{\kappa, V}(c) = A K(c)$ be the species formation rate function
of the power-law kinetics $K_j(c) = k_j c^{v_j}$, where $c^{v_j} = \prod_i c_i^{v_{j i}}$ (the
mass-action field with real powers of the network whose reaction $j$ has source $v_j$ and product
$v_j + A_{\cdot j}$), and let $\tilde f_{\kappa, V}$ be the extended rate function, $f_{\kappa, V}$
with its first $d$ components replaced by the conservation laws $\omega^i \cdot c$. Call $A$
injective over the power-law kinetics with kinetic order $V$ if, for every $\kappa$ with positive
entries, $f_{\kappa, V}$ takes different values at any two distinct $a, b \in \mathbb R^n_{>0}$ with
$a - b \in \operatorname{im} A$. Then:

1. for every $\kappa$ and every $c \in \mathbb R^n_{>0}$, the kernel of the Jacobian
   $J_c(f_{\kappa, V})$ meets $\operatorname{im} A$ only in $0$ exactly when
   $\det J_c(\tilde f_{\kappa, V}) \ne 0$: a positive steady state, degenerate when that kernel
   meets $\operatorname{im} A$ in a nonzero vector, is degenerate exactly when this determinant
   vanishes;
2. $A$ is injective over the power-law kinetics with kinetic order $V$ exactly when
   $\det J_c(\tilde f_{\kappa, V}) \ne 0$ for all $c \in \mathbb R^n_{>0}$ and all
   $\kappa \in \mathbb R^m_{>0}$;
3. for every $\kappa$ and every $c \in \mathbb R^n_{>0}$, $\det J_c(\tilde f_{\kappa, V})$ is the
   polynomial in $\kappa$, homogeneous of degree $s$ and linear in each $k_j$, whose coefficient of
   $\prod_{j \in J} k_j$, for a set $J$ of $s$ reactions, is
   $c^{-\mathbf 1 + \sum_{j \in J} v_j} \sum_I \det(A_{I,J}) \det(V_{J,I}) \prod_{i \notin I} c_i$,
   the sum over the sets $I$ of $s$ species, where
   $c^{-\mathbf 1 + \sum_{j \in J} v_j} = \prod_i c_i^{-1 + \sum_{j \in J} v_{j i}}$;
4. $A$ is injective over the power-law kinetics with kinetic order $V$ exactly when the nonzero
   products $\det(A_{I,J}) \det(V_{J,I})$, over the sets $I$ of $s$ species and $J$ of $s$
   reactions, all have the same sign, and at least one of these products is nonzero.

Source: C. Wiuf and E. Feliu, *Power-law kinetics and determinant criteria for the preclusion of
multistationarity in networks of interacting species*, arXiv:1202.3621v3: (6.4) in Section 6, from
Proposition 5.2, with Definition 6.3 (item 1); Theorem 8.1 (item 2); Proposition 8.2 (item 3); and
Proposition 8.4 (item 4); under the source's standing assumption that the species are ordered so
that a reduced basis exists (Section 6). -/
theorem_wanted determinantCriteria {n m d : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (V : Matrix (Fin m) (Fin n) ℝ) (hd : d ≤ n) {ω : Fin d → Fin n → ℝ}
    (hω : IsReducedBasis A hd ω) :
    (∀ (κ : Fin m → ℝ) (c : Fin n → ℝ), (∀ i, 0 < c i) →
      (LinearMap.ker (fderiv ℝ ((network A V).massActionField κ) c).toLinearMap ⊓
          LinearMap.range A.mulVecLin = ⊥ ↔
        LinearMap.det (fderiv ℝ (extendedRate A ω κ V) c).toLinearMap ≠ 0)) ∧
    (IsInjectiveOver A V ↔ ∀ c : Fin n → ℝ, (∀ i, 0 < c i) → ∀ κ : Fin m → ℝ, (∀ j, 0 < κ j) →
      LinearMap.det (fderiv ℝ (extendedRate A ω κ V) c).toLinearMap ≠ 0) ∧
    (∀ (κ : Fin m → ℝ) (c : Fin n → ℝ), (∀ i, 0 < c i) →
      LinearMap.det (fderiv ℝ (extendedRate A ω κ V) c).toLinearMap =
        ∑ J : {J : Finset (Fin m) // J.card = A.rank}, (∏ j ∈ J.1, κ j) *
          ((∏ i, c i ^ (-1 + ∑ j ∈ J.1, V j i)) *
            ∑ I : {I : Finset (Fin n) // I.card = A.rank},
              minorProduct A V I.1 J.1 I.2 J.2 * ∏ i ∈ I.1ᶜ, c i)) ∧
    (IsInjectiveOver A V ↔
      (∀ (I I' : Finset (Fin n)) (J J' : Finset (Fin m)) (hI : I.card = A.rank)
          (hJ : J.card = A.rank) (hI' : I'.card = A.rank) (hJ' : J'.card = A.rank),
          0 ≤ minorProduct A V I J hI hJ * minorProduct A V I' J' hI' hJ') ∧
        ∃ (I : Finset (Fin n)) (J : Finset (Fin m)) (hI : I.card = A.rank) (hJ : J.card = A.rank),
          minorProduct A V I J hI hJ ≠ 0)

end WantedExt.Biology.Dynamics.PowerLawInjectivityWanted
