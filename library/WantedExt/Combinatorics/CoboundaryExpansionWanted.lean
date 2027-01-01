/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.CoboundaryExpansion

/-!
# Deferred theorems on coboundary expansion and topological overlap

This module records the target theorem statements for complete simplicial complexes
(Linial–Meshulam–Wallach) and Gromov's topological overlap theorem for coboundary expanders,
building on `MathlibExt.Combinatorics.CoboundaryExpansion`.

* `linial_meshulam_complete`: coboundary expansion lower bound
  $h^i(\Delta_n^{(d)}) \ge \frac{n}{n - i - 1}$ for $0 \le i < d$ and $d + 1 \le n$.
* `gromov_topological_overlap`: weighted `PureWeightedComplex` generalization of Gromov's
  topological overlap theorem for $\varepsilon$-coboundary expanders.
* `gromov_topological_overlap_uniform`: uniform-norm specialization stating the $c$-fraction
  topological overlap property on `PureWeightedComplex.uniform`.

## References

* [N. Linial and R. Meshulam][linial2006homological],
  *Homological connectivity of random 2-complexes*, Combinatorica 26 (2006), 475–487.
* [R. Meshulam and N. Wallach][meshulam2006homologicalv1],
  *Homological connectivity of random $k$-dimensional complexes*,
  arXiv:math/0609773v1 (Random Structures Algorithms 34 (2009), 408–417).
* [M. Gromov][gromov2010singularities],
  *Singularities, expanders and topology of maps. Part 2*, Geom. Funct. Anal. 20 (2010), 416–526.
* [D. Dotterrer, T. Kaufman, and U. Wagner][dotterrer2016expansion],
  *On Expansion and Topological Overlap*, SoCG 2016 / arXiv:1506.04558.
* [A. Lubotzky][lubotzky2018high],
  *High dimensional expanders*, Proc. ICM 2018 / arXiv:1712.02526.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.CoboundaryExpansion

open MathlibExt.Combinatorics
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- **Linial–Meshulam–Wallach coboundary expansion bound for the complete complex.** For all
integers $d + 1 \le n$ and $0 \le i < d$, the $i$-th $\mathbb{F}_2$-coboundary expansion
constant of the uniformly weighted complete $d$-dimensional complex $\Delta_n^{(d)}$ satisfies

$$h^i(\Delta_n^{(d)}) \ge \frac{n}{n - i - 1} \ge 1.$$

Sources:
- [N. Linial and R. Meshulam (2006)][linial2006homological] (not read; unverified), for the
  $2$-dimensional binary case.
- [R. Meshulam and N. Wallach, §2, Proposition 2.1, eq. (3)][meshulam2006homologicalv1], for
  $b(\varphi) \ge \frac{n}{k+1} w(\varphi)$, yielding $n / (n - i - 1)$ after normalizing by
  face counts $\binom{n}{i+2}/\binom{n}{i+1} = (n - i - 1)/(i + 2)$.
- [A. Lubotzky, §3.2, Theorem 3.4][lubotzky2018high], stating the asymptotic $1 - o_d(1)$
  consequence for $\Delta_n^{(d)}$. -/
public theorem_wanted linial_meshulam_complete :
    ∀ {n d : ℕ} (hn : d + 1 ≤ n) {i : ℕ} (hi : i < d),
      (n : ℝ) / ((n : ℝ) - (i : ℝ) - 1) ≤ coboundaryExpansion (completeComplex n d hn) hi

/-- **Gromov's topological overlap theorem (weighted mass generalization).** For every $d \ge 1$
and $\varepsilon > 0$, there exists $c = c(d, \varepsilon) > 0$ such that every pure weighted
$d$-dimensional $\varepsilon$-coboundary expander has the weighted $c$-topological overlap
property: every continuous map $|K| \to \mathbb{R}^d$ maps $d$-faces of total `topLaw`-weight
at least $c$ onto a common point $p \in \mathbb{R}^d$.

Unlike the literal unweighted statement of [A. Lubotzky, §3.2, Theorem 3.5][lubotzky2018high]
(formalized separately as `gromov_topological_overlap_uniform`), this statement quantifies over
arbitrary full-support `PureWeightedComplex` weights; that weighted derivation follows from
[D. Dotterrer, T. Kaufman, and U. Wagner, Theorem 8, Remark 9, and §3][dotterrer2016expansion],
since local sparsity holds in the complement of a heavy vertex under normalized coboundary
expansion.

Sources:
- [D. Dotterrer, T. Kaufman, and U. Wagner, Theorem 8, Remark 9, and §3][dotterrer2016expansion].
- [M. Gromov, Geom. Funct. Anal. 20 (2010), 416–526][gromov2010singularities]
  (not read; unverified).
- [A. Lubotzky, §3.2, Theorem 3.5][lubotzky2018high], for the uniform special case. -/
public theorem_wanted gromov_topological_overlap :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ) (_hε : 0 < ε),
      ∃ c : ℝ, 0 < c ∧
        ∀ (K : Finset (Finset ℕ)) (X : PureWeightedComplex K d),
          IsCoboundaryExpander X ε → HasTopologicalOverlap X c

/-- **Gromov's topological overlap theorem (uniform specialization).** For every $d \ge 1$ and
$\varepsilon > 0$, there exists $c = c(d, \varepsilon) > 0$ such that every pure $d$-dimensional
simplicial complex `K` whose uniform weighting is an $\varepsilon$-coboundary expander has the
uniform $c$-topological overlap property: every continuous map $|K| \to \mathbb{R}^d$ maps at
least a $c$-fraction of its $(d+1)$-vertex top simplices onto a common point
$p \in \mathbb{R}^d$.

Sources:
- [M. Gromov, Geom. Funct. Anal. 20 (2010), 416–526][gromov2010singularities]
  (not read; unverified).
- [A. Lubotzky, §3.2, Theorem 3.5][lubotzky2018high]. -/
public theorem_wanted gromov_topological_overlap_uniform :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ) (_hε : 0 < ε),
      ∃ c : ℝ, 0 < c ∧
        ∀ (K : Finset (Finset ℕ)) (hK : IsSimplicialComplex K)
          (hc : ∀ τ ∈ K, ∃ σ : facesOfCard K (d + 1), τ ⊆ σ.1)
          (hne : (facesOfCard K (d + 1)).Nonempty),
          IsCoboundaryExpander (PureWeightedComplex.uniform hK hc hne) ε →
            HasUniformTopologicalOverlap K d c

end MathlibExt.Combinatorics.CoboundaryExpansion
