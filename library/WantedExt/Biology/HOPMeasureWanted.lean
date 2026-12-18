/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import Domains.Biology.Phylogenetics.HOPMeasure
public import Domains.Biology.Phylogenetics.OLAMeasureBound

/-!
# The HOP measure equals the hybrid number

For an ordering $\sigma$ of the taxa, the HOP construction labels the vertices of a rooted binary
phylogenetic tree and cuts it into paths, one ending at each leaf; the labels met along each path
form a block. The HOP distance of two trees under $\sigma$ counts the block labels left outside
longest common subsequences of corresponding blocks, and the HOP measure is the least HOP
distance over all orderings. The statements here say that the HOP distance is a metric for each
fixed ordering, that the HOP, ordered leaf attachment (OLA) and Phylo2Vec (P2V) measures are at
most the hybrid number, that the HOP measure equals the hybrid number, which equals the least
number of components minus one of an acyclic agreement forest, and that computing the hybrid
number and computing the HOP measure are NP-hard. The definitions are those of
`Domains.Biology.Phylogenetics.HOPMeasure`, which also proves that the HOP measure is not a metric
(`hopMeasure_not_metric`), and the OLA measure is `olaMeasure` of
`WantedExt.Biology.OLAMeasureBoundWanted`.

## References

* [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
  phylogenetic trees*][linz2025order]
-/

public section

namespace WantedExt.Biology.HOPMeasureWanted

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open WantedExt.Biology.OLAMeasureBoundWanted (clusters olaMeasure)
open Domains.Biology.Phylogenetics.HOPMeasure

variable {n : ℕ}

/-- **HOP vectors have $2n$ coordinates, and the HOP distance is a metric.** Let $\sigma$ be an
ordering of the taxa and $T$, $T'$, $T''$ trees whose leaves are the taxa, each exactly once. Then
the HOP vector of $T$
has $2n$ coordinates, $d^\sigma_{\mathrm{HOP}}(T, T) = 0$, $d^\sigma_{\mathrm{HOP}}(T, T') = 0$
exactly when $T$ and $T'$ have the same clusters, and
$d^\sigma_{\mathrm{HOP}}(T, T'') \le d^\sigma_{\mathrm{HOP}}(T, T') +
d^\sigma_{\mathrm{HOP}}(T', T'')$. With the symmetry `hopDist_comm`, $d^\sigma_{\mathrm{HOP}}$
is a metric on the trees, compared by their clusters.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 2.3, p. 5, and Section 2.4, p. 7)][linz2025order], which credits the
triangle inequality and the metric property to Chauve, Colijn and Zhang. -/
public theorem_wanted hopDist_isMetric (σ : Equiv.Perm (Fin n)) (T T' T'' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT'' : T''.leaves = (Finset.univ : Finset (Fin n)).val) :
    (hopVector σ T).length = 2 * n ∧ hopDist σ T T = 0 ∧
      (hopDist σ T T' = 0 ↔ clusters T = clusters T') ∧
      hopDist σ T T'' ≤ hopDist σ T T' + hopDist σ T' T''

/-- **The hybrid number is the maximum acyclic agreement forest number.** For trees $T$ and $T'$
whose leaves are the taxa, each exactly once, $h(T, T') = m_a(T, T')$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, Theorem 2, p. 9)][linz2025order], which credits it to Baroni,
Grünewald, Moulton and Semple. -/
public theorem_wanted hybridNumber_eq_acyclicAgreementNumber (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    hybridNumber T T' = acyclicAgreementNumber T T'

/-- **Order-dependent measures are at most the hybrid number.** For trees $T$ and $T'$ whose leaves
are the taxa, each exactly once, $d^*_{\mathrm{HOP}}(T, T') \le h(T, T')$,
$d^*_{\mathrm{OLA}}(T, T') \le h(T, T')$ and $d^*_{\mathrm{P2V}}(T, T') \le h(T, T')$, where
$d^*_{\mathrm{OLA}}$ is the OLA measure `olaMeasure`.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3.2, Theorem 4, p. 14)][linz2025order]. -/
public theorem_wanted measures_le_hybridNumber (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    hopMeasure T T' ≤ hybridNumber T T' ∧ olaMeasure T T' ≤ hybridNumber T T' ∧
      p2vMeasure T T' ≤ hybridNumber T T'

/-- **The HOP measure equals the hybrid number.** For trees $T$ and $T'$ whose leaves are the
taxa, each exactly once, $d^*_{\mathrm{HOP}}(T, T') = h(T, T')$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3.2, Theorem 5 and Lemma 7, p. 18)][linz2025order]. -/
public theorem_wanted hopMeasure_eq_hybridNumber (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    hopMeasure T T' = hybridNumber T T'

/-- **Computing the hybrid number is NP-hard.** SAT reduces in polynomial time to HYBRID NUMBER,
the problem whether $h(T, T') \le k$ for given trees $T$ and $T'$ and a bound $k$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3, p. 9)][linz2025order], which states that computing $h(T, T')$ is
NP-hard and credits this to Bordewich and Semple. -/
public theorem_wanted satDec_polyManyOneRed_hybridNumberDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hybridNumberDec

/-- **Computing the HOP measure is NP-hard.** SAT reduces in polynomial time to HOP MEASURE, the
problem whether $d^*_{\mathrm{HOP}}(T, T') \le k$ for given trees $T$ and $T'$ and a bound $k$.

Source: [S. Linz, K. St. John, C. Semple and K. Wicke, *Order-dependent dissimilarity measures on
phylogenetic trees* (Section 3.2, Corollary 1, p. 19)][linz2025order], which states that computing
$d^*_{\mathrm{HOP}}(T, T')$ is NP-hard. -/
public theorem_wanted satDec_polyManyOneRed_hopMeasureDec :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hopMeasureDec

end WantedExt.Biology.HOPMeasureWanted
