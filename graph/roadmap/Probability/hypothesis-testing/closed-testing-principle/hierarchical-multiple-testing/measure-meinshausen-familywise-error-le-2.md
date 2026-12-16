# Meinshausen’s hierarchical procedure controls the familywise error rate

Let $T$ be a family
of clusters (subsets of $\{1, \dots, m\}$) with levels $a_C$ and p-values $p_C$; the hierarchical
procedure rejects a cluster $C \in T$ when $p_D \le a_D$ for every $D \in T$ containing $C$. Let $T$
be laminar, $\mu$ a measure, $H_0 \subseteq T$ the true-null clusters with valid p-values, and use
the levels $\alpha|C|/m$ with $\alpha \in [0, 1]$, read as $0$ when $m = 0$. Then the $\mu$-measure
of rejecting some true-null cluster is at most $\alpha$, without an independence assumption.

## Sources

- Meinshausen (2008), §2.3, Theorem 1, gives the probability bound for the rooted variable hierarchy and the true-null clusters of (8); the measure formulation for any laminar family and designated valid nulls is a generalisation.
