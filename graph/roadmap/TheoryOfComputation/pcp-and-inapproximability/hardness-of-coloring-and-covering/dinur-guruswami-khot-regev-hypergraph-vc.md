# Dinur–Guruswami–Khot–Regev: hardness of hypergraph vertex cover

Dinur, Guruswami, Khot and Regev proved, without any conjecture, that vertex cover in k-uniform hypergraphs is NP-hard to approximate within k − 1 − ε, using a new multilayered PCP.

**Theorem (Dinur–Guruswami–Khot–Regev, 2005).** For every integer $k \ge 3$ and every $\varepsilon > 0$, it is $\mathrm{NP}$-hard to approximate the minimum vertex cover of a $k$-uniform hypergraph within a factor $k - 1 - \varepsilon$.

## Expansion

The authors construct a multilayered label cover: $\ell$ layers of variables with projection constraints between every pair of layers, such that for any choice of a constant fraction of vertices in each of several layers, the induced constraints are weakly dense and hard to satisfy. Each variable is replaced by a long code over the $p$-biased cube with $p \approx 1 - 1/(k-1)$; a small vertex cover yields, in many layers, $p$-biased families that are $s$-wise intersecting, and an extremal result for $s$-wise intersecting families (an Erdős–Ko–Rado type bound under $\mu_p$) forces influential coordinates that decode a labelling.

Key unstated prerequisites needed before this node is ready for formalization:

- Multilayered label cover with smooth projections and weak density.
- Measure bounds for $s$-wise intersecting families under the $p$-biased measure.

## Depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Proof depends on

- [The PCP theorem: NP = PCP(O(log n), O(1))](../pcp-theorem.md)

## Sources

- I. Dinur, V. Guruswami, S. Khot and O. Regev, "A new multilayered PCP and the hardness of hypergraph vertex cover", SIAM Journal on Computing 34(5) (2005), 1129–1146, [doi:10.1137/S0097539704443057](https://doi.org/10.1137/S0097539704443057) (main theorem, stated in the abstract and Section 1).
