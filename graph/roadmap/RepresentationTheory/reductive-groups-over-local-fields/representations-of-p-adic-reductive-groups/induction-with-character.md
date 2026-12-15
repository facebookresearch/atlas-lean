# Induction with a character of a normalized subgroup

Let $G$ be an $\ell$-group, that is, a Hausdorff [topological group](../../../Topology/topological-groups/topological-group.md) in which the compact open subgroups form a base of neighbourhoods of the identity, with closed subgroups $M$ and $U$ such that $M$ normalises $U$, $M \cap U = \{e\}$ and $P = MU$ is closed in $G$. Let $\theta \colon U \to \mathbb{C}^\times$ be a locally constant character normalised by $M$. For a smooth representation (a representation on a complex vector space in which every vector has an open stabilizer) $(\rho, L)$ of $M$, let $I(L)$ be the space of functions $f \colon G \to L$ with $f(umg) = \theta(u)\, \mathrm{mod}_U(m)^{1/2}\, \rho(m) f(g)$ for all $u \in U$, $m \in M$ and $g \in G$, where $\mathrm{mod}_U(m)$, for $m \in M$, is the positive number with $d(mum^{-1}) = \mathrm{mod}_U(m)\,du$ for a [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) $du$ on $U$, such that there is an open subgroup $K_f$ of $G$, depending on $f$, with $f(gk) = f(g)$ for all $g \in G$ and $k \in K_f$. The induction $I_{U,\theta}(\rho)$, also written $I_{U,\theta}(G, M, \rho)$, is the representation of $G$ on $I(L)$ by right translation, $(\delta(g) f)(g') = f(g' g)$ for $g, g' \in G$.

## Depends on

- [Topological group](../../../Topology/topological-groups/topological-group.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)
## Proof depends on

None.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, "Induced representations of reductive p-adic groups. I", Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, <http://www.numdam.org/item?id=ASENS_1977_4_10_4_441_0>: §1.8(a), p. 444 (the induction $I_{U,\theta}$).
