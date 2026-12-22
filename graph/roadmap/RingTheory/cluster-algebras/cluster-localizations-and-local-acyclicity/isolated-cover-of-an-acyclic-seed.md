# Covering an acyclic cluster algebra by isolated cluster algebras

Let $\mathcal A$ be a cluster algebra with normalized coefficients in $\mathbb Z\mathbb P$, the integral group ring of a semifield $\mathbb P$. Here $\mathbb P$ is a torsion-free abelian multiplicative group with a commutative, associative auxiliary addition $\oplus$ over which multiplication distributes. A rank-$n$ seed consists of a cluster $\mathbf x=(x_1,\ldots,x_n)$, coefficients $\mathbf y\in\mathbb P^n$, and a skew-symmetrizable $n\times n$ integer matrix $B$. The cluster freely generates the ambient rational function field over $\operatorname{Frac}(\mathbb Z\mathbb P)$.

For a seed draw an arrow from $i$ to $j$ when $B_{ji}>0$. Call $\mathcal A$ *acyclic* if at least one seed has no directed cycle, and *isolated* if the exchange matrix is zero in every seed (equivalently, in one seed).

Freezing variables in a seed makes them invertible coefficients and leaves only the other directions available for mutation. Write $d$ for the product of the variables frozen in that seed. The resulting algebra is a *cluster localization* when it equals $\mathcal A[d^{-1}]$ inside the ambient field. A family of cluster localizations $\{\mathcal A_i\}_{i\in I}$ is a *cover* if every prime ideal $\mathfrak p$ of $\mathcal A$ satisfies $\mathfrak p\mathcal A_i\ne\mathcal A_i$ for at least one $i$. Different members may come from different seeds.

If $\mathcal A$ is acyclic, it has a cover in which every $\mathcal A_i$ is isolated.

## Depends on

- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md) and [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md), for exchange matrices and the variables produced by seed mutation. The normalized coefficient and mutation conventions are those of Muller, §§2.1–2.2 (pp. 2–3).
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for survival of a prime after inverting a product of cluster variables.
- Muller, §§3.1–3.3 (pp. 3–5): freezing $x_k$ replaces the semifield by $\mathbb P\times\langle x_k\rangle$, with $(p x_k^a)\oplus(q x_k^b)=(p\oplus q)x_k^{\min(a,b)}$. Delete row and column $k$ of $B$ and replace $y_j$ by $y_j x_k^{B_{kj}}$ for $j\ne k$. A set of variables is frozen by iterating these operations. Definition 1 requires equality with the localization, not just inclusion in it.

## Proof depends on

- Muller, §3.2, Lemma 1 (pp. 4–5): if a freezing equals its own upper cluster algebra, it is a cluster localization. Apply [An isolated cover gives equality with the upper cluster algebra](equality-from-an-isolated-cover.md) to the freezing once it has an isolated cover.
- [Ideal of a ring](../../commutative-rings/ideals-and-ideal-operations/ideal.md) and the proof of Proposition 4 (p. 7): in a nonisolated acyclic seed there is a sink $i$ with an incident arrow from $j$. The normalized exchange relation at $i$ gives $(x_i,x_j)=\mathcal A$, and the two single-variable freezings have acyclic seeds of smaller rank.
- Muller, §3.3 (p. 5) and Proposition 4 (p. 7): covers compose. The rank induction starts with zero exchange matrices, in particular in ranks zero and one.

## Expansion

Formalize the sink induction in Proposition 4 (p. 7), establishing the localization equality for each freezing before using the prime-ideal cover condition.

## Sources

- Greg Muller, [*A = U for Locally Acyclic Cluster Algebras*](https://doi.org/10.3842/SIGMA.2014.094), *SIGMA* **10** (2014), 094. Locators refer to the published text [arXiv:1308.1141v4](https://arxiv.org/pdf/1308.1141v4): §§2.1–2.2, pp. 2–3; §§3.1–3.3, pp. 3–5; §§4.1–4.2, pp. 6–7, especially Proposition 4.
