# A locally acyclic cluster algebra equals its upper cluster algebra

Let $\mathcal A$ have normalized coefficients in the integral group ring $\mathbb Z\mathbb P$ of a semifield $\mathbb P$, with skew-symmetrizable integral exchange matrices. In its ambient field $\mathcal F$, the ring $\mathcal A$ is generated over $\mathbb Z\mathbb P$ by the variables in the clusters of all mutation-equivalent seeds. The upper algebra is

$$
\mathcal U=\bigcap_{\mathbf x}\mathbb Z\mathbb P[x_1^{\pm1},\ldots,x_n^{\pm1}]\ \subseteq\ \mathcal F,
$$

where $\mathbf x=(x_1,\ldots,x_n)$ runs through **all** clusters, not just the initial one and its immediate mutations.

A cluster localization is a freezing whose algebra equals the ordinary localization obtained by inverting the frozen variables. A cover is a family of these localizations in which each prime ideal of $\mathcal A$ extends to a proper ideal in at least one member. Call $\mathcal A$ *locally acyclic* if it has such a cover by isolated cluster algebras, meaning that each member has zero exchange matrix. In a seed with exchange matrix $B$, draw an arrow $i\to j$ when $B_{ji}>0$. The algebra is *acyclic* when some seed has no directed cycle among these arrows (Muller, §4.2, p. 6; for freezing, §3.1, pp. 3–4).

If $\mathcal A$ is acyclic or locally acyclic, then $\mathcal A=\mathcal U$. No coprimeness condition on the exchange polynomials is required.

## Depends on

- [Skew-symmetrizable integer matrix](../seed-mutation-and-the-laurent-phenomenon/is-skew-symmetrizable.md) and [Cluster variables of a seed pattern](../seed-mutation-and-the-laurent-phenomenon/cluster-variables.md), with the semifield, normalized seeds and upper algebra of Muller, §§2.1–2.2 (pp. 2–3).
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/localization-prime-correspondence.md), for the prime-ideal condition on a cover. Muller defines cluster localization and local acyclicity in Definitions 1 and 2 (pp. 4 and 7).

## Proof depends on

- Muller, §2.2 (p. 3): the Laurent phenomenon for normalized coefficients gives $\mathcal A\subseteq\mathcal U$. For the reverse inclusion, Lemma 1 (p. 4) embeds $\mathcal U$ into the upper algebra of each chart. Proposition 2 and Lemma 2 (p. 5) recover the cluster algebra as the intersection of a cover and allow equality to be checked there.
- [An isolated cover gives equality with the upper cluster algebra](equality-from-an-isolated-cover.md) gives the equality when an isolated cover is already known.
- [Covering an acyclic cluster algebra by isolated cluster algebras](isolated-cover-of-an-acyclic-seed.md), for applying the isolated-cover criterion when an acyclic seed is given rather than a cover.

## Expansion

Formalize Theorem 2 (p. 2) using the normalized Laurent phenomenon, the cover argument in §3.3 and the isolated case in §4.1. Use Proposition 4 and Corollary 2 for the acyclic case.

## Related results

- [A coprime acyclic seed gives equality with the upper cluster algebra](https://github.com/facebookresearch/atlas-lean/blob/43d45e31de1e0b5bf50b5541cc3e6c21311eb723/graph/roadmap/RingTheory/cluster-algebras/upper-and-lower-bounds-for-acyclic-cluster-algeb/when-the-upper-cluster-algebra-agrees.md), an equality criterion with a coprimeness hypothesis.

## Sources

- Greg Muller, [*A = U for Locally Acyclic Cluster Algebras*](https://doi.org/10.3842/SIGMA.2014.094), *SIGMA* **10** (2014), 094. Locators refer to the published text [arXiv:1308.1141v4](https://arxiv.org/pdf/1308.1141v4): Theorem 2, p. 2; §§2.1–2.2, pp. 2–3; Definition 1 and §3.3, pp. 4–5; Corollaries 1–2 and Definition 2, pp. 6–7.
