# Coefficient injectivity for a unimodular one-relator quotient, as a statement

Let $A$ be any group and $w\in A*\mathbb Z$. Its exponent sum is the image of $w$ under the projection killing $A$ and sending the infinite-cyclic generator to $1\in\mathbb Z$. This is the statement that, if the exponent sum is $1$ or $-1$, the composite $A\to A*\mathbb Z\to(A*\mathbb Z)/\langle\!\langle w\rangle\!\rangle$ is injective. The quotient is by the normal closure of the single relator. No torsion restriction on $A$ is imposed.

The preprint cited below presents this as the unimodular case of the Kervaire–Laudenbach conjecture. Klyachko (2005) writes that the statement "no nonabelian simple group can be obtained from a nonsimple group by adding one generator and one relator" is "equivalent to the Kervaire–Laudenbach conjecture" and "becomes true under the additional assumption that the initial nonsimple group is either finite or torsion-free". A proof of the statement here has been claimed in an OpenAI preprint, "The Kervaire theorem for groups" (24 September 2026, Theorem 1.1).

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

The same preprint deduces from it the Kervaire conjecture (Corollary 1.2); as that preprint records, Kawauchi has published a proposed resolution of the Kervaire conjecture by other methods.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Kervaire.coefficient_injective` in the challenge file [lean/ComparatorChallenges/Kervaire.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Kervaire.lean#L31-L33), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Kervaire.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- A. A. Klyachko, *The Kervaire–Laudenbach conjecture and presentations of simple groups*, Algebra Logic 44 (2005), 219–242, <https://doi.org/10.1007/s10469-005-0023-y>: abstract; read in [arXiv:math/0409146](https://arxiv.org/abs/math/0409146).
- OpenAI, *The Kervaire theorem for groups* (24 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Kervaire-Theorem-for-Groups-September-24-2026/The-Kervaire-Theorem-for-Groups-September-24-2026.pdf). The source is a preprint; no published version is listed.
