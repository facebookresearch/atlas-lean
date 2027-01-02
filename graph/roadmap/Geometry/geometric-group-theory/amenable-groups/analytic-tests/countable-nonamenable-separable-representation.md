# A separable 101-bounded representation of a countable nonamenable group, as a statement

This is the statement that if a countable discrete group $G$ has no normalized positive left-invariant complex-linear mean on bounded complex functions on $G$, then there is a group representation $\pi$ on a separable complete complex Hilbert space $H$ by bounded linear operators, with $\|\pi(g)\|\leq101$ for every $g\in G$, that is not similar to a unitary representation. Left translation of $f$ by $g$ is $x\mapsto f(g^{-1}x)$; positivity means pointwise real nonnegative functions have real nonnegative mean. Similarity would require a bounded complex-linear isomorphism $S$ with $\|S\pi(g)S^{-1}x\|=\|x\|$ for all $g,x$. The group and Hilbert-space universes are independent in the source.

Monod and Ozawa (2010) write that "J. Dixmier asked in 1950 whether every non-amenable group admits uniformly bounded representations that cannot be unitarised", and provide such representations "upon passing to extensions by abelian groups". A proof of the statement here has been claimed in an unrefereed OpenAI preprint (2026). The source is a preprint; no published version is listed.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Expansion

The [triangular construction from a derivation](triangular-representation-uniform-boundedness.md) and its [innerness criterion](triangular-representation-unitarizability.md) explain how [nonzero first bounded cohomology obstructs unitarizability](bounded-cohomology-obstruction-to-unitarizability.md). The [wreath-product criterion](amenability-via-wreath-product-unitarizability.md) gives a nonunitarizable uniformly bounded representation on an extension of a nonamenable group by an abelian group. The remaining step is to construct a representation on the countable group itself and prove that its Hilbert space is separable, its operator norms are bounded by $101$, and it is not similar to a unitary representation.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Dixmier.main_theorem_all_universes` in the challenge file [lean/ComparatorChallenges/Dixmier.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Dixmier.lean#L12-L45), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Dixmier.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- N. Monod and N. Ozawa, *The Dixmier problem, lamplighters and Burnside groups*, J. Funct. Anal. 258 (2010), 255–259, <https://doi.org/10.1016/j.jfa.2009.06.029>: abstract; read in [arXiv:0902.4585](https://arxiv.org/abs/0902.4585).
- OpenAI (2026), unrefereed preprint, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Unitarizability-Implies-Amenability-for-Countable-Groups-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
