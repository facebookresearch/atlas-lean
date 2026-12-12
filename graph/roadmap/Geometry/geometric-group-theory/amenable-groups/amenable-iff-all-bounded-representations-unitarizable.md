# Amenability and unitarizability of arbitrary discrete groups, as a statement

This is the statement that a discrete group $G$ admits a complex-linear mean $m$ on bounded complex functions, normalized by $m(1)=1$, nonnegative real on pointwise nonnegative real functions and invariant under $f(x)\mapsto f(g^{-1}x)$, if and only if every uniformly operator-norm-bounded representation $\pi$ of $G$ on a complete complex Hilbert space is similar by a bounded invertible operator to an isometric representation. Isometric here means $\|S\pi(g)S^{-1}x\|=\|x\|$ for all $g,x$; each operator is invertible because this is a group representation. There is no countability assumption on $G$. Hilbert spaces range over every universe at least the group's, as in the comparator.

Monod and Ozawa (2010) write that "J. Dixmier asked in 1950 whether every non-amenable group admits uniformly bounded representations that cannot be unitarised", and provide such representations "upon passing to extensions by abelian groups". A proof of the statement here has been claimed in an OpenAI preprint, "Unitarizability implies amenability for discrete groups" (23 September 2026, Theorem 1.1, first sentence). The source is a preprint; no published version is listed.

This library's maintainers checked the cited formal development independently on 9 December 2026: Comparator against the challenge with only the three standard axioms, a kernel replay of every project module in the closure, and a second independent kernel (nanoda), all of which accepted it.

## Depends on
The positive complex invariant-mean condition and uniformly bounded group homomorphisms into the algebra of bounded Hilbert-space operators.

## Proof depends on
- [Near-isometric nonunitarizable representations of nonamenable groups, as a statement](near-isometric-nonamenable-witness.md), for the nonamenable direction.

## Expansion
Prove the equivalent positive form is represented by a bounded positive invertible operator and gives a similarity. Record the universes in both the amenability and representation statements rather than imposing countability.

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DixmierAllDiscrete.lean#L12-L44) and [formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/251.md).
- N. Monod and N. Ozawa, *The Dixmier problem, lamplighters and Burnside groups*, J. Funct. Anal. 258 (2010), 255–259, <https://doi.org/10.1016/j.jfa.2009.06.029>: abstract; read in [arXiv:0902.4585](https://arxiv.org/abs/0902.4585).
- OpenAI, *Unitarizability implies amenability for discrete groups* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Unitarizability-Implies-Amenability-for-Countable-Groups-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
