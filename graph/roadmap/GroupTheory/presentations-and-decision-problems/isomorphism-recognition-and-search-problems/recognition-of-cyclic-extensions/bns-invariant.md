# Character sphere and the Bieri–Neumann–Strebel invariant

For a finitely generated group, the Bieri–Neumann–Strebel invariant is the set of directions in its character sphere along which the half of the Cayley graph where the character is nonnegative stays connected.

Fix a [finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md) $G$. A *character* of $G$ is a homomorphism $\chi \colon G \to \mathbb R$ into the reals under addition. Two nonzero characters are equivalent if one is a positive real multiple of the other, and the *character sphere* $S(G)$ is the set of equivalence classes $[\chi]$ of nonzero characters. Fix a finite generating set $X$ of $G$, and let $\Gamma(G, X)$ be the [Cayley graph](../../../../GraphTheory/algebraic-graph-theory/undirected-multiplicative-cayley-graphs/the-simple-graph-defined-by-right-multiplication.md) of $G$ with generators $X$: the simple graph on $G$ in which distinct $g, h$ are adjacent when $h = gx$ or $g = hx$ for some $x \in X$. For $[\chi] \in S(G)$, let $\Gamma_\chi$ be the subgraph of $\Gamma(G, X)$ induced on the vertices $g$ with $\chi(g) \ge 0$. For this $X$, define the *Bieri–Neumann–Strebel invariant* by

$$
\Sigma^1(G, X) = \{ [\chi] \in S(G) : \Gamma_\chi \text{ is connected} \}.
$$

## Remarks

The source's claims beyond the statement above. The set $\Sigma^1(G, X)$ is independent of $X$, and this geometric description is equivalent to the original definition of Bieri, Neumann and Strebel (Definition 6.1 and the paragraph before it, p. 12); the source cites the literature for both facts without proof. When $G$ has first Betti number $1$, its character sphere has exactly two points (p. 12).

## Depends on

- [Finitely generated group](../../finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [The simple graph defined by right multiplication by generators](../../../../GraphTheory/algebraic-graph-theory/undirected-multiplicative-cayley-graphs/the-simple-graph-defined-by-right-multiplication.md)

## Proof depends on

None.

## Sources

- B. Cavallo, J. Delgado, D. Kahrobaei and E. Ventura, "Algorithmic recognition of infinite cyclic extensions", Journal of Pure and Applied Algebra 221 (2017), no. 9, 2157–2179, https://doi.org/10.1016/j.jpaa.2016.10.008 (not read; unverified); read in arXiv:1509.05879v2, whose numbering and pages are used here: Section 6, characters, the character sphere, equations (17)–(19) and Definition 6.1 (pp. 11–12).
