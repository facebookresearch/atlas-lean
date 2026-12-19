# The Schützenberger automaton of a nonempty word

Let $S=\mathrm{Inv}\langle X\mid R\rangle$, and denote by $[u]$ the element of $S$ represented by a nonempty word $u$ over $\widetilde X=X\sqcup X^{-1}$. For such a word $w$, the Schützenberger automaton $\mathcal A(X,R;w)$ is defined as follows.

- Its vertices form the Green $\mathcal R$-class of $[w]$: the elements of $S$ generating the same principal right ideal as $[w]$.
- For $x\in\widetilde X$ there is an edge labelled $x$ from $s$ to $s[x]$ whenever both are vertices. These are all the edges.
- Its initial vertex is $[ww^{-1}]$ and its final vertex is $[w]$. Here $w^{-1}$ reverses the letter order and switches each letter with its formal inverse.

The underlying labelled graph is the Schützenberger graph. A word is accepted if it labels a path from the initial to the final vertex. The definition imposes no finiteness condition on the vertex set.

## Depends on

- [Nonempty signed words](../nonempty-word.md)
- [Formal inversion of nonempty words](../inverse-nonempty-word.md)
- [The inverse semigroup of a presentation](../semigroup-of.md)
- [The quotient map of a semigroup presentation](../mk.md)
- [Green's relation $\mathcal R$](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/green-s-relations/greens-r.md)

## Proof depends on

None.

## Sources

- E. Rodaro and P. V. Silva, *Amalgams of inverse semigroups and reversible two-counter machines*, Journal of Pure and Applied Algebra 217 (2013), read as [arXiv:1105.1905v1](https://arxiv.org/abs/1105.1905v1), §2, pp. 3–4, definition of $\mathcal A(X,R;w)$ and its underlying graph.
