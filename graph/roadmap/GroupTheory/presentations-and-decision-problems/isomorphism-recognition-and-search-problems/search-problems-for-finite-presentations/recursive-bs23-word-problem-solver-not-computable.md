# Word-problem solvers for recursive presentations of BS(2,3) cannot be computed uniformly

**Theorem (Chiodo, Theorem 4.1).** The Baumslag–Solitar group $\mathrm{BS}(2,3)=\langle s,t\mid s^{-1}t^2s=t^3\rangle$ has solvable word problem. Nevertheless, no partial algorithm takes a recursive presentation $Q$ promised to present a group isomorphic to $\mathrm{BS}(2,3)$ and always returns a procedure deciding whether a word on the generators of $Q$ represents the identity. Here a recursive presentation specifies finitely many generators and a program enumerating the relators.

## Depends on

- [Group](../../../group-basics/group.md)

## Proof depends on

- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

Fix two finite presentations $P=\langle X\mid R\rangle$ and $P'=\langle X\mid R\cup S\rangle$ of groups abstractly isomorphic to $\mathrm{BS}(2,3)$ for which the natural quotient map from the first to the second is not injective. Fix a word $u$ on $X$ representing a nonidentity element in its kernel. Choose a recursively enumerable, nonrecursive set $W$ of natural numbers. From a number $j$, construct a relator enumerator that lists $R$ and adds $S$ if $j$ appears in the enumeration of $W$. Its presentation satisfies the promise either way. The word $u$ represents the identity in that presentation exactly when $j$ belongs to $W$. Running the supposed solver-producing algorithm and then testing $u$ would decide membership in $W$.

## Sources

- M. Chiodo, "The subgroup identification problem for finitely presented groups", International Journal of Algebra and Computation 23 (2013), no. 3, 673–684, https://doi.org/10.1142/S021819671350015X; arXiv:1109.1792v4, §2.1 (p. 4), Theorem 2.3 (p. 5), Lemma 3.6 (p. 7), and Theorem 4.1 (p. 8).
