# A bounded cohomology obstruction to unitarizability

**Lemma (Monod and Ozawa, §2, opening paragraph).** Let $G$ be a group and $\pi$ a unitary representation of $G$ on a complex Hilbert space $H$. Give the space $B(H)$ of bounded complex-linear operators the action $g\cdot T=\pi(g)T\pi(g)^*$ for $g\in G$ and $T\in B(H)$, where the star denotes the Hilbert-space adjoint.

The first bounded cohomology group $H_b^1(G,B(H))$ is the quotient of the space of bounded $1$-cocycles by the space of $1$-coboundaries. A bounded $1$-cocycle is a map $c:G\to B(H)$ with $\sup_{g\in G}\|c(g)\|<\infty$ in operator norm and $c(gh)=c(g)+g\cdot c(h)$ for all $g,h\in G$. The $1$-coboundaries are the maps $g\mapsto g\cdot T-T$ for $T\in B(H)$. If $H_b^1(G,B(H))$ is nonzero, then $G$ has a uniformly bounded representation on $H\oplus H$ that is not similar by a bounded invertible operator to a unitary representation.

The correspondence $D(g)=c(g)\pi(g)$, with inverse $c(g)=D(g)\pi(g)^*$, identifies bounded $1$-cocycles with bounded derivations and takes the coboundary $g\mapsto g\cdot T-T$ to the inner derivation $g\mapsto\pi(g)T-T\pi(g)$. Thus a nonzero cohomology class gives a bounded derivation that is not inner. Its triangular representation is uniformly bounded by the boundedness criterion and is not unitarizable by the innerness criterion.

## Proof depends on

- [Uniform boundedness of a triangular representation from a derivation](triangular-representation-uniform-boundedness.md)
- [A triangular representation is unitarizable exactly when its derivation is inner](triangular-representation-unitarizability.md)

## Sources

- N. Monod and N. Ozawa, *The Dixmier problem, lamplighters and Burnside groups*, J. Funct. Anal. 258 (2010), 255–259, [arXiv:0902.4585v1, §2, opening paragraph, p. 2](https://arxiv.org/pdf/0902.4585#page=2).
