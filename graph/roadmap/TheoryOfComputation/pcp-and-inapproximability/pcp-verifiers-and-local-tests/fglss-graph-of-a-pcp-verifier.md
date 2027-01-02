# FGLSS graph of a nonadaptive PCP verifier

Fix a bit string $x$ and a number $r \ge 0$ of random bits. A nonadaptive
[PCP verifier](../../complexity-classes/time-and-space-complexity-classes/pcp.md)
$V$ specifies, for each random string $\rho \in \{0,1\}^r$, a finite list of
positions in $\mathbb{N}$ to query. Write $Q_\rho$ for the set of positions in this list.

A *view* is a pair $(\rho,a)$ with $a : Q_\rho \to \{0,1\}$. The verifier decides
whether to accept from $x$, $\rho$ and the answers in query order. Repeated queries
receive the same bit, and an empty query list gives an empty answer list.

The *FGLSS graph* $G_{V,x}$ has the accepting views as vertices. Two distinct vertices
$(\rho,a)$ and $(\rho',a')$ are adjacent exactly when $a(p) \ne a'(p)$ for some
$p \in Q_\rho \cap Q_{\rho'}$. In particular, [distinct vertices with the same random
string are adjacent](fglss-graph-adj-of-coins-eq.md).

## Sources

- U. Feige, S. Goldwasser, L. Lovász, S. Safra and M. Szegedy, "Interactive Proofs and the Hardness of Approximating Cliques", Journal of the ACM 43(2), 1996.
- O. Goldreich, "Computational Complexity: A Conceptual Perspective", Cambridge University Press, 2008.
