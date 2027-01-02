# The domino problem is undecidable on orbit graphs of expanding substitutions

Let $(A,R)$ be a non-deterministic substitution: $A$ is a finite alphabet and $R\subseteq A\times A^\ast$ is a finite set of replacement rules $(a,w)$. Suppose $(A,R)$ has an expanding eigenvalue $\lambda>1$: there is $v:A\to\mathbb R_{>0}$ with $\lambda v(a)=\sum_{i=1}^{|w|}v(w_i)$ for every $(a,w)\in R$, where $w=w_1\cdots w_{|w|}$ and $|w|$ is the length of $w$. Let $M=\max_{(a,w)\in R}|w|$. An orbit $\Omega=(\omega^i,P_i)_{i\in\mathbb Z}$ consists of bi-infinite words $\omega^i\in A^{\mathbb Z}$ and onto non-decreasing maps $P_i:\mathbb Z\to\mathbb Z$, sending positions in row $i$ to their parents in row $i-1$, such that $(\omega^{i-1}_j,\ \omega^i|_{P_i^{-1}(j)})\in R$ for all $i,j\in\mathbb Z$, where $\omega^i|_{P_i^{-1}(j)}$ is the finite subword of $\omega^i$ on the positions $P_i^{-1}(j)$. Define $\Delta_i:\mathbb Z\to\mathbb Z$ by

$$
\Delta_i(j)=\min P_i^{-1}(j),\qquad\text{so that}\qquad \Delta_i(j+1)-\Delta_i(j)=|P_i^{-1}(j)|\quad(j\in\mathbb Z).
$$

The labeled orbit graph $\Gamma_\Omega$ has vertex set $\mathbb Z^2$. It has an edge from $(i,j)$ to $(i,j+1)$ labeled $\mathrm{next}$ and, for every integer $k$ with $\Delta_{i+1}(j)\le k<\Delta_{i+1}(j+1)$, an edge from $(i,j)$ to $(i+1,k)$ labeled $k-\Delta_{i+1}(j)\in\{0,\ldots,M-1\}$.

A pattern is a coloring of a finite connected set $S$ of vertices of $\Gamma_\Omega$. Its code is the directed graph that $S$ induces, with the labels of its edges and the colors of its vertices. The pattern occurs in a coloring of $\Gamma_\Omega$ if there is an injective map $\varphi:S\to\mathbb Z^2$, to any place of the graph, that preserves the colors and for which, for all $s,t\in S$, there is an edge from $\varphi(s)$ to $\varphi(t)$ with a given label exactly when there is one from $s$ to $t$ with that label. A coloring avoids a pattern if the pattern occurs nowhere in it.

For every such $\Omega$, no algorithm decides, given a finite alphabet and a finite set of forbidden finite labeled patterns, whether $\Gamma_\Omega$ admits a coloring avoiding those patterns.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Prove that when $\lambda>2$, there are a finite alphabet $B$ and finite forbidden patterns $F$ whose subshift on every $\Gamma_\Omega$ is nonempty (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.1, Lemma 8).
- Prove that each coloring permitted by $F$ encodes an orbit graph of the substitution $0\mapsto00$ (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.1).
- Prove that enriching $B$ with colors from a finite alphabet $\Sigma$ yields a subshift that is empty exactly when the subshift defined by nearest-neighbor forbidden patterns $F_\Sigma$ on an orbit graph of $0\mapsto00$ is empty (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.2, Lemma 9).
- Prove that the enriched alphabet and its forbidden patterns can be computed from $\Sigma$ and $F_\Sigma$ (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.2, Theorem 11).
- Prove that the domino problem is undecidable on every orbit graph of $0\mapsto00$ (used without proof in Aubrun, Barbieri and Moutot, 2019, Section 4, citing Kari, *On the undecidability of the tiling problem*, 2008).
- Define $R^{(n)}$ by applying replacement rules from $R$ to every letter for $n$ successive rounds, for a positive integer $n$ (Aubrun, Barbieri and Moutot, 2019, Section 4.2, Theorem 11).
- Prove that $R^{(n)}$ has expanding eigenvalue $\lambda^n>2$ for a suitable positive integer $n$ (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.2, Theorem 11).
- Prove that combining the simulations on the $n$ residue classes of rows produces an effectively specified subshift on $\Gamma_\Omega$ that is empty exactly when the prescribed subshift on an orbit graph of $0\mapsto00$ is empty (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 4.2, Theorem 11).

## Sources

N. Aubrun, S. Barbieri and E. Moutot, The domino problem is undecidable on surface groups, MFCS 2019, LIPIcs 138, article 46, 2019, [published version](https://doi.org/10.4230/LIPIcs.MFCS.2019.46): Definition 6; Section 4.1, Lemma 8; Section 4.2, Lemma 9 and Theorem 11.

The same authors, arXiv:1811.08420v1: Section 2.1, for patterns and their occurrences; Section 3.1, for parent maps. There $\Delta_i$ is normalized by $\Delta_i(0)=0$, which gives the children of the stated parents only when $\min P_i^{-1}(0)=0$.
