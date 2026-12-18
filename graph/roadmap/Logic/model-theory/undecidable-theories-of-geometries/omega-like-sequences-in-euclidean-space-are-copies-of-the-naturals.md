# ω-like sequences in Euclidean space are copies of the naturals

Let $T \subseteq \mathbb R^n$ with its [betweenness relation](affine-betweenness-structures.md) $\beta$, write $\beta^*(s, u, t)$ when $\beta(s, u, t)$ and $u \ne s, t$. A *sequence* in $T$ is a nonempty subset of a line in $T$. A sequence $Q$ is *discretely spaced* if for all distinct $s, t \in Q$ some $u \in T \setminus \{s\}$ has $\beta(s, u, t)$ and no point of $Q$ strictly between $s$ and $u$; it is *discretely infinite* if it is discretely spaced and some $s \in Q$ has, for each $u \in Q$, a point $v \in Q \setminus \{u\}$ with $\beta(s, u, v)$. A point $s \in Q$ is a *zero-point* of $Q$ if no $u, v \in Q \setminus \{s\}$ have $\beta(u, s, v)$. A discretely infinite sequence $Q$ with a zero-point is *ω-like* if every $r \in T$ with $\beta(s, r, u)$ for some $s, u \in Q \setminus \{r\}$ also has $\beta(s', r, u')$ for some $s', u' \in Q \setminus \{r\}$ such that no point of $Q$ other than $r$ lies strictly between $s'$ and $u'$. Let $P \subseteq T$ be an ω-like sequence in $T$ with zero-point $z$, and let $E \subseteq P \times P$ be its successor relation: the pairs $(u, v)$ of distinct points of $P$ with no point of $P$ strictly between them and with $\beta(z, u, v)$. Then there is an embedding of $(\mathbb N, \mathrm{succ})$ into $(P, E)$ sending $0$ to $z$, and if $T = \mathbb R^n$ this embedding is an isomorphism.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)

## Proof depends on

None.

## Expansion

- Prove that no discretely infinite sequence has two distinct zero-points (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, after Definition 4.3).

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, doi:10.2168/LMCS-9(4:26)2013; read as arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Definitions 4.1 to 4.4 and 4.6, and Lemma 4.7 with its proof.
