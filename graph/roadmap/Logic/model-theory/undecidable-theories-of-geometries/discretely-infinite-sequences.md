# Discretely infinite sequences

Let $n\ge 1$ be an integer, let $T\subseteq\mathbb R^n$, and let $\beta$ be Euclidean betweenness restricted to $T$. For $a,r,b\in T$, write $\beta^*(a,r,b)$ when $\beta(a,r,b)$ holds and $r\notin\{a,b\}$. A sequence in $T$ is a nonempty subset of a line in $T$.

A sequence $Q$ in $T$ is *discretely spaced* if, for each ordered pair of distinct points $s,t\in Q$, there is a point $u\in T\setminus\{s\}$ such that $\beta(s,u,t)$ holds and no $r\in Q$ satisfies $\beta^*(s,r,u)$.

A *base point* of $Q$ is a point $s\in Q$ such that for every $u\in Q$ there is a $v\in Q\setminus\{u\}$ with $\beta(s,u,v)$. The sequence is *discretely infinite* if it is discretely spaced and has a base point.

A *zero-point* of $Q$ is a point $z\in Q$ for which there are no $a,b\in Q\setminus\{z\}$ with $\beta(a,z,b)$.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, “Undecidable First-Order Theories of Affine Geometries,” *Logical Methods in Computer Science* 9(4:26), 2013, <https://arxiv.org/pdf/1310.8200v3>, §2.3 (pp. 5–6) for betweenness and lines; §4.1, opening paragraph and Definitions 4.1–4.3 (p. 11).
