# Erdős–Rado closure set

For an infinite cardinal $\kappa$ let $2^\kappa_0 = \kappa$ and $2^\kappa_{m+1} = 2^{2^\kappa_m}$. Let $n \ge 1$, let $\theta = (2^\kappa_n)^+$, and let $f : [\theta]^{n+1} \to \kappa$ be a colouring of the $(n+1)$-element subsets of $\theta$, in the notation $[X]^m$ of the [partition relation for cardinals](partition-relation.md). For $\alpha < \theta$ define $F_\alpha : [\theta \setminus \{\alpha\}]^n \to \kappa$ by $F_\alpha(x) = f(x \cup \{\alpha\})$. Then there is a set $A \subseteq \theta$ of cardinality $2^\kappa_n$ such that for every $C \subseteq A$ of cardinality $2^\kappa_{n-1}$ and every $u \in \theta \setminus C$ there is a $v \in A \setminus C$ with $F_u \restriction [C]^n = F_v \restriction [C]^n$.

## Depends on

- [Partition relation for cardinals](partition-relation.md), for the notation $[X]^m$ of the $m$-element subsets of $X$

## Proof depends on

None among the pages. Monk builds an increasing sequence $\langle A_\alpha : \alpha < (2^\kappa_{n-1})^+ \rangle$ of subsets of $\theta$ of size $2^\kappa_n$, starting from $A_0 = 2^\kappa_n$ and taking unions at limits. At a successor step, for each $C \subseteq A_\alpha$ of cardinality $2^\kappa_{n-1}$ he adds one element from each class of the relation $F_u \restriction [C]^n = F_v \restriction [C]^n$ on $\theta \setminus C$; there are at most $\kappa^{|[C]^n|} \le 2^\kappa_n$ classes, and the cardinal identity $(2^\kappa_n)^{2^\kappa_{n-1}} = 2^\kappa_n$ keeps $|A_{\alpha+1}| = 2^\kappa_n$. The union of the sequence is the set $A$. Monk's printed proof leaves the last step to the reader. Since $(2^\kappa_{n-1})^+$ is a regular cardinal, every $C \subseteq A$ of cardinality $2^\kappa_{n-1}$ lies in some $A_\alpha$, and the element added at stage $\alpha + 1$ for the class of $u$ is the required $v$. The regularity of successor cardinals is Monk's Theorem 11.47 (p. 152).

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 24, p. 449 and Theorem 24.7 with claim (1) of its proof, p. 450; Chapter 11, Theorem 11.47, p. 152.
