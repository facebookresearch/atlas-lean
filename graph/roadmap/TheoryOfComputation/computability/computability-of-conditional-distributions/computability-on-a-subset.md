# Computability on a subset of a computable Polish space

Let $S,T$ be computable Polish spaces and $(B_n)_{n\in\mathbb N}$ the enumeration of the ideal balls of $T$. A function $f:S\to T$ is *computable on* $R\subseteq S$ if there is a uniformly computable sequence of computably enumerable open sets $U_n$ of $S$ such that, for every $n$,

$$
f^{-1}(B_n)\cap R=U_n\cap R.
$$

A computably enumerable open set is a union of ideal balls whose indices form a computably enumerable set. Uniformity means that one program enumerates such indices for $U_n$ from $n$. The definition does not require a decision procedure for membership in $R$. For computability relative to an oracle $A\subseteq\mathbb N$, the program may query $A$.

## Depends on

- [Computable Polish spaces](computable-polish-presentation.md)
- [Standard enumeration of the recursively enumerable sets](../../degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.2, Definitions 2.5–2.6 and the paragraph on relativization following Definition 2.6.
