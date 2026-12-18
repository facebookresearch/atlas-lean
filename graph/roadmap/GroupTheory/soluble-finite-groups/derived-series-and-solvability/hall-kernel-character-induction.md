# Multiplicity-free character induction from a normal Hall subgroup

Let $G$ be a finite group and let $N\le G_0$ be normal subgroups of $G$ such that $G_0/N$ is abelian and $\gcd(|N|,[G_0:N])=1$. Let $\theta$ be the trace character of a finite-dimensional irreducible complex representation of $N$. Define its inertia subgroup by $I=\{x\in G:\theta(x^{-1}nx)=\theta(n)\text{ for every }n\in N\}$, and suppose $I\le G_0$. Write $[A:B]$ for the number of left cosets of $B$ in $A$. The induced character, defined for $g\in G$ by

$$
(\operatorname{Ind}_N^G\theta)(g)=\frac{1}{|N|}\sum_{\substack{x\in G\\x^{-1}gx\in N}}\theta(x^{-1}gx),
$$

is the sum of $[I:N]$ pairwise distinct irreducible complex characters of $G$, each of degree $[G:I]\theta(1)$, where the degree of a character is its value at the identity.

## Depends on

- [Abelian group](../../group-basics/abelian-group.md)

## Proof depends on

- [A character congruence for a commuting prime-power factor](character-congruence-at-prime-power.md)

## Sources

- W. Feit and J. G. Thompson, "Solvability of groups of odd order", Pacific Journal of Mathematics 13, no. 3 (1963), Chapter I, Lemma 4.5, pp. 784–785, https://msp.org/pjm/1963/13-3/pjm-v13-n3-p01-s.pdf.
