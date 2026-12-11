# Interval boundedness from one-sided names

A left name of a real $a$ is a sequence of rationals $(q_n)$ with $a=\sup_n q_n$; a right name of $b$ is a sequence of rationals $(r_n)$ with $b=\inf_n r_n$. The interval boundedness problem $\mathrm B_I$ takes a left name of $a$ and a right name of $b$, with $a,b\in\mathbb R$ and $a\le b$, and returns a Cauchy name of any $x\in[a,b]$. Only the supremum and infimum are prescribed; no convergence rate is part of the input. One may take the left name strictly increasing and the right name strictly decreasing.

Write $\mathrm B'_I$ for the restriction to $0<a\le b<1$, with output in $(0,1)$. This restricts the location of the endpoints, not the length of the interval: $a=b$ is allowed in both problems.

## Depends on

- [Represented spaces, problems and realizers](represented-spaces-and-realizers.md)

## Proof depends on

None.

## Sources

- V. Brattka and G. Gherardi, [*Effective choice and boundedness principles in computable analysis*](https://doi.org/10.2178/bsl/1294186663), *Bulletin of Symbolic Logic* 17 (2011), 73–117. [arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 3.2(2) and the remarks on representations (p. 12); definition of the restriction in Lemma 3.5 (p. 14).
