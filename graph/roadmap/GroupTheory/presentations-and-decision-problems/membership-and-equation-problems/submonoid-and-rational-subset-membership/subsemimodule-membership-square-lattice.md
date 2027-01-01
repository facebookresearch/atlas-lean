# Undecidable subsemimodule membership in a free module over the square lattice

Let $G=\mathbb Z\times\mathbb Z$ with its two standard generators. There exist a free
$\mathbb Z[G]$-module $M$ of finite rank with basis $B$ and a finite set $X\subseteq M$
such that [membership in the fixed subsemimodule](fixed-subsemimodule-membership.md)
$N=\mathbb N[G]\cdot X$ is undecidable.

In other words, no algorithm decides whether an input integer linear combination of
translates of basis elements is a sum of translates of elements of $X$. Each input
translate is specified by a word in the two generators and their inverses. In the sum
being sought, terms may repeat, but they may not be subtracted; the empty sum is allowed.

## Depends on

- [Membership in a fixed finitely generated subsemimodule](fixed-subsemimodule-membership.md)
- [Free module](../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the zero tiling sum problem](zero-tiling-sum-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. In §3, p. 14, Lohrey and Steinberg use
one basis element for each choice of edge direction (horizontal or vertical) and color.
The generators of $N$ are the signed edge functions of the tiles. For input $f_0$ to
the zero tiling sum problem, the membership query is whether $-f_0$ belongs to $N$.

## Sources

- M. Lohrey and B. Steinberg, *Tilings and Submonoids of Metabelian Groups*, Theory of Computing Systems 48 (2011), 411–427, read in [arXiv:0903.0648v1](https://arxiv.org/abs/0903.0648v1), §2, p. 3 (inputs) and Theorem 4, p. 4; §3, proof of Theorem 4, p. 14.
