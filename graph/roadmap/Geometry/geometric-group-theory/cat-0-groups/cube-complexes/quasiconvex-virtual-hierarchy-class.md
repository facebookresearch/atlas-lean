# The quasiconvex virtual hierarchy class

The quasiconvex virtual hierarchy class $\mathrm{QVH}$ is the smallest class of word-hyperbolic groups that contains the trivial group, is closed under group isomorphism, and satisfies the following rules.

1. If a word-hyperbolic group $G$ is an amalgamated free product $A*_B C$ with $A,C\in\mathrm{QVH}$, and the finitely generated subgroup $B$ embeds quasi-isometrically in $G$, then $G\in\mathrm{QVH}$.
2. If a word-hyperbolic group $G$ is an HNN extension of $A\in\mathrm{QVH}$ with finitely generated associated subgroup $B$ that embeds quasi-isometrically in $G$, then $G\in\mathrm{QVH}$.
3. If a word-hyperbolic group $G$ has a finite-index subgroup in $\mathrm{QVH}$, then $G\in\mathrm{QVH}$.

The amalgam identifies the two copies of $B$ in $A$ and $C$; the HNN extension identifies two copies of $B$ in $A$ by conjugation with an added generator. In the first two rules, quasi-isometric embedding means that for word metrics $d_B$ and $d_G$ from finite generating sets there are constants $\lambda\ge 1$ and $c\ge 0$ such that $\lambda^{-1}d_B(x,y)-c\le d_G(x,y)\le\lambda d_B(x,y)+c$ for every $x,y\in B$, with the arguments of $d_G$ taken in the embedded copy of $B$.

## Depends on

- [Word-hyperbolic groups](../../hyperbolic-groups/is-hyperbolic.md)

## Proof depends on

None.

## Sources

- Ian Agol, "The virtual Haken conjecture", Documenta Mathematica 18 (2013), 1045–1087, doi:10.4171/dm/421; arXiv:1204.2810v1, Section 2, Definition 2.6.
