# The powers of a negative element define a congruence of a commutative residuated lattice

Let $\mathbf A$ be a commutative residuated lattice, as on [simple and spineless equations](simple-and-spineless-equations-over.md), with the operations $\vee,\wedge,\cdot,\to$ and the constant $1$, and let $b\in A$ with $b\le 1$. Define the relation $R_b$ on $A$ by

$$
x\,R_b\,y \iff b^k\le(x\to y)\wedge(y\to x)\ \text{ for some } k\in\mathbb N,
$$

with $b^0=1$. Then $R_b$ is a congruence of $\mathbf A$: an equivalence relation such that $x\,R_b\,y$ and $u\,R_b\,v$ imply $(x\circ u)\,R_b\,(y\circ v)$ for each of $\circ=\vee,\wedge,\cdot,\to$. Moreover $b\,R_b\,1$.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md), for commutative residuated lattices

## Proof depends on

None.

## Expansion

The proof uses the elementary laws of residuation: $x(x\to y)\le y$, monotonicity of multiplication, its distributivity over joins and $(ab)\to c=a\to(b\to c)$. A source check compares the statement with the cited book.

## Sources

- N. Galatos, P. Jipsen, T. Kowalski and H. Ono, *Residuated Lattices: An Algebraic Glimpse at Substructural Logics*, Studies in Logic and the Foundations of Mathematics 151, Elsevier, 2007, Theorem 3.47 (not read; unverified), for the correspondence between congruences and convex submonoids of the negative cone, as background.

The statement in this form and its proof are derived here.
