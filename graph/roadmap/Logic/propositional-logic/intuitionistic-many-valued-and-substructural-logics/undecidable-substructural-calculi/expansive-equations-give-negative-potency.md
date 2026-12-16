# Expansive equations make commutative residuated lattices negatively potent

Let $\Gamma$ be a set of [simple equations](simple-and-spineless-equations-over.md) containing an expansive equation, with a substitution instance $x^n \leq \bigvee_{j=1}^m x^{n + c_j}$, where $n, m \geq 1$ and all $c_j \geq 1$. Then the variety $\mathsf{CRL} + \Gamma$ is *negatively $n$-potent*: it satisfies

$$(x \wedge 1)^n = (x \wedge 1)^{n+1}.$$

The *negative cone* of a residuated lattice $\mathbf{A}$ is $A^- = \{a \in A : a \leq 1\}$; the equation says that $a^n = a^{n+1}$ for every $a$ in the negative cone of every algebra in the variety. A variety is called *expansive* if it satisfies an expansive equation.

## Depends on

- [Simple and spineless equations over commutative residuated lattices](simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Expansion

A good expansion checks the statement against the remark of Galatos and St. John at the locator below, and derives it from two facts about commutative residuated lattices: multiplication is order-preserving, and the powers of an element below $1$ decrease.

## Sources

The definitions are those of [simple and spineless equations](simple-and-spineless-equations-over.md). The main result is derived here.

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46, Section 5.3, p. 18, numbering of arXiv:2005.00645v1 (not read; unverified), for the term negatively $n$-potent.
