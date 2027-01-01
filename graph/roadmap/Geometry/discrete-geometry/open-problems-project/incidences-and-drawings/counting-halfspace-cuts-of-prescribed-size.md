# Counting halfspace cuts of prescribed size

**Question as posed (TOPP 7).** For $n$ points in $d$-dimensional Euclidean space, count the distinct subsets of size $k$ that can be selected by an open halfspace. How large can this count be as a function of $n$ and $k$ for fixed $d$? The source also asks for the corresponding extremal complexity of a level in a hyperplane arrangement.

Related Atlas material: [Point–line duality](../../../../ComputerScience/computational-geometry/arrangements-and-duality/point-line-duality.md).

Precisely, fix integers $d\ge1$ and $0\le k\le n$, and let $P\subset\mathbb R^d$ be a set of $n$ points. An *open halfspace* is a set $\{x\in\mathbb R^d:\langle a,x\rangle>c\}$ with $a\in\mathbb R^d$ nonzero and $c\in\mathbb R$; a point of $P$ on its boundary [hyperplane](../../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md) $\{\langle a,x\rangle=c\}$ is not selected. A *$k$-set* of $P$ is a subset $S\subseteq P$ with $|S|=k$ and $S=P\cap H$ for some open halfspace $H$. Write $e_k(P)$ for the number of $k$-sets of $P$, and $e^{(d)}_k(n)$ for the largest value of $e_k(P)$ over all such $P$. The first question asks how $e^{(d)}_k(n)$ grows with $n$ and $k$ for fixed $d$. Since $P$ is finite, closed halfspaces would select the same subsets.

For the dual form write $x=(x',x_d)$ with $x'\in\mathbb R^{d-1}$. A hyperplane is *nonvertical* if it is the graph $\{x_d=\langle s,x'\rangle+t\}$ of an affine function, with $s\in\mathbb R^{d-1}$ and $t\in\mathbb R$, and it passes *strictly below* a point $q$ if $\langle s,q'\rangle+t<q_d$. As in the plane, a point $p$ is dual to the nonvertical hyperplane $p^*=\{x_d=\langle p',x'\rangle-p_d\}$. Then $p^*$ passes strictly below $q$ exactly when $p$ lies in the open halfspace $\{x_d>\langle q',x'\rangle-q_d\}$, and every open halfspace of the form $\{x_d>\langle s,x'\rangle+t\}$ arises from one point $q=(s,-t)$. So the $k$-sets selected by these upper halfspaces are the sets $\{p\in P:p^*\text{ passes strictly below }q\}$ with exactly $k$ elements.

Accordingly, let $\mathcal A$ be a set of $n$ nonvertical hyperplanes in $\mathbb R^d$. Its *$k$-level* is the set of points that lie on a hyperplane of $\mathcal A$ and have exactly $k$ hyperplanes of $\mathcal A$ passing strictly below them. A *face* of $\mathcal A$ is a nonempty set of points that is maximal for having the same position, on, strictly above or strictly below, with respect to each hyperplane of $\mathcal A$; a $k$-level is a union of faces. Its *complexity* is the number of these faces. The second question asks for the largest complexity of a $k$-level over all such $\mathcal A$, as a function of $n$ and $k$ for fixed $d$.

## Depends on

- [Hyperplane arrangement](../../../../Combinatorics/partially-ordered-sets/m-bius-algebras-and-flag-vectors/is-hyperplane-arrangement.md): take the field to be the reals for the dual formulation.
- [Point–line duality](../../../../ComputerScience/computational-geometry/arrangements-and-duality/point-line-duality.md): the case $d=2$ of the duality $p\mapsto p^*$.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 7](https://topp.openproblem.net/p7).
