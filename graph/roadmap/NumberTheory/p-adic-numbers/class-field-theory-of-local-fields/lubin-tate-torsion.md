# Torsion of a Lubin–Tate formal group

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $A$,
uniformizer $\pi$ and residue field of size $q$. Take a monic polynomial $f\in A[T]$ of degree $q$
with $f(T)\equiv\pi T\pmod{T^2}$ and $f(T)\equiv T^q\pmod{\pi}$. Write $F_f$ and $[a]_f$ for the
associated Lubin–Tate group law and scalar series for $a\in A$.

For each integer $n\ge 1$, let $\Lambda_n$ be the set of roots of the $n$-fold iterate $f^{\circ n}$
in an algebraic closure $\overline K$, and put $\Lambda_0=\{0\}$. All these roots have absolute value
less than $1$ for the extended $p$-adic absolute value. They form an $A$-module under the convergent
operations

$$
x+_{F_f}y=F_f(x,y),\qquad a\cdot x=[a]_f(x).
$$

This is the $\pi^n$-torsion of $F_f$ on $\{x\in\overline K:|x|<1\}$. It has $q^n$ elements, and
for any $\lambda\in\Lambda_n\setminus\Lambda_{n-1}$ the map

$$
A/(\pi^n)\longrightarrow\Lambda_n,\qquad a\bmod\pi^n\longmapsto [a]_f(\lambda)
$$

is an isomorphism of $A$-modules.

## Depends on

- [The Lubin–Tate formal group and its scalar action](lubin-tate-formal-group.md)

## Proof depends on

- [Power series identities over complete non-archimedean fields](../power-series-identities-over-complete-nonarchimedean-fields.md), for evaluation and composition in finite extensions of $K$

## Sources

- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), Definition 3.9, Definition 4.1, Lemma 4.3 and Proposition 4.4(i) with its proof, for $L=K$.
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  I.3, pp. 36–37, the module of points and Remark 3.1.
