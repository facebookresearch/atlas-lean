# Finite Lubin–Tate extensions

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $A$,
uniformizer $\pi$ and residue field of size $q$. Let $f\in A[T]$ be monic of degree $q$ with
$f(T)\equiv\pi T\pmod{T^2}$ and $f(T)\equiv T^q\pmod{\pi}$. For $n\ge 1$, write $\Lambda_n$ for the
$\pi^n$-torsion of its Lubin–Tate formal group in a fixed algebraic closure of $K$, and set
$\Lambda_0=\{0\}$. Put $K_{\pi,n}=K(\Lambda_n)$.

Then $K_{\pi,n}/K$ is abelian and totally ramified of degree $(q-1)q^{n-1}$. Every
$\lambda\in\Lambda_n\setminus\Lambda_{n-1}$ generates this field over $K$, is a uniformizer of it
and satisfies $\mathrm{Nm}_{K_{\pi,n}/K}(-\lambda)=\pi$. The isomorphism

$$
(A/(\pi^n))^\times\xrightarrow{\ \sim\ }\mathrm{Gal}(K_{\pi,n}/K)
$$

sends the class of a unit $a\in A^\times$ to the automorphism acting by $x\mapsto [a]_f(x)$ on
$\Lambda_n$, where $[a]_f$ denotes multiplication by $a$ in the formal group.

## Depends on

- [Torsion of a Lubin–Tate formal group](lubin-tate-torsion.md), for the torsion levels and their module structure
- [Norm of an element of an algebra](../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-norm.md)

## Proof depends on

- [The fundamental identity for an extension of discrete valuation rings](../../../RingTheory/ramification/totally-ramified-extensions-and-eisenstein-polyn/finrank-eq-ramification-idx-mul-finrank.md), for the bound on the ramification index by the degree
- [Power series identities over complete non-archimedean fields](../power-series-identities-over-complete-nonarchimedean-fields.md), for the Galois action on the evaluated series

## Sources

- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), §2.1, Definition 4.1 and Proposition 4.4(ii)–(iii), with $L=K$.
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  Lemma I.3.5, Theorem I.3.6 and Summary I.3.7, for the Galois action, degree and ramification.
