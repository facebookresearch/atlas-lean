# Local reciprocity on Lubin–Tate torsion

Let $K$ be a finite extension of $\mathbb{Q}_p$ for a prime $p$, with ring of integers $A$,
uniformizer $\pi$ and residue field of size $q$. Let $f\in A[T]$ be monic of degree $q$, with
$f(T)\equiv\pi T\pmod{T^2}$ and $f(T)\equiv T^q\pmod{\pi}$. Write $\Lambda_n$ for the $\pi^n$-torsion
of the corresponding formal group and $[a]_f$ for the action of $a\in A$.

In a fixed algebraic closure let $K_\pi=\bigcup_{n\ge 1}K(\Lambda_n)$ and let $K^{\mathrm{ur}}$
be the maximal unramified extension. Write $\sigma$ for arithmetic Frobenius on $K^{\mathrm{ur}}$,
inducing the $q$-power map on residues. For $u\in A^\times$ and $t\in\mathbb{Z}$ the local Artin map,
normalized by arithmetic Frobenius, acts on the compositum $K_\pi K^{\mathrm{ur}}$ as follows:

$$
\left.\mathrm{rec}_K(u\pi^t)\right|_{K^{\mathrm{ur}}}=\sigma^t,
\qquad \mathrm{rec}_K(u\pi^t)(x)=[u^{-1}]_f(x)\quad(n\ge 1,\ x\in\Lambda_n).
$$

## Depends on

- [The local Artin map](local-class-field-theory.md), for $\mathrm{rec}_K$ and the Frobenius normalization
- [Finite Lubin–Tate extensions](lubin-tate-extensions.md), for the abelian torsion fields and the action of units

## Proof depends on

- [A totally ramified extension is linearly disjoint from the maximal unramified extension](../../algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/period-rings/sen-theory/ramification-estimates-for-z-p-extensions/completed-unramified-base-change/linear-disjointness-from-the-maximal-unramified-extension.md), for specifying the two actions separately
- [Changing the uniformizer of a Lubin–Tate formal group](lubin-tate-change-of-uniformizer.md), for independence of the construction from the uniformizer
- [Power series identities over complete non-archimedean fields](../power-series-identities-over-complete-nonarchimedean-fields.md), for evaluating the comparison isomorphism on torsion points

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  I.3, the formula preceding Theorem 3.9 on p. 40 and the independence proof on pp. 42–43;
  I.1.14, p. 26, for agreement with the local Artin map on the compositum.
- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), §2.2, Proposition 4.7(ii), Corollary 4.9, Definition 4.10 and Corollary 5.16(i),
  for the construction with the reciprocal convention (geometric Frobenius).
  The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse* 17(2)
  (arXiv:math/0606108v2, listing read 2026-12-19).
