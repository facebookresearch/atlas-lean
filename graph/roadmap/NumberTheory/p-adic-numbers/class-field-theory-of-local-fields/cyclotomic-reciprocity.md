# The local Artin map of $\mathbb{Q}_p$ on roots of unity

Let $p$ be a prime. Work in an algebraic closure of $\mathbb{Q}_p$ and write $\mu_n$ for the group of
$n$-th roots of unity. Use the local Artin map $\mathrm{rec}_{\mathbb{Q}_p}$ normalized by arithmetic
Frobenius. Write $a\in\mathbb{Q}_p^\times$ as $a=up^t$ with $u\in\mathbb{Z}_p^\times$ and
$t\in\mathbb{Z}$.

- For every integer $r\ge 1$, let $v$ be an integer representing the inverse of the class of $u$
  in $(\mathbb{Z}/p^r\mathbb{Z})^\times$. On $\mu_{p^r}$ the action is

    $$
    \mathrm{rec}_{\mathbb{Q}_p}(a)(\zeta)=\zeta^v.
    $$

- For every integer $m\ge 1$ prime to $p$, the extension $\mathbb{Q}_p(\mu_m)/\mathbb{Q}_p$ is
  unramified. On $\mu_m$ the action is

    $$
    \mathrm{rec}_{\mathbb{Q}_p}(a)(\zeta)=\mathrm{Frob}^t(\zeta),
    $$

    where $\mathrm{Frob}$ is the automorphism inducing $x\mapsto x^p$ on the residue field.
    The power is taken in the Galois group, also for negative $t$.

## Depends on

- [The local Artin map](local-class-field-theory.md), for the arithmetic normalization

## Proof depends on

- [Local reciprocity on Lubin–Tate torsion](lubin-tate-reciprocity.md), for the action with $\pi=p$ and $f(T)=(1+T)^p-1$, whose level $r$ consists of $\zeta-1$ for $\zeta\in\mu_{p^r}$
- [Composition of the binomial endomorphisms of the multiplicative Lubin–Tate law](../local-fields-units-and-extensions/multiplicative-lubin-tate-binomial-endom.md), for the scalar series $(1+T)^a-1$ with $a\in\mathbb{Z}_p$
- [Inertia fixes roots of unity of residually invertible order](../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-roots-of-unity/apply-eq-self-of-pow-eq-one-of-mem-inert.md), for $m$ prime to $p$
- [Order of the inertia group](../../algebraic-number-theory/discriminants-ramification/card-inertia-eq-ramification-idx-in-mul.md), for the ramification index in the prime-to-$p$ case

## Sources

- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), version 4.03 (2020),
  pp. 19–20 and Theorem I.1.1, Examples I.2.13 and I.2.18, I.3, p. 36 (the action on $\mu_{p^r}$),
  Example I.3.13(a)–(b), p. 44 (the two actions), and Example VII.8.2, p. 221.
- T. Yoshida, [*Local class field theory via Lubin-Tate theory*](https://arxiv.org/abs/math/0606108v2)
  (2008), Examples 3.6 and 4.2 for the formal group and its torsion, and Appendix I, Proposition I.2
  for unramifiedness. The arXiv listing announces acceptance in *Annales de la Faculté des Sciences de Toulouse*
  17(2) (arXiv:math/0606108v2, listing read 2026-12-19).
