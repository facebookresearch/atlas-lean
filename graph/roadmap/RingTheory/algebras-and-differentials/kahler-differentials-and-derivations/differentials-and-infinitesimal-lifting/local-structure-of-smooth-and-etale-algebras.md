# Local structure of smooth and étale algebras

This node covers the local normal forms of smooth and étale algebras over a commutative ring $R$.

- *Standard smooth algebras*: $R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ with $c \le n$ such that the
  $c \times c$ minor $\det(\partial f_j/\partial x_i)_{i, j \le c}$ is invertible in the quotient;
  every smooth $R$-algebra $S$ is covered by principal opens $D(g)$ with $S_g$ standard smooth.
- *Standard étale algebras*: $R[x]_g/(f)$ with $f$ monic and $f'$ invertible in $R[x]_g/(f)$; if
  $R \to S$ is étale at a prime $\mathfrak q$ (some $S_h$ with $h \notin \mathfrak q$ is étale)
  then $S_g$ is standard étale for some $g \notin \mathfrak q$.

## Expansion

A good expansion adds, as separate planned pages with their own dependencies: the definition of a
standard smooth algebra (Stacks Definition 10.137.5) and that its module of differentials is free
of rank $n - c$ (Lemma 10.137.6); that smooth algebras are locally standard smooth
(Lemma 10.137.9); the definition of a standard étale algebra and that it is étale
(Definition 10.144.1 and Lemma 10.144.2); and that étale algebras are locally standard étale
(Proposition 10.144.4). Étale is the notion of Stacks Definition 10.143.1, which for a finitely
presented algebra agrees with Mathlib's by Lemma 10.150.3. Each states its finite presentation
hypothesis, links
[Smooth algebra](smooth-algebra.md) and the étale algebras of Mathlib
([`Algebra.Etale`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L202 "Algebra.Etale")), and uses the
[Jacobian criterion](jacobian-criterion-over-a-field.md) only over a field.

## Depends on

- [Étale algebra over a commutative ring](../../etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [Smooth algebra](smooth-algebra.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137 (Smooth ring maps), Definition 10.137.5 and Lemmas 10.137.6 and 10.137.9,
  <https://stacks.math.columbia.edu/tag/00T1>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.144 (Local structure of étale ring maps), Definition 10.144.1,
  Lemma 10.144.2 and Proposition 10.144.4, <https://stacks.math.columbia.edu/tag/0G1A>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.143 (Étale ring maps), Definition 10.143.1,
  <https://stacks.math.columbia.edu/tag/00U1>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.150 (Formally étale maps), Lemma 10.150.3,
  <https://stacks.math.columbia.edu/tag/00UR>.
