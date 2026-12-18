# Local structure of smooth and étale algebras

This node covers the local normal forms of smooth and étale algebras over a commutative ring $R$.

- *Standard smooth algebras*: $R[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ with $c \le n$ such that the
  $c \times c$ minor $\det(\partial f_j/\partial x_i)_{i, j \le c}$ is invertible in the quotient;
  every smooth $R$-algebra $S$ is covered by principal opens $D(g)$ with $S_g$ standard smooth.
- *Standard étale algebras*: $R[x]_g/(f)$ with $f$ monic and $f'$ invertible in $R[x]_g/(f)$; if
  $R \to S$ is étale at a prime $\mathfrak q$ (some $S_h$ with $h \notin \mathfrak q$ is étale)
  then $S_g$ is standard étale for some $g \notin \mathfrak q$.

## Expansion

The [differential basis of a standard smooth presentation](standard-smooth-differential-basis.md) gives the rank $n-c$ in Lemma 10.137.6(2), using the [conormal basis](standard-smooth-conormal-basis.md) from part (3).

- Treat the principal-open cover by standard smooth algebras (Lemma 10.137.9) as a separate result. Start with a finitely presented [smooth algebra](smooth-algebra.md). Account for the choice of conormal bases on principal opens, the passage to defining equations, and the choice of an invertible minor of the conormal map into the [Kähler differentials](module-of-kahler-differentials.md) of the polynomial ring tensored with the quotient. Use the [Jacobian criterion over a field](jacobian-criterion-over-a-field.md) only with a field as the base.
- Treat the implication from standard étale to étale (Lemma 10.144.2(1)) separately. The standard presentation supplies finite presentation, but the cited lemma omits the proof of the implication.
- Treat the local standard étale form (Proposition 10.144.4) as a separate result. Account for descent to a Noetherian base, the finite-algebra reduction, the choice of a monic equation with invertible derivative near the prime, and the localization of the resulting étale quotient. The hypothesis is that some principal localization at the prime is étale and hence finitely presented over the base; the original algebra need not be finitely presented.
- Use the étale notion of Stacks Definition 10.143.1. Record its comparison with [Mathlib’s étale-algebra notion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Basic.lean#L202) via Lemma 10.150.3, which identifies étaleness with formal étaleness under the finite-presentation hypothesis.

## Depends on


- [Étale algebra over a commutative ring](../etale-unramified-and-quasi-finite-algebras/etale-algebra.md)
- [Smooth algebra](smooth-algebra.md)
- [Standard smooth algebra](standard-smooth-algebra.md)
- [Standard étale algebra](standard-etale-algebra.md)

## Proof depends on

- [Module of Kähler differentials](module-of-kahler-differentials.md)

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.137 (Smooth ring maps), Definition 10.137.5 and Lemmas 10.137.6 and 10.137.9,
  <https://stacks.math.columbia.edu/tag/00T1>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.144 (Local structure of étale ring maps), Definition 10.144.1,
  Lemma 10.144.2 and Proposition 10.144.4, <https://stacks.math.columbia.edu/tag/0G1A>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.143 (Étale ring maps), Definition 10.143.1,
  <https://stacks.math.columbia.edu/tag/00U1>.
- The Stacks Project, version a04446e (28 July 2026), Section 10.150 (Formally étale maps), Lemma 10.150.3,
  <https://stacks.math.columbia.edu/tag/00UR>.
