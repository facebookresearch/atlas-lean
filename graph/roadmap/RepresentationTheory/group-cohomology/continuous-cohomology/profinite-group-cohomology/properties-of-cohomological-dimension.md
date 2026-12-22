# Properties of cohomological dimension

This node is still to be broken down. It covers the basic properties of the
[cohomological dimension](cohomological-dimension.md) of a profinite group $G$ and a prime number $p$: that
$\operatorname{cd}_p G = \infty$ when $G$ has an element of order $p$; the criterion that $\operatorname{cd}_p G \le n$ if
and only if $H^{n+1}(G, A) = 0$ for all simple discrete $G$-modules $A$ with $pA = 0$, so that a pro-$p$-group has
$\operatorname{cd} G \le n$ if and only if $H^{n+1}(G, \mathbb{Z}/p\mathbb{Z}) = 0$; the inequalities
$\operatorname{cd}_p G \le \operatorname{scd}_p G \le \operatorname{cd}_p G + 1$; and the behaviour under closed, open,
Sylow and normal subgroups.

## Expansion

The [simple-module test](../tests-for-cohomological-dimension/simple-module-dimension-criterion.md)
anchors the comparisons below. Three points still need independent sources in the indicated generality:

- Extend the finite-group result to the assertion about elements of order $p$ in arbitrary profinite groups.
- Supply the pro-$p$ test for the ordinary dimension in the opening paragraph. Harari's Theorem 3.16
  tests $\operatorname{cd}_p$.
- Identify hypotheses for equality in the extension bound, including the role of finiteness of cohomology
  for open subgroups of the kernel. Harari's Proposition 3.22 gives the inequality only.

## Depends on

- [Cohomological dimension of a profinite group](cohomological-dimension.md), for $\operatorname{cd}_p$ and
  $\operatorname{scd}_p$

## Proof depends on

- [The simple-module criterion](../tests-for-cohomological-dimension/simple-module-dimension-criterion.md)
  and [the pro-$p$ test](../tests-for-cohomological-dimension/pro-p-dimension-criterion.md)
- The [lower bound](cohomological-pdimension-le-strict-cohom.md) and
  [upper bound](../tests-for-cohomological-dimension/strict-dimension-upper-bound.md) for strict dimension
- [The open-subgroup test](../tests-for-cohomological-dimension/strict-dimension-open-subgroup-test.md)
  and [the profinite integers](../tests-for-cohomological-dimension/dimensions-of-the-profinite-integers.md)
- [Comparison with closed subgroups](../tests-for-cohomological-dimension/dimensions-of-closed-subgroups.md)
  and [computation on a Sylow subgroup](../tests-for-cohomological-dimension/dimensions-on-sylow-subgroups.md)
- [Dimension zero](../tests-for-cohomological-dimension/cohomological-p-dimension-zero.md)
  and [infinite dimension for finite groups](../tests-for-cohomological-dimension/infinite-dimension-from-p-torsion.md)
- [The extension inequality](../tests-for-cohomological-dimension/dimension-in-extensions.md)
- [Shapiro's lemma for profinite groups](discrete-coefficients/shapiro-s-lemma.md), for (3.3.5)
- [Corestriction after restriction](discrete-coefficients/change-of-group/corestriction-after-restriction.md),
  for the injectivity of restriction to subgroups of index prime to $p$
- [The Hochschild–Serre spectral sequence](discrete-coefficients/hochschild-serre-spectral-sequence.md), for (3.3.8)
- [The long exact cohomology sequence](discrete-coefficients/long-exact-cohomology-sequence.md), for the dimension
  shifting in (3.3.2) and (3.3.3)

## Sources

- D. Harari, [*Cohomologie galoisienne et théorie des nombres*](https://www.imo.universite-paris-saclay.fr/~david.harari/enseignement/cogal/poly.pdf),
  Orsay M2, final 2011–2012 lecture notes, §3.4, Theorems 3.14 and 3.16, pp. 41–43, Propositions 3.18–3.19,
  Corollary 3.21 and Propositions 3.22–3.23 including footnote 19, pp. 44–46; §3.5, Exercise 1(a), p. 47.
- D. Harari, [*Théorie du corps de classes*](https://www.imo.universite-paris-saclay.fr/~david.harari/enseignement/corpsclass/poly.pdf),
  Orsay M2, final revision of 29 April 2013, §3.3, paragraph before Definition 3.11, p. 37, for finite groups;
  example (a) after Corollary 3.16, p. 39, for the profinite integers.
- J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
  Springer, 2nd ed., electronic version 2.3 (May 2020), Chapter III, §3, remark after Definition (3.3.1),
  results (3.3.2)–(3.3.8) and the example after (3.3.4), pp. 172–175 (not read; unverified).
