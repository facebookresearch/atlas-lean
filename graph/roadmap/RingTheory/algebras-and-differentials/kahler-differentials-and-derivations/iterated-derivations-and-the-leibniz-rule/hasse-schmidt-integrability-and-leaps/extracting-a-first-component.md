# Integrating an early component with control of the final operator

Let $A$ be a commutative algebra over a commutative ring of prime characteristic $p$, and let $I\subseteq A$. Assume that $I$ is an ideal and that for some $a\geq1$ the logarithmically integrable first-component modules agree at $M-1$ and $M$ for every $1<M<p^a$ which is not a power of $p$. Fix integers $e\geq1$ and $1\leq s\leq a$. Suppose $D$ has length $ep^s$, satisfies $D_i=0$ for $1\leq i<e$, and preserves $I$ through degree $ep^s-1$. There exists a length-$p^s$ integral $E$ of $D_e$, preserving $I$ through degree $p^s-1$, such that

$$\left(E_{p^s}-D_{ep^s}\right)(I)\subseteq I.$$

Neither top component is assumed to preserve $I$.

## Remarks

The source's claims beyond the statement above. The source states its Theorem 3.14 for every integer $p\ge2$ and every commutative base ring, under the [no-leap condition](nonpower-logarithmic-integrability.md) $H^I_{p,a}$. To remove a component in degree $m$, its proof uses two facts on exponents. Let $p\ge2$, $s\ge1$, $e\ge1$ and $m$ be integers with $e\le m<ep^s$. There is a largest integer $r\ge0$ with $mp^r<ep^s$, and $r<s$ (Definition 3.1 and Lemma 3.2). If $e$ does not divide $m$, then $mp^{r+1}-1\ge ep^s$ (Lemma 3.3).

## Depends on

- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [Linear map](../../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [The no-leap condition at nonpower lengths below a bound](nonpower-logarithmic-integrability.md), for the assumption on the modules

## Proof depends on

- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncations
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic integrals of higher derivations](logarithmic-integrals.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md), for the subgroup of logarithmic sequences
- [Right composition by a logarithmic sequence preserves the final obstruction](composition-preserves-top-obstruction.md)
- [A component outside an additively closed set of indices is a derivation](component-outside-an-additive-set-is-a-derivation.md)
- [A logarithmic integral spaced to start at a given index](spaced-logarithmic-corrections.md)
- [A sequence supported on the multiples of an integer is a spaced sequence](sequences-supported-on-multiples.md)

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §3.2, Hypothesis 3.7, p. 16, and Theorem 3.14, pp. 18–20, in its prime-characteristic application; the theorem itself is conditional on that hypothesis. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
- The proof given with this page, by induction on $s$, is derived here.
