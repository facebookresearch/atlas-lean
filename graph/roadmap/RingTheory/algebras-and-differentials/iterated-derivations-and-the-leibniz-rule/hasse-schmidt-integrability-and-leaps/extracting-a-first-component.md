# Integrating an early component with control of the final operator

Let $A$ be a commutative algebra over a commutative ring of prime characteristic $p$, and let $I\subseteq A$. Assume that $I$ is an ideal and that for some $a\geq1$ the logarithmically integrable first-component modules agree at $M-1$ and $M$ for every $1<M<p^a$ which is not a power of $p$. Fix integers $e\geq1$ and $1\leq s\leq a$. Suppose $D$ has length $ep^s$, satisfies $D_i=0$ for $1\leq i<e$, and preserves $I$ through degree $ep^s-1$. There exists a length-$p^s$ integral $E$ of $D_e$, preserving $I$ through degree $p^s-1$, such that

$$\left(E_{p^s}-D_{ep^s}\right)(I)\subseteq I.$$

Neither top component is assumed to preserve $I$.

## Depends on


- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Ideal of a ring](../../../commutative-rings/ideal.md)
- [The no-leap condition at nonpower lengths below a bound](nonpower-logarithmic-integrability.md)

## Proof depends on


- [Series maps and the group law for higher derivations](composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Extending a fixed sequence and integrating a derivation](integrals-of-sequences.md)
- [The largest exponent below the extraction length](exponent-below-extraction-length.md)
- [The next spaced length reaches past the extraction index](truncation-bound-off-multiples.md)
- [Top-component control under logarithmic right composition](top-component-under-log-composition.md)

## Expansion

Induct on $s$ under Hypothesis 3.7. The case $e=1$ needs no correction; the base case $s=1$ uses the block-removal argument of Lemmas 3.10–3.11. For the inductive step, obtain logarithmic integrability to length $p^r$ for a first surviving component in degree $m$ by truncating to $mp^r<ep^s$ and applying the smaller-exponent case when $r>0$ (Lemma 3.15). Use the nonpower equalities only to pass from $p^r$ to $p^{r+1}-1$, not to $p^{r+1}$. Construct and truncate the signed, spaced correction (Lemmas 1.11–1.13, Definition 1.14, and Lemma 3.12): length $ep^s-1$ suffices when $e$ divides $m$, and the sharper bound permits length $ep^s$ otherwise. Account for the component-by-component removal on the truncation, first removing the earlier multiples of $e$ without changing the off-multiple block, then constructing corrections for that block (Lemmas 3.13 and 3.16–3.17). Use the coefficient rules for composition to combine those corrections at full length (Lemmas 1.16–1.19 and 3.18). Verify that each block removal leaves $D_e$ fixed and changes the top component only by a map preserving $I$. Finally, iterate the block removal and compress the sequence supported at multiples of $e$ using Lemma 1.12, carrying the accumulated top-component difference through the compression as in Theorem 3.14.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §3.2, Hypothesis 3.7, p. 16, and Theorem 3.14, pp. 18–20, in its prime-characteristic application; the theorem itself is conditional on that hypothesis. Published in *Journal of Pure and Applied Algebra* 224 (2020), article 106209.
