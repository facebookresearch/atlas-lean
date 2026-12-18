# Acceptance is equivalent to o-conjugacy in the homogeneous monoid construction

Use the machine $\mathcal M$ and rewriting system $(A,R)$ of the [Cain–Malheiro construction](cain-malheiro-rewriting-system.md), and let $M=\langle A\mid R\rangle$ be the [monoid presented by these rules](semigroup-presentations-and-the-word-problem.md), with the configuration notation modulo trailing blanks of [computation and rewriting](homogeneous-monoid-computation-and-rewriting.md). Let $\Sigma$ be the alphabet of nonblank tape symbols and $L(\mathcal M)$ the set of input words on which $\mathcal M$ reaches its halting state. For every nonempty word $w\in\Sigma^{+}$,

$$
w\in L(\mathcal M)
\quad\Longleftrightarrow\quad
h'q_0wh\sim_o h'q_awh,
$$

where $o$-conjugacy is taken in $M$: elements $r,s\in M$ satisfy $r\sim_o s$ if there are $g,h\in M$ with $rg=gs$ and $hr=sh$.

## Depends on

- [Computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-computation-and-rewriting.md)
- [The Cain–Malheiro rewriting system](cain-malheiro-rewriting-system.md)
- [Semigroup presentations and the word problem](semigroup-presentations-and-the-word-problem.md)

## Proof depends on

- [One-step computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-one-step-computation-and-rewriting.md)
- [Computation and rewriting in the homogeneous monoid construction](homogeneous-monoid-computation-and-rewriting.md)
- [The Cain–Malheiro rewriting system is noetherian](cain-malheiro-rewriting-system-noetherian.md)
- [The Cain–Malheiro rewriting system is locally confluent](cain-malheiro-rewriting-system-locally-confluent.md)
- [Newman's lemma](../../../Logic/first-order-logic/term-rewriting/newman-s-lemma.md)
- [The Church–Rosser property is equivalent to confluence](../../../Logic/first-order-logic/term-rewriting/church-rosser-property-and-confluence.md)
- [Terminating relations are normalizing](../../../Logic/first-order-logic/term-rewriting/terminating-relations-are-normalizing.md)

## Sources

A. J. Cain and A. Malheiro, *Deciding conjugacy in sylvester monoids and other homogeneous monoids*, International Journal of Algebra and Computation 25, 899–915, 2015, [doi:10.1142/S0218196715500241](https://doi.org/10.1142/S0218196715500241): Section 4.2, Lemma 4.6 and the completeness observation after Lemma 4.3; Section 1, equation (1.2), in [arXiv:1404.2618v2](https://arxiv.org/abs/1404.2618v2).
