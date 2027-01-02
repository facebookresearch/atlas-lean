# Solvability of subword history equations is undecidable

No algorithm decides, given two subword histories, whether some word gives them equal values. This holds already for
letter-restricted subword histories over a fixed alphabet of nine letters.

Let `SubwordEqSolvability` be the problem: given a finite alphabet $\Sigma$ and two
[subword histories](subword-histories.md) $SH_1$ and $SH_2$ in $\Sigma$, decide whether there is a word $w \in \Sigma^*$
(the empty word allowed) with

$$
|w|_{SH_1} = |w|_{SH_2}.
$$

**Theorem.** `SubwordEqSolvability` is undecidable. It remains undecidable when the alphabet is fixed to have nine letters
and both subword histories are restricted to be letter-restricted.

In the first statement the alphabet is part of the input. The source also states the conditional form: if solvability
of Diophantine equations is undecidable for $n$ variables, then the problem is undecidable for letter-restricted
subword histories over an $n$-letter alphabet; the nine comes from Matiyasevich's nine-variable bound. The source does
not settle alphabets of at most eight letters, and it states that equivalence of two subword histories is decidable
(Mateescu, Salomaa and Yu).

## Depends on

- [Subword histories](subword-histories.md) — the two expressions in an equation.
- [Value of a subword history in a word](eval.md) — the integer values compared.
- [Letter-restricted subword histories](is-letter-restricted.md) — the restriction on both inputs in the nine-letter case.
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) — the decision model.

## Proof depends on

- [Values of scalar multiples and powers of subword histories](extended-subword-history-eval.md) — the constant value of the zero multiple.
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md) — Diophantine representation without a bound on the number of unknowns.
- [Hilbert's tenth problem over the natural numbers with nine unknowns](../../../../NumberTheory/diophantine-equations/undecidable-diophantine-problems-over-the-integers/h10-over-n-with-nine-unknowns.md) — undecidability for nine nonnegative integer unknowns.
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) — preservation of decidability under computable preimages.

## Expansion

The remaining results are the effective representation of each integer polynomial $P$ in $m$ variables by a
letter-restricted subword history $H$ over $m$ letters with $|w|_H = P(v(w))$ for every word $w$, and surjectivity
of the Parikh map $w \mapsto v(w)$ onto $\mathbb N^m$. Here $v(w)$ is the vector of letter counts, which may be zero.

## Sources

- S. Seki, "Absoluteness of subword inequality is undecidable", *Theoretical Computer Science* 418:116–120, 2012, doi:[10.1016/j.tcs.2011.10.017](https://doi.org/10.1016/j.tcs.2011.10.017). Numbering of the version read, arXiv:1108.2758v1: Theorem 1 (undecidability), Theorem 2 (the conditional form for n letters) and Corollary 2 (nine letters, letter-restricted), with the nine-variable bound for Diophantine equations recalled from Matiyasevich in the paragraph before Theorem 2.
