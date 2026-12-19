# Heine–Borel covering and weak König’s lemma

Over $\mathsf{RCA}_0$, weak König’s lemma is equivalent to the following sentence
$\mathsf{HB}$ about the closed unit interval.

Quantify over every coded sequence $i\mapsto\langle p_i,q_i\rangle$ of pairs of
rationals with $p_i<q_i$. For a real code $x$ let $U_i(x)$ mean $p_i<x<q_i$, using
the real comparisons with constant rational codes. The assertion is

$$
\bigl(\forall x\in[0,1]\;\exists i\; U_i(x)\bigr)
\quad\longrightarrow\quad
\exists N\;\forall x\in[0,1]\;\exists i\le N\; U_i(x).
$$

Here $i,N$ are numbers and both occurrences of $[0,1]$ include the endpoints. The
intervals are open in the line and can extend beyond the unit interval. The same cutoff
$N$ must work for every point.

Precisely, $\mathsf{WKL}_0\vdash\mathsf{HB}$ and
$\mathsf{RCA}_0+\mathsf{HB}$ proves weak König’s lemma.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Recursive comprehension: RCA₀](rca.md)
- [Pairs, functions and finite sequences](sequence-codes.md)
- [Real numbers as fast rational sequences](real-codes.md)
- [Weak König’s lemma: WKL₀](wkl.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Theorem I.10.3(1)
  and §I.13, pp. 48–49 (the reversal for interval covers).
- J. M. Barrett, [*The reverse mathematics of Cousin’s lemma*](https://arxiv.org/abs/2011.13060v1),
  honours thesis, Victoria University of Wellington, 2020, Definitions 5.1.4–5.1.6,
  5.2.1–5.2.2 and 6.4.1–6.4.2, Proposition 6.4.3 (the codes, rational endpoints and
  finite initial subcover used here).
