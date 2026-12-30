# Lexicographic well-orders on finite powers in ZF

ZF proves the following without the axiom of choice. Let $\le_X$ be a well-order on a set $X$,
with strict part $<_X$. For every natural number $n$, the lexicographic order $\le_{\mathrm{lex}}$
well-orders the set $X^n$ of $n$-tuples from $X$. For $a,b\in X^n$, one has
$a\le_{\mathrm{lex}} b$ exactly when $a=b$ or, at the first index $i$ in $1,\ldots,n$ at which
$a$ and $b$ differ, $a_i <_X b_i$.

This includes the singleton $X^0$ containing the empty tuple, even when $X=\emptyset$.
For $X=\emptyset$ and $n>0$, the ordered set is empty.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../zermelo-fraenkel-axioms/zf-axioms.md)

## Proof depends on

Induction on the natural numbers in ZF.

## Expansion

A breakdown should distinguish linearity of the first-difference order from the existence of
a least tuple in every nonempty subset of $X^n$, with $n$ quantified inside ZF in both statements.

## Sources

The well-ordering assertion, including the empty cases, is derived here. The reference is
for the convention of comparing parameter tuples lexicographically only.

- Alexandre Miquel, *An Introduction to Forcing*, graduate course notes, Facultad de Ingeniería,
  Universidad de la República, Montevideo, 2014, Chapter 2, proof of Proposition 2.13
  (not read; unverified), <https://www.fing.edu.uy/~amiquel/forcing/forcing-chap2.pdf>.
