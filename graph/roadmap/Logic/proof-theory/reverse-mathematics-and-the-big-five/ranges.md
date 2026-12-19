# Ranges of functions and arithmetical comprehension

Over $\mathsf{RCA}_0$, $\mathsf{ACA}_0$ is equivalent to the range principle $R$:
for every coded total function $f:\mathbb N\to\mathbb N$ there is a set $Y$ with

$$
\forall n\;\bigl(n\in Y\leftrightarrow \exists m\,(\langle m,n\rangle\in f)\bigr).
$$

There is no injectivity assumption. The conclusion asks for a set in the set sort,
not just a formula expressing that $n$ is a value of $f$.

That is, $\mathsf{ACA}_0\vdash R$ and $\mathsf{RCA}_0+R$ proves each axiom of
$\mathsf{ACA}_0$, in particular every instance of arithmetical comprehension with
parameters.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Recursive comprehension: RCA₀](rca.md)
- [Pairs, functions and finite sequences](sequence-codes.md)
- [Arithmetical comprehension: ACA₀](aca.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, §I.13, p. 47,
  outline of §III.1; §I.4, p. 10 (function graphs).
