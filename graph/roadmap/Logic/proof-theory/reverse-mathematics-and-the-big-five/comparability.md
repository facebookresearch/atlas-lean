# Comparability of well-orderings and transfinite recursion

Let $\mathsf{CWO}$ assert that for any two coded countable well-orderings $(A,<_A)$
and $(B,<_B)$, at least one of the following holds:

- There is an order isomorphism between $A$ and $B$.
- For some $b\in B$, there is an order isomorphism from $A$ onto $\{x\in B:x<_B b\}$.
- For some $a\in A$, there is an order isomorphism from $B$ onto $\{x\in A:x<_A a\}$.

The well-ordering tests exclude coded infinite descending sequences. The isomorphisms
must themselves have graphs in the set sort. Empty and finite domains are included.

Over $\mathsf{RCA}_0$, $\mathsf{CWO}$ is equivalent to $\mathsf{ATR}_0$: the latter
proves $\mathsf{CWO}$, and $\mathsf{RCA}_0+\mathsf{CWO}$ proves every axiom of
$\mathsf{ATR}_0$, including all instances of arithmetical transfinite recursion.

## Depends on

- [Axioms of second-order arithmetic and provability](theories.md)
- [Recursive comprehension: RCA₀](rca.md)
- [Countable well-orderings](well-orders.md)
- [Arithmetical transfinite recursion: ATR₀](atr.md)

## Proof depends on

- [Trees on the natural numbers and their paths](trees.md)

## Expansion

Separate the construction of the comparison map in $\mathsf{ATR}_0$ from the reversal.
For the latter, give the coding and lemmas for the double descent trees in Simpson’s
outline and isolate the recovery of the recursion scheme over the base theory. External
comparison of genuine well-orders does not address the coded hypothesis here.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definition I.6.1,
  Theorem I.11.5(1) and §I.13, p. 51 (use of double descent trees in the reversal).
