# Arithmetical transfinite recursion: ATR₀

The system $\mathsf{ATR}_0$ adds the following scheme to $\mathsf{ACA}_0$. Fix an
arithmetical formula $\theta(n,X)$ with a number input $n$, a set input $X$ and any
additional number and set parameters. For every coded countable well-ordering
$(A,<_A)$ there must be a set $Y\subseteq\mathbb N\times A$ satisfying

$$
\forall a\in A\;\forall n\quad
\bigl(n\in Y_a\leftrightarrow\theta(n,Y^{<a})\bigr),
$$

where the column and the earlier history are

$$
\begin{aligned}
Y_a&=\{m:\langle m,a\rangle\in Y\},\\
Y^{<a}&=\{\langle m,b\rangle\in Y:b<_A a\}.
\end{aligned}
$$

The input is the whole earlier history with its stage labels, not just a preceding
column. For the empty order $Y$ must be empty. The axiom is universally closed over
the parameters and the order code, with well-ordering as a hypothesis and $Y$ a fresh
existential variable.

## Depends on

- [Arithmetical comprehension: ACA₀](aca.md)
- [Formula classes for induction and comprehension](formula-classes.md)
- [Pairs, functions and finite sequences](sequence-codes.md)
- [Countable well-orderings](well-orders.md)

## Proof depends on

None.

## Sources

- S. G. Simpson, [*Subsystems of Second Order Arithmetic*](https://sgslogic.net/t20/sosoa/chapter1.pdf),
  2nd ed., Perspectives in Logic, author’s text of 7 February 2006, Definition I.11.1,
  pp. 39–40, with Definition I.6.1.
