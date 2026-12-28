# Division of transformation semigroups is compatible with wreath products

Let $(P,S)$ and $(Q,T)$ be [transformation semigroups](wreath-products-of-transformation-semigroups.md) with $S$ and $T$ nonempty, both acting on the right. Say that $(P,S)$ **divides** $(Q,T)$ if there is a surjective map $\varphi\colon D\to P$ from a subset $D\subseteq Q$ such that for every $s\in S$ there is $t\in T$ with

$$
q\cdot t\in D\quad\text{and}\quad\varphi(q\cdot t)=\varphi(q)\cdot s\qquad\text{for all }q\in D .
$$

1. If $(P,S)$ divides $(Q,T)$, then the semigroup $S$ is a quotient of a subsemigroup of $T$.
2. If $(P,S)$ divides $(Q,T)$ and $(Q,T)$ divides $(R,U)$, then $(P,S)$ divides $(R,U)$.
3. If $X$ divides $X'$ and $Y$ divides $Y'$, then the wreath product $X\circ Y$ divides $X'\circ Y'$.
4. If the condition on $\varphi$ holds for the elements of a generating set of $S$, then it holds for all elements of $S$.

## Depends on

- [Semidirect and wreath products of transformation semigroups](wreath-products-of-transformation-semigroups.md)

## Expansion

Find the locator in the paper of Diekert, Kufleitner and Steinberg and compare the statement with it. The proof uses only the definitions.

## Sources

- V. Diekert, M. Kufleitner and B. Steinberg, "The Krohn–Rhodes theorem and local divisors", *Fundamenta Informaticae* 116 (2012), 65–77 (not read; unverified), for the notion of division of transformation semigroups.
- The four assertions are derived here.
