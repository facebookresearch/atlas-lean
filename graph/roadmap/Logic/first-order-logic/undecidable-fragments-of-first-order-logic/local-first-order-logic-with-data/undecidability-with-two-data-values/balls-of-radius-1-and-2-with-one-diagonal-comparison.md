# Balls of radius 1 and 2 in the data graph with one diagonal comparison

Let $\mathfrak A = (A, (P_\sigma)_{\sigma \in \Sigma}, f_1, f_2)$ be a [$2$-data structure](../local-first-order-logic-with-data.md), let $\Gamma = \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\}$, and let $a \in A$. Put

$$
B_{11}=\{b\in A:f_1(b)=f_1(a)\},\qquad B_{12}=\{b\in A:f_2(b)=f_1(a)\},\qquad B_{22}=\{b\in A:f_2(b)=f_2(a)\}.
$$

In the data graph of $\mathfrak A$ for the comparison symbols of $\Gamma$, the ball of radius $1$ of $a$ is

$$
\bigl(B_{11}\times\{1\}\bigr)\cup\bigl((B_{12}\cup B_{22})\times\{2\}\bigr),
$$

and the ball of radius $2$ of $a$ is $(B_{11}\cup B_{12}\cup B_{22})\times\{1,2\}$.

The edges of the data graph are directed as on the page of the definition: the symbol ${}_1{\sim}_2$ gives edges from vertices $(b,1)$ to vertices $(c,2)$ and none from $(c,2)$ to $(b,1)$ with $b\ne c$. With edges in both directions the ball of radius $2$ can be larger, as it then contains the $(c,1)$ with $f_1(c)=f_2(a)$.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md), for the data graph and its balls

## Proof depends on

None.

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
