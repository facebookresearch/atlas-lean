# The 2-view of a node with one diagonal comparison

Let $\mathfrak A = (A, (P_\sigma)_{\sigma \in \Sigma}, f_1, f_2)$ be a [$2$-data structure](../local-first-order-logic-with-data.md), let $\Gamma = \{{}_1{\sim}_1, {}_2{\sim}_2, {}_1{\sim}_2\}$, and let $a \in A$. The $2$-view $\mathfrak A|^2_a$, computed with the comparison symbols of $\Gamma$, has the set of nodes

$$
\{b \in A : f_1(b) = f_1(a) \ \text{ or } \ f_2(b) = f_1(a) \ \text{ or } \ f_2(b) = f_2(a)\},
$$

and all these nodes keep both of their data values. So $\mathfrak A|^2_a$ is the substructure of $\mathfrak A$ on this set, and no data value is replaced by a fresh one.

## Depends on

- [Local first-order logic with data](../local-first-order-logic-with-data.md)

## Proof depends on

- [Balls of radius 1 and 2 in the data graph with one diagonal comparison](balls-of-radius-1-and-2-with-one-diagonal-comparison.md)

## Expansion

The vertices of the data graph within distance $1$ and $2$ of the two vertices of $a$ are listed on the page above, for the data graph of the definition page. It remains to compare this definition of the data graph and of the view with Section 2 of the paper of Bollig, Sangnier and Stietel, in particular the direction of the edges for the diagonal comparison, on which the statement depends.

## Sources

- B. Bollig, A. Sangnier and O. Stietel, *On the Satisfiability of Local First-Order Logics with Data*, Logical Methods in Computer Science 20(3) (2024), paper 1, 1:1–1:42, <https://doi.org/10.46298/lmcs-20(3:1)2024>, Section 2 (not read; unverified), for data graphs and views.

The main result is derived here.
