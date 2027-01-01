# Pairwise independent variables that determine one another are uniform of one support size

Let $Y_1,Y_2,Y_3$ be jointly distributed discrete random variables, with values in countable sets, that are pairwise independent and such that, for each $i$, $Y_i=f_i(Y_j,Y_k)$ almost surely for some function $f_i$, with $\{j,k\}=\{1,2,3\}\setminus\{i\}$. Then there is an integer $m\ge1$ such that each $Y_i$ takes exactly $m$ values with positive probability, each with probability $1/m$.

No assumption on the entropies is needed, and the supports are finite by the conclusion.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof shows that, for each value $y_1$ in the support of $Y_1$, the map $y_2\mapsto f_3(y_1,y_2)$ is a bijection between the supports of $Y_2$ and $Y_3$ that preserves the probabilities. A source check compares the statement with the cited article.

## Sources

- Z. Zhang and R. W. Yeung, "A non-Shannon-type conditional inequality of information quantities", IEEE Transactions on Information Theory 43 (1997), no. 6, 1982–1986 (not read; unverified), as background.

The statement in this form and its proof are derived here.
