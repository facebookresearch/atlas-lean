# Variational posterior formula for mutual information

For finite observations $Y$
and targets $X$, let $K_y$ be the actual posterior. Among all posterior predictions $R_y$,
the prior entropy of $X$ minus the expected logarithmic loss of $R_Y$ has greatest value
$I(Y;X)$ in bits, attained by $K$. A prediction ruling out an observed target can have score
$-\infty$, and the choice on zero-probability observation rows has no effect.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §4.1, Theorem 4.4 and (4.7)–(4.8), p. 70, specialized to finite alphabets, in bits. The maximization here allows all row predictions, including mass outside the prior support. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
