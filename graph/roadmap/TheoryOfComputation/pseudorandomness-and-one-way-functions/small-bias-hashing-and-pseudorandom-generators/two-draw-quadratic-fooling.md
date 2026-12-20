# Two small-bias samples fool quadratic phases

A generator maps a uniform seed from a
finite nonempty set into the $n$-bit sign cube. Assume the mean of every product over a
nonempty set of coordinates has magnitude at most $0\le\varepsilon\le1$. Let $f$ be a sign
table whose translated products $f(xu)f(xv)$ are each a signed parity as functions of $x$;
this is the derivative condition for a binary quadratic phase. Multiplication of cube points
is coordinatewise. Taking the product of two independent generator outputs changes the mean
of $f$ from its uniform value by at most $3\sqrt{\varepsilon}$.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Viola’s theorem, p. 161, gives error at most $9\sqrt{\varepsilon}$ in its degree-two specialization, and Proposition 6.50, p. 162, gives the binary degree drop for translated differences. The bound $3\sqrt{\varepsilon}$ under the stated translated-product hypothesis is proved here.
