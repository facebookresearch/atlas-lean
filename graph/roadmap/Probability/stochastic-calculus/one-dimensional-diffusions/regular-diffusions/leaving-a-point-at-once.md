# A regular diffusion leaves each point at once in both directions

Let $(P_x)$ be a [regular diffusion](regular-diffusion-on-an-interval.md) on $(A,B)$ with a scale function, and let $y\in(A,B)$. Then, $P_y$-almost surely,

$$
\inf\{t>0:X_t<y\}=0=\inf\{t>0:X_t>y\}.
$$

So $T_z\to0$ as $z\to y$, $P_y$-almost surely. For every starting point $x$, $P_x$-almost surely the path is not constant on any interval of positive length in $[0,\zeta)$.

## Depends on

- [Regular diffusions on an interval and their scale functions](regular-diffusion-on-an-interval.md)

## Proof depends on

None.

## Expansion

The proof excludes a holding time by the strong Markov property and then compares the two exit probabilities of a small interval. A source check looks for the statement in the cited book.

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Grundlehren der mathematischen Wissenschaften 293, Springer (1999), [Springer](https://link.springer.com/book/10.1007/978-3-662-06400-9), Chapter VII, Section 3 (not read; unverified), as background.

The statement in this form and its proof are derived here.
