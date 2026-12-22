# Independent grid increments give an exponential upper bound on Brownian confinement

For a real standard Brownian motion $W$ on $[0,1]$ and radius $e>0$, let $p$ be the standard
normal mass of $[-2,2]$. Then $0\lt p<1$ and the probability of remaining inside $[-e,e]$ at
all times is at most $p^{\lfloor 1/e^2\rfloor}$. The bound uses only the finite-dimensional
Brownian laws: at consecutive grid points separated by $e^2$, confinement forces each increment
to have magnitude at most $2e$. No sample-path continuity assumption is needed for this
upper bound on the outer measure of the confinement event.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part V, Exercise V.30(a,b), p. 553, asks for rescaling and a one-step upper bound with the standard normal mass of $[-1,1]$. The direct grid bound using the larger interval $[-2,2]$, including the integer part of the exponent, is proved here; it does not assert the sharp constant or the opposite inequality. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
