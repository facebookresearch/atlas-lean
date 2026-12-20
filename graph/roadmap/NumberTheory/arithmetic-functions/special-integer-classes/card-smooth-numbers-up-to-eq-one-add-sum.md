# Smooth-number counting recursion

For real $x,y\ge1$, let $\Psi(x,y)$ count the positive
integers at most $x$ all of whose prime factors are at most $y$, including $1$. Then
$\Psi(x,y)=1+\sum_{p\le\min(x,y)}\Psi(x/p,p)$, with the sum over primes. The bound $y\ge1$
is the source's domain convention.

## Sources

- A. Granville, *Smooth numbers: computational number theory and beyond*, §3.5, p. 285, equation (3.10).
