# Landweber filtration

Fix a prime $p$. Every graded $BP_*BP$-comodule finitely presented as a
$BP_*$-module has a finite filtration by graded subcomodules. Each factor
is a degree shift of the quotient comodule $BP_*/I_n$ for some finite
$n\geq 0$, where $I_0=(0)$ and $I_n=(p,v_1,\ldots,v_{n-1})$ for $n>0$.

## Idea

The coaction restricts which prime quotients we need. Instead of testing
all primes of a polynomial ring with infinitely many variables, we can
work with one chain of ideals. Its first three quotients are $BP_*$,
$BP_*/(p)$ and $BP_*/(p,v_1)$. At each step, the next generator gives the
injectivity test for changing coefficients. The same ideals describe the
[height strata](../../../chromatic-homotopy-theory/height-strata.md) of formal
groups.

## Statements

- [Landweber filtration theorem](filtration-theorem.md)
- [Morava–Landweber invariant prime ideal theorem](invariant-prime-ideals.md), including the maps between successive quotients.
- [The Tor test for the Landweber filtration quotients](tor-test.md), for changing coefficients on the factors.

## Sources

- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Annals of Mathematics Studies **128**, Princeton University Press, 1992, October 2026 online version, §B.5, (B.5.19), p. 180.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), AMS Chelsea, 2nd ed., online revision of April 29, 2026, §4.2, pp. 115–116, and Theorem 4.3.2, p. 118.
