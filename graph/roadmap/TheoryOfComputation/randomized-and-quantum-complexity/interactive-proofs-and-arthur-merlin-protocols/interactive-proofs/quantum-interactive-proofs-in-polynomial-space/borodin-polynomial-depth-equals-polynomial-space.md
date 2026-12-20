# Borodin: NC(poly) = PSPACE

A decision problem with yes-language $L$ belongs to $\mathrm{PSPACE}$ if and only if the total promise problem $(L,L^c)$ belongs to $\mathrm{NC}(\mathrm{poly})$. For every space-constructible $s$ with $s(n)\ge\lfloor\log_2(n+1)\rfloor$ for all $n$, consider $O(s(n))$-space-uniform bounded-fan-in Boolean circuit families of size at most $2^{O(s(n))}$. Every language decided by such a family of depth $O(s(n))$ is in $\mathrm{DSPACE}(s(n))$, and every language in $\mathrm{NSPACE}(s(n))$ is decided by such a family of depth $O(s(n)^2)$.

## Expansion

Statement prerequisites:

- [The class NC(poly) of polynomial-depth bounded fan-in circuit families](polynomial-depth-circuit-class-nc-poly.md)
- [Polynomial space for decision problems](../../../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Sources

- Allan Borodin, "On relating time and space to size and depth", SIAM Journal on Computing 6(4) (1977).
