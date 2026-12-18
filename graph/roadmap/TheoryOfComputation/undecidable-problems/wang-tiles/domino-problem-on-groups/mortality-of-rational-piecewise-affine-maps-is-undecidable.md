# Mortality of rational piecewise-affine maps is undecidable

An instance consists of rational affine maps $f_1,\ldots,f_n:\mathbb R^2\to\mathbb R^2$ and pairwise disjoint unit squares $U_1,\ldots,U_n$ with integer corners. The squares are the domains of a partial piecewise-affine map $f$ on $U=U_1\cup\cdots\cup U_n$, with $f(x)=f_i(x)$ for $x\in U_i$. A point $x\in U$ is *immortal* when $f^k(x)\in U$ for every $k\ge 0$.

**Theorem (Kari).** It is undecidable whether such a finite rational piecewise-affine system has an immortal starting point.

Kari effectively encodes configurations of a deterministic Turing machine as pairs of real numbers representing the two halves of its tape. Each transition becomes a rational affine map on an integer-cornered unit square, and the resulting point is immortal exactly when the machine configuration never reaches its halting state. Hooper's undecidability of Turing-machine mortality therefore gives the result.

## Depends on

- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

A further page is needed for Hooper's undecidability of Turing-machine mortality; ordinary blank-input halting is a different decision problem. Then separate the two-real encoding of a bi-infinite tape and state and the affine map associated to each transition. The remaining proof checks that the encoding is injective and preserves immortal configurations.

## Sources

- Jarkko Kari, "The tiling problem revisited", *Machines, Computations, and Universality 2007*, LNCS 4664, pp. 72–79, Section 2, "Mortality Problems of Turing Machines and Piecewise Affine Maps" (the definition and the undecidability conclusion).
- Philip K. Hooper, "The undecidability of the Turing machine immortality problem", *Journal of Symbolic Logic* 31 (1966), 219–234, doi:10.2307/2269811 (cited by Kari for Turing-machine mortality).
