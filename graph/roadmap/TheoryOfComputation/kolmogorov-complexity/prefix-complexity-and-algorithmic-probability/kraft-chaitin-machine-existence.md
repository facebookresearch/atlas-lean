# Kraft–Chaitin bounded request theorem

From any computably enumerable list of requested code lengths whose Kraft sum is at most one, one can effectively build a prefix-free machine granting each request, so requested lengths bound prefix-free complexity.

**Theorem (Chaitin, 1975; Levin).** A *bounded request set* is a c.e. set $W \subseteq \mathbb{N} \times 2^{<\mathbb{N}}$ with $\sum_{(d, \tau) \in W} 2^{-d} \le 1$. For every bounded request set $W$ there is a prefix-free machine $M$ such that for every $(d, \tau) \in W$ there is a string $p$ with $|p| = d$ and $M(p) = \tau$, and these strings are distinct for distinct requests. Consequently, with $K$ prefix-free complexity, there is a constant $c$ with $K(\tau) \le d + c$ for every $(d, \tau) \in W$.

## Expansion

Process requests in order of enumeration while maintaining the set of unused dyadic intervals of $[0,1)$ as a finite union of intervals of distinct lengths (the binary expansion of the remaining measure). To serve a request of length $d$, take the shortest unused interval of length at least $2^{-d}$, split it, assign one subinterval of length $2^{-d}$ (a string of length $d$) to $\tau$, and keep the remaining pieces, which again have distinct lengths. The invariant ensures that whenever the remaining measure is at least $2^{-d}$, a suitable interval exists, and assigned strings form a prefix-free set. Universality of $U$ then gives the bound on $K$.

Key unstated prerequisites needed before this node is ready for formalization:

- Kraft's inequality for prefix-free codes
- Dyadic intervals of the unit interval and binary strings
- Universal prefix-free machines and the invariance theorem

## Depends on

- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Kolmogorov complexity](../k.md)

## Proof depends on

- [Kraft's inequality for prefix codes](../../../InformationTheory/source-coding/kraft-mcmillan-lengths.md)
- [Kolmogorov complexity](../k.md)
- [Optimality (the invariance theorem)](../exists-k-le-of-partrec.md)

## Sources

- G. J. Chaitin, "A theory of program size formally identical to information theory", *Journal of the ACM* 22 (1975), 329–340, [https://doi.org/10.1145/321892.321894](https://doi.org/10.1145/321892.321894) (the machine existence theorem for c.e. requests).
