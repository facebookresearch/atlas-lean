# Sum of two rings of rationals integral at sets of primes

For any sets
$\Delta_1, \Delta_2$ of primes (for finite sets these rings are semilocal),

$$\bigcap_{\ell \in \Delta_1} \mathbb{Z}_{(\ell)} + \bigcap_{\ell \in \Delta_2} \mathbb{Z}_{(\ell)}
  = \bigcap_{\ell \in \Delta_1 \cap \Delta_2} \mathbb{Z}_{(\ell)},$$

with the pointwise sum of sets on the left: `integralAtPrimes Δ₁ + integralAtPrimes Δ₂` equals
`integralAtPrimes (Δ₁ ∩ Δ₂)`.

This is the finite-place case of the second equality of the source, extended to arbitrary sets
of rational primes. The source states it for the finite ramification sets $\Delta_{a,b}$ and
$\Delta_{c,d}$, which may contain the real place: when $\infty \in \Delta_{a,b}$, its summand
$T_{a,b}$ is also bounded at the real place, which `integralAtPrimes` does not model. No finiteness
is needed here, as the proof splits the denominator by Bézout's identity instead of using
approximation.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93; preprint arXiv:1011.3424v2 (13 Nov 2013), Remark 8(a), p. 8: "$T_{a,b} + T_{c,d} = \bigcap_{l \in \Delta_{a,b}} \mathbb{Z}_{(l)} + \bigcap_{l \in \Delta_{c,d}} \mathbb{Z}_{(l)} = \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$", the second equality, with its proof on p. 9: "For the second equation, the inclusion '⊆' is obvious. For '⊇', assume $x \in \bigcap_{l \in \Delta_{a,b} \cap \Delta_{c,d}} \mathbb{Z}_{(l)}$. By approximation, there is $y \in \mathbb{Q}$ such that …".
