# Proposition 10(c), the case of primes

Let $p \equiv 1 \pmod 8$ and $q \equiv 3 \pmod 8$
be primes with $p$ not a square modulo $q$. Then $\Delta_{-2p,q} \cap \Delta_{2p,q} = \{p\}$.

By quadratic reciprocity $(q/p) = (p/q) = -1$, so $p$ lies in both sets; $2 \notin \Delta_{-2p,q}$
(`Rat.two_notMem_quaternionRamifiedPrimes_neg_two_mul`); $q \notin \Delta_{2p,q}$ as
$(2p/q) = (2/q)(p/q) = (-1)(-1) = 1$; and every other prime has $v_\ell(q) = 0$ and an
$\ell$-unit $2p$. (The preprint's proof lists $\Delta_{-2p,q} = \{p\}$ and
$\Delta_{2p,q} = \{p, q\}$; here $q \notin \Delta_{2p,q}$, so $q$ is not in the intersection, which
is $\{p\}$ as claimed.)

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93; preprint arXiv:1011.3424v2 (13 Nov 2013), Proposition 10(c), p. 9: "In particular, if $p$ is a prime $\equiv 1 \bmod 8$ and $q$ is a prime $\equiv 3 \bmod 8$ with $\left(\frac{p}{q}\right) = -1$ then $\mathbb{Z}_{(p)} = R^{[1]}_{p,q}$", with its proof, p. 10: "by quadratic reciprocity, $\left(\frac{q}{p}\right) = -1$".
