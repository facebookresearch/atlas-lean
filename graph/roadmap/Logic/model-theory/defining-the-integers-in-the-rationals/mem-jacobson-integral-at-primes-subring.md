# The Jacobson radical of $\bigcap_{\ell \in \Delta} \mathbb{Z}_{(\ell)}$

Let $\Delta$ be a
nonempty set of primes and $R$ the subring `Rat.integralAtPrimesSubring Δ` of $\mathbb{Q}$, the
rationals $t$ with $|t|_\ell \le 1$ for all $\ell \in \Delta$. An element $x$ of $R$ lies in the
Jacobson radical $J(R)$ of $R$ if and only if $|x|_\ell < 1$ for every $\ell \in \Delta$, that is,
$J(R) = \bigcap_{\ell \in \Delta} \ell\,\mathbb{Z}_{(\ell)}$.

Finiteness of $\Delta$ (that $R$ is semilocal) is not needed. Nonemptiness is: for
$\Delta = \emptyset$, $R = \mathbb{Q}$ has $J(R) = 0$, while every rational satisfies the condition.

The proof uses that $x \in J(R)$ if and only if $x y + 1$ is a unit for every $y \in R$, and that
the units of $R$ are the $t$ with $|t|_\ell = 1$ for $\ell \in \Delta$
(`Rat.isUnit_integralAtPrimesSubring_iff`). If $|x|_\ell = 1$ for some $\ell \in \Delta$, a
natural number $y \equiv -x^{-1} \pmod{\ell}$ gives $|x y + 1|_\ell < 1$.

## Sources

- J. Koenigsmann, "Defining $\mathbb{Z}$ in $\mathbb{Q}$", Ann. of Math. 183 (2016), 73–93, <https://doi.org/10.4007/annals.2016.183.1.2>, read in the preprint arXiv:1011.3424v2, p. 15, proof of Lemma 17(b): "Then for all $l \in \Delta$, $v_l(x) < 0$, and hence $y := x^{-1} \in \bigcap_{l \in \Delta} l\,\mathbb{Z}_{(l)} = J(R)$", for a semilocal subring "$R = \bigcap_{l \in \Delta} \mathbb{Z}_{(l)}$ for some finite $\Delta \subseteq \mathbb{P}$" (Step 4, p. 15).
