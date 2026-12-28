# Splitting off the least slope of a φ-module over K_0

Let $k$ be a perfect field of characteristic $p$, $W = W(k)$, $K_0 = W[1/p]$, and let $D \ne 0$ be a $\varphi$-module over $K_0$ of dimension $l$ with its subspaces $D^\mu$, $\mu \in \mathbb{Q}$, as on [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md). For $\mu = d/h$ with $d \in \mathbb{Z}$, $h \ge 1$, a $\varphi$-module $E$ is *pure of slope $\mu$* if it has a $W$-lattice $N$ with $p^{-d}\varphi^h(N) = N$. Then:

1. among the rational numbers $\mu$ with $D^\mu = D$ there is a largest one, $a$, and its denominator is at most $l$;
2. there are unique $\varphi$-submodules $P, Q$ of $D$ with $D = P \oplus Q$ such that $P \ne 0$ is pure of slope $a$ and $Q = D^\mu$ for some rational $\mu > a$;
3. $Q = D^\mu$ for all rational $\mu$ with $a < \mu \le a + \frac{1}{lh}$, where $a = d/h$ in lowest terms, and $a \dim_{K_0} P \in \mathbb{Z}$.

Repeated application to $Q$ decomposes $D$ into pure $\varphi$-modules of increasing slopes, the first assertion of the [Dieudonné–Manin classification](dieudonne-manin-classification.md).

## Depends on

- [The subspaces D^μ of a φ-module over K_0](slope-filtration-of-phi-modules.md), for $D^\mu$

## Expansion

Compare the statement with the proofs of the classification theorem that the page on it names. The proof here takes the least slope from the recursion of a cyclic vector and splits a stable lattice into the part where $p^{-d}\varphi^h$ is bijective and the part where it is topologically nilpotent.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26), §8.2.2, the definitions before Proposition 8.27, p. 201, and Definition 8.23, p. 200 (not read; unverified), for the subspaces $D^\mu$ and for purity.
- The three assertions are derived here.
