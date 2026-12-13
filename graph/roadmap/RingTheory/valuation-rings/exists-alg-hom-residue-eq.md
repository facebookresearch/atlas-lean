# Lifting a character of a split finite free algebra over a discrete valuation ring

Let
$\mathcal{O}$ be a discrete valuation ring with maximal ideal $\mathfrak{m}$, residue field $k$ and
field of fractions $K$, and let $\mathcal{H}$ be a commutative $\mathcal{O}$-algebra that is free of
finite rank as an $\mathcal{O}$-module and such that every maximal ideal $Q$ of
$K \otimes_{\mathcal{O}} \mathcal{H}$ has residue field $K$, that is, $K \to
(K \otimes_{\mathcal{O}} \mathcal{H})/Q$ is surjective. Then every homomorphism of
$\mathcal{O}$-algebras $\chi \colon \mathcal{H} \to k$ lifts to a homomorphism of
$\mathcal{O}$-algebras $\chi' \colon \mathcal{H} \to \mathcal{O}$:

$$\chi'(h) \equiv \chi(h) \pmod{\mathfrak{m}} \qquad \text{for every } h \in \mathcal{H}.$$

The kernel $\mathfrak{p}$ of $\chi'$ is a prime ideal of $\mathcal{H}$ contained in
$\operatorname{Ker}(\chi)$ with $\mathfrak{p} \cap \mathcal{O} = 0$. Here $k$ is
`IsLocalRing.ResidueField O`, reduction modulo $\mathfrak{m}$ is `IsLocalRing.residue O`, and
$\mathfrak{p} \cap \mathcal{O}$ is the preimage of $\mathfrak{p}$ under `algebraMap O H`.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, proof of Lemme 6.11, p. 522.
