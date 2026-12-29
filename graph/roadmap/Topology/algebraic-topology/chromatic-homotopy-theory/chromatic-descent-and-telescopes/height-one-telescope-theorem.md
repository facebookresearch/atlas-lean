# Height-one telescope theorem

At chromatic height $n = 1$ and every prime $p$, the telescopic localization $L_{T(1)}$ coincides with the Morava $K(1)$-localization $L_{K(1)}$: the canonical maps $L_{T(1)} X \to L_{K(1)} X$ and $L_1^f X \to L_1 X$ are equivalences for every spectrum $X$, establishing $\langle T(1) \rangle = \langle K(1) \rangle$.

Fix any prime $p$. Let $V(0) = \mathbb{S}/p$ be the mod-$p$ Moore spectrum (a finite type-$1$ spectrum) with Adams $v_1$-self-map $v_1 \colon \Sigma^{2p-2} V(0) \to V(0)$ for odd $p$ (and $v_1^4 \colon \Sigma^8 V(0) \to V(0)$ for $p = 2$).

1. The canonical localization map $v_1^{-1} V(0) \to L_{K(1)} V(0)$ (and $L_{T(1)} \mathbb{S} \to L_{K(1)} \mathbb{S}$) is an equivalence of spectra, proving that the height-$1$ telescope $v_1^{-1} V(0)$ is already $K(1)$-local (and $E(1)$-local).
2. Consequently, $\langle T(1) \rangle = \langle K(1) \rangle$, and for every spectrum $X$,

$$
L_{T(1)} X \xrightarrow{\;\sim\;} L_{K(1)} X \qquad \text{and} \qquad L_1^f X \xrightarrow{\;\sim\;} L_1 X.
$$

3. On homotopy groups, $\pi_*(L_{T(1)} V(0)) \cong \pi_*(L_{K(1)} V(0))$ computes the $v_1$-periodic homotopy of the sphere and recovers the $p$-primary image of the $J$-homomorphism via the $K(1)$-local $J$-spectrum.

## Expansion

Separate the odd-prime and prime-$2$ proofs: (1) for odd primes $p$, Miller (1981) compares the Adams and Adams–Novikov spectral sequences for $V(0)$ to show $v_1^{-1} V(0) \simeq L_{K(1)} V(0)$ via the fiber of $\psi^q - 1$ on $p$-completed $K$-theory (Adams summand $\ell$); and (2) for $p = 2$, Mahowald (1982) computes $v_1^{-1} \pi_*(V(0))$ using the $bo$-resolution / $EHP$ sequence and identifies $v_1^{-1} V(0) \simeq L_{K(1)} V(0)$ via $KO$-theory. Clause 2 and the statement on $L_{T(1)}\mathbb{S}$ follow from the statement on $v_1^{-1} V(0)$ by the page on [equivalent forms at one height](telescope-statement-at-one-height.md).

## Depends on

- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Chromatic localization](../chromatic-localization.md)
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)

## Proof depends on

- [Equivalent forms of the telescope statement at one height](telescope-statement-at-one-height.md), for clause 2 and the maps for all spectra $X$
- [Independence of the telescopic Bousfield class](telescopic-bousfield-class-independence.md)
- [Finite chromatic localization](finite-chromatic-localization.md)
- [Johnson–Wilson localization is smashing](../chromatic-smash-product-theorem.md)
- [Image of the J-homomorphism and Bernoulli denominators](../../stable-homotopy-theory/hopf-and-kervaire-invariants/image-of-j-bernoulli-theorem.md)
- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)

## Sources

- H. R. Miller, [“On relations between Adams spectral sequences, with an application to the stable homotopy of a Moore space”](https://doi.org/10.1016/0022-4049(81)90064-5), *Journal of Pure and Applied Algebra* **20** (1981), 287–312.
- M. Mahowald, [“The image of $J$ in the $EHP$ sequence”](https://doi.org/10.2307/2007048), *Annals of Mathematics* **116** (1982), 65–112, Theorem 1.1.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://doi.org/10.1515/9781400882489), Annals of Mathematics Studies **128**, Princeton University Press, 1992, Chapter 7, Section 7.5.
