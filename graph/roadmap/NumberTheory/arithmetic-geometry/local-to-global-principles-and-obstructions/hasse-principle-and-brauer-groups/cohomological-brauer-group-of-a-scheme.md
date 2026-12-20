# Cohomological and Azumaya Brauer groups of a scheme

The cohomological Brauer group $\operatorname{Br}(X) = H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m)$ of a scheme $X$ generalizes the Brauer group of central simple algebras over a field, receiving the Azumaya Brauer group $\operatorname{Br}_{\mathrm{Az}}(X)$ and carrying the algebraic–transcendental filtration over a base field $K$.

**Definition (Brauer groups of a scheme and algebraic filtration).** Let $X$ be a scheme.

1. The **cohomological Brauer group** of $X$ is the second étale cohomology group of the multiplicative group sheaf:

$$
\operatorname{Br}(X) := H^2_{\mathrm{\acute{e}t}}(X, \mathbb{G}_m).
$$

2. An **Azumaya $\mathcal{O}_X$-algebra** is a locally free $\mathcal{O}_X$-algebra $\mathcal{A}$ of finite positive rank that is étale-locally isomorphic to a matrix algebra $M_n(\mathcal{O}_X)$ ($n \ge 1$). Two Azumaya algebras $\mathcal{A}, \mathcal{B}$ are Brauer-equivalent if there exist finite-rank locally free $\mathcal{O}_X$-modules $\mathcal{E}, \mathcal{F}$ of everywhere positive rank such that $\mathcal{A} \otimes_{\mathcal{O}_X} \mathcal{E}nd(\mathcal{E}) \cong \mathcal{B} \otimes_{\mathcal{O}_X} \mathcal{E}nd(\mathcal{F})$. The equivalence classes under tensor product form the **Azumaya Brauer group** $\operatorname{Br}_{\mathrm{Az}}(X)$, which admits a canonical injection

$$
\operatorname{Br}_{\mathrm{Az}}(X) \hookrightarrow \operatorname{Br}(X)_{\mathrm{tors}} \subseteq \operatorname{Br}(X)
$$

(surjective onto $\operatorname{Br}(X)_{\mathrm{tors}}$ whenever $X$ is quasi-projective over a Noetherian ring, by Gabber's theorem, and equal to $\operatorname{Br}(X)$ when $X$ is regular integral quasi-compact with an ample line bundle).
3. When $X$ is a $K$-scheme over a field $K$ with separable closure $K^{\mathrm{sep}}$ and $\overline{X} = X \times_K K^{\mathrm{sep}}$, the **constant** and **algebraic** subgroups are defined by

$$
\operatorname{Br}_0(X) := \operatorname{im}\bigl(\operatorname{Br}(K) \to \operatorname{Br}(X)\bigr), \qquad \operatorname{Br}_1(X) := \ker\bigl(\operatorname{Br}(X) \to \operatorname{Br}(\overline{X})\bigr),
$$

giving the canonical filtration $\operatorname{Br}_0(X) \subseteq \operatorname{Br}_1(X) \subseteq \operatorname{Br}(X)$, with **transcendental Brauer quotient** $\operatorname{Br}(X)/\operatorname{Br}_1(X)$.

## Depends on

- [The small étale site is subcanonical](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/small-etale-site-is-subcanonical.md)
- [Pullback of étale cohomology along a morphism of schemes](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/pullback-of-etale-cohomology.md)

## Proof depends on

- [The small étale site is subcanonical](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/small-etale-site-is-subcanonical.md)
- [Pullback of étale cohomology along a morphism of schemes](../../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/pullback-of-etale-cohomology.md)

## Sources

- Alexander Grothendieck, *Le groupe de Brauer I: Algèbres d'Azumaya et interprétations diverses*, Séminaire Bourbaki, Vol. 9 (1964–1966), Exposé 290, 199–219 (reprinted in *Dix exposés sur la cohomologie des schémas*, North-Holland, 1968, 46–66), <https://www.numdam.org/item/SB_1964-1966__9__199_0/>.
- Jean-Louis Colliot-Thélène and Alexei N. Skorobogatov, *The Brauer–Grothendieck Group*, Ergebnisse der Mathematik und ihrer Grenzgebiete 71, Springer, 2021, Chapters 3 and 5, <https://doi.org/10.1007/978-3-030-74248-5>.
- Bjorn Poonen, *Rational Points on Varieties*, Graduate Studies in Mathematics 186, American Mathematical Society, 2017, §6.6, <https://doi.org/10.1090/gsm/186>.
