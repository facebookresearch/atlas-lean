# Devinatz–Hopkins continuous descent for the K(n)-local sphere

For every prime $p$ and height $n \ge 1$, the $K(n)$-local sphere satisfies $L_{K(n)}\mathbb{S} \simeq E_n^{h\mathbb{G}_n}$ as continuous homotopy fixed points of Morava $E$-theory, with a strongly convergent descent spectral sequence $H_c^s(H; \pi_t E_n) \Rightarrow \pi_{t-s}(E_n^{hH})$ for every closed subgroup $H \le \mathbb{G}_n$.

Fix a prime $p$ and an integer $n \ge 1$, and let $E_n$ denote the height-$n$ Morava $E$-theory spectrum with its Goerss–Hopkins–Miller action by $\mathbb{G}_n$. For every closed subgroup $H \le \mathbb{G}_n$, Devinatz and Hopkins construct a $K(n)$-local commutative $E_\infty$-ring spectrum $E_n^{hH}$ (constructed as the $K(n)$-localized homotopy colimit $L_{K(n)} \operatorname{hocolim}_i E_n^{h(U_i H)}$ over a cofinal decreasing chain of open normal subgroups $U_i \trianglelefteq \mathbb{G}_n$) satisfying:

1. For $H = \mathbb{G}_n$, the unit map $L_{K(n)}\mathbb{S} \to E_n$ factors through a canonical equivalence of $K(n)$-local commutative ring spectra

$$
L_{K(n)}\mathbb{S} \xrightarrow{\;\sim\;} E_n^{h\mathbb{G}_n}.
$$

2. For every closed subgroup $H \le \mathbb{G}_n$ and finite spectrum $X$, there is a strongly convergent $K(n)$-local homotopy fixed point spectral sequence

$$
E_2^{s,t} = H_c^s\bigl(H; \pi_t(E_n \wedge X)\bigr) \Longrightarrow \pi_{t-s}\bigl(E_n^{hH} \wedge X\bigr),
$$

whose $E_2$-page is the continuous group cohomology of the profinite group $H$ with coefficients in the completed Morava module $\pi_t(E_n \wedge X)$. When $H$ is a finite subgroup of $\mathbb{G}_n$, $E_n^{hH}$ agrees with the ordinary homotopy fixed points of the discrete $H$-action on $E_n$.

## Expansion

Break the Devinatz–Hopkins proof into: (1) identification of the completed cooperation algebra $\pi_*(L_{K(n)}(E_n \wedge E_n)) \cong \operatorname{Map}_c(\mathbb{G}_n, \pi_* E_n)$ as continuous functions on $\mathbb{G}_n$ (Devinatz–Hopkins 2004, Section 2); (2) construction of $E_n^{hH}$ for open normal subgroups $U \triangleleft \mathbb{G}_n$ and closed subgroups $H = \bigcap HU$ via $K(n)$-local $E_n$-Adams resolutions; (3) verification of $E_n$-homology nilpotent completeness of $L_{K(n)}\mathbb{S}$ via the Devinatz–Hopkins–Smith nilpotence theorem; and (4) identification of the $K(n)$-local $E_n$-Adams spectral sequence with the continuous group cohomology spectral sequence $H_c^*(H; \pi_* E_n) \Rightarrow \pi_*(E_n^{hH})$.

## Depends on

- [Goerss–Hopkins–Miller realization of Morava E-theory](goerss-hopkins-miller-theorem.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Chromatic localization](../chromatic-localization.md)
- [Morava E-theory](../morava-e-theory.md)

## Proof depends on

- [Goerss–Hopkins–Miller realization of Morava E-theory](goerss-hopkins-miller-theorem.md)
- [Morava stabilizer group](morava-stabilizer-group.md)
- [Chromatic localization](../chromatic-localization.md)
- [The nilpotence theorem](../nilpotence-theorem.md)
- [The Adams–Novikov spectral sequence](../adams-novikov-spectral-sequence.md)
- [Closed subgroups as profinite groups](../../../topological-groups/profinite-groups-and-their-finite-quotients/closed-subgroups-as-profinite-groups.md), for the profinite group $H$ in the continuous cohomology term.
- [Closed subgroups as intersections of open subgroups](../../../topological-groups/open-subgroups-of-topological-groups/closed-subgroups-as-intersections-of-open-subgroups.md), for the intersection describing $H$.
- [Open normal subgroups in identity neighbourhoods](../../../topological-groups/open-subgroups-of-topological-groups/open-normal-subgroups-in-identity-neighbourhoods.md), for the open normal subgroups $U$ in the products $HU$.
- [The product of a subgroup and a normal subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/product-with-normal-subgroup.md), for $HU$ when $U$ is normal.

## Sources

- E. S. Devinatz and M. J. Hopkins, [“Homotopy fixed point spectra for closed subgroups of the Morava stabilizer groups”](https://doi.org/10.1016/S0040-9383(03)00029-6), *Topology* **43** (2004), 1–47, Theorems 1–3 and Appendix A.
