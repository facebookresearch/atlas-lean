# Complex comparison for geometric cusp forms

Fix integers $k,N\ge1$. For $z$ in the upper half-plane let $E_z=\mathbb C/(\mathbb Z+z\mathbb Z)$, with coordinate $u$ on the covering plane. Let $\alpha_z:\mu_N\hookrightarrow E_z$ send $e^{2\pi i/N}$ to the class of $1/N$. The map

$$
f\longmapsto F,\qquad F(z)=\frac{f(E_z,\alpha_z)}{(2\pi i\,du)^{\otimes k}}
$$

identifies the geometric space $S_{\mathbb C}$ with the classical space of weight-$k$ cusp forms on $\Gamma_1(N)$. For $d\in(\mathbb Z/N\mathbb Z)^\times$, replacing $\alpha$ by $d\alpha$ in the law corresponds to $F\mapsto F|_k\gamma$ for any $\gamma\in\Gamma_0(N)$ with lower right entry congruent to $d$ modulo $N$.

For $q=e^{2\pi i z}$ the analytic expansion of $F$ agrees coefficientwise with $f_\infty(q)$, the scalar obtained by evaluating $f$ on the Tate curve with the level embedding induced by $\mu_N\subset\mathbf G_m$ and dividing by $(dt/t)^{\otimes k}$ for the multiplicative coordinate $t$.

## Depends on

- [Cuspidality for geometric forms of level Γ₁(N)](cuspidality-for-geometric-forms-of-level-gamma-one.md)
- [Cusp form](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Congruence subgroup $\Gamma_0(N)$](../../../../../modular-forms-q-series/modular-forms/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- The normalized evaluation $f_\infty(q)$ of §2.5: use the Tate curve with its natural $\mu_N$-level embedding and the trivialization $(dt/t)^{\otimes k}$.

## Proof depends on

- [Complex uniformization of elliptic curves](../../../../../../AlgebraicGeometry/elliptic-curves/faltings-height-of-elliptic-curves/complex-uniformization.md)
- Compatibility of the lattice and multiplicative uniformizations with the level embedding, differential and action of $d$.
- Comparison of vanishing on the degenerate fibres with the analytic condition at every cusp.
- Identification of the normalized formal evaluation with the Fourier expansion at infinity for $q=e^{2\pi i z}$.

## Expansion

- Compare the lattice description with the multiplicative quotient via $t=e^{2\pi i u}$, including the differential and level point. Match the cusp conditions and the two actions of $d$.
- Compare formal evaluation at the Tate curve with the expansion of the analytic function on $0<|q|<1$.

## Sources

- P. Deligne and J.-P. Serre, [*Formes modulaires de poids 1*](https://www.numdam.org/item/ASENS_1974_4_7_4_507_0.pdf#page=6), Annales scientifiques de l’École Normale Supérieure (4) 7 (1974), §§1.2–1.4, p. 508, for the slash action and Fourier variable; (2.2.1), p. 510, and §2.4, (2.4.1)–(2.4.2), p. 511, for the identification and the operators; §2.5, pp. 511–512, especially the paragraph after (2.5.2), for equality with the formal expansion in the holomorphic case.
- P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in Mathematics 349 (1973), VII, §4 (not read; unverified), as cited in Deligne–Serre §2.5.
