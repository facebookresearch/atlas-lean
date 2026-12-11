# Global existence of paracontrolled solutions to the KPZ equation

For every KPZ enhancement, the paracontrolled solution of the periodic KPZ equation from a $\mathcal C^{2\alpha+1}$ perturbation of the enhancement's linear solution exists for all times.

Fix $\alpha\in(1/3,1/2)$, use the notation of the [renormalized KPZ enhancement](kpz-enhancement.md) and let $\mathcal D_{\mathrm{kpz}}(T)$ be as in the [local existence and uniqueness of paracontrolled solutions to the KPZ equation](paracontrolled-kpz-local-existence-and-uniqueness.md). Let $\mathbb Y\in\mathcal Y_{\mathrm{kpz}}$, $\theta=\mathcal LY$ and $h_0\in\mathcal C^{2\alpha+1}$.

Then the explosion time of that theorem is $T^*=\infty$. For every $T>0$ there is a unique $(h,h',h^\sharp)\in\mathcal D_{\mathrm{kpz}}(T)$ solving

$$
\mathcal Lh=(\mathrm Dh)^{\diamond2}+\theta,\qquad h(0)=Y(0)+h_0,
$$

on $[0,T]$.

## Depends on

- [Renormalized KPZ enhancement](kpz-enhancement.md)
- [Local existence and uniqueness of paracontrolled solutions to the KPZ equation](paracontrolled-kpz-local-existence-and-uniqueness.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Local existence and uniqueness of paracontrolled solutions to the KPZ equation](paracontrolled-kpz-local-existence-and-uniqueness.md)
- [Cole–Hopf correspondence between paracontrolled KPZ and rough heat equation solutions](kpz-rough-heat-cole-hopf-correspondence.md)

## Expansion

The source obtains this by combining Theorem 7.3 with Corollary 4.10 (proof of Corollary 7.5, p. 47). Give pages to these ingredients and list them under Proof depends on:

- the variational representation of the KPZ solution for smooth enhancements as the value function of a stochastic control problem (Theorem 7.3, p. 46). It rests on Üstünel's form of the Boué–Dupuis formula (Theorem 7.1, p. 44);
- the resulting bound $\|h\|_{C_TL^\infty}\le C(1+\|\bar h\|_{L^\infty})$, with $C$ depending only on $T$ and $\|\mathbb Y\|_{\mathcal Y_{\mathrm{kpz}}(T)}$ (Corollary 7.4, p. 46);
- the characterization of the explosion time as the blow-up time of $\|h(t)\|_{L^\infty}$ (Corollary 4.10, p. 33).

## Remarks

The source's claims beyond the statement above:

- "In Theorem 4.2, Theorem 4.9 and Theorem 6.13 we have $T^*=\infty$." (Corollary 7.5, p. 47) Theorem 4.9 there is the [Cole–Hopf correspondence](kpz-rough-heat-cole-hopf-correspondence.md), and Theorem 6.13 covers singular initial conditions.
- "for any $\omega$ for which $\xi(\omega)$ can be enhanced to a KPZ-enhancement (see Definition 4.1) and for any initial condition $h_0\in\mathcal C^\beta$ with $\beta>0$ there exists a unique global in time paracontrolled solution $h(\omega)$" (Introduction, p. 7)

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 7.1, Theorem 7.1 and Corollary 7.2, p. 44;
  - Theorem 7.3 and Corollary 7.4, p. 46;
  - Corollary 7.5 and its proof, p. 47.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
