# Cole–Hopf correspondence between paracontrolled KPZ and rough heat equation solutions

Up to the first time it vanishes somewhere, the logarithm of a paracontrolled solution of the rough heat equation is a paracontrolled solution of the KPZ equation. Conversely, the exponential of a paracontrolled KPZ solution solves the rough heat equation.

Fix $\alpha\in(1/3,1/2)$, $\mathbb Y\in\mathcal Y_{\mathrm{kpz}}$ and $w_0\in\mathcal C^{2\alpha+1}$, with the notation of the [renormalized KPZ enhancement](kpz-enhancement.md).

Let $w$ be the [paracontrolled solution of the rough heat equation](paracontrolled-rough-heat-equation.md) $\mathcal Lw=w\diamond\theta$, $w(0)=e^{Y(0)}w_0$, and set

$$
T^*=\inf\Bigl\{t\geqslant0:\min_{x\in\mathbb T}w(t,x)=0\Bigr\}.
$$

Then for every $T<T^*$ the function $\log w|_{[0,T]}$ belongs to $\mathcal D_{\mathrm{kpz}}(T)$ and solves the [KPZ equation](paracontrolled-kpz-local-existence-and-uniqueness.md) $\mathcal Lh=(\mathrm Dh)^{\diamond2}+\theta$ driven by $\mathbb Y$ and started in $Y(0)+\log w_0$.

Conversely, if $T>0$ and $h\in\mathcal D_{\mathrm{kpz}}(T)$ solves the KPZ equation driven by $\mathbb Y$ and started in $Y(0)+h_0$, then $w=\exp(h)$ solves the rough heat equation with $w_0=\exp(h_0)$.

## Depends on

- [Renormalized KPZ enhancement](kpz-enhancement.md)
- [Paracontrolled solutions of the rough heat equation](paracontrolled-rough-heat-equation.md)
- [Local existence and uniqueness of paracontrolled solutions to the KPZ equation](paracontrolled-kpz-local-existence-and-uniqueness.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)

## Proof depends on

- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)

## Expansion

Give pages to these steps of the source's proof and list them under Proof depends on:

- the paracontrolled chain rule: for $F\in C^2$, $F(h^P)-(F'(h^P)h')\prec\!\!\!\prec P\in\mathcal L^{2\alpha+1-\varepsilon}$ (Lemma 4.6, p. 31). Its proof uses Bony's associativity estimate (Lemma 2.6, p. 12) and a Young-integral bound;
- from a KPZ solution $h$ to the rough heat equation for $e^h$ (Lemma 4.7, p. 31);
- from a strictly positive solution $w$ of the rough heat equation to the KPZ equation for $\log w$ (Lemma 4.8, p. 32).

## Remarks

The source's claims beyond the statement above:

- "As an immediate consequence we obtain a better characterization of the blow up time for the solution to the KPZ equation: Corollary 4.10. In the context of Theorem 4.2, the explosion time $T^*$ of the paracontrolled norm of the solution $h$ to the KPZ equation is given by $T^*=\inf\{t\geqslant0:\min_{x\in\mathbb T}\exp(h(t,x))=0\}=\sup\{t\geqslant0:\|h(t)\|_{L^\infty}<\infty\}$." (p. 33)

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 4.3, Lemmas 4.6–4.8, pp. 31–32;
  - Theorem 4.9, pp. 32–33;
  - Corollary 4.10, p. 33.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
