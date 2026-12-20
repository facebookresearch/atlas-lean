# Paracontrolled solutions of the rough heat equation

Every KPZ enhancement drives a linear rough heat equation with a unique global paracontrolled solution. The solution is nonnegative for nonnegative data. When the enhancement comes from space-time white noise, the solution is almost surely the Itô solution.

Fix $\alpha\in(1/3,1/2)$ and use the notation of the [renormalized KPZ enhancement](kpz-enhancement.md). For $\mathbb Y=(Y,Y^{(2)},Y^{(3)},Y^{(4a)},Y^{(4b)},\mathrm DP\circ\mathrm DY)\in\mathcal Y_{\mathrm{kpz}}$, write $\theta=\mathcal LY$ and let $P$ solve $\mathcal LP=\mathrm DY$, $P(0)=0$.

For $T>0$, a triple $(w,w',w^\sharp)$ belongs to $\mathcal D_{\mathrm{rhe}}(T)=\mathcal D_{\mathrm{rhe},\mathbb Y}(T)$ if $w'\in\mathcal L^\alpha_T$, $w^\sharp\in\mathcal L^{2\alpha+1}_T$ and, on $[0,T]$,

$$
w=e^{Y+Y^{(2)}+2Y^{(3)}}\,w^P,\qquad w^P=w'\prec\!\!\!\prec P+w^\sharp .
$$

Here $\prec\!\!\!\prec$ is the source's modified paraproduct. For such $w$, $w\diamond\theta$ is the source's renormalized product (39):

- it equals $w(\theta-c^{(2)})$ when $\mathbb Y=\Theta_{\mathrm{kpz}}(\theta,c^{(2)},c^{(4b)})$ with $\theta\in\mathcal LC^{\alpha/2}_{\mathrm{loc}}(\mathbb R,C^\infty(\mathbb T))$;
- it depends continuously on $(\mathbb Y,w',w^\sharp)\in\mathcal Y_{\mathrm{kpz}}\times\mathcal L^\alpha\times\mathcal L^{2\alpha}$.

Then for every $\mathbb Y\in\mathcal Y_{\mathrm{kpz}}$, every $w_0\in\mathcal C^{2\alpha+1}$ and every $T>0$, the rough heat equation

$$
\mathcal Lw=w\diamond\theta,\qquad w(0)=e^{Y(0)}w_0,
$$

has a unique solution $(w,w',w^\sharp)\in\mathcal D_{\mathrm{rhe}}(T)$ on $[0,T]$. The solution is nonnegative whenever $w_0$ is nonnegative. If $\mathbb Y$ is the [KPZ enhancement of a space-time white noise](kpz-enhancement-of-space-time-white-noise.md) $\xi$, then $w$ is almost surely equal to the Itô solution of this equation driven by $\xi$.

## Depends on

- [Renormalized KPZ enhancement](kpz-enhancement.md)
- [KPZ enhancement of space-time white noise](kpz-enhancement-of-space-time-white-noise.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)

## Proof depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [KPZ enhancement of space-time white noise](kpz-enhancement-of-space-time-white-noise.md)

## Expansion

Give a page to the Itô solution of the multiplicative stochastic heat equation $\mathcal Lw=w\xi$ on $\mathbb T$, driven by a space-time white noise on $\mathbb R\times\mathbb T$, and list it under Depends on. The statement's last sentence uses it. It is the periodic counterpart of the [Walsh mild solution](../../stochastic-heat-equation-and-kpz/stochastic-heat-equation-walsh-mild-solution.md).

Give pages to these ingredients of the source's proof and list them under Proof depends on:

- the definition and continuity of the product $w\diamond\theta$ (equation (39) and Lemma 4.3, p. 28);
- its agreement with the Itô integral for an enhancement of white noise (Proposition 4.4, p. 29);
- Bony's associativity estimate (Lemma 2.6, p. 12);
- the paracontrolled fixed point for equation (40) (p. 30).

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 4.2: the paracontrolled ansatz, p. 27;
  - equation (39) and Lemma 4.3, p. 28;
  - Proposition 4.4, p. 29;
  - Theorem 4.5 and equation (41), p. 30.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
