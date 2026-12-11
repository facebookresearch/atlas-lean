# Local existence and uniqueness of paracontrolled solutions to the KPZ equation

Fix a KPZ enhancement and an initial condition that differs from the enhancement's linear solution by a $\mathcal C^{2\alpha+1}$ function. The periodic KPZ equation then has a unique paracontrolled solution up to a positive explosion time.

Fix $\alpha\in(1/3,1/2)$ and use the notation of the [renormalized KPZ enhancement](kpz-enhancement.md). For $\mathbb Y=(Y,Y^{(2)},Y^{(3)},Y^{(4a)},Y^{(4b)},\mathrm DP\circ\mathrm DY)\in\mathcal Y_{\mathrm{kpz}}$, write $\theta=\mathcal LY$ and let $P$ solve $\mathcal LP=\mathrm DY$, $P(0)=0$.

For $T>0$, a triple $(h,h',h^\sharp)$ belongs to $\mathcal D_{\mathrm{kpz}}(T)=\mathcal D_{\mathrm{kpz},\mathbb Y}(T)$ if $h'\in\mathcal L^\alpha_T$, $h^\sharp\in\mathcal L^{2\alpha+1}_T$ and, on $[0,T]$,

$$
h=Y+Y^{(2)}+2Y^{(3)}+h^P,\qquad h^P=h'\prec\!\!\!\prec P+h^\sharp .
$$

Here $\prec\!\!\!\prec$ is the source's modified paraproduct, which smooths its low-frequency factor in time at each dyadic scale. For such $h$, the renormalized square $(\mathrm Dh)^{\diamond2}$ is the source's bounded multilinear operator, defined through the paracontrolled product as for the rough Burgers equation. When $\mathbb Y=\Theta_{\mathrm{kpz}}(\theta,c^{(2)},c^{(4b)})$ with $\theta\in\mathcal LC^{\alpha/2}_{\mathrm{loc}}(\mathbb R,C^\infty(\mathbb T))$, it equals $(\mathrm Dh)^2-c^{(2)}$.

Then for every $\mathbb Y\in\mathcal Y_{\mathrm{kpz}}$ and $h_0\in\mathcal C^{2\alpha+1}$ there is $T^*\in(0,\infty]$ such that, for every $T<T^*$, the KPZ equation

$$
\mathcal Lh=(\mathrm Dh)^{\diamond2}+\theta,\qquad h(0)=Y(0)+h_0,
$$

has a unique solution $(h,h',h^\sharp)\in\mathcal D_{\mathrm{kpz}}(T)$ on $[0,T]$.

## Depends on

- [Renormalized KPZ enhancement](kpz-enhancement.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)

## Proof depends on

- [Paracontrolled distributions and multiplication theorem](paracontrolled-distributions-and-multiplication.md)
- [Gubinelli–Imkeller–Perkowski commutator lemma for paraproducts](gip-commutator-lemma-for-resonant-products.md)
- [Parabolic commutator estimate for the Duhamel integral and paraproducts](parabolic-commutator-for-paraproducts.md)
- [Parabolic Schauder estimates in Besov–Hölder spaces](parabolic-schauder-estimates-in-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)

## Expansion

Give pages to these ingredients of the source's proof and list them under Proof depends on:

- the rough Burgers equation:
  - the RBE enhancement (Definition 3.2, p. 19) and its paracontrolled distributions (Definition 3.3, p. 19);
  - the a priori estimates of Section 3.4 (pp. 18–23);
  - the local existence and uniqueness of its paracontrolled solutions (Theorem 3.5, p. 21);
- the correspondence between paracontrolled solutions of the KPZ and rough Burgers equations (Section 4.1, pp. 26–27). From it the source obtains this theorem "exactly as for the Burgers equation" (p. 26);
- the estimates for the modified paraproduct and the small-time gain (Lemmas 2.7, 2.10 and 2.11, pp. 12–13).

## Remarks

The source's claims beyond the statement above:

- "The map that sends $(\mathbb Y,h_0)\in\mathcal Y_{\mathrm{kpz}}\times\mathcal C^{2\alpha+1}$ to the solution $h\in\mathcal D_{\mathrm{kpz},\mathbb Y}$ is “continuous” in the sense of Theorem 3.7 and we can choose $T^*=\sup\{t\geqslant0:\|h\|_{\mathcal D_{\mathrm{kpz}}(t)}<\infty\}$." (Theorem 4.2, p. 27)
- "If $\mathbb X=\mathrm D\mathbb Y$, then $\mathbb X\in\mathcal X_{\mathrm{rbe}}$ and $u=\mathrm Dh\in\mathcal D_{\mathrm{rbe}}(T)$ solves the rough Burgers equation with data $\mathbb X$ and initial condition $u(0)=X(0)+\mathrm Dh_0$." (Theorem 4.2, p. 27)
- "We analyze the one-dimensional periodic Kardar–Parisi–Zhang equation in the language of paracontrolled distributions, giving an alternative viewpoint on the seminal results of Hairer." (Abstract, p. 1)

Two of these claims have pages of their own:

- That one can take $T^*=\infty$ is the [global existence of paracontrolled solutions to the KPZ equation](global-existence-of-paracontrolled-kpz-solutions.md).
- Hairer's rough-path solution of the periodic KPZ equation is the [rough-path solution map for the 1D KPZ equation](../../stochastic-heat-equation-and-kpz/hairer-kpz-regularity-and-renormalized-solution.md).

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 2.2, p. 12 (the modified paraproduct);
  - Section 4.1, equation (36) and the renormalized square, p. 26;
  - Theorem 4.2 and equation (37), p. 27.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
