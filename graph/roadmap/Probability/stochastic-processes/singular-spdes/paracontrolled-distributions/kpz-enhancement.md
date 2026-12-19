# Renormalized KPZ enhancement

A KPZ enhancement is the data of the paracontrolled analysis of the periodic KPZ equation. It has six components: the linear solution, four renormalized iterated solutions and one resonant product. The space of KPZ enhancements is the closure of the enhancements of driving signals that are smooth in space.

Let $\mathbb T=\mathbb R/(2\pi\mathbb Z)$.

- $\mathcal L=\partial_t-\Delta$ is the heat operator with periodic boundary conditions on $\mathbb T$, $\mathrm D=\partial_x$, and $P_t=e^{t\Delta}$ ($t\ge0$) is the periodic heat semigroup.
- $\Pi_{\ne0}$ is the projection onto the nonzero spatial Fourier modes.
- $\mathcal C^\beta=B^\beta_{\infty,\infty}(\mathbb T)$ are the Hölder–Besov spaces.
- $CX=C(\mathbb R_+,X)$ carries the topology of uniform convergence on compacts, and $C_TX=C([0,T],X)$ the supremum norm.
- For $\beta\in(0,2)$, $\mathcal L^\beta=C^{\beta/2}_{\mathrm{loc}}L^\infty\cap C\mathcal C^\beta$ is the space of functions on $\mathbb R_+\times\mathbb T$ that are locally $\beta/2$-Hölder in time with values in $L^\infty(\mathbb T)$ and continuous in time with values in $\mathcal C^\beta$. Its finite-horizon version $\mathcal L^\beta_T=C^{\beta/2}_TL^\infty\cap C_T\mathcal C^\beta$ has the norm $\max\{\|f\|_{C^{\beta/2}_TL^\infty},\|f\|_{C_T\mathcal C^\beta}\}$.

Fix $\alpha\in(1/3,1/2)$. Let $\theta\in\mathcal L C^{\alpha/2}_{\mathrm{loc}}(\mathbb R,C^\infty(\mathbb T))$, that is $\theta=\mathcal Lf$ for a locally $\alpha/2$-Hölder map $f\colon\mathbb R\to C^\infty(\mathbb T)$, and let $c^{(2)},c^{(4b)}\in\mathbb R$. Let $Y,Y^{(2)},Y^{(3)},Y^{(4a)},Y^{(4b)},P$ solve the following equations on $\mathbb R_+\times\mathbb T$, where $\circ$ is Bony's resonant product:

$$
\begin{aligned}
\mathcal LY&=\theta, & \mathcal LY^{(2)}&=(\mathrm DY)^2-c^{(2)}, & \mathcal LY^{(3)}&=\mathrm DY\,\mathrm DY^{(2)},\\
\mathcal LY^{(4a)}&=\mathrm DY^{(3)}\circ\mathrm DY+c^{(4b)}/4, & \mathcal LY^{(4b)}&=\mathrm DY^{(2)}\,\mathrm DY^{(2)}-c^{(4b)}, & \mathcal LP&=\mathrm DY.
\end{aligned}
$$

All of them start from zero, except $Y$, which starts from the stationary initial condition

$$
Y(0)=\int_{-\infty}^0P_{-s}\Pi_{\ne0}\theta(s)\,ds .
$$

The **renormalized KPZ enhancement** of $\theta$ is

$$
\Theta_{\mathrm{kpz}}(\theta,c^{(2)},c^{(4b)})=\bigl(Y,Y^{(2)},Y^{(3)},Y^{(4a)},Y^{(4b)},\mathrm DP\circ\mathrm DY\bigr).
$$

The space $\mathcal Y_{\mathrm{kpz}}$ of **KPZ enhancements** is the closure of the image of $\Theta_{\mathrm{kpz}}$ in

$$
\mathcal L^\alpha\times\mathcal L^{2\alpha}\times\mathcal L^{\alpha+1}\times\mathcal L^{2\alpha+1}\times\mathcal L^{2\alpha+1}\times C\mathcal C^{2\alpha-1}.
$$

For $T>0$, $\mathcal Y_{\mathrm{kpz}}(T)$ is the set of restrictions of elements of $\mathcal Y_{\mathrm{kpz}}$ to $[0,T]$. The norm $\|\mathbb Y\|_{\mathcal Y_{\mathrm{kpz}}(T)}$ is the norm of $\mathbb Y$ in

$$
\mathcal L^\alpha_T\times\mathcal L^{2\alpha}_T\times\mathcal L^{\alpha+1}_T\times\mathcal L^{2\alpha+1}_T\times\mathcal L^{2\alpha+1}_T\times C_T\mathcal C^{2\alpha-1}.
$$

The source indexes $Y^{(2)},Y^{(3)},Y^{(4a)},Y^{(4b)}$ by binary trees with two, three, four and four leaves.

## Depends on

- [Littlewood–Paley dyadic blocks and Besov–Hölder spaces $B^s_{p, q}$](littlewood-paley-decomposition-and-besov-spaces.md)
- [Bony paraproduct decomposition and resonant product estimates](bony-paraproduct-and-resonant-product-estimates.md)
- [Hölder continuity on a set](../../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder-on.md)

## Proof depends on

None. This page defines the enhancement and its space.

## Remarks

The source's claims beyond the statement above. Tree-indexed terms are written in this page's notation, in brackets.

- "There are two other terms which need to be renormalized, [$Y^{(4a)}$] and [$Y^{(4b)}$]. But on the level of the equation these renormalizations will cancel exactly, so that it suffices to introduce the renormalization of [$Y^{(2)}_\varepsilon$] by subtracting $c_\varepsilon$." (Section 4.1, p. 25)
- "Observe the link between the renormalizations for [$Y^{(4a)}$] and [$Y^{(4b)}$]. It is chosen so that [$c^{(4b)}$] will never appear in the equation." (Section 4.1, p. 26)

That suitable renormalizations exist for regularized space-time white noise is the [KPZ enhancement of space-time white noise](kpz-enhancement-of-space-time-white-noise.md).

## Sources

- M. Gubinelli and N. Perkowski, *KPZ reloaded*, Comm. Math. Phys. 349 (2017), 165–269, [doi:10.1007/s00220-016-2788-3](https://doi.org/10.1007/s00220-016-2788-3):
  - Section 2.1, pp. 8–9 (notation and the spaces $\mathcal L^\beta$);
  - Section 4.1, Definition 4.1 and equations (34)–(35), p. 25.

  The locators are those of the authors' copy dated 22 September 2016, at https://www.mi.fu-berlin.de/math/groups/stoch/members/publ_Perkowski/2017_kpz-reloaded.pdf.
