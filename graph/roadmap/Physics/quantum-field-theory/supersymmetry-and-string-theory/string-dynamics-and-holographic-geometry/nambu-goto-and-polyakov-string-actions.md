# Nambu–Goto and Polyakov string actions

On a two-dimensional worldsheet, the Polyakov action of a string in Minkowski space is invariant under diffeomorphisms and Weyl rescalings; its metric equation says the induced metric is conformal to the worldsheet metric, and its critical points with nondegenerate induced metric are exactly the critical points of the Nambu–Goto area action.

**Setting.** Let $D\ge2$ and let $\mathbb{R}^{1,D-1}$ be $\mathbb{R}^D$ with metric $\eta=\mathrm{diag}(-1,1,\dots,1)$; indices $\mu,\nu$ run over $0,\dots,D-1$ and $X_\mu=\eta_{\mu\nu}X^\nu$. Let $T>0$ be a constant (the string tension), $\Sigma$ a smooth two-dimensional manifold with local coordinates $\sigma^a=(\sigma^0,\sigma^1)$, and $X:\Sigma\to\mathbb{R}^{1,D-1}$ smooth. The induced tensor is $\gamma_{ab}=\eta_{\mu\nu}\partial_aX^\mu\partial_bX^\nu$, and $X$ is a **timelike immersion** if $\det\gamma<0$ everywhere. For a timelike immersion and a Lorentzian metric $h$ on $\Sigma$, the Nambu–Goto and Polyakov actions over a compact region $K\subseteq\Sigma$ are

$$
S_{\mathrm{NG}}[X]=-T\int_K\sqrt{-\det\gamma}\;d^2\sigma,\qquad
S_{\mathrm{P}}[X,h]=-\frac T2\int_K\sqrt{-\det h}\;h^{ab}\,\eta_{\mu\nu}\,\partial_aX^\mu\partial_bX^\nu\;d^2\sigma .
$$

The Polyakov action makes sense for every smooth $X$. A critical point is a configuration whose first variation vanishes for all smooth variations $\delta X$, $\delta h$ with compact support in the interior of $\Sigma$ (and inside $K$).

**Theorem.**

1. **Symmetries.** $S_{\mathrm{P}}$ is invariant under diffeomorphisms of $\Sigma$, $(X,h)\mapsto(X\circ f,f^*h)$ with $K$ replaced by $f^{-1}(K)$; under Weyl rescalings $h\mapsto e^{2\omega}h$ for every smooth $\omega:\Sigma\to\mathbb{R}$; and under Poincaré transformations $X\mapsto\Lambda X+c$ of the target. $S_{\mathrm{NG}}$ is invariant under diffeomorphisms of $\Sigma$ and Poincaré transformations.
2. **Metric equation.** The variation with respect to $h$ is

    $$
    \delta S_{\mathrm{P}}=-\frac T2\int\sqrt{-\det h}\;T_{ab}\,\delta h^{ab}\,d^2\sigma,\qquad T_{ab}=\gamma_{ab}-\frac12\,h_{ab}\,h^{cd}\gamma_{cd}.
    $$

    The worldsheet stress tensor $T_{ab}$ is traceless, $h^{ab}T_{ab}=0$, and $T_{ab}=0$ holds if and only if $\gamma_{ab}=\lambda\,h_{ab}$ with $\lambda=\frac12h^{cd}\gamma_{cd}$.
3. **Matter equation.** The variation with respect to $X$ gives the wave equation $\partial_a\big(\sqrt{-\det h}\,h^{ab}\partial_bX^\mu\big)=0$.
4. **Classical equivalence.** Let $X$ be a timelike immersion. Then $(X,h)$ is a critical point of $S_{\mathrm{P}}$ if and only if $h=\mu\,\gamma$ for a nowhere-vanishing smooth function $\mu$ and $X$ is a critical point of $S_{\mathrm{NG}}$, that is,

    $$
    \partial_a\big(\sqrt{-\det\gamma}\;\gamma^{ab}\,\partial_bX^\mu\big)=0 .
    $$

    Conversely, for every critical timelike immersion $X$ of $S_{\mathrm{NG}}$ and every nowhere-vanishing smooth $\mu$, the pair $(X,\mu\gamma)$ is a critical point of $S_{\mathrm{P}}$. On such a pair $S_{\mathrm{P}}[X,\mu\gamma]=\operatorname{sgn}(\mu)\,S_{\mathrm{NG}}[X]$ on every compact region of a connected $\Sigma$, so the actions agree when $\mu>0$.
5. **Conformal gauge.** On a domain where $h=e^{2\omega}(-(d\sigma^0)^2+(d\sigma^1)^2)$, the equations of items 2 and 3 read $\partial_0^2X^\mu-\partial_1^2X^\mu=0$, $\eta_{\mu\nu}\partial_0X^\mu\partial_1X^\nu=0$ and $\eta_{\mu\nu}(\partial_0X^\mu\partial_0X^\nu+\partial_1X^\mu\partial_1X^\nu)=0$.

These are statements about the classical variational problems on a two-dimensional manifold; the string models built on them are proposed physical frameworks.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Tong, *Lectures on String Theory*, University of Cambridge Part III lecture notes ([arXiv:0908.0333v3](https://arxiv.org/abs/0908.0333v3)), §§1.2–1.3, equations (1.12) and (1.22)–(1.28).
- J. Polchinski, *String Theory, Vol. I: An Introduction to the Bosonic String*, Cambridge University Press, 1998, Chapter 1 (not read; unverified).
- M. B. Green, J. H. Schwarz and E. Witten, *Superstring Theory, Vol. 1: Introduction*, Cambridge University Press, 1987, Chapter 2 (not read; unverified).
- R. Penrose, *The Road to Reality: A Complete Guide to the Laws of the Universe*, Jonathan Cape, London, 2004, Chapter 31, §§31.5 and 31.9 (not read; unverified).
