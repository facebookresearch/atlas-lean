# Invariances and first two moments of the Critical 2D Stochastic Heat Flow

Let $\mathscr{Z}^{\vartheta}$ be the universal Critical 2D Stochastic Heat Flow. It is translation invariant in space and time: for every $a\ge0$ and $b\in\mathbb{R}^2$,

$$
\bigl(\mathscr{Z}^{\vartheta}_{s+a,t+a}(d(x+b),d(y+b))\bigr)_{0\le s\le t}
\stackrel{d}{=}
\bigl(\mathscr{Z}^{\vartheta}_{s,t}(dx,dy)\bigr)_{0\le s\le t}.
$$

It satisfies the scaling covariance: for every $c>0$,

$$
\bigl(\mathscr{Z}^{\vartheta}_{cs,ct}(\sqrt c\,dx,\sqrt c\,dy)\bigr)_{0\le s\le t}
\stackrel{d}{=}
\bigl(c\,\mathscr{Z}^{\vartheta+\log c}_{s,t}(dx,dy)\bigr)_{0\le s\le t}.
$$

With $g_t(z)=(2\pi t)^{-1}e^{-|z|^2/(2t)}$ and $K_t^\vartheta$ the kernel defined on [the first- and second-moment page](critical-polymer-first-second-moment-limits.md),

$$
\mathbb{E}[\mathscr{Z}^{\vartheta}_{s,t}(dx,dy)]
=\frac12 g_{(t-s)/2}(y-x)\,dx\,dy,
$$

and

$$
\operatorname{Cov}\!\left(
\mathscr{Z}^{\vartheta}_{s,t}(dx,dy),
\mathscr{Z}^{\vartheta}_{s,t}(dx',dy')
\right)
=\frac12 K_{t-s}^{\vartheta}(x,x';y,y')\,dx\,dy\,dx'\,dy'.
$$

## Depends on

- [Universal Critical 2D Stochastic Heat Flow limit](critical-2d-stochastic-heat-flow-limit.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)

## Proof depends on

- [Universal Critical 2D Stochastic Heat Flow limit](critical-2d-stochastic-heat-flow-limit.md)
- [First and second moment limits in the critical window](critical-polymer-first-second-moment-limits.md)
- [Higher-moment control for critical 2D polymer partition functions](critical-polymer-higher-moment-control.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *The critical 2d Stochastic Heat Flow*, *Inventiones Mathematicae* 233 (2023), 325–460, Theorem 1.2, equations (1.12)–(1.13), Theorem 6.1, and Section 9.2. Read in the authors' submitted-final manuscript dated 2023-01-31, whose numbering these locators follow; the published *Inventiones Mathematicae* numbering and text were not checked.
