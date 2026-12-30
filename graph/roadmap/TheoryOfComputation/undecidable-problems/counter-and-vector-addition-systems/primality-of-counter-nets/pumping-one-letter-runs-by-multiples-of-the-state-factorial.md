# Pumping a one-letter run of a one-counter net by multiples of $|Q|!$

Let $\mathcal V=(\Sigma,Q,Q_0,\delta,F)$ be a $1$-dimensional [counter net](counter-nets.md),
let $\sigma\in\Sigma$, and suppose that a run $\rho$ of $\mathcal V$ reading $\sigma^n$ has a
[$\ge0$ cycle](cycles-in-runs-of-one-counter-nets.md). Then, for each $m\in\mathbb N$, some run
$\rho'$ of $\mathcal V$ reads $\sigma^{n+m\,|Q|!}$, starts with the first configuration of
$\rho$, ends in the last state of $\rho$ and has
$\operatorname{eff}(\rho')\ge\operatorname{eff}(\rho)$.

## Depends on

- [Counter nets](counter-nets.md)
- [Cycles in runs of one-counter nets](cycles-in-runs-of-one-counter-nets.md)

## Proof depends on

- [A $\ge0$ or $>0$ cycle on one letter contains a pumpable simple cycle](non-negative-cycles-contain-pumpable-simple-cycles.md):
  a simple cycle of effect at least $0$, pumpable inside a $\ge0$ cycle of $\rho$.

Its proof also uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links two steps that the
argument uses and no page states: the length $\ell\le|Q|$ of a simple cycle divides $|Q|!$; and
pumping a simple cycle inside an infix of $\rho$ that is a cycle extends to a run on the whole
word, whose counter values after that infix rise by the added effect.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: Corollary 1 and the sentence before it, p. 9.
