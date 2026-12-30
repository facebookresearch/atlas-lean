# Under containment, the reduction net accepts a one-counter language

Let $\mathcal C$ be the [reduction net](reduction-net-of-two-one-counter-nets.md) of
$1$-dimensional counter nets $\mathcal A$ and $\mathcal B$ over an alphabet $\Sigma$, built with
the separator letter $\triangleright\notin\Sigma\cup\Lambda$, where $\Lambda=\{a,b,c,\#\}$. If
$L(\mathcal A)\subseteq L(\mathcal B)$, then
$L(\mathcal C)=\{u\triangleright v: u\in L(\mathcal B),\ v\in\Lambda^*\}$, and some
$1$-dimensional counter net accepts this language. So $\mathcal C$ is $(1,1)$-composite, and
hence neither [dimension-minimal nor prime](prime-and-dimension-minimal-counter-nets.md).

## Depends on

- [Counter nets](counter-nets.md)
- [The reduction net of two one-counter nets](reduction-net-of-two-one-counter-nets.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

## Proof depends on

None among the pages.

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering and pages are used: proof of Theorem 2, first direction, Section 5, p. 15.
