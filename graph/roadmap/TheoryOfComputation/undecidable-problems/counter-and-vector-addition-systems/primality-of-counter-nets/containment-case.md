# Containment makes the second counter unnecessary

Let $\mathcal A$ and $\mathcal B$ be one-counter nets over $\Sigma$, and let $\mathcal C$ be their separator construction, with separator $\diamond$ and suffix alphabet $\Lambda=\{a,b,c,\#\}$. If $L(\mathcal A)\subseteq L(\mathcal B)$, then

$$
L(\mathcal C)=\{u\diamond v\mid u\in L(\mathcal B),\ v\in\Lambda^*\}.
$$

A single one-counter net accepts this language: retain the branch through $\mathcal B$ and its accepting sink, and drop the unused second counter. In this case $\mathcal C$ is neither dimension-minimal nor prime.

## Depends on

- [The separator construction for two one-counter nets](separator-construction.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)

## Proof depends on

No further prerequisites: the branch through $\mathcal B$ accepts every suffix after each prefix accepted by $\mathcal A$.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §5, proof of Theorem 2, containment case, p. 243.
