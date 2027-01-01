# The regular part of a fibre

Let $f:M\to N$ be a smooth map between Hausdorff, second-countable real smooth manifolds without boundary of finite dimensions $m$ and $n$. Let $R=\{x\in M:df_x\text{ is surjective}\}$ be its regular locus.

For any $a\in N$, the fibre of $f|_R$ over $a$ is

$$
F_{\mathrm{reg}}=\{x\in R:f(x)=a\}.
$$

If nonempty, $F_{\mathrm{reg}}$ is a smooth embedded submanifold of $M$ of dimension $m-n$. No regularity is required of the points of $f^{-1}(a)$ outside $R$. When $a$ is a regular value, $F_{\mathrm{reg}}$ is the whole fibre.

## Depends on

- [Regular points and regular values](regular-points-and-values.md)
- [Smooth embeddings](../smooth-embeddings/smooth-embedding.md)

## Proof depends on

- [The submersion locus is open](../../derivatives/derivatives-and-tangent-maps-on-manifolds/is-open-set-of-surjective-mfderiv.md)
- [Surjectivity in terms of rank](../../derivatives/derivatives-and-tangent-maps-on-manifolds/surjective-mfderiv-iff-finrank-range-eq.md)
- [Fibres of constant rank](constant-rank-fibres.md)

## Sources

- Marco Gualtieri, [*Geometry and Topology I*](https://www.math.utoronto.ca/mgualt/courses/MAT1300F-2012/docs/1300-2012-notes.pdf#page=18), University of Toronto, 2012, Propositions 2.12 and 2.14 and Definition 2.15, p. 18, for the map $f|_R:R\to N$.
- Frédéric Paulin, [*Variétés différentielles et formes différentielles*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/polyPaulin2018.pdf#page=13), Université Paris-Saclay, 2018–19, Porisme 1.22 and its proof, p. 26 (openness of the submersion locus and fibres of a submersion).
