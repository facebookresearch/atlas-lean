# The models of the patch blueprint are the punctured tilings

For $K \ge 117$ and $L \ge 2K + 14$, reading the patches of radius $K\rho$ about the positions reached by words of generators is a homeomorphism from the punctured tilings of a set of punctured tiles with finite local complexity onto the models of its patch blueprint.

Let $\mathcal{P}$ be a set of [punctured tiles](punctured-tiles-and-finite-local-complexity.md) of $\mathbb{R}^d$ with finite local complexity such that $\Omega(\mathcal{P}) \ne \varnothing$, let $\rho$, $M$, $S$ and $\mathrm{val}$ be as for its [patch blueprint](patch-blueprint-of-punctured-tiles.md) $\Gamma(\mathcal{P}, K, L)$, and define $\Psi\colon \Omega_\circ(\mathcal{P}) \to (M \cup \{\varnothing\})^{S^*}$ by induction on the length of words:

1. $\Psi(T)(\varepsilon) = T \sqcap B_{K\rho}$;
2. for $w \in S^*$ and $s \in S$, $\Psi(T)(ws) = (T - \mathrm{val}(ws)) \sqcap B_{K\rho}$ if $\Psi(T)(w) \ne \varnothing$, $\mathfrak{i}(s) = \Psi(T)(w)$ and $T - \mathrm{val}(ws) \in \Omega_\circ(\mathcal{P})$, and $\Psi(T)(ws) = \varnothing$ otherwise.

**Proposition (Barbieri and Bitar).** For all integers $K \ge 117$ and $L \ge 2K + 14$, the map $\Psi$ is a homeomorphism from $\Omega_\circ(\mathcal{P})$, with its metric, onto the space $\mathcal{M}(\Gamma(\mathcal{P}, K, L))$ of [models](blueprints-and-their-models.md) of the patch blueprint, with its product topology (Proposition 6.6 of the source).

The source does not claim that the bounds on $K$ and $L$ are optimal. It states the proposition without the hypothesis $\Omega(\mathcal{P}) \ne \varnothing$, which the patch blueprint needs.

## Depends on

- [The patch blueprint of a set of punctured tiles](patch-blueprint-of-punctured-tiles.md)
- [Punctured tiles, their tilings and finite local complexity](punctured-tiles-and-finite-local-complexity.md)
- [Blueprints, their models and model graphs](blueprints-and-their-models.md)

## Proof depends on

None.

## Expansion

Continuity and injectivity of $\Psi$ follow from its inductive definition: tilings that match in $B_{(3n + K)\rho}$ have images that agree on words of length at most $n$. The image $\Psi(T)$ is a model because $\Psi(T)(w) = (T - \mathrm{val}(w)) \sqcap B_{K\rho}$ for $w$ in its support and $\mathrm{val}$ is constant on the $\Gamma$-equivalence classes of the words in the support of a model, as the relations preserve valuations (Lemmas 6.3 and 6.7). Most of the work is surjectivity: for a model $\varphi$, the tiles $t_w = \mathrm{val}(w) + (\varphi(w) \sqcap \{0\})$ with $w \in \mathrm{supp}(\varphi)$ form a punctured tiling $T_\varphi$ with $\Psi(T_\varphi) = \varphi$. The proof is an induction on $n$ over the words all of whose prefixes have valuations of norm at most $n\rho$, showing that the patches they read agree where they overlap (Lemma 6.8 with Claims 6.9 to 6.12). It follows segments through the tiles in steps of length at most $3\rho$ (the interpolation lemma, Lemma 6.4) and between two tiles whose $K\rho$-balls share a point (the visibility lemma, Lemma 6.5), and the relations of length at most $2K + 14$ identify words that reach the same position. The claims in that proof also give that two words of the support of a model with the same valuation are $\Gamma$-equivalent, which the source's proof of Theorem 6.18 uses. A complete expansion states Lemmas 6.3 to 6.5 and Lemma 6.8, and this identification of words of equal valuation, as pages and links them.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Section 6.3 (Correspondence between models and punctured tilings), the map $\Psi$ and Proposition 6.6 with its proof through Lemmas 6.3 to 6.5, 6.7 and 6.8 and Claims 6.9 to 6.12.
