# The domino problem for punctured tiles with finite local complexity is undecidable in every dimension

For every dimension $d \ge 2$ and every finite set of tiles of $\mathbb{R}^d$ that tile space with finite local complexity, no algorithm decides whether
colored copies of the tiles, subject to finitely many forbidden patches, tile space; this holds even inside one fixed tiling.

**Theorem (Barbieri and Bitar).** Let $d \ge 2$ and let $\mathcal{P}$ be a finite set of [punctured tiles](punctured-tiles-and-finite-local-complexity.md) of $\mathbb{R}^d$ with finite local complexity such that $\Omega(\mathcal{P}) \ne \varnothing$. Then the [$\mathcal{P}$-domino problem](colored-tilings-and-the-punctured-domino-problem.md) is undecidable, and for every tiling $\widehat{T} \in \Omega(\mathcal{P})$ the $\widehat{T}$-domino problem is undecidable (Theorem 6.18 of the source). Here $\mathcal{P}$ and $\widehat{T}$ are fixed; an input is an alphabet $A$ with a finite set of colored pretiling codings of forbidden colored patches.

The nonemptiness hypothesis is not printed in Theorem 6.18 but is used by its proof, which goes through models of a patch blueprint quasi-isometric to $\mathbb{Z}^d$ (Proposition 6.13); if $\Omega(\mathcal{P}) = \emptyset$, for instance for $\mathcal{P}$ a single closed ball, FLC holds vacuously and the $\mathcal{P}$-domino problem always answers no.

This extends to every dimension $d \ge 2$ the planar results for [rhombus tilings](domino-problem-on-every-rhombus-subshift.md) and for [sets of tilings with finite local complexity](the-domino-problem-is-undecidable-on-every-set-o.md); for example it applies to the hat monotile and its tilings.

## Depends on

- [Colored tilings and the domino problem for punctured tiles](colored-tilings-and-the-punctured-domino-problem.md)
- [Punctured tiles, their tilings and finite local complexity](punctured-tiles-and-finite-local-complexity.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The domino problem on the patch blueprint is undecidable in dimension at least 2](domino-problem-on-the-patch-blueprint-is-undecidable.md)
- [The models of the patch blueprint are the punctured tilings](models-of-the-patch-blueprint-are-punctured-tilings.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

Take $K = 117$, $L = 248$ and the [patch blueprint](patch-blueprint-of-punctured-tiles.md) $\Gamma = \Gamma(\mathcal{P}, K, L)$. A nearest-neighbor forbidden pattern $p$ for $\Gamma$ over $A$, with $p(\varepsilon) = (m, a)$ and $p(s) = (m', b)$, becomes the set $\mathcal{C}_p$ of colored pretiling codings of the patch $m \cup (m' + \mathrm{val}(s))$ that give its tile at the origin the color $a$, its tile at position $\mathrm{val}(s)$ the color $b$, and its other tiles any colors; the positions of its tiles lie in the punctured position group, as do those of every tile of a punctured tiling, which the source derives from the interpolation lemma (Lemma 6.4). The map from a finite set $\mathcal{N}$ of such patterns to $\mathcal{C} = \bigcup_{p \in \mathcal{N}} \mathcal{C}_p$ is computable, since $M$ and $S$ are finite. Through the homeomorphism $\Psi$ of the [correspondence between models and punctured tilings](models-of-the-patch-blueprint-are-punctured-tilings.md), a colored tiling in $\Omega(\mathcal{P}, A, \mathcal{F}(\mathcal{C}))$, shifted to be punctured, gives a configuration of $X[\Gamma, \mathcal{N}]$ on the model $\Psi(\pi(T))$, reading the color of the tile at each position $\mathrm{val}(w)$, and every configuration of $X[\Gamma, \mathcal{N}]$ on a model $\varphi$ gives a colored tiling with projection $\Psi^{-1}(\varphi)$ avoiding the coded patches, the color of the tile at position $\mathrm{val}(w)$ being $x(w)$; this is well defined because two words of the support of a model with the same valuation are $\Gamma$-equivalent, a fact the source's proof asserts and that comes from the claims in the proof of the correspondence (Lemma 6.8). So the map many-one reduces the $\Gamma$-domino problem to the $\mathcal{P}$-domino problem and, after shifting $\widehat{T}$ to a punctured tiling, the $\Psi(\widehat{T})$-domino problem to the $\widehat{T}$-domino problem; both are undecidable by [the undecidability on the patch blueprint](domino-problem-on-the-patch-blueprint-is-undecidable.md).

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Theorem 6.18 of Section 6.4 (The domino problem on geometric tilings) with its proof and the remark after it, Definitions 6.16 and 6.17, Proposition 6.13, Lemma 6.4 and Example 6.1 (the hat tiles).
