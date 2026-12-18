# The sunny-side-up and sofic subshifts on a Schreier graph

The colorings of a Schreier graph that mark a single vertex of one orbit, and what it means for a set of
colorings to be cut out by a tileset.

Let $\Gamma$ be the [Schreier graph](domino-problem-on-schreier-graphs.md) of a group $G = \langle A \rangle$
acting on a set $X$, with tilesets $\Theta \subseteq B \times A \times B$ and spaces of tilings
$X_\Theta \subseteq B^X$ as defined there.

**The sunny-side-up.** For a vertex $v$, the *sunny-side-up* $S_v \subseteq \{0, 1\}^X$ consists of the colorings
with a single $1$, at a vertex in the orbit of $v$ under the label-preserving automorphism group of the graph, together with the
all-$0$ coloring when that orbit is infinite.

**Soficity.** A set $S \subseteq \{0, 1\}^X$ of colorings is *sofic* when there are a tileset $\Theta$ and a map
$\pi : B \to \{0, 1\}$ with $S = \pi \circ X_\Theta$, that is, when projecting the tilings of $\Theta$ through
$\pi$ gives exactly $S$.

## Depends on

- [The domino problem on Schreier graphs](domino-problem-on-schreier-graphs.md)

## Proof depends on

None.

## Sources

- L. Bartholdi, "Monadic second-order logic and the domino problem on self-similar graphs", *Groups, Geometry, and Dynamics* 16(4):1423–1459, 2022, doi:[10.4171/GGD/689](https://doi.org/10.4171/GGD/689); read in [arXiv:2011.02735v1](https://arxiv.org/abs/2011.02735v1): Section 2.1, the sunny-side-up $S_v$ and soficity.
