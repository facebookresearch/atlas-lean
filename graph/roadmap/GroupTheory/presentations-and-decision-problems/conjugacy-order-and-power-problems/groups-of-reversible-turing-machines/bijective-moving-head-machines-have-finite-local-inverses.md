# Bijective moving-head machines have finite local inverses

Fix positive integers $d,n,k$. Put $\Gamma=\mathbb Z^d$, $\Sigma=\{0,\ldots,n-1\}$ and
$Q=\{1,\ldots,k\}$. A configuration consists of a tape $x:\Gamma\to\Sigma$, a state $q\in Q$
and an absolute head position $h\in\Gamma$. Write $H=\Sigma^\Gamma\times Q\times\Gamma$.

Let $T:H\to H$ be a [moving-head machine](reversible-turing-machine-group.md). Its finite
local rule reads the state and the tape on $h+R$, writes on $h+W$, and returns the new
state and head displacement. The finite windows $R,W\subseteq\Gamma$ are relative to the
old head. The tape outside $h+W$ is unchanged.

Then $T$ is bijective on $H$ if and only if it is reversible: there is a moving-head machine
$U:H\to H$ with

$$
T\circ U=U\circ T=\mathrm{id}_H.
$$

The inverse may have different finite read and write windows. Bijectivity refers to the
map on whole configurations, not to the table of the local rule.

## Depends on

- [Reversible Machines](reversible-turing-machine-group.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)

## Proof depends on

- [Moving-head local maps on the optional-head space](moving-head-local-maps-on-the-optional-head-space.md)
- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [A closed subset of a compact space is compact](../../../../Topology/compactness/closed-subset-compact.md)
- [Homeomorphisms from a compact space to a Hausdorff space](../../../../Topology/compactness/maps-from-compact-to-hausdorff/homeomorphism-criterion.md)

## Expansion

Distinguish continuity of the inverse on the space allowing a missing head from locality of
its restriction to configurations with one head.

## Sources

- [S. Barbieri, J. Kari and V. Salo, *The group of reversible Turing machines: subgroups, generators, and computability*, Forum of Mathematics, Sigma 13 (2025), e176](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/211ADC1F9478BC66C81233336975AC7F/S2050509425101187a.pdf): Definition 2.1, p. 6, and Corollary 2.5, p. 9 (not read; unverified).

The equivalence is derived here.
