# Integrable height gain and radius of a regeneration word

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $\nu$ be a probability law on rows, let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin, and let $\ell\in\mathbb R^d$ be a vector with $\langle X_n,\ell\rangle\to+\infty$, $P_0$-almost surely. Use the no-drop event $D_\ell$, the no-drop law $P^+_\ell$ with expectation $E^+_\ell$, the first regeneration word $W_0$, its height gain $\langle x(W_0),\ell\rangle$ and its radius $R(W_0)$, as in [Directional regeneration words](directional-regeneration-words.md).

1. If $|\ell_i|\le1$ for every coordinate $i$, then the height gain $\langle x(W_0),\ell\rangle$ is $P^+_\ell$-integrable and

    $$
    0<E^+_\ell\langle x(W_0),\ell\rangle\le\frac1{P_0(D_\ell)}.
    $$

2. If $\nu$ is uniformly elliptic, that is, for some $\kappa>0$ all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely, and if $\langle\ell,\ell\rangle=1$, then the radius $R(W_0)$ is $P^+_\ell$-integrable.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on:

- for part 1, the integrability of the number of strict records of the path of $W_0$ at the times $1,\dots,|W_0|$, with $P^+_\ell$-mean at most $1/P_0(D_\ell)$ (`conditioned_wordRecordCount_integrable`), and the bound of the height gain of a word by this number when $|\ell_i|\le1$ for every $i$ (`wordHeightGain_le_recordCount`);
- for part 2, linear lower and upper bounds, holding together with $P^+_\ell$-probability close to one, on the summed height gains of the first $k$ regeneration words for every $k$, from the strong law (`conditioned_height_template`); the lower bound on the probability of a fresh forward continuation, from uniform ellipticity (`forwardTemplate_probability_lower`); for a signed coordinate vector $u$, constants $a\ge1$ and $b\ge0$, the tilted coordinate $Y(x)=\langle x,u\rangle+ab\,\langle x,\ell\rangle$ and the running maximum $M_n=\max(0,\langle X_0,\ell\rangle,\dots,\langle X_n,\ell\rangle)$, the bound $(1-\varepsilon)^j$ on the $P_0$-probability that the ratio $Y(X_n)/(a(1+M_n))$ exceeds the $j$-th of a sequence of evenly spaced thresholds at a time $n$ up to which the heights stay in a strip $[0,H]$, given a set of paths of $P_0$-probability at least $\varepsilon$ along which the ratio stays controlled until the height exceeds $H$ (`ratio_hit_geometric`), and the bound $2d(1-\varepsilon)^j$ on the union of these events over the $2d$ signed coordinate vectors $u$ (`ratio_hit_union_bound`); and the lower bound of order $1/B$ on the $P_0$-probability of that union, at thresholds up to a fixed fraction of a large parameter $B$, that a nonintegrable radius would force (`conditioned_polynomial_ratio_lower`), which contradicts the union bound (`radius_integrable_of_template_constants`).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.conditioned_wordHeightGain_moments`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordHeightGain.lean#L230-L262) (part 1).
- [Claimed proof of `conditioned_wordRadius_integrable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordCoordinate.lean#L332-L376) (part 2).
- [*Directional transience implies ballisticity*, Lemma 2.1, p. 6](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=6), which states $0<\mathbb EL\le\mathbb ES_*\le p_h^{-1}$ for the height $h(x)=(\ell/\|\ell\|_\infty)\cdot x$, and [Proposition 2.2, p. 7](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=7), "Under the conditioned word law, $\mathbb ER<\infty$", with its claimed proof on pp. 7–10; claimed (preprint, 23 Sep 2026).
