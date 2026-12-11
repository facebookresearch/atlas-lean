# A signed coordinate direction of transience

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $\nu$ be a uniformly elliptic probability law on rows: for some $\kappa>0$, all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely. Let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin, and let $\ell\in\mathbb R^d$ satisfy $\langle\ell,\ell\rangle=1$ and $\langle X_n,\ell\rangle\to+\infty$, $P_0$-almost surely. Use the no-drop law $P^+_\ell$ with expectation $E^+_\ell$ and the first regeneration word $W_0$, with displacement $x(W_0)$, of [Directional regeneration words](directional-regeneration-words.md). Write $U=\{\pm e_1,\dots,\pm e_d\}$ for the signed coordinate vectors.

1. For every $u\in U$ the coordinate gain $\langle x(W_0),u\rangle$ is $P^+_\ell$-integrable, and $E^+_\ell\langle x(W_0),u\rangle>0$ for at least one $u\in U$.
2. For every $u\in U$ with $E^+_\ell\langle x(W_0),u\rangle>0$, $\langle X_n,u\rangle\to+\infty$ $P^+_\ell$-almost surely.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)
- [Integrable height gain and radius of a regeneration word](regeneration-word-height-and-radius.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on:

- the strong laws along the regeneration words: for every $u\in U$, $P^+_\ell$-almost surely, $\frac1n\sum_{i<n}\langle x(W_i),u\rangle\to E^+_\ell\langle x(W_0),u\rangle$ and $R(W_n)/n\to0$ (`conditioned_word_spatial_strong_laws`, with `increment_sublinear_of_average`);
- the positions at the regeneration times as sums over the words, $\langle X_{T_n},u\rangle=\sum_{i<n}\langle x(W_i),u\rangle$ (`regeneration_coordinate_sum`), and the path between two regeneration times as the path of a regeneration word (`regeneration_span`);
- the interpolation between cut times: for integers $0=T_0<T_1<T_2<\cdots$ and real sequences $Y$, $f$ and $R$ with $Y(T_n)=\sum_{i<n}f(i)$, $\frac1n\sum_{i<n}f(i)\to m>0$, $R(k)/k\to0$ and $|Y(n)-Y(T_k)|\le R(k)$ whenever $T_k\le n<T_{k+1}$, one has $Y(n)\to+\infty$ (`scalar_cut_interpolation`).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.conditioned_wordCoordinate_integrable`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordCoordinate.lean#L401-L408); [claimed proof of `conditioned_coordinate_positive_mean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Geometry/WordCoordinate.lean#L410-L440) (part 1).
- [Claimed proof of `conditioned_coordinate_transience`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Walk/FixedQuenchedKernel.lean#L70-L90), with [claimed proof of the strong laws along the regeneration words, `conditioned_word_spatial_strong_laws`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Walk/FixedQuenchedKernel.lean#L12-L30) (part 2).
- [*Directional transience implies ballisticity*, Corollary 2.3, p. 10](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=10), which takes the signed coordinate from a deterministic limiting ray $r$, with $r_1>0$ after a signed permutation of the axes, and concludes $(X_n)_1\to+\infty$ almost surely; claimed (preprint, 23 Sep 2026).
