# Velocity from regeneration words of finite mean duration

The following is claimed in the openai/math directional ballisticity formal development (revision 3344da59).

Let $\nu$ be a uniformly elliptic probability law on rows: for some $\kappa>0$, all $2d$ entries of a row are at least $\kappa$, $\nu$-almost surely. Let $P_0$ be the [annealed path law](nearest-neighbor-environment-law.md) from the origin, and let $\ell\in\mathbb R^d$ satisfy $\langle\ell,\ell\rangle=1$ and $\langle X_n,\ell\rangle\to+\infty$, $P_0$-almost surely. Use the no-drop law $P^+_\ell$ with expectation $E^+_\ell$ and the first regeneration word $W_0$, with displacement $x(W_0)$ and length $|W_0|$, of [Directional regeneration words](directional-regeneration-words.md). Suppose that $|W_0|$ is $P^+_\ell$-integrable, and define $v\in\mathbb R^d$ by

$$
v_i=\frac{E^+_\ell\,[x(W_0)_i]}{E^+_\ell\,|W_0|}\qquad(1\le i\le d),
$$

where $x(W_0)_i$ is the $i$-th coordinate of the displacement. Then $\langle v,\ell\rangle>0$, and $X_n/n\to v$ coordinatewise, $P_0$-almost surely.

## Depends on

- [IID nearest-neighbor environments and the annealed path law](nearest-neighbor-environment-law.md)
- [Directional regeneration words](directional-regeneration-words.md)

## Proof depends on

- [I.i.d. regeneration words under the no-drop law](iid-regeneration-words.md)
- [Integrable height gain and radius of a regeneration word](regeneration-word-height-and-radius.md)
- [A signed coordinate direction of transience](signed-coordinate-direction-of-transience.md)
- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

The prerequisites still to be written are listed under Expansion.

## Expansion

Give pages to the development's ingredients of this proof, and list them under Proof depends on:

- the strong laws along the regeneration words: $P^+_\ell$-almost surely, $T_n/n\to E^+_\ell|W_0|$ (`conditioned_word_temporal_strong_law`) and, for every coordinate $i$, $\frac1n\sum_{j<n}x(W_j)_i\to E^+_\ell[x(W_0)_i]$ and $R(W_n)/n\to0$ (`conditioned_word_spatial_strong_laws`);
- the positions at the regeneration times as sums over the words (`regeneration_coordinate_sum`), and the path between two regeneration times as the path of a regeneration word (`regeneration_span`);
- the interpolation between cut times: for integers $0=T_0<T_1<T_2<\cdots$ and real sequences $Y$ and $R$ with $T_n/n\to t>0$, $Y(T_n)/n\to m$, $R(k)/k\to0$ and $|Y(n)-Y(T_k)|\le R(k)$ whenever $T_k\le n<T_{k+1}$, one has $Y(n)/n\to m/t$ (`scalar_cut_speed`);
- the positivity of $E^+_\ell|W_0|$ (`conditioned_wordDuration_mean_positive`), and $\langle v,\ell\rangle$ as the mean height gain $E^+_\ell\langle x(W_0),\ell\rangle$ over $E^+_\ell|W_0|$ (`renewalVelocity_projection`).

## Sources

- [Claimed proof of `OAI.DirectionalTransience.velocity_from_integrable_words`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L63-L73), for [the velocity `renewalVelocity`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/VelocityWords.lean#L12-L14); [claimed proof of the strong law of the regeneration times, `conditioned_word_temporal_strong_law`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/Ballisticity/Renewal/DurationMoment.lean#L39-L51).
- [*Directional transience implies ballisticity*, proof of Proposition 2.5, p. 12](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Directional-transience-implies-ballisticity-September-23-2026/paper.pdf#page=12): "The iid-word strong laws now give the velocity as mean displacement divided by mean duration; its first coordinate is $\mathbb EL_{\rm s}/\mathbb E\tau_{\rm s}>0$", for the coordinate height $x_1$; claimed (preprint, 23 Sep 2026).
